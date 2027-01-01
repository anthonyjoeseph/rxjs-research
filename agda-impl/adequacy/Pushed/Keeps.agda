{-# OPTIONS --safe --guardedness #-}

-- A STEP OWES NOTHING BUT WHAT IS FRESH.  A run at or under `e` rises,
-- begins and runs marks there, so what it makes the tree owe is keyed
-- fresh under `e` (`adequacy.Pushed.Under`): whatever holds of every such
-- key, and held of every mark before the step, holds of every one after.
-- It makes no tape but by starting a cold, and shows one row at most.
module adequacy.Pushed.Keeps where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (Bool; true; false; not; if_then_else_; _∧_; _∨_)
open import Data.List using (List; []; _∷_; [_]; _++_; _ʳ++_; null)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁻ˡ to all-++ˡ; ++⁻ʳ to all-++ʳ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (pred; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Level using (Lift; lift) renaming (suc to lsuc; zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; last; _⊕_) renaming (sub to subᴾ)
open import operation.Key using (Key; at; after)
open import operation.driver.Pure using (PureObs; Tape; module Machine)
open Machine using (Ctx; top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody;
                    St; flatS; connS; CS; cs; attAt; free; cpAt; cutAt; overAt; Ev; nx; cp; Mode; subscribing; absorbed; rising;
                    Conf; ⟨_,_,_,_⟩; Shown; plug; own; unsubIf; cut; killAll; closed; closedUp; alive; ended; start; dequeue; admit; rise; run; begin;
                    leafM; Stepped; moved; starting; turn; quiet)
open import adequacy.Found using (Marked; ofK; attK; conK; joinK; leafK; stopK; cutK)
open import adequacy.Apart.Items using (items; csI; lhs; plug-items)
open import adequacy.Floor.Keys using (own-cls; ob)
open import adequacy.Pushed.Under using (Under; Fresh; fresh-at; fresh-pos; fresh-root; down)
open import adequacy.Pushed.Owed using (Owed; OwedL; OwedC; OwedK; csO; owed-ʳ++; owed-unsubIf; owed-cut; owed-killAll; owed-ended; owed-feed; Early)

-- A run is at or under a position while it runs.
At : ∀ {A} → Pos → Mode A → Pos → Set
At e absorbed p = ⊤
At e _        p = Under e p

-- A program that is no cold.
Warm : ∀ {Γ A} → PureObs Γ A → Set
Warm (cold _) = ⊥
Warm _        = ⊤

-- One row at most.
One : ∀ {R} → Shown R → Set
One []          = ⊤
One (_ ∷ [])    = ⊤
One (_ ∷ _ ∷ _) = ⊥

at-if : ∀ {A e p} b {x y : Mode A} → At e x p → At e y p → At e (if b then x else y) p
at-if true  hx hy = hx
at-if false hx hy = hy

module _ (M : Key → Set) (T : ∀ {A} → Tape A → Set) (e : Pos) (new : ∀ κ → Fresh e κ → M κ) where
  -- What a step hands on, where the runtime has no part in it.
  Kept : ∀ {R} → Stepped R → Set₁
  Kept (moved k r _)    = Lift (lsuc lzero) (OwedK M T k × At e (Conf.mode k) (Conf.pos k) × One r)
  Kept (starting _ _ _) = Lift (lsuc lzero) ⊥
  Kept (turn _)         = Lift (lsuc lzero) ⊥
  Kept quiet            = Lift (lsuc lzero) ⊥

  private
    KeptK : ∀ {R} → Conf R → Set
    KeptK k = OwedK M T k × At e (Conf.mode k) (Conf.pos k) × ⊤

    -- A step's mark, and a position's after.
    mk : ∀ {r} l {n} → Under e r → M (at (r ⊕ [ l ]))
    mk {r} l {n} u = new (at (r ⊕ [ l ])) (fresh-at l {n} u)

    aft : ∀ {r} → Under e r → M (after r)
    aft {r} u = new (after r) u

  begin-keeps : ∀ {R Γ A} (c : Ctx R Γ A) (o : PureObs Γ A) p → Warm o → Under e p → OwedC M T c → Kept (begin c o p)
  begin-keeps c (cold x)          p () u hc
  begin-keeps c empty             p _ u hc = lift ((hc , mk last u) , tt , tt)
  begin-keeps c (of [])           p _ u hc = lift ((hc , mk last u) , tt , tt)
  begin-keeps c (of (_ ∷ _))      p _ u hc = lift ((hc , mk (ix 0) u) , tt , tt)
  begin-keeps c (map f s)         p _ u hc = lift ((hc , tt) , u , tt)
  begin-keeps c (scan f z s)      p _ u hc = lift ((hc , tt) , u , tt)
  begin-keeps c (takeWhile i q s) p _ u hc = lift (((aft u , tt , hc) , tt) , u , tt)
  begin-keeps c (flatMap op f s)  p _ u hc = lift (((aft u , tt , hc) , tt) , u , tt)
  begin-keeps c (connect s b)     p _ u hc = lift ((((mk (ix 1) u , tt , tt) , tt , hc) , tt) , down (ix 0) u , tt)
  begin-keeps c (connected x)     p _ u hc with closedUp c x
  ... | true  = lift ((hc , mk last u) , tt , tt)
  ... | false = lift ((hc , tt) , tt , tt)
  begin-keeps c (defer l)         p _ u hc = lift ((hc , tt) , down (ix 1) u , tt)

  start-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls a p → Under e p
              → OwedC M T c → Owed M T o → OwedL M T ls → KeptK (start c op f ω d n q o ls a p)
  start-keeps c op f ω d n q o ls a p u hc ho hl with closed c
  ... | true  = (hc , ho , hl) , tt , tt
  ... | false = ((aft (down (ix 1) u) , ho , owed-ʳ++ M T ls hl tt , tt , hc) , tt) , down (ix 1) u , tt

  dequeue-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls p → Under e p
                → OwedC M T c → Owed M T o → OwedL M T ls → KeptK (dequeue c op f ω d n q o ls p)
  dequeue-keeps c op f ω d n []      o ls p u hc ho hl = (hc , ho , hl) , at-if (d ∧ (n ≡ᵇ 0) ∧ true) u tt , tt
  dequeue-keeps c op f ω d n (a ∷ q) o ls p u hc ho hl = start-keeps c op f ω d n q o ls a p u hc ho hl

  admit-keeps : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls a p → Under e p
              → OwedC M T c → Owed M T o → OwedL M T ls → Kept (admit c op f ω d n q o ls a p)
  admit-keeps c (mergeᶠ nothing)  f ω d n q o ls a p u hc ho hl = lift (start-keeps c _ f ω d n q o ls a p u hc ho hl)
  admit-keeps c (mergeᶠ (just m)) f ω d n q o ls a p u hc ho hl with n <ᵇ m
  ... | true  = lift (start-keeps c _ f ω d n q o ls a p u hc ho hl)
  ... | false = lift ((hc , ho , hl) , tt , tt)
  admit-keeps c switchᶠ           f ω d n q o ls a p u hc ho hl with killAll ls | owed-killAll M T ls hl
  ... | ls′ , t | hl′ = lift (start-keeps c _ f ω d 0 q o ls′ a p u hc ho hl′)
  admit-keeps c exhaustᶠ          f ω d n q o ls a p u hc ho hl with n ≡ᵇ 0
  ... | true  = lift (start-keeps c _ f ω d n q o ls a p u hc ho hl)
  ... | false = lift ((hc , ho , hl) , tt , tt)

  private
    -- A source's step at `p` fed to its body.
    fed : ∀ {R Γ X B} (c : Ctx R Γ B) k (s : St Γ X) (b : St (X ∷ Γ) B) (ev : Ev X) p → Under e p
        → All (Early M T p) (items (plug c (connS k s b))) → Owed M T b → Owed M T (Machine.feed (here refl) p ev b)
    fed c k s b ev p u hj hb =
      owed-feed M T p (λ j → mk (subᴾ j) u) (here refl) ev b
        (all-++ʳ (items s) (all-++ʳ (csI k) (all-++ˡ (csI k ++ items s ++ items b)
          (all-++ʳ (lhs c) (subst (All (Early M T p)) (plug-items c (connS k s b)) hj))))) hb

  rise-keeps : ∀ {R Γ A} (c : Ctx R Γ A) s (ev : Ev A) p → Under e p → All (Early M T p) (items (plug c s))
             → OwedC M T c → Owed M T s → Kept (rise c s ev p)
  rise-keeps top                 s ev     p u hj hc hs = lift ((tt , hs) , tt , tt)
  rise-keeps (inMap f c)         s ev     p u hj hc hs = lift ((hc , hs) , u , tt)
  rise-keeps (inScan f z c)      s (nx a) p u hj hc hs = lift ((hc , hs) , u , tt)
  rise-keeps (inScan f z c)      s cp     p u hj hc hs = lift ((hc , hs) , u , tt)
  rise-keeps (inCut l a c)       s ev     p u hj (ha , hc) hs = lift ((hc , ha , hs) , at-if l u tt , tt)
  rise-keeps (inLn b c)          s ev     p u hj hc hs = lift ((hc , hs) , u , tt)
  rise-keeps (inTake i q free c) s (nx a) p u hj (_ , hc) hs with q a | i
  ... | true  | _     = lift ((hc , tt , hs) , u , tt)
  ... | false | true  = lift ((hc , mk last u , hs) , down (ix 0) u , tt)
  ... | false | false = lift ((hc , mk last u , hs) , tt , tt)
  rise-keeps (inTake i q free c)       s cp p u hj (_ , hc) hs = lift ((hc , tt , hs) , u , tt)
  rise-keeps (inTake i q (cpAt r) c)   s ev p u hj (hw , hc) hs = lift ((hc , hw , hs) , tt , tt)
  rise-keeps (inTake i q (cutAt r) c)  s ev p u hj (hw , hc) hs = lift ((hc , hw , hs) , tt , tt)
  rise-keeps (inTake i q (overAt r) c) s ev p u hj (hw , hc) hs = lift ((hc , hw , hs) , tt , tt)
  rise-keeps (inOuter op f ω d n q ls c) o (nx a) p u hj (hl , hc) ho = admit-keeps c op f ω d n q o ls a p u hc ho hl
  rise-keeps (inOuter op f ω d n q ls c) o cp     p u hj (hl , hc) ho =
    lift ((hc , ho , hl) , at-if d tt (at-if (true ∧ (n ≡ᵇ 0) ∧ null q) u tt) , tt)
  rise-keeps (inLanes op f ω d n q o pre post c) s (nx b) p u hj (ho , hpr , hpo , hc) hs with alive s
  ... | true  = lift ((hc , ho , owed-ʳ++ M T pre hpr (hs , hpo)) , u , tt)
  ... | false = lift ((hc , ho , owed-ʳ++ M T pre hpr (hs , hpo)) , tt , tt)
  rise-keeps (inLanes op f ω d n q o pre post c) s cp     p u hj (ho , hpr , hpo , hc) hs with alive s
  ... | true  = lift (dequeue-keeps c op f ω d (pred n) q o (pre ʳ++ ended s ∷ post) p u hc ho (owed-ʳ++ M T pre hpr (owed-ended M T s hs , hpo)))
  ... | false = lift ((hc , ho , owed-ʳ++ M T pre hpr (hs , hpo)) , tt , tt)
  rise-keeps (inSrc k b c) s (nx a) p u hj (hk , hb , hc) hs = lift ((hc , hk , hs , fed c k s b (nx a) p u hj hb) , tt , tt)
  rise-keeps (inSrc k@(cs cl true sa ba as ow ca ea sr sc) b c)  s cp p u hj (hk , hb , hc) hs = lift ((hc , hk , hs , fed c k s b cp p u hj hb) , tt , tt)
  rise-keeps (inSrc k@(cs cl false sa ba as ow ca ea sr sc) b c) s cp p u hj (hk , hb , hc) hs = lift ((hc , hk , hs , fed c k s b cp p u hj hb) , tt , tt)
  rise-keeps (inBody (cs cl true sa ba as ow ca ea sr sc) o c)  s (nx b) p u hj (hk , ho , hc) hs = lift ((hc , hk , ho , hs) , u , tt)
  rise-keeps (inBody (cs cl false sa ba as ow ca ea sr sc) o c) s (nx b) p u hj (hk , ho , hc) hs = lift ((hc , hk , ho , hs) , tt , tt)
  rise-keeps (inBody (cs cl true sa ba as ow ca ea sr sc) o c)  s cp p u hj ((hb , ha , _) , ho , hc) hs = lift ((hc , (hb , ha , aft u) , ho , hs) , u , tt)
  rise-keeps (inBody (cs cl false sa ba as ow ca ea sr sc) o c) s cp p u hj (hk , ho , hc) hs = lift ((hc , hk , ho , hs) , tt , tt)

  -- A mark fresh under `e` run.
  run-keeps : ∀ {R Γ A} (c : Ctx R Γ A) {s : St Γ A} {m κ} → Marked s m → (m , κ) ∈ own s → (m ≡ leafM → ⊥) → Fresh e κ → ∀ r
            → OwedC M T c → Owed M T s → Kept (run c s m r)
  run-keeps c (ofK i p [])       (here refl) nl fr r hc hs with closed c
  ... | true  = lift ((hc , tt) , tt , tt)
  ... | false = lift ((hc , tt) , fresh-pos fr , tt)
  run-keeps c (ofK i p (x ∷ xs)) (here refl) nl fr r hc hs with closed c | xs
  ... | true  | _     = lift ((hc , tt) , tt , tt)
  ... | false | []    = lift ((hc , mk last (fresh-root p (ix i) fr)) , fresh-pos fr , tt)
  ... | false | _ ∷ _ = lift ((hc , mk (ix _) (fresh-root p (ix i) fr)) , fresh-pos fr , tt)
  run-keeps c (attK l p s) (here refl) nl fr r hc (_ , hs) with unsubIf (not l) s | owed-unsubIf M T (not l) s hs
  ... | s′ , t | h = lift ((hc , tt , h) , tt , tt)
  run-keeps c (conK k@(cs cl sl sa (just p) as ow ca ea sr sc) o b _ (inj₁ refl)) mi nl fr r hc ((_ , _ , hw) , ho , hb) with own-cls k {o} {b} mi
  ... | ob refl = lift ((((tt , aft (fresh-pos fr) , hw) , hb , hc) , ho) , fresh-pos fr , tt)
  run-keeps c (conK (cs cl sl sa nothing as ow ca ea sr sc) o b _ (inj₁ refl)) mi nl fr r hc hs = lift ((hc , hs) , tt , tt)
  run-keeps c (conK (cs cl sl sa ba (just p) ow ca ea sr sc) o b _ (inj₂ (inj₁ refl))) mi nl fr r hc ((h₁ , _ , h₃) , ho , hb)
    with unsubIf (not sl ∨ closed c) o | owed-unsubIf M T (not sl ∨ closed c) o ho
  ... | o′ , t | h = lift ((hc , (h₁ , tt , h₃) , h , hb) , tt , tt)
  run-keeps c (conK (cs cl sl sa ba nothing ow ca ea sr sc) o b _ (inj₂ (inj₁ refl))) mi nl fr r hc hs = lift ((hc , hs) , tt , tt)
  run-keeps c (conK (cs cl sl sa ba as (just p) ca ea sr sc) o b _ (inj₂ (inj₂ refl))) mi nl fr r hc ((h₁ , h₂ , _) , ho , hb)
    with unsubIf sa o | owed-unsubIf M T sa o ho
  ... | o′ , t | h = lift ((hc , (h₁ , h₂ , tt) , h , hb) , tt , tt)
  run-keeps c (conK (cs cl sl sa ba as nothing ca ea sr sc) o b _ (inj₂ (inj₂ refl))) mi nl fr r hc hs = lift ((hc , hs) , tt , tt)
  run-keeps c (joinK j g x q (nx a) ib) (here refl) nl fr r hc (_ , hb) = lift ((hc , hb) , at-if (g ∧ not (closed c)) (fresh-pos fr) tt , tt)
  run-keeps c (joinK j g x q cp ib)     (here refl) nl fr r hc (_ , hb) = lift ((hc , hb) , at-if (g ∧ not (closed c)) (fresh-pos fr) tt , tt)
  run-keeps c (leafK b l) mi nl fr r hc hl = ⊥-elim (nl refl)
  run-keeps c (stopK i q p s) (here refl) nl fr r hc (_ , hs) =
    lift ((hc , aft (fresh-root p last fr) , hs) , at-if (not (closed c)) (fresh-pos fr) tt , tt)
  run-keeps c (cutK i q p s) (here refl) nl fr r hc (_ , hs) with cut s | owed-cut M T s hs
  ... | s′ , t | h = lift ((hc , tt , h) , tt , tt)
