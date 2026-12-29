{-# OPTIONS --safe --guardedness #-}

-- THE SCAN IDLE BETWEEN ROWS (`CombIdle`): the routes a run of the scan
-- leaves are named for its last row's instant, which a wait
-- shares while one is open.
module simultaneous.HeldIdle where

open import simultaneous.CutEnv using (few; fin-ev)
open import simultaneous.Relabel using (++-split)
open import simultaneous.FlatCtx using (FlatCtx)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; ∷ʳ-injective)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; nothing)
open import Data.Nat using (ℕ; zero; suc)
import Data.Nat as ℕ
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_|>′_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
import Relation.Nullary as Nl
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (decidable-stable; _⊎-dec_)

open import Tree using (Obs; FlatOp; mergeᶠ; scan)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (enter; DenEnv; Ev; out; end; skip; pin; _≼_; _≺_; Den; module Op)
open import denotation.Read using (After; Visible; cursor; _∷_)
open import simultaneous.CutEnv using (GoodEnv; inv-ev; upto; ev)
open import denotation.Laws.Worlds using (Hots; Ok; ⊑-≼; InvAt; ⊕-assoc; ⊕-identityʳ; _⊑_)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-irrefl)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Idle; ToCome; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (outRows; init; from; past; lay; lay-in; from-++; run-row)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.CombRun using (comb-run; each-scan)
open import simultaneous.PosUnder using (sub-between)
open import simultaneous.Layers using (snoc-view; module ScanLayer; module EachLayer; scanRows; run-tail; cursor-snoc)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Stretch using (module Stretched)
open import simultaneous.WaitIdle using (module CombWait; outRows-++; below-aft; under-name)
open import simultaneous.OpenRoute using (horizon)
open import simultaneous.LiveRuns using (upto-last)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Out; Input; Routes; react; each)

-- WHERE A RUN OF THE SCAN STOPS IN WHAT ITS SOURCE LAYS OUT: at the
-- source's end, or inside one step's output, past every earlier step's.
CutLay : ∀ {B} → FlatOp → Out B → List (Pos × Ev (Maybe (Input B))) → List (Pos × Ev (IE B)) → Pos → Ev (IE B) → List (Pos × Ev (IE B)) → Set
CutLay op o rx rs₀ y e ext =
  (Σ _ λ rx₀ → Σ _ λ rx₂ → rx ≡ rx₀ ++ (y , end) ∷ rx₂ × rs₀ ≡ outRows op o rx₀ × e ≡ end)
  ⊎ Σ _ λ rx₀ → Σ Pos λ q → Σ _ λ x → Σ _ λ rx₂ → Σ _ λ L₀ → Σ _ λ ext′
    → rx ≡ rx₀ ++ (q , out x) ∷ rx₂ × rs₀ ≡ outRows op o rx₀ ++ L₀
    × L₀ ++ (y , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op o rx₀) x))

opaque
  cut-lay : ∀ {B} op (o : Out B) rx rs₀ {y e} ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op o rx → CutLay op o rx rs₀ y e ext
  cut-lay op o []                []          _   ()
  cut-lay op o []                (_ ∷ _)     _   ()
  cut-lay op o ((q , end) ∷ rx)  []          ext refl = inj₁ ([] , rx , refl , refl , refl)
  cut-lay op o ((q , end) ∷ rx)  (_ ∷ [])    _   ()
  cut-lay op o ((q , end) ∷ rx)  (_ ∷ _ ∷ _) _   ()
  cut-lay op o ((q , skip) ∷ rx) rs₀ ext eq with cut-lay op o rx rs₀ ext eq
  ... | inj₁ (rx₀ , rx₂ , refl , e₁ , e₂) = inj₁ ((q , skip) ∷ rx₀ , rx₂ , refl , e₁ , e₂)
  ... | inj₂ (rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂) = inj₂ ((q , skip) ∷ rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂)
  cut-lay op o ((q , pin r) ∷ rx) rs₀ ext eq with cut-lay op o rx rs₀ ext eq
  ... | inj₁ (rx₀ , rx₂ , refl , e₁ , e₂) = inj₁ ((q , pin r) ∷ rx₀ , rx₂ , refl , e₁ , e₂)
  ... | inj₂ (rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂) = inj₂ ((q , pin r) ∷ rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂)
  cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq
    with ++-split rs₀ ((y , e) ∷ ext) (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) eq
  ... | inj₁ ([] , e₁ , e₂) with cut-lay op (react op o x) rx [] ext e₂
  ...   | inj₁ (rx₀ , rx₂ , refl , e₃ , e₅) =
    inj₁ ((q , out x) ∷ rx₀ , rx₂ , refl ,
          trans (trans (sym (++-identityʳ rs₀)) (sym e₁))
                (trans (sym (++-identityʳ (lay q 0 (proj₂ (react op o x))))) (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)) ,
          e₅)
  ...   | inj₂ (rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl , e₃ , e₄) =
    inj₂ ((q , out x) ∷ rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl ,
          trans (trans (sym (++-identityʳ rs₀)) (sym e₁))
                (trans (sym (++-identityʳ (lay q 0 (proj₂ (react op o x)))))
                       (trans (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)
                              (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₀) L₀)))) ,
          e₄)
  cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₁ ((y′ , e′) ∷ m′ , e₁ , e₂) with ∷-injective e₂
  ... | refl , _ = inj₂ ([] , q , x , rx , rs₀ , m′ , refl , refl , sym e₁)
  cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₂ (m , e₁ , e₂) with cut-lay op (react op o x) rx m ext (sym e₂)
  ... | inj₁ (rx₀ , rx₂ , refl , e₃ , e₅) = inj₁ ((q , out x) ∷ rx₀ , rx₂ , refl , trans e₁ (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃) , e₅)
  ... | inj₂ (rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl , e₃ , e₄) =
    inj₂ ((q , out x) ∷ rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl ,
          trans e₁ (trans (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)
                          (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₀) L₀))) ,
          e₄)

-- WHAT THE SOURCE MEETS, LAID OUT, IS MET OF THE SCANNED STREAM: the scan
-- meets its source's rows, each folded, and the each lays every fold's
-- list beneath it.
comb-fwd : ∀ {B} op (d : Den (Maybe (Input B))) P {H H′ : Pos → Set}
         → InvAt H P (enter d P) → InvAt H′ P (enter (Op.scan (react op) init d) P)
         → ∀ {rx} → Met (enter d P) rx
         → Met (enter (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (proj₂ x)) (Op.scan (react op) init d)) P) (outRows op init rx)
comb-fwd op d P IS ISc {rx} mx with ScanLayer.in-go (react op) init d P (InvAt.func IS) ScanLayer.none mx
... | _ , ms , _ , _ , refl with EachLayer.Over.each-go proj₂ (Op.scan (react op) init d) P ISc (scanRows (react op) init rx) ms (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) ms
...   | _ , mE , _ , _ , eqr , _ = subst (Met _) (trans eqr (each-scan op init rx)) mE

comb-in : ∀ m {Γ B} op (s : Obs Timeline Γ (Maybe (Input B))) (ρ : DenEnv Γ) P → GoodEnv ρ → Ok (Hots ρ) P
        → ∀ {rx} → Met (enter (ev m s ρ) P) rx → Met (enter (ev m (each proj₂ (scan (react op) init s)) ρ) P) (outRows op init rx)
comb-in (upto K n) op s ρ P g ok =
  comb-fwd op (ev (upto K n) s ρ) P (inv-ev (upto K n) s ρ g P ok) (inv-ev (upto K n) (scan (react op) init s) ρ g P ok)

-- TWO ROWS OF ONE STEP'S OUTPUT are of one instant.
same-lay : ∀ {B} q (xs : List (IE B)) {y e z e′} → (y , e) ∈ lay q 0 xs → (z , e′) ∈ lay q 0 xs → nameOf y ≡ nameOf z
same-lay q xs iy iz with lay-in q 0 xs iy | lay-in q 0 xs iz
... | j , _ , ey , _ | j′ , _ , ez , _ = trans (sym (under-name (_ , ey))) (under-name (_ , ez))

past-++ : ∀ {B} op (o : Out B) rx zs → (∀ {c} → (c , end) ∈ rx → ⊥) → past op o (rx ++ zs) ≡ past op (past op o rx) zs
past-++ op o []                 zs ne = refl
past-++ op o ((q , out x) ∷ rx) zs ne = past-++ op (react op o x) rx zs (λ i → ne (there i))
past-++ op o ((q , end) ∷ rx)   zs ne = ⊥-elim (ne (here refl))
past-++ op o ((q , skip) ∷ rx)  zs ne = past-++ op o rx zs (λ i → ne (there i))
past-++ op o ((q , pin _) ∷ rx) zs ne = past-++ op o rx zs (λ i → ne (there i))

-- The source's end is laid out.
end-in : ∀ {B} op (o : Out B) rx {c} → (c , end) ∈ rx → Σ Pos λ c′ → (c′ , end) ∈ outRows op o rx
end-in op o ((q , out x) ∷ rx) (there i) = let (c′ , j) = end-in op (react op o x) rx i in c′ , ∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) j
end-in op o ((q , end) ∷ rx)   _         = q , here refl
end-in op o ((q , skip) ∷ rx)  (there i) = end-in op o rx i
end-in op o ((q , pin _) ∷ rx) (there i) = end-in op o rx i

-- WHAT A RUN OF THE SOURCE FIRST LAYS OUT: nothing, or a first row under
-- the row of the source that laid it.
first-loud : ∀ {B} op (o : Out B) zs → outRows op o zs ≡ []
           ⊎ Σ _ λ zs₀ → Σ Pos λ q → Σ _ λ e → Σ _ λ zs₁ → Σ Pos λ y → Σ _ λ e′ → Σ _ λ ext
             → zs ≡ zs₀ ++ (q , e) ∷ zs₁ × outRows op o zs₀ ≡ []
             × outRows op (past op o zs₀) ((q , e) ∷ zs₁) ≡ (y , e′) ∷ ext × q ⊑ y
first-loud op o [] = inj₁ refl
first-loud op o ((q , end) ∷ zs) = inj₂ ([] , q , end , zs , q , end , [] , refl , refl , refl , ([] , sym (⊕-identityʳ q)))
first-loud op o ((q , skip) ∷ zs) with first-loud op o zs
... | inj₁ z = inj₁ z
... | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy) = inj₂ ((q , skip) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy)
first-loud op o ((q , pin r) ∷ zs) with first-loud op o zs
... | inj₁ z = inj₁ z
... | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy) = inj₂ ((q , pin r) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy)
first-loud op o ((q , out x) ∷ zs) with proj₂ (react op o x) in h
... | v ∷ vs = inj₂ ([] , q , out x , zs , q ⊕ (ix 1 ∷ ix 0 ∷ []) , out v , lay q 1 vs ++ outRows op (react op o x) zs ,
                     refl , refl , cong (λ l → lay q 0 l ++ outRows op (react op o x) zs) h , (ix 1 ∷ ix 0 ∷ [] , refl))
... | [] with first-loud op (react op o x) zs
...   | inj₁ z = inj₁ z
...   | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy) =
  inj₂ ((q , out x) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl ,
        trans (cong (λ l → lay q 0 l ++ outRows op (react op o x) zs₀) h) z0 , hd , qy)

module CombIdle (Φ : FlatCtx) where
  open FlatCtx Φ using (m; B; op; L₁; ok₃; M; P; R; c; env′; scanned; src)
  open CombSrc Φ using (g₃; named; I-M)
  open CombReal Φ using (start-current)
  open CombWait Φ using (Wait; idle-wait)

  -- The arm of `last-name` at a step laying out the last row.
  last-at : ∀ rx₀ {q x rx₂} L₀ {y e ext′} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
          → L₀ ++ (y , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
          → proj₂ (cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ [])) ≡ 0 ⊎ proj₁ (cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ [])) ≡ nameOf y
  last-at rx₀ {q} {x} {rx₂} L₀ {y} {e} {ext′} mx e₄ =
    subst (λ c → proj₂ c ≡ 0 ⊎ proj₁ c ≡ nameOf y) (sym cnt≡) goal
    where
      xs : List (IE B)
      xs = proj₂ (react op (past op init rx₀) x)

      c₀ : Routes
      c₀ = from r₀ (outRows op init rx₀)

      P′ : List (Pos × Ev (IE B))
      P′ = L₀ ++ (y , e) ∷ []

      cnt≡ : cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ []) ≡ from c₀ P′
      cnt≡ = trans (cong (from r₀) (++-assoc (outRows op init rx₀) L₀ ((y , e) ∷ []))) (from-++ r₀ (outRows op init rx₀) P′)

      in-lay : ∀ {k e′} → (k , e′) ∈ P′ → (k , e′) ∈ lay q 0 xs
      in-lay i = subst ((_ , _) ∈_) (trans (++-assoc L₀ ((y , e) ∷ []) ext′) e₄) (∈-++⁺ˡ i)

      mq : M q (out x)
      mq = proj₁ (run-row rx₀ mx)

      under : Σ ℕ λ j → y ≡ q ⊕ (ix 1 ∷ ix j ∷ [])
      under = let (j , _ , ey , _) = lay-in q 0 xs (in-lay (∈-++⁺ʳ L₀ (here refl))) in j , ey

      y≡ : nameOf y ≡ nameOf q
      y≡ = cong nm (trans (cong rootOf (proj₂ under)) (rootOf-ext q _))

      begin-q : ∀ {k N} → (k , out (instEmit (mark begin) N)) ∈ P′ → N ≡ nameOf q
      begin-q i with lay-in q 0 xs (in-lay i)
      ... | _ , _ , _ , refl , vi with react-sent op (past op init rx₀) x vi
      ...   | routed _ ex = named (subst (λ z → M q (out z)) ex mq)

      goal : proj₂ (from c₀ P′) ≡ 0 ⊎ proj₁ (from c₀ P′) ≡ nameOf y
      goal with proj₂ (from c₀ P′) in h
      ... | zero  = inj₁ refl
      ... | suc _ with cnt-begin c₀ P′ h
      ...   | inj₁ (_ , i) = inj₂ (trans (begin-q i) (sym y≡))
      ...   | inj₂ (n≡ , _ , e″) with start-current rx₀ mx
      ...     | inj₁ z = ⊥-elim (0≢1+n (trans (sym z) e″))
      ...     | inj₂ a = inj₂ (trans n≡ (trans a (sym y≡)))

  -- THE ROUTES THE SCAN LEAVES ARE NAMED FOR ITS LAST ROW'S INSTANT, or
  -- none: its last row lies in one step's output, whose begins are of
  -- the step's instant, and the routes counted before the step are too.
  last-name : ∀ {rx} rs₀ {y e} ext → Met M rx → rs₀ ++ (y , e) ∷ ext ≡ outRows op init rx → (e ≡ end → ⊥)
            → proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ 0 ⊎ proj₁ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ nameOf y
  last-name {rx} rs₀ {y} {e} ext mx eq ne with cut-lay op init rx rs₀ ext eq
  ... | inj₁ (_ , _ , _ , _ , refl) = ⊥-elim (ne refl)
  ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , refl , e₄) = last-at rx₀ L₀ mx e₄

  full : ∀ {rx} → Met M rx → Met scanned (outRows op init rx)
  full = comb-in m op src env′ P g₃ ok₃

  open Stretched (ev m src env′) P I-M using (stretch)

  -- WHERE THE SCAN STANDS BETWEEN TWO STEPS with a route open, its instant
  -- has a row to come.  The source's run is stretched past that instant:
  -- laying out nothing more, the count would be of a later instant
  -- (`idle-wait`); so it lays out a row, and the count is of the instant
  -- of the source's row laying it.
  gap-come : ∀ rx₁ {rx₂} → Met M (rx₁ ++ rx₂) → (∀ {c} → (c , end) ∈ outRows op init rx₁ → ⊥)
           → ¬ proj₂ (cnt (outRows op init rx₁)) ≡ 0
           → (Σ Pos λ b → proj₁ (cnt (outRows op init rx₁)) ≡ nameOf b × (∀ {k e} → (k , e) ∈ outRows op init rx₁ → k ≼ b))
           → ¬ ¬ ToCome scanned (outRows op init rx₁) (proj₁ (cnt (outRows op init rx₁)))
  gap-come rx₁ {rx₂} mx ne nz (b , nb , upb) no =
    stretch mx₁ (few (fin-ev m src env′ (proj₂ g₃) P)) λ (zs , mz , below , later) → [ quiet zs mz below later , loud zs mz ]′ (first-loud op (past op init rx₁) zs)
    where
      rs : List (Pos × Ev (IE B))
      rs = outRows op init rx₁

      mx₁ : Met M rx₁
      mx₁ = run-prefix rx₁ mx

      ne-M : ∀ {c} → (c , end) ∈ rx₁ → ⊥
      ne-M i = ne (proj₂ (end-in op init rx₁ i))

      -- The source's last row met, or any position.
      far : Σ Pos λ c → ∀ {k e} → (k , e) ∈ rx₁ → k ≼ c
      far with snoc-view rx₁
      ... | inj₁ refl                 = root , λ ()
      ... | inj₂ (r , (c , _) , refl) = c , λ {k} i → upto-last r mx₁ {k} i

      hz : Σ Pos λ w → proj₁ far ≺ w × b ≺ w × (∀ {y} → nameOf y ≡ nameOf b → y ≺ w)
      hz = horizon (proj₁ far) b

      w : Pos
      w = proj₁ hz

      rows-++ : ∀ zs → outRows op init (rx₁ ++ zs) ≡ rs ++ outRows op (past op init rx₁) zs
      rows-++ zs = outRows-++ op init rx₁ zs ne-M

      still : ∀ zs → outRows op (past op init rx₁) zs ≡ [] → outRows op init (rx₁ ++ zs) ≡ rs
      still zs z0 = trans (rows-++ zs) (trans (cong (rs ++_) z0) (++-identityʳ rs))

      -- A wait on the source past rows laying out nothing is of the count's instant.
      named-at : ∀ zs → outRows op (past op init rx₁) zs ≡ [] → ∀ {v} → Wait (rx₁ ++ zs) v → proj₁ (cnt rs) ≡ nameOf v
      named-at zs z0 {v} W = [ (λ z → ⊥-elim (nz (subst (λ r → proj₂ (cnt r) ≡ 0) (still zs z0) z)))
                             , subst (λ r → proj₁ (cnt r) ≡ nameOf v) (still zs z0) ]′ (idle-wait (rx₁ ++ zs) W)

      no-end : ∀ zs → outRows op (past op init rx₁) zs ≡ [] → ∀ {c} → (c , end) ∈ rx₁ ++ zs → ⊥
      no-end zs z0 i = ne (subst ((proj₁ (end-in op init (rx₁ ++ zs) i) , end) ∈_) (still zs z0) (proj₂ (end-in op init (rx₁ ++ zs) i)))

      quiet : ∀ zs → Met M (rx₁ ++ zs) → (∀ {k e} → (k , e) ∈ zs → k ≺ w)
            → (∀ {q e} → M q e → Visible e → After (cursor nothing (rx₁ ++ zs)) q → w ≼ q)
            → outRows op (past op init rx₁) zs ≡ [] → ⊥
      quiet zs mz below later z0 =
        ≺-irrefl {w} (proj₂ (proj₂ (proj₂ hz)) {w} (trans (sym (named-at zs z0 record { met = mz ; noend = no-end zs z0 ; aftM = aft ; later = later })) nb))
        where
          aft : After (cursor nothing (rx₁ ++ zs)) w
          aft = below-aft (rx₁ ++ zs) λ {k} i → [ (λ i₁ → ≼-≺-≺ {k} {proj₁ far} {w} (proj₂ far i₁) (proj₁ (proj₂ hz))) , below ]′ (∈-++⁻ rx₁ i)

      loud : ∀ zs → Met M (rx₁ ++ zs)
           → (Σ _ λ zs₀ → Σ Pos λ q → Σ _ λ e → Σ _ λ zs₁ → Σ Pos λ y → Σ _ λ e′ → Σ _ λ ext
                → zs ≡ zs₀ ++ (q , e) ∷ zs₁ × outRows op (past op init rx₁) zs₀ ≡ []
                × outRows op (past op (past op init rx₁) zs₀) ((q , e) ∷ zs₁) ≡ (y , e′) ∷ ext × q ⊑ y) → ⊥
      loud _ mz (zs₀ , q , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy) =
        no (y , e′ , proj₁ next , proj₁ (proj₂ next) , proj₂ (proj₂ next) , trans (sym (under-name qy)) (sym nq))
        where
          mt : Met M ((rx₁ ++ zs₀) ++ (q , e) ∷ zs₁)
          mt = subst (Met M) (sym (++-assoc rx₁ zs₀ ((q , e) ∷ zs₁))) mz

          nq : proj₁ (cnt rs) ≡ nameOf q
          nq with run-tail (rx₁ ++ zs₀) mt
          ... | (_ , _ , aq , lq) ∷ _ = named-at zs₀ z0 record { met = run-prefix (rx₁ ++ zs₀) mt ; noend = no-end zs₀ z0 ; aftM = aq ; later = lq }

          rows : outRows op init ((rx₁ ++ zs₀) ++ (q , e) ∷ zs₁) ≡ rs ++ (y , e′) ∷ ext
          rows = trans (outRows-++ op init (rx₁ ++ zs₀) ((q , e) ∷ zs₁) (no-end zs₀ z0))
                       (cong₂ _++_ (still zs₀ z0) (trans (cong (λ o → outRows op o ((q , e) ∷ zs₁)) (past-++ op init rx₁ zs₀ ne-M)) hd))

          next : scanned y e′ × Visible e′ × After (cursor nothing rs) y
          next with run-tail rs (subst (Met scanned) rows (full mt))
          ... | (((sy , _) , _) , vy , ay , _) ∷ _ = sy , vy , ay

  -- PAST ITS LAST ROW the scan has a row to come in the same step's
  -- output, or it stands between two steps.
  row-come : ∀ {rx rs₀ y e} ext → Met M rx → (rs₀ ++ [ (y , e) ]) ++ ext ≡ outRows op init rx
           → (∀ {c} → (c , end) ∈ rs₀ ++ [ (y , e) ] → ⊥) → ¬ proj₂ (cnt (rs₀ ++ [ (y , e) ])) ≡ 0
           → proj₁ (cnt (rs₀ ++ [ (y , e) ])) ≡ nameOf y
           → ¬ ¬ ToCome scanned (rs₀ ++ [ (y , e) ]) (proj₁ (cnt (rs₀ ++ [ (y , e) ])))
  row-come {rx} {rs₀} {y} {e} ext mx eq ne nz ny no = go ext eq
    where
      gap : ∀ rx₁ rx₂ → rx ≡ rx₁ ++ rx₂ → rs₀ ++ [ (y , e) ] ≡ outRows op init rx₁ → ⊥
      gap rx₁ rx₂ refl e₁ =
        subst (λ rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ¬ proj₂ (cnt rs) ≡ 0 → (Σ Pos λ b → proj₁ (cnt rs) ≡ nameOf b × (∀ {k e} → (k , e) ∈ rs → k ≼ b))
                    → ¬ ¬ ToCome scanned rs (proj₁ (cnt rs))) (sym e₁) (gap-come rx₁ mx) ne nz
              (y , ny , λ {k} → upto-last rs₀ (subst (Met scanned) (sym e₁) (full (run-prefix rx₁ mx))) {k}) no

      go : ∀ ext → (rs₀ ++ [ (y , e) ]) ++ ext ≡ outRows op init rx → ⊥
      go []                eq = gap rx [] (sym (++-identityʳ rx)) (trans (sym (++-identityʳ _)) eq)
      go ((z , ez) ∷ ext″) eq with cut-lay op init rx (rs₀ ++ [ (y , e) ]) ext″ eq
      ... | inj₁ (rx₀ , rx₂ , ex , e₁ , _) = gap rx₀ _ ex e₁
      ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , ex , e₁ , e₄) with snoc-view L₀
      ...   | inj₁ refl = gap rx₀ _ ex (trans e₁ (++-identityʳ _))
      ...   | inj₂ (L₁ , l , refl) with ∷ʳ-injective rs₀ (outRows op init rx₀ ++ L₁) (trans e₁ (sym (++-assoc (outRows op init rx₀) L₁ [ l ])))
      ...     | _ , refl with run-tail (rs₀ ++ [ (y , e) ]) (subst (Met scanned) (sym eq) (full mx))
      ...       | (((sz , _) , _) , vz , az , _) ∷ _ = no (z , ez , sz , vz , az , trans (sym yz) (sym ny))
        where
          yz : nameOf y ≡ nameOf z
          yz = same-lay q (proj₂ (react op (past op init rx₀) x))
                        (subst ((y , e) ∈_) e₄ (∈-++⁺ˡ (∈-++⁺ʳ L₁ (here refl))))
                        (subst ((z , ez) ∈_) e₄ (∈-++⁺ʳ (L₁ ++ [ (y , e) ]) (here refl)))

  -- THE SCAN IDLES: the routes it counts are its last row's.
  scan-idle : Idle scanned
  scan-idle {rs} mt ne nz no = comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) → at rs mt ne nz no mx eq (snoc-view rs)
    where
      at : ∀ rs → Met scanned rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ¬ proj₂ (cnt rs) ≡ 0 → ¬ ToCome scanned rs (proj₁ (cnt rs))
         → ∀ {rx ext} → Met M rx → rs ++ ext ≡ outRows op init rx → rs ≡ [] ⊎ (Σ _ λ rs₀ → Σ _ λ l → rs ≡ rs₀ ++ [ l ]) → ⊥
      at _ mt ne nz no mx eq (inj₁ refl) = nz refl
      at _ mt ne nz no {ext = ext} mx eq (inj₂ (rs₀ , (y , e) , refl)) =
        [ nz , (λ ny → row-come ext mx eq ne nz ny no) ]′
          (last-name rs₀ ext mx (trans (sym (++-assoc rs₀ [ (y , e) ] ext)) eq) (λ { refl → ne (∈-++⁺ʳ rs₀ (here refl)) }))
