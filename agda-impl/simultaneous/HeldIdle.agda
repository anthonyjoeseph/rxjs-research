{-# OPTIONS --guardedness #-}

-- THE SCAN IDLE BETWEEN ROWS (`CombIdle`): the routes a run of the scan
-- leaves are named for its last row's instant, which a wait few rows
-- precede shares while one is open.
module simultaneous.HeldIdle where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; ∷ʳ-injective)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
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
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; Few; _≼_; _≺_; Den; module Op; ⟦_⟧)
open import denotation.Read using (After; Visible; cursor; _∷_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ⊑-≼; InvAt; ⊕-assoc; ⊕-identityʳ; _⊑_)
open import denotation.Laws.Modulus using (≺→≼; ≼-≺-≺)
open import denotation.Laws.Shows using (few-down)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldIn using (IdleIn; Upto; ++-split)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; lay; lay-in; from-++; run-row)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.CombRun using (comb-run; each-scan)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.Layers using (snoc-view; module ScanLayer; module EachLayer; scanRows; run-tail; cursor-snoc)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Stretch using (module Stretched)
open import simultaneous.SrcFew using (few-src)
open import simultaneous.WaitIdle using (module CombWait; outRows-++)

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
comb-in nothing op s ρ P g ok =
  comb-fwd op (⟦ s ⟧ ρ) P (inv-ev nothing s ρ g P ok) (inv-ev nothing (scan (react op) init s) ρ g P ok)
comb-in (just n) op s ρ P g ok =
  comb-fwd op (ev (just n) s ρ) P (inv-ev (just n) s ρ g P ok) (inv-ev (just n) (scan (react op) init s) ρ g P ok)

-- TWO ROWS OF ONE STEP'S OUTPUT: what lies between them is of its instant.
same-lay : ∀ {B} q (xs : List (IE B)) {y e z e′ w} → (y , e) ∈ lay q 0 xs → (z , e′) ∈ lay q 0 xs → y ≺ w → w ≼ z
         → nameOf y ≡ nameOf w
same-lay q xs {y} {z = z} {w = w} iy iz yw wz with lay-in q 0 xs iy | lay-in q 0 xs iz
... | j , _ , ey , _ | j′ , _ , ez , _ =
  cong nm (trans (cong rootOf ey) (trans (rootOf-ext q _) (sym (trans (cong rootOf (proj₂ bw)) (trans (rootOf-ext b (proj₁ bw)) (rootOf-ext q [ ix 1 ]))))))
  where
    b : Pos
    b = q ⊕ [ ix 1 ]

    by : b ≼ y
    by = ⊑-≼ ([ ix j ] , trans ey (sym (⊕-assoc q [ ix 1 ] [ ix j ])))

    bw : b ⊑ w
    bw = sub-between {b} {z} {w} ([ ix j′ ] , trans ez (sym (⊕-assoc q [ ix 1 ] [ ix j′ ]))) (≺→≼ {b} {w} (≼-≺-≺ {b} {y} {w} by yw)) wz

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
-- the row of the source that laid it, a value's step or the end.
first-loud : ∀ {B} op (o : Out B) zs → outRows op o zs ≡ []
           ⊎ Σ _ λ zs₀ → Σ Pos λ q → Σ _ λ e → Σ _ λ zs₁ → Σ Pos λ y → Σ _ λ e′ → Σ _ λ ext
             → zs ≡ zs₀ ++ (q , e) ∷ zs₁ × outRows op o zs₀ ≡ []
             × outRows op (past op o zs₀) ((q , e) ∷ zs₁) ≡ (y , e′) ∷ ext × q ⊑ y
             × ((e ≡ end × y ≡ q) ⊎ Σ _ λ a → e ≡ out a)
first-loud op o [] = inj₁ refl
first-loud op o ((q , end) ∷ zs) = inj₂ ([] , q , end , zs , q , end , [] , refl , refl , refl , ([] , sym (⊕-identityʳ q)) , inj₁ (refl , refl))
first-loud op o ((q , skip) ∷ zs) with first-loud op o zs
... | inj₁ z = inj₁ z
... | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy , k) = inj₂ ((q , skip) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy , k)
first-loud op o ((q , pin r) ∷ zs) with first-loud op o zs
... | inj₁ z = inj₁ z
... | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy , k) = inj₂ ((q , pin r) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy , k)
first-loud op o ((q , out x) ∷ zs) with proj₂ (react op o x) in h
... | v ∷ vs = inj₂ ([] , q , out x , zs , q ⊕ (ix 1 ∷ ix 0 ∷ []) , out v , lay q 1 vs ++ outRows op (react op o x) zs ,
                     refl , refl , cong (λ l → lay q 0 l ++ outRows op (react op o x) zs) h , (ix 1 ∷ ix 0 ∷ [] , refl) , inj₂ (x , refl))
... | [] with first-loud op (react op o x) zs
...   | inj₁ z = inj₁ z
...   | inj₂ (zs₀ , q′ , e , zs₁ , y , e′ , ext , refl , z0 , hd , qy , k) =
  inj₂ ((q , out x) ∷ zs₀ , q′ , e , zs₁ , y , e′ , ext , refl ,
        trans (cong (λ l → lay q 0 l ++ outRows op (react op o x) zs₀) h) z0 , hd , qy , k)

module CombIdle (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
               (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
               (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
               (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
               (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
               (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                         (FlatHots.p₀₀ m ρ op f s env p))
               (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
               (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; named; I-M)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (start-current)
  open CombWait m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (src-idle)

  -- The arm of `last-name` at a step laying out the last row.
  last-at : ∀ rx₀ {q x rx₂} L₀ {y e ext′} → Met M (rx₀ ++ (q , out x) ∷ rx₂)
          → L₀ ++ (y , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x)) → Few R y
          → proj₂ (cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ [])) ≡ 0 ⊎ proj₁ (cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ [])) ≡ nameOf y
  last-at rx₀ {q} {x} {rx₂} L₀ {y} {e} {ext′} mx e₄ fy =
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

      Fq : Few R q
      Fq = few-down fy (⊑-≼ (_ , proj₂ under))

      begin-q : ∀ {k N} → (k , out (instEmit (mark begin) N)) ∈ P′ → N ≡ nameOf q
      begin-q i with lay-in q 0 xs (in-lay i)
      ... | _ , _ , _ , refl , vi with react-sent op (past op init rx₀) x vi
      ...   | routed _ ex = named (subst (λ z → M q (out z)) ex mq)

      goal : proj₂ (from c₀ P′) ≡ 0 ⊎ proj₁ (from c₀ P′) ≡ nameOf y
      goal with proj₂ (from c₀ P′) in h
      ... | zero  = inj₁ refl
      ... | suc _ with cnt-begin c₀ P′ h
      ...   | inj₁ (_ , i) = inj₂ (trans (begin-q i) (sym y≡))
      ...   | inj₂ (n≡ , _ , e″) with start-current rx₀ mx Fq
      ...     | inj₁ z = ⊥-elim (0≢1+n (trans (sym z) e″))
      ...     | inj₂ a = inj₂ (trans n≡ (trans a (sym y≡)))

  -- THE ROUTES THE SCAN LEAVES ARE NAMED FOR ITS LAST ROW'S INSTANT, or
  -- none: its last row lies in one step's output, whose begins are of
  -- the step's instant, and the routes counted before the step are too.
  last-name : ∀ {rx} rs₀ {y e} ext → Met M rx → rs₀ ++ (y , e) ∷ ext ≡ outRows op init rx → (e ≡ end → ⊥) → Few R y
            → proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ 0 ⊎ proj₁ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ nameOf y
  last-name {rx} rs₀ {y} {e} ext mx eq ne fy with cut-lay op init rx rs₀ ext eq
  ... | inj₁ (_ , _ , _ , _ , refl) = ⊥-elim (ne refl)
  ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , refl , e₄) = last-at rx₀ L₀ mx e₄ fy

  full : ∀ {rx} → Met M rx → Met scanned (outRows op init rx)
  full = comb-in m op src env′ P g₃ ok₃

  open Stretched (ev m src env′) P I-M using (stretch)

  src-few : ∀ {w} → Few scanned w → Few M w
  src-few = few-src m op src env′ P g₃ ok₃

  quiet-ne : ∀ {B′} op′ (o : Out B′) zs → outRows op′ o zs ≡ [] → ∀ {c} → (c , end) ∈ zs → ⊥
  quiet-ne op′ o zs z0 i with subst ((proj₁ (end-in op′ o zs i) , end) ∈_) z0 (proj₂ (end-in op′ o zs i))
  ... | ()

  -- The arm of `gap-wait` at a run of the source laying out a row first.
  gap-loud : ∀ rx₁ zs₀ {q e zs₁ y e′ ext} → Met M (rx₁ ++ zs₀ ++ (q , e) ∷ zs₁) → (∀ {c} → (c , end) ∈ rx₁ → ⊥)
           → ¬ proj₂ (cnt (outRows op init rx₁)) ≡ 0 → ∀ {w} → Few R w
           → (∀ {y′ e″} → scanned y′ e″ → Visible e″ → After (cursor nothing (outRows op init rx₁)) y′ → w ≼ y′)
           → (∀ {k e″} → (k , e″) ∈ zs₀ ++ (q , e) ∷ zs₁ → k ≺ w)
           → outRows op (past op init rx₁) zs₀ ≡ []
           → outRows op (past op (past op init rx₁) zs₀) ((q , e) ∷ zs₁) ≡ (y , e′) ∷ ext → q ⊑ y
           → ((e ≡ end × y ≡ q) ⊎ Σ _ λ a → e ≡ out a) → proj₁ (cnt (outRows op init rx₁)) ≡ nameOf w
  gap-loud rx₁ zs₀ {q} {e} {zs₁} {y} {e′} {ext} mz ne-M nz {w} fR lw below z0 hd qy kind = loud kind
    where
      rs : List (Pos × Ev (IE B))
      rs = outRows op init rx₁

      ne₀ : ∀ {c} → (c , end) ∈ zs₀ → ⊥
      ne₀ = quiet-ne op (past op init rx₁) zs₀ z0

      ne₁ : ∀ {c} → (c , end) ∈ rx₁ ++ zs₀ → ⊥
      ne₁ i with ∈-++⁻ rx₁ i
      ... | inj₁ i₁ = ne-M i₁
      ... | inj₂ i₂ = ne₀ i₂

      rows₀ : outRows op init (rx₁ ++ zs₀) ≡ rs
      rows₀ = trans (outRows-++ op init rx₁ zs₀ ne-M) (trans (cong (rs ++_) z0) (++-identityʳ rs))

      mt′ : Met M ((rx₁ ++ zs₀) ++ (q , e) ∷ zs₁)
      mt′ = subst (Met M) (sym (++-assoc rx₁ zs₀ ((q , e) ∷ zs₁))) mz

      rows : outRows op init ((rx₁ ++ zs₀) ++ (q , e) ∷ zs₁) ≡ rs ++ (y , e′) ∷ ext
      rows = trans (outRows-++ op init (rx₁ ++ zs₀) ((q , e) ∷ zs₁) ne₁)
                   (cong₂ _++_ rows₀ (trans (cong (λ o → outRows op o ((q , e) ∷ zs₁)) (past-++ op init rx₁ zs₀ ne-M)) hd))

      next : scanned y e′ × Visible e′ × After (cursor nothing rs) y
      next with run-tail rs (subst (Met scanned) rows (full mt′))
      ... | (((sy , _) , _) , vy , ay , _) ∷ _ = sy , vy , ay

      wy : w ≼ y
      wy = lw (proj₁ next) (proj₁ (proj₂ next)) (proj₂ (proj₂ next))

      qw : q ≺ w
      qw = below (∈-++⁺ʳ zs₀ (here refl))

      qw′ : q ⊑ w
      qw′ = sub-between {q} {y} {w} qy (≺→≼ {q} {w} qw) wy

      wq : nameOf w ≡ nameOf q
      wq = cong nm (trans (cong rootOf (proj₂ qw′)) (rootOf-ext q (proj₁ qw′)))

      loud : ((e ≡ end × y ≡ q) ⊎ Σ _ λ a → e ≡ out a) → proj₁ (cnt rs) ≡ nameOf w
      loud (inj₁ (_ , y≡q)) = ⊥-elim (wy (subst (_≺ w) (sym y≡q) qw))
      loud (inj₂ (a , e≡)) with start-current (rx₁ ++ zs₀) {q} {a} {zs₁} (subst (λ e″ → Met M ((rx₁ ++ zs₀) ++ (q , e″) ∷ zs₁)) e≡ mt′)
                                  (few-down fR (⊑-≼ qw′))
      ... | inj₁ z  = ⊥-elim (nz (subst (λ r → proj₂ (cnt r) ≡ 0) rows₀ z))
      ... | inj₂ nq = trans (subst (λ r → proj₁ (cnt r) ≡ nameOf q) rows₀ nq) (sym wq)

  -- A ROUTE OPEN WHERE THE SCAN STANDS BETWEEN TWO STEPS OF A RUN OF THE
  -- SOURCE KEEPS ITS INSTANT TO A WAIT: the run stretched to the wait lays
  -- out nothing more, so the count idles at the wait on the source; or it
  -- lays out a row first, which the wait lies under, a value's step the
  -- routes are of the instant of by `start-current`.
  --
  -- Few rows of the scanned stream lie before the wait, not only few of
  -- the real flatMap's: a connect in scope looping forever in the instant
  -- holds a parked stop's route open for good, the scan reading its
  -- tracker's rows without end while the real flatMap reads on into a
  -- later instant.
  --
  -- REFUTED: 9e244736 `scan-idle` unrestricted, by a switch whose cut lane loops: the real flatMap never gets past the loop, while the scan reads on in the clairvoyant hot outer to the closer's `outerDone`, which keeps the outer completion's route as the counts empty, and waits in a later instant still holding it
  gap-wait : ∀ rx₁ {rx₂} → Met M (rx₁ ++ rx₂) → (∀ {c} → (c , end) ∈ outRows op init rx₁ → ⊥)
           → ¬ proj₂ (cnt (outRows op init rx₁)) ≡ 0 → ∀ {w} → Few R w → Few scanned w → After (cursor nothing (outRows op init rx₁)) w
           → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing (outRows op init rx₁)) y′ → w ≼ y′)
           → proj₁ (cnt (outRows op init rx₁)) ≡ nameOf w
  gap-wait rx₁ {rx₂} mx ne nz {w} fR fS aw lw =
    decidable-stable (proj₁ (cnt rs) ≟ᵖ nameOf w) λ ng →
      stretch (run-prefix rx₁ mx) fM λ (zs , mz , below , later) → ng (body zs mz below later)
    where
      rs : List (Pos × Ev (IE B))
      rs = outRows op init rx₁

      fM : Few M w
      fM = src-few fS

      ne-M : ∀ {c} → (c , end) ∈ rx₁ → ⊥
      ne-M i = ne (proj₂ (end-in op init rx₁ i))

      body : ∀ zs → Met M (rx₁ ++ zs) → (∀ {k e} → (k , e) ∈ zs → k ≺ w)
           → (∀ {q e} → M q e → Visible e → After (cursor nothing (rx₁ ++ zs)) q → w ≼ q) → proj₁ (cnt rs) ≡ nameOf w
      body zs mz below later = [ quiet , loud ]′ (first-loud op (past op init rx₁) zs)
        where
          quiet : outRows op (past op init rx₁) zs ≡ [] → proj₁ (cnt rs) ≡ nameOf w
          quiet z0 =
            [ (λ z → ⊥-elim (nz (subst (λ r → proj₂ (cnt r) ≡ 0) rows≡ z))) , subst (λ r → proj₁ (cnt r) ≡ nameOf w) rows≡ ]′
              (src-idle (rx₁ ++ zs) mz ne′ fR fM (subst (λ r → After (cursor nothing r) w) (sym rows≡) aw) later)
            where
              rows≡ : outRows op init (rx₁ ++ zs) ≡ rs
              rows≡ = trans (outRows-++ op init rx₁ zs ne-M) (trans (cong (rs ++_) z0) (++-identityʳ rs))

              ne′ : ∀ {c} → (c , end) ∈ rx₁ ++ zs → ⊥
              ne′ i = ne (subst ((proj₁ (end-in op init (rx₁ ++ zs) i) , end) ∈_) rows≡ (proj₂ (end-in op init (rx₁ ++ zs) i)))

          loud : (Σ _ λ zs₀ → Σ Pos λ q → Σ _ λ e → Σ _ λ zs₁ → Σ Pos λ y → Σ _ λ e′ → Σ _ λ ext
                    → zs ≡ zs₀ ++ (q , e) ∷ zs₁ × outRows op (past op init rx₁) zs₀ ≡ []
                    × outRows op (past op (past op init rx₁) zs₀) ((q , e) ∷ zs₁) ≡ (y , e′) ∷ ext × q ⊑ y
                    × ((e ≡ end × y ≡ q) ⊎ Σ _ λ a → e ≡ out a))
               → proj₁ (cnt rs) ≡ nameOf w
          loud (zs₀ , q , e , zs₁ , y , e′ , ext , eq , z0 , hd , qy , kind) =
            gap-loud rx₁ zs₀ (subst (λ z → Met M (rx₁ ++ z)) eq mz) ne-M nz fR lw (λ {k} {e″} i → below (subst ((k , e″) ∈_) (sym eq) i)) z0 hd qy kind

  at-gap : ∀ rx₁ rx₂ {rs} → Met M (rx₁ ++ rx₂) → rs ≡ outRows op init rx₁
         → (∀ {c} → (c , end) ∈ rs → ⊥) → ¬ proj₂ (cnt rs) ≡ 0 → ∀ {w} → Few R w → Few scanned w → After (cursor nothing rs) w
         → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing rs) y′ → w ≼ y′) → proj₁ (cnt rs) ≡ nameOf w
  at-gap rx₁ rx₂ mx refl ne nz fw fs aw lw = gap-wait rx₁ mx ne nz fw fs aw lw

  -- The arm of `wait-at` at a next row in the last row's step.
  wait-last : ∀ {rx₀ q} {x : Maybe (Input B)} L₁ {rs₀ y e z ez ext′ w}
            → (L₁ ++ (y , e) ∷ []) ++ (z , ez) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
            → After (cursor nothing (rs₀ ++ (y , e) ∷ [])) w → w ≼ z → nameOf y ≡ nameOf w
  wait-last {rx₀} {q} {x} L₁ {rs₀} {y} {e} {z} {ez} e₄ aw wz =
    same-lay q (proj₂ (react op (past op init rx₀) x))
             (subst ((y , e) ∈_) e₄ (∈-++⁺ˡ (∈-++⁺ʳ L₁ (here refl))))
             (subst ((z , ez) ∈_) e₄ (∈-++⁺ʳ (L₁ ++ (y , e) ∷ []) (here refl)))
             (subst (λ c → After c _) (cursor-snoc nothing rs₀) aw) wz

  -- THE SCAN'S NEXT ROW PAST ITS LAST lies in the same step's output, so
  -- a wait between them is of their instant; or in a later step's, or it
  -- is the end, or there is none in the run, the scan standing between
  -- two steps.
  wait-at : ∀ {rx rs₀ y e} ext → Met M rx → (rs₀ ++ (y , e) ∷ []) ++ ext ≡ outRows op init rx
          → (∀ {c} → (c , end) ∈ rs₀ ++ (y , e) ∷ [] → ⊥) → ¬ proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ 0
          → ∀ {w} → Few R w → Few scanned w → After (cursor nothing (rs₀ ++ (y , e) ∷ [])) w
          → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing (rs₀ ++ (y , e) ∷ [])) y′ → w ≼ y′)
          → nameOf y ≡ nameOf w ⊎ proj₁ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ nameOf w
  wait-at {rx} {rs₀} {y} {e} [] mx eq ne nz fw fs aw lw =
    inj₂ (at-gap rx [] (subst (Met M) (sym (++-identityʳ rx)) mx) (trans (sym (++-identityʳ _)) eq) ne nz fw fs aw lw)
  wait-at {rx} {rs₀} {y} {e} ((z , ez) ∷ ext″) mx eq ne nz {w} fw fs aw lw =
    [ (λ (rx₀ , rx₂ , ex , e₁ , _) → inj₂ (at-gap rx₀ ((z , end) ∷ rx₂) (subst (Met M) ex mx) e₁ ne nz fw fs aw lw))
    , (λ (rx₀ , q , x , rx₂ , L₀ , ext′ , ex , e₁ , e₄) →
         [ (λ L≡ → inj₂ (at-gap rx₀ ((q , out x) ∷ rx₂) (subst (Met M) ex mx)
                          (trans e₁ (trans (cong (outRows op init rx₀ ++_) L≡) (++-identityʳ _))) ne nz fw fs aw lw))
         , (λ (L₁ , l , L≡) → inj₁ (wait-step rx₀ q x L₁ l (trans e₁ (cong (outRows op init rx₀ ++_) L≡))
                                      (subst (λ L → L ++ (z , ez) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))) L≡ e₄))) ]′
           (snoc-view L₀)) ]′
      (cut-lay op init rx (rs₀ ++ (y , e) ∷ []) ext″ eq)
    where
      wz : w ≼ z
      wz = run-tail (rs₀ ++ (y , e) ∷ []) (subst (Met scanned) (sym eq) (full mx)) |>′ λ where
        ((((sz , _) , _) , vz , az , _) ∷ _) → lw sz vz az

      -- The last row's step lays out the next row: the wait is in it.
      wait-step : ∀ rx₀ q (x : Maybe (Input B)) L₁ l {ext′} → rs₀ ++ (y , e) ∷ [] ≡ outRows op init rx₀ ++ (L₁ ++ [ l ])
              → (L₁ ++ [ l ]) ++ (z , ez) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x)) → nameOf y ≡ nameOf w
      wait-step rx₀ q x L₁ l {ext′} e₁ e₄ =
        wait-last {rx₀} {q} {x} L₁ {rs₀}
          (subst (λ l′ → (L₁ ++ [ l′ ]) ++ (z , ez) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x)))
                 (sym (proj₂ (∷ʳ-injective rs₀ (outRows op init rx₀ ++ L₁) (trans e₁ (sym (++-assoc (outRows op init rx₀) L₁ [ l ]))))))
                 e₄)
          aw wz

  -- IDLE BETWEEN ROWS, ON A RUN OF THE SOURCE: the routes the scan counts
  -- are its last row's, which a wait shares while one is open.
  laid-idle : ∀ {rx rs ext} → Met M rx → rs ++ ext ≡ outRows op init rx → Upto (Few R) rs
            → (∀ {c} → (c , end) ∈ rs → ⊥) → ∀ {w} → Few R w → Few scanned w → After (cursor nothing rs) w
            → (∀ {y e} → scanned y e → Visible e → After (cursor nothing rs) y → w ≼ y)
            → proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w
  laid-idle {rx} {rs} {ext} mx eq up ne fw fs aw lw with snoc-view rs
  ... | inj₁ refl = inj₁ refl
  ... | inj₂ (rs₀ , (y , e) , refl)
    with last-name rs₀ ext mx (trans (sym (++-assoc rs₀ ((y , e) ∷ []) ext)) eq) (λ { refl → ne (∈-++⁺ʳ rs₀ (here refl)) })
                   (up (∈-++⁺ʳ rs₀ (here refl)))
  ...   | inj₁ z = inj₁ z
  ...   | inj₂ ny with proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ℕ.≟ 0
  ...     | Nl.yes z = inj₁ z
  ...     | Nl.no nz with wait-at ext mx eq ne nz fw fs aw lw
  ...       | inj₁ a = inj₂ (trans ny a)
  ...       | inj₂ b = inj₂ b

  -- IDLE BETWEEN ROWS: the counts are decidable, so the run of the source
  -- the scan's run lays out from is had classically.
  scan-idle : IdleIn (Few R) scanned
  scan-idle {rs} mt up ne {w} fw fs aw lw =
    decidable-stable ((proj₂ (cnt rs) ℕ.≟ 0) ⊎-dec (proj₁ (cnt rs) ≟ᵖ nameOf w)) λ ng →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) → ng (laid-idle mx eq up ne fw fs aw lw)
