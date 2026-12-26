{-# OPTIONS --safe --guardedness #-}

-- FEW ROWS OF THE EACH OF A SCAN BEFORE A WAIT, FEW OF ITS SOURCE'S: a
-- row of the source is the scan's at its position, and leaves a row of
-- the each there, or a value's skip at its first child, which a wait past
-- the value cannot lie strictly before.  What each such row waits on
-- hangs under the source rows its source row waits on, or under that row
-- itself, the lanes of their values among them, collected classically.
module simultaneous.SrcFew where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-concatMap⁺)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (Obs; FlatOp; mergeᶠ; scan)
open import denotation.Position using (Pos; Label; _∙_; ix; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh; ofᴱ)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; enter; Ev; out; skip; pin; end; Few; Reach; Dep; InE; on-out;
  _≺_; _≼_; module Op; module Scan; module Merge; ⟦_⟧)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≼-split; ≼-or-≻; ≼-≺-≺; ≺-ext; ≺-trans; reach-via; entered-reach; entered-few)
open import denotation.Laws.BoundedInv using (first-child)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Shows using (∈-stable)
open import denotation.Laws.Worlds using (InvAt; GoodEnv; Ok; Hots)
open import denotation.Laws.Worlds.Leaves using (of-rows; of-in)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev; init)
open import simultaneous.LaneLayers using (acc-row)
open import simultaneous.LaneLocal using (inv-ev)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Out; Input; react; each)

-- A POSITION'S PARENT: one label up.
initˡ : List Label → List Label
initˡ []          = []
initˡ (_ ∷ [])    = []
initˡ (x ∷ y ∷ l) = x ∷ initˡ (y ∷ l)

initˡ-snoc : ∀ l a → initˡ (l ++ [ a ]) ≡ l
initˡ-snoc []          a = refl
initˡ-snoc (x ∷ [])    a = refl
initˡ-snoc (x ∷ y ∷ l) a = cong (x ∷_) (initˡ-snoc (y ∷ l) a)

par : Pos → Pos
par (i ∙ l) = i ∙ initˡ l

par-⊕ : ∀ y a → par (y ⊕ [ a ]) ≡ y
par-⊕ (i ∙ l) a = cong (i ∙_) (initˡ-snoc l a)

-- A list's lane holds no pin.
of-nopin : ∀ {A} p i (xs : List A) {y r} → InE (ofᴱ p i xs) y (pin r) → ⊥
of-nopin p i []       ()
of-nopin p i (x ∷ xs) (on-out t) = of-nopin p (suc i) xs t

out-inj : ∀ {X : Set} {a b : X} → out a ≡ out b → a ≡ b
out-inj refl = refl

-- What a row waits on, read through rows of the same kinds.
dep-map : ∀ {X Y : Set} {y : Pos} {e₀ : Ev X} {e₀′ : Ev Y} {k} {e : Ev X} {e″ : Ev Y}
        → (∀ {r} → e₀′ ≡ pin r → e₀ ≡ pin r) → (∀ {r} → e ≡ pin r → e″ ≡ pin r) → Dep y e₀ k e → Dep y e₀′ k e″
dep-map {e₀′ = out _} _ _ _ = tt
dep-map {e₀′ = skip}  _ _ _ = tt
dep-map {e₀′ = end}   _ _ _ = tt
dep-map {e₀′ = pin r} h pe dp i rewrite h refl = [ inj₁ , (λ eq → inj₂ (pe eq)) ]′ (dp i)

module SrcFew {B : Set} (op : FlatOp) (d : Den (Maybe (Input B))) (P : Pos)
              (fu : ∀ {y e e′} → enter (Op.scan (react op) init d) P y e → enter (Op.scan (react op) init d) P y e′ → e ≡ e′) where
  D : EmissionSet (Maybe (Input B))
  D = enter d P

  F : Out B → Den (IE B)
  F x = Op.of (proj₂ x)

  Sc : EmissionSet (Out B)
  Sc = enter (Op.scan (react op) init d) P

  E : EmissionSet (IE B)
  E = enter (Op.flatMap (mergeᶠ nothing) F (Op.scan (react op) init d)) P

  module SC = Scan (react op) init D
  module MG = Merge F Sc

  -- A row of the scan is its source's, a pin for a pin.
  sc-src : ∀ {q e} → SC.ScanT q e → Σ _ λ e″ → D q e″ × (∀ {r} → e ≡ pin r → e″ ≡ pin r)
  sc-src (SC.sval ac) = _ , proj₂ (acc-row ac) , λ ()
  sc-src (SC.sstep x) = _ , x , λ ()
  sc-src (SC.spin x)  = _ , x , λ { refl → refl }
  sc-src (SC.send x)  = _ , x , λ ()

  -- A row of the scan over a row of its source waits on as few.
  sc-row : ∀ {y e e′} → D y e → SC.ScanT y e′ → (∀ {r} → e ≡ pin r → e′ ≡ pin r) → Sc y e′
  sc-row {y} {e} {e′} x s pe = s , reach-via back (entered-reach d P x)
    where
      back : ∀ {k e₁} → SC.ScanT k e₁ → k ≺ y → Dep y e′ k e₁ → Σ _ λ e″ → D k e″ × Dep y e k e″
      back t _ dp = let (e″ , x′ , pk) = sc-src t in e″ , x′ , dep-map pe pk dp

  -- THE SOURCE ROW A ROW OF THE EACH HANGS UNDER: at it, at its first
  -- child, or in its value's lane.
  anchor : ∀ {k e′} → MG.JoinT k e′
         → Σ Pos λ q → Σ _ λ e_q → Sc q e_q × q ≼ k × (∀ {r} → e′ ≡ pin r → e_q ≡ pin r)
           × (k ≡ q ⊎ k ≡ q ⊕ [ ix 0 ] ⊎ Σ _ λ b → Sc q (out b) × Σ _ λ e → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (proj₂ b)) k e)
  anchor (MG.val {q} x)   = q , _ , x , ≺→≼ {q} (≺-ext q []) , (λ ()) , inj₂ (inj₁ refl)
  anchor (MG.step {q} x)  = q , _ , x , ≼-refl {q} , (λ ()) , inj₁ refl
  anchor (MG.opin {q} x)  = q , _ , x , ≼-refl {q} , (λ { refl → refl }) , inj₁ refl
  anchor (MG.oend {c} x _)  = c , _ , x , ≼-refl {c} , (λ ()) , inj₁ refl
  anchor (MG.opass {c} x _) = c , _ , x , ≼-refl {c} , (λ ()) , inj₁ refl
  anchor (MG.lane {q} {a} {k} {e} x _ L _ _) =
    q , _ , x , ≺→≼ {q} {k} (≺-trans {q} (≺-ext q []) (proj₂ L)) ,
    (λ eq → ⊥-elim (of-nopin _ 0 (proj₂ a) (subst (InE _ k) eq (proj₁ (proj₁ L))))) ,
    inj₂ (inj₂ (a , x , e , proj₁ (proj₁ L)))
  anchor (MG.lend {q} {a} {c} x _ L _ _ _) =
    q , _ , x , ≺→≼ {q} {c} (≺-trans {q} (≺-ext q []) (proj₂ L)) , (λ ()) , inj₂ (inj₂ (a , x , end , proj₁ (proj₁ L)))
  anchor (MG.lpass {q} {a} {c} x _ L _ _ _) =
    q , _ , x , ≺→≼ {q} {c} (≺-trans {q} (≺-ext q []) (proj₂ L)) , (λ ()) , inj₂ (inj₂ (a , x , end , proj₁ (proj₁ L)))
  anchor (MG.hand _ _ _ _ ())
  anchor (MG.left {a = a} _ _ L _ _) = ⊥-elim (of-nopin _ 0 (proj₂ a) (proj₁ (proj₁ L)))
  anchor (MG.run () _)
  anchor (MG.rend () _ _)
  anchor (MG.rpass () _ _)
  anchor (MG.rhand () _)

  -- The lanes of the values at some positions, collected classically.
  lanes : ∀ qs → ¬ ¬ Σ (List Pos) λ kl → ∀ {q b k e} → q ∈ qs → Sc q (out b) → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (proj₂ b)) k e → k ∈ kl
  lanes []       ret = ret ([] , λ ())
  lanes (q ∷ qs) ret = lanes qs λ (kl , h) → ¬¬-excluded-middle {A = Σ _ λ b → Sc q (out b)} λ
    { (no nb) → ret (kl , λ { (here refl) x _ → ⊥-elim (nb (_ , x)) ; (there i) x t → h i x t })
    ; (yes (b , xb)) → ret (of-rows (q ⊕ [ ix 1 ]) 0 (proj₂ b) ++ kl , λ
        { (here refl) x t → ∈-++⁺ˡ (subst (λ c → _ ∈ of-rows (q ⊕ [ ix 1 ]) 0 (proj₂ c)) (out-inj (fu x xb)) (of-in _ 0 _ t))
        ; (there i) x t → ∈-++⁺ʳ (of-rows (q ⊕ [ ix 1 ]) 0 (proj₂ b)) (h i x t) }) }

  -- A ROW OF THE EACH OVER A SOURCE ROW WAITS ON FEW: what it waits on
  -- hangs under the source rows that row waits on, or under the row.
  join-reach : ∀ {y e z e′} → D y e → (∀ {q} → q ≺ z → q ≼ y)
             → (∀ {q k e_k e_q} → q ≼ k → (∀ {r} → e_k ≡ pin r → e_q ≡ pin r) → Dep z e′ k e_k → Dep y e q e_q)
             → ¬ ¬ Reach MG.JoinT z e′
  join-reach {y} {e} {z} {e′} x zy dp ret = lanes (y ∷ proj₁ RL) λ (kl , hk) → ret (anc (y ∷ proj₁ RL) ++ kl , pick kl hk)
    where
      RL : Reach D y e
      RL = entered-reach d P x

      anc : List Pos → List Pos
      anc = L.concatMap (λ q → q ∷ (q ⊕ [ ix 0 ]) ∷ [])

      pick : ∀ kl → (∀ {q b k e} → q ∈ y ∷ proj₁ RL → Sc q (out b) → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (proj₂ b)) k e → k ∈ kl)
           → ∀ {k e_k} → MG.JoinT k e_k → k ≺ z → Dep z e′ k e_k → k ∈ anc (y ∷ proj₁ RL) ++ kl
      pick kl hk {k} j lt dz with anchor j
      ... | q , e_q , sq , qk , pe , form = at form
        where
          src : Σ _ λ e″ → D q e″ × (∀ {r} → e_q ≡ pin r → e″ ≡ pin r)
          src = sc-src (proj₁ sq)

          q∈ : q ∈ y ∷ proj₁ RL
          q∈ with ≼-split {q} {y} (zy (≼-≺-≺ {q} {k} {z} qk lt))
          ... | inj₂ refl = here refl
          ... | inj₁ qy = there (proj₂ RL (proj₁ (proj₂ src)) qy (dp qk (λ eq → proj₂ (proj₂ src) (pe eq)) dz))

          at : (k ≡ q ⊎ k ≡ q ⊕ [ ix 0 ] ⊎ Σ _ λ b → Sc q (out b) × Σ _ λ e → InE (ofᴱ (q ⊕ [ ix 1 ]) 0 (proj₂ b)) k e)
             → k ∈ anc (y ∷ proj₁ RL) ++ kl
          at (inj₁ refl) = ∈-++⁺ˡ (∈-concatMap⁺ (λ q′ → q′ ∷ (q′ ⊕ [ ix 0 ]) ∷ []) (any-map (λ { refl → here refl }) q∈))
          at (inj₂ (inj₁ refl)) = ∈-++⁺ˡ (∈-concatMap⁺ (λ q′ → q′ ∷ (q′ ⊕ [ ix 0 ]) ∷ []) (any-map (λ { refl → there (here refl) }) q∈))
          at (inj₂ (inj₂ (b , xb , _ , t))) = ∈-++⁺ʳ (anc (y ∷ proj₁ RL)) (hk q∈ xb t)

  -- THE SOURCE BEFORE A WAIT, FROM THE EACH: every source row before it
  -- leaves a row of the each at it, or at its first child, no later.
  src-few : ∀ {w} → Few E w → Few D w
  src-few {w} FE = K , λ x lt → ∈-stable λ ¬i → row x lt ¬i
    where
      K : List Pos
      K = proj₁ FE ++ L.map par (proj₁ FE) ++ [ par w ]

      pass : ∀ {y e′} → E y e′ → y ≺ w → y ∈ K
      pass x lt = ∈-++⁺ˡ (proj₂ FE x lt)

      row : ∀ {y e} → D y e → y ≺ w → ¬ (y ∈ K) → ⊥
      row {y} {out a} x lt ¬i =
        fold (react op) init D (entered-few d P (λ {_} {_} → tt) x) x λ (b , ac) →
          join-reach {e′ = skip} x (λ {q} qz yq → first-child y yq qz) (λ _ _ _ → tt) λ rj →
            place (MG.val (sc-row x (SC.sval ac) (λ ())) , rj)
        where
          place : E (y ⊕ [ ix 0 ]) skip → ⊥
          place ex with ≼-or-≻ (y ⊕ [ ix 0 ]) w
          ... | inj₂ wz = first-child y lt wz
          ... | inj₁ zw with ≼-split {y ⊕ [ ix 0 ]} {w} zw
          ...   | inj₁ zlt = ¬i (∈-++⁺ʳ (proj₁ FE) (∈-++⁺ˡ (subst (_∈ L.map par (proj₁ FE)) (par-⊕ y (ix 0)) (∈-map⁺ par (proj₂ FE ex zlt)))))
          ...   | inj₂ z≡ = ¬i (∈-++⁺ʳ (proj₁ FE) (∈-++⁺ʳ (L.map par (proj₁ FE)) (here (trans (sym (par-⊕ y (ix 0))) (cong par z≡)))))
      row {y} {skip} x lt ¬i =
        join-reach {e′ = skip} x (λ {q} → ≺→≼ {q} {y}) (λ _ _ _ → tt) λ rj → ¬i (pass (MG.step (sc-row x (SC.sstep x) (λ ())) , rj) lt)
      row {y} {pin r} x lt ¬i =
        join-reach {e′ = pin r} x (λ {q} → ≺→≼ {q} {y})
          (λ {q} {k} qk pe dz i → [ (λ kr → inj₁ (≼-≺-≺ {q} {k} {r} qk kr)) , (λ ek → inj₂ (pe ek)) ]′ (dz i))
          λ rj → ¬i (pass (MG.opin (sc-row x (SC.spin x) (λ { refl → refl })) , rj) lt)
      row {y} {end} x lt ¬i = ¬¬-excluded-middle {A = MG.Done y} λ
        { (yes dn) → join-reach {e′ = end} x (λ {q} → ≺→≼ {q} {y}) (λ _ _ _ → tt) λ rj → ¬i (pass (MG.oend (sc-row x (SC.send x) (λ ())) dn , rj) lt)
        ; (no nd)  → join-reach {e′ = skip} x (λ {q} → ≺→≼ {q} {y}) (λ _ _ _ → tt) λ rj → ¬i (pass (MG.opass (sc-row x (SC.send x) (λ ())) nd , rj) lt) }

-- FEW ROWS OF THE EACH OF A SCAN BEFORE A WAIT, FEW OF ITS SOURCE'S, for a
-- source read at any subscription.
few-src : ∀ m {Γ B} op (s : Obs Timeline Γ (Maybe (Input B))) (ρ : DenEnv Γ) P → GoodEnv ρ → Ok (Hots ρ) P
        → ∀ {w} → Few (enter (ev m (each proj₂ (scan (react op) init s)) ρ) P) w → Few (enter (ev m s ρ) P) w
few-src nothing op s ρ P g ok =
  SrcFew.src-few op (⟦ s ⟧ ρ) P (InvAt.func (inv-ev nothing (scan (react op) init s) ρ g P ok))
few-src (just n) op s ρ P g ok =
  SrcFew.src-few op (ev (just n) s ρ) P (InvAt.func (inv-ev (just n) (scan (react op) init s) ρ g P ok))
