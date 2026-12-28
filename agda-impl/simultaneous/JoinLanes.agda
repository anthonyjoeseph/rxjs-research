{-# OPTIONS --safe --guardedness #-}

-- A JOIN'S CUTS: the join of an outer's cuts and its lanes', at each cut,
-- and where an outer's rows lie against a value's lane.
module simultaneous.JoinLanes where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Bool using (T)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; Label; ix; _⊕_; _≟ᵖ_; inside)
open import denotation.EmissionSet using (Ev; out; pin; EmissionSet; _≺_; _≼_; At; Ended; Den; coldAt; module Joining; module Bounded)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; ≺-ext; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-refl; ≼-trans; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; InvAt; Disj; W; W⁼; step; inW; here; plain-ix; lead; l-root; l-in; l-hot; leads;
  ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊑-refl; ⊑-inside; ⊑-≼; inside-⊑; w-up; not-up; apart-w; nest-in; nest; nest⁼; Plain; ⊕-injʳ; ⊕-injˡ; ⊕-identityʳ)
open import simultaneous.PosUnder using (under-child)

------------------------------------------------------------------------
-- A bounded merge

-- A bounded merge's cuts, each lane read where the schedule subscribes it.
module CcJ {A B : Set} (m : ℕ) (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B) where

  -- The lanes at `N`, each read off its cut wherever it is subscribed.
  fD : ℕ → A → Den B
  fD N a = coldAt (λ s → L a s N)

  module BN (N : ℕ) = Bounded m (fD N) (o N)

  Jc : ℕ → EmissionSet B
  Jc N = BN.JoinT N

------------------------------------------------------------------------
-- An outer's rows, against a value's second child's world

module JoinRows {A : Set} (o : ℕ → EmissionSet A) (H : ℕ → Pos → Set) (p : Pos)
  (io : ∀ N → InvAt (H N) p (o N)) (dj : ∀ N → Disj (H N) p) where

  -- A lane's subscription lies in the join's world.
  ow : ∀ {N q a} → o N q (out a) → W (H N) p (q ⊕ [ ix 1 ])
  ow {N} x = step (inW (InvAt.world (io N) x)) plain-ix

  -- What a plain child of an outer row reaches leads no position of
  -- another child's world, unless it is that child: the two worlds are
  -- apart, and neither row lies in the other's children's.
  off-lane : ∀ {N q₀ a₀ y e l w b} → o N q₀ (out a₀) → o N y e → Plain l → W⁼ (H N) (y ⊕ [ l ]) w
           → ¬ (y ⊕ [ l ] ≡ q₀ ⊕ [ ix 1 ]) → W⁼ (H N) (q₀ ⊕ [ ix 1 ]) b → ¬ w ⊑ b
  off-lane {N} {q₀} x₀ x pl v ne wb le with lead wb le
  ... | l-in u     = apart-w pl plain-ix ne (λ z → InvAt.under (io N) x₀ x plain-ix z (⊑-refl _))
                       (λ z → InvAt.under (io N) x x₀ pl z (⊑-refl _)) v (inW u)
  ... | l-hot hh r = dj N hh (nest-in (step (inW (InvAt.world (io N) x)) pl) v) (⊑-inside r)
  ... | l-root r with ⊑-snoc q₀ r
  ...   | inj₁ wq   = InvAt.under (io N) x x₀ pl v wq
  ...   | inj₂ refl = [ ne , (λ z → InvAt.under (io N) x x₀ pl z (⊑-refl q₀)) ]′ (w-up plain-ix v)

  -- An outer row leads another only as itself.
  row-lead : ∀ {N y e q e′} → o N y e → o N q e′ → y ⊑ q → y ≡ q
  row-lead {y = y} _ _ ([] , eq) = sym (trans eq (⊕-identityʳ y))
  row-lead {N} oy oq (_ ∷ _ , refl) = ⊥-elim (InvAt.flat (io N) oy oq)

  -- A valueless outer row leads nothing in a value's second child's
  -- world: no other outer row leads that world.
  root-lo : ∀ {N q a b y e} → o N q (out a) → W (H N) (q ⊕ [ ix 1 ]) b → o N y e → (∀ {a′} → ¬ e ≡ out a′) → ¬ y ⊑ b
  root-lo {N} x wb oy ne le with lead (inW wb) le
  ... | l-hot hh r = dj N hh (InvAt.world (io N) oy) (⊑-inside r)
  ... | l-in v     = InvAt.under (io N) x oy plain-ix (inW v) (⊑-refl _)
  root-lo {N} {q} x wb oy ne le | l-root r with ⊑-snoc q r
  ...   | inj₂ refl = InvAt.flat (io N) x oy
  ...   | inj₁ yq with row-lead oy x yq
  ...     | refl = ne (InvAt.func (io N) oy x)

  -- Nor does any value's marker.
  root-lv : ∀ {N q a b y a′} → o N q (out a) → W (H N) (q ⊕ [ ix 1 ]) b → o N y (out a′) → ¬ (y ⊕ [ ix 0 ]) ⊑ b
  root-lv {N} x wb oy le with lead (inW wb) le
  ... | l-hot hh r = dj N hh (step (inW (InvAt.world (io N) oy)) plain-ix) (⊑-inside r)
  root-lv {N} {q} {y = y} x wb oy le | l-in v with w-up plain-ix (inW v)
  ...   | inj₂ v′ = InvAt.under (io N) x oy plain-ix v′ (⊑-refl y)
  ...   | inj₁ eq with ⊕-injʳ q y eq
  ...     | ()
  root-lv {N} {q} {y = y} x wb oy le | l-root r with ⊑-snoc q r
  ...   | inj₂ eq with ⊕-injʳ y q eq
  ...     | ()
  root-lv {N} {q} {y = y} x wb oy le | l-root r | inj₁ r′ with row-lead oy x (⊑-trans (⊑-snoc⁺ y) r′)
  ...     | refl = not-up {H = H N} (InvAt.real (io N) x) here r′

------------------------------------------------------------------------
-- A join's cuts

-- The join of an outer's cuts and its lanes', each value's lane
-- subscribed where its policy seats it, an end handing its place on
-- where `Hand` holds.
module JoinS {A B : Set} (o : ℕ → EmissionSet A) (Lane : ℕ → Pos → A → EmissionSet B)
  (Runs : ℕ → Pos → Set) (Cut : ℕ → Pos → Pos → Set) (Hand : ℕ → Pos → Set) where

  module J (N : ℕ) = Joining (Lane N) (o N) (λ _ _ → ⊥) (Ended (o N)) (Runs N) (Cut N) (Hand N)

  Jc : ℕ → EmissionSet B
  Jc N = J.JoinT N

-- The join of an outer's cuts and its lanes', each value's lane
-- subscribed under its row, running and cut as the policy says.
module JoinJ {A B : Set} (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B)
  (Runs : ℕ → Pos → Set) (Cut : ℕ → Pos → Pos → Set) where

  Lane : ℕ → Pos → A → EmissionSet B
  Lane N = At (λ a s → L a s N)

  open JoinS o Lane Runs Cut (λ _ _ → ⊥) public

-- The merge: every lane runs, none is cut.
module MergeJ {A B : Set} (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B) = JoinJ o L (λ _ _ → ⊤) (λ _ _ _ → ⊥)
