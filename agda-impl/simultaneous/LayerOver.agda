{-# OPTIONS --safe --guardedness #-}

-- THE FLATMAP'S OUTER LAYERS OVERRUN ONLY INSIDE: the combined scan and
-- the closer read hots and lists, which never overrun a cut three rows
-- deep (`OverStill`), so an overrun of either layer is one of what it
-- wraps.
module simultaneous.LayerOver where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Nat using (suc; _≤_)
open import Data.Product using (_,_)
open import Data.Unit using (tt)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Overrun using (Over; source; body)
open import simultaneous.OverStill using (Still; still)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone
  using (IE; AIE; outerB; laneB; closeB; trackers; drops; watch; closer; combined)

trackers-still : ∀ {Δ} Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Still (trackers Γ i ρ)
trackers-still []      i ρ = tt
trackers-still (X ∷ Γ) i ρ = tt , λ { true → tt ; false → trackers-still Γ (suc i) (λ j → ρ (there j)) }

drops-still : ∀ {Δ} Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Still (drops Γ i ρ)
drops-still []      i ρ = tt
drops-still (X ∷ Γ) i ρ = tt , λ { true  → tt , λ { true → tt , (λ _ → tt) ; false → tt }
                                 ; false → drops-still Γ (suc i) (λ j → ρ (there j)) }

watch-still : ∀ {Δ} Γ (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Still (watch Γ ρ)
watch-still Γ ρ = tt , λ { true → trackers-still Γ 0 ρ ; false → drops-still Γ 0 ρ }

combined-still : ∀ {Δ A B} op Γ (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ IE B ∷ IE B ∷ IE A ∷ Δ) → Still (combined {Δ} {A} {B} op (watch Γ ρ))
combined-still op Γ ρ =
  (tt , λ { true  → watch-still Γ ρ
          ; false → tt , λ { true → tt , (λ { outerB → tt ; laneB → tt ; closeB → tt }) ; false → tt } })
  , λ _ → tt

closer-still : ∀ {Δ A B} → Still (closer {Δ} {A} {B})
closer-still = tt , λ { true → tt , (λ _ → tt) ; false → tt }

-- The combined scan's: what it reads.
comb-over : ∀ {Δ A B} K n op Γ (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ IE B ∷ IE B ∷ IE A ∷ Δ) (o : Obs Timeline (IE B ∷ IE A ∷ Δ) (IE B)) ρ p → 3 ≤ K
          → ∀ {b} → Over K n (connect o (combined {Δ} {A} {B} op (watch Γ ρι))) ρ p b → Over K n o ρ (p ⊕ [ ix 1 ]) b
comb-over K n op Γ ρι o ρ p le (source v)  = v
comb-over K n op Γ ρι o ρ p le (body _ v) = ⊥-elim (still K n (combined op (watch Γ ρι)) _ _ le (combined-still op Γ ρι) v)
