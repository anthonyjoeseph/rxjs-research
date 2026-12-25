{-# OPTIONS --guardedness #-}

-- A HOT'S READER READS ITS HOT'S ROWS (`OffHot`): each live row lies one
-- label under a live hot row, its image under the hot row's image, and
-- each put row so off a put hot row; or it is the end of a reader
-- subscribed past the hot's end, under the reader's own subscription on
-- both sides.  A hot row's image and the reader's agree on every lane of
-- a hot in scope the reader's row lies in: its own hot row's, whose
-- reader is the subscription, or one the hot row lies in itself.
module simultaneous.HotOff where

open import Data.List using (_∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; last; root; sub; _≟ᵖ_; _⊕_)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Events using (Timeline; fresh)
import quickcheck.Tabled as Tb
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableFair using (Live)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.TablePos using (_⊕ˡ_; ψ; π)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- The lane of `h′`, imaged at `h′*`, that a reader's row off `h` lies in:
-- `h`'s own, or one `h` lies in, its image and the row's in one lane of
-- the other image.
data LaneOff (q q* h h* m h′ h′* v : Pos) : Set where
  own   : ∀ ws → v ≡ q → m ≡ h′* ⊕ˡ (sub q* ∷ ws) → LaneOff q q* h h* m h′ h′* v
  above : ∀ {ys₁} v* ys₂ ws → h ≡ h′ ⊕ˡ (sub v ∷ ys₁) → h* ≡ h′* ⊕ˡ (sub v* ∷ ys₂) → m ≡ h′* ⊕ˡ (sub v* ∷ ws) → LaneOff q q* h h* m h′ h′* v

-- A row `y` and where it is shown or put, `m`, read off a hot row `C`
-- holds of.
data ReadAt {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N (C : Pos → Pos → Set) (q q* y m : Pos) : Set₁ where
  laned : ∀ {h h*} → C h h* → y ≡ h ⊕ [ sub q ] → instantOf m ≡ instantOf h*
        → (∀ {X} (i : X ∈ Γ) {h′ v ys} → Live Ψ ρ N i h′ → y ≡ h′ ⊕ˡ (sub v ∷ ys) → LaneOff q q* h h* m h′ (ψ (Ψ i N) h′) v)
        → ReadAt Ψ ρ N C q q* y m
  gone  : ∀ ws → y ≡ q ⊕ [ last ] → m ≡ q* ⊕ˡ ws → ReadAt Ψ ρ N C q q* y m

-- A live hot row at its image, and a row at its put.
Shown : ∀ {Γ X} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → X ∈ Γ → Pos → Pos → Set
Shown Ψ ρ N i h m = Live Ψ ρ N i h × m ≡ ψ (Ψ i N) h

Placed↓ : ∀ {Γ X} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → X ∈ Γ → Pos → Pos → Set
Placed↓ Ψ ρ N i h m = Σ _ (Rows (lookup (ρ N) i) h) × π (Ψ i N) h m

record OffHot {Γ X} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (i : X ∈ Γ) {A Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {q q*}
              (R : Rel Sp P Q q q*) (N : ℕ) : Set₁ where
  field
    rows : ∀ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ReadAt Ψ ρ N (Shown Ψ ρ N i) q q* y (Rel.φ R N y)
    puts : ∀ {y e m} → TR (P N) y e → Rel.Put R N y m → ReadAt Ψ ρ N (Placed↓ Ψ ρ N i) q q* y m
