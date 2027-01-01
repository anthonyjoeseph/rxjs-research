{-# OPTIONS --safe --guardedness #-}

-- A TABLE BEHIND A GUARD ROW: a skip at one position before a table's
-- rows, the map that sends the guard to its image and any other row along
-- the child's, and a pair cut alike by a row and its image.
module library.Guarded where

open import Data.Empty using (⊥-elim)
open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)
open import denotation.Position using (Pos; _≟ᵖ_; ix; _⊕_)
open import denotation.EmissionSet using (Ev; skip; _≺_)
open import denotation.Laws.Modulus using (≺-irrefl)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; short; bind; _⊣_)
open import library.TableKit using (TR; Got)

------------------------------------------------------------------------
-- A table with a skip at `q` before its rows

Guarded : ∀ {X : Set} → Pos → Maybe (Tb.Listed X) → Maybe (Tb.Listed X)
Guarded q m = bind m λ b → just (((q , skip) ∷ rows b) ⊣ short b)

tr-g→ : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) {k e} → TR (Guarded q m) k e → (k ≡ q × e ≡ skip) ⊎ TR m k e
tr-g→ q nothing (_ , () , _)
tr-g→ q (just L) (_ , refl , here refl) = inj₁ (refl , refl)
tr-g→ q (just L) (_ , refl , there r)   = inj₂ (L , refl , r)

tr-g← : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) {k e} → TR m k e → TR (Guarded q m) k e
tr-g← q _ (L , refl , r) = _ , refl , there r

tr-g0 : ∀ {X : Set} q (m : Maybe (Tb.Listed X)) → Got m → TR (Guarded q m) q skip
tr-g0 q _ (L , refl) = _ , refl , here refl

-- Every row of `m` past `q`.
Past : ∀ {X : Set} → Pos → Maybe (Tb.Listed X) → Set
Past {X} q m = ∀ {y} {e : Ev X} → TR m y e → q ≺ y

module _ {X : Set} (q : Pos) where
  -- A guarded row past the guard is the child's.
  strip : ∀ (n : Maybe (Tb.Listed X)) {y e} → q ≺ y → TR (Guarded q n) y e → TR n y e
  strip n lt x with tr-g→ q n x
  ... | inj₁ (refl , _) = ⊥-elim (≺-irrefl {q} lt)
  ... | inj₂ x₀         = x₀

------------------------------------------------------------------------
-- The record, guarded

-- A guard's map over its child's: the guard on its image, any other row
-- along the child's.
guardφ : Pos → Pos → (Pos → Pos) → Pos → Pos
guardφ g g* ψ k with k ≟ᵖ g
... | yes _ = g*
... | no _  = ψ k

-- Children mapping alike, guarded alike.
guardφ-cong : ∀ g g* {ψ ψ′ : Pos → Pos} → (∀ k → ψ k ≡ ψ′ k) → ∀ k → guardφ g g* ψ k ≡ guardφ g g* ψ′ k
guardφ-cong g g* e k with k ≟ᵖ g
... | yes _ = refl
... | no _  = e k

-- A pair cut alike by a row and its image.
CutAlike : Pos → Pos → Pos → Pos → Set
CutAlike k k* z z* = (k ≺ z → k* ≺ z*) × (k* ≺ z* → k ≺ z)

-- A defer's cuts: its marker, then its child's rows.
Deferred : ∀ {X : Set} → Pos → (ℕ → Maybe (Tb.Listed X)) → ℕ → Maybe (Tb.Listed X)
Deferred p P N = bind (P N) λ b → just (((p ⊕ [ ix 0 ] , skip) ∷ rows b) ⊣ short b)
