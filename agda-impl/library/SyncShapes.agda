{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS THAT COMPLETE IN THEIR SUBSCRIBING CALL (`Sync`), and a row of
-- one-source operators beside its list function (`Pipeline`).
module library.SyncShapes where

open import Data.Bool using (Bool)
open import Data.List using ([])
import Data.List as L
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Product using (_×_; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (end; enter; ⟦_⟧)
open import library.Readings using (instantOf)
open import library.Programs using (steady; Unbatched; plain)

------------------------------------------------------------------------
-- Programs

-- Completes within the call that subscribes it.
SyncAt : ∀ {A} → Unbatched steady [] A → Pos → Set
SyncAt s p = Σ Pos λ c → enter (⟦ plain s ⟧ []ᴬ) p c end × instantOf c ≡ instantOf p

Sync : ∀ {A} → Unbatched steady [] A → Set
Sync s = ∀ p → SyncAt s p

-- One-source operators in a row, each beside its list function.
data Pipeline : Set → Set → Set₁ where
  done       : ∀ {A} → Pipeline A A
  mapᵖ       : ∀ {A B C} → (A → B) → Pipeline B C → Pipeline A C
  filterᵖ    : ∀ {A B} → (A → Bool) → Pipeline A B → Pipeline A B
  scanᵖ      : ∀ {A B C} → (B → A → B) → B → Pipeline B C → Pipeline A C
  takeWhileᵖ : ∀ {A B} → (A → Bool) → Pipeline A B → Pipeline A B
