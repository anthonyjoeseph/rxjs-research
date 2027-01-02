{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM SPENT: finitely many rows in all (`Spent`), and a program
-- completed at one tick hiding nothing at another (`Clear`).
module library.ClearOf where

open import Data.List using (List; [])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (Σ; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (out; end; pin; enter; _≺_; _≼_; Few; ⟦_⟧; module Joining; module Bounded; module Values) renaming (After to Past)
open import library.Programs using (steady; events; Unbatched)

-- Finitely many rows in all.
Spent : ∀ {A} → Unbatched steady [] A → Set
Spent s = Σ (List Pos) λ ks → ∀ {k e} → events s k e → k ∈ ks

-- A program completed at tick `T` hides nothing at tick `K`.
Clear : ∀ {A} → Unbatched steady [] A → ℕ → ℕ → Set
Clear s T K = Spent s ⊎ (0 < T × K ≡ T)
