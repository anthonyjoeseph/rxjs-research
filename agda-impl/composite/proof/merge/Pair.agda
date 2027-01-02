{-# OPTIONS --safe --guardedness #-}

-- TWO PROGRAMS MERGED: `merge s t` shows the values of each at its own
-- slot, and ends where the later of them does.  Swapped, each program is
-- the same one in the other slot; where no tick has a value of both, the
-- slots decide nothing, so the merge does not depend on the order.
module composite.proof.merge.Pair where

open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Relation.Binary.PropositionalEquality using (_≢_)

open import Tree using (merge)
open import denotation.Position using (tick)
open import denotation.EmissionSet using (out)
open import library.Programs using (steady; events; Unbatched)
open import library.Runs using (Live; _≈_)
open import library.MergeSlots using (module Comm)

merge-comm : ∀ {A} (s t : Unbatched steady [] A) → Live s → Live t
  → (∀ {q r a b} → events s q (out a) → events t r (out b) → tick q ≢ tick r) → merge s t ≈ merge t s
merge-comm s t ls lt apart = Comm.comm s t ls lt apart
