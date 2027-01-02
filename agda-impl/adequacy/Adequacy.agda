{-# OPTIONS --safe --guardedness #-}

-- THE THEOREM: the runtime's loop (`operation.Observable`), run by the
-- pure driver on a program, shows exactly what a subscriber to the
-- program's emission set is shown — the values and end among the rows a
-- reader meets (`denotation.Read.Meets`, the reader the simultaneous spec
-- reads by): with any fuel the loop shows what the reader meets first,
-- and whatever the reader meets, the loop shows at some fuel.  A run is
-- read up to the root's completion (`adequacy.Driven`).
module adequacy.Adequacy where

open import Data.List using (List; [])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; root)
open import denotation.EmissionSet using (Ev; enter; ⟦_⟧)
open import operation.driver.Pure using (PureObs)
open import denotation.Read using (Meets)
open import adequacy.Rows using (conv)
open import adequacy.Driven using (driven; toEnd; loop-steps; steps-loop)
open import adequacy.Simulation using (sound)
open import adequacy.Simulated using (cursor)
open import adequacy.Complete using (complete)

-- The rows a reader of `o`'s emission set, subscribed at the root, meets
-- first.
Met : ∀ {R} → PureObs [] R → List (Pos × Ev R) → Set
Met o rs = Meets (enter (⟦ o ⟧ []ᴬ) root) rs

Sound : ∀ {R} → PureObs [] R → Set
Sound o = ∀ n → Met o (conv (toEnd (driven n o)))

Complete : ∀ {R} → PureObs [] R → Set
Complete o = ∀ {rs} → Met o rs → Σ ℕ λ n → conv (toEnd (driven n o)) ≡ rs

adequacy : ∀ {R} (o : PureObs [] R) → Sound o × Complete o
adequacy o = (λ n → sound (cursor o) (loop-steps o n)) , shown
  where
    shown : Complete o
    shown m with complete o (cursor o) m
    ... | rs′ , st , refl with steps-loop o st
    ...   | n , refl = n , refl
