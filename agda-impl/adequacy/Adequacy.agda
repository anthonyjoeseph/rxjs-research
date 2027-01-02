{-# OPTIONS --guardedness #-}

-- THE THEOREM: the runtime's loop (`operation.Observable`), run by the
-- pure driver on a program, shows exactly what a subscriber to the
-- program's emission set is shown — the values and end among the rows a
-- reader meets (`denotation.Read.Meets`, the reader the simultaneous spec
-- reads by): with any fuel the loop shows what the reader meets first,
-- and whatever the reader meets, the loop shows at some fuel.  A run is
-- read up to the root's completion (`adequacy.Driven`).  And whenever a
-- step stops inputs, it stops them in an order the program allows
-- (`denotation.Stops`); and between one instant and the next, the inputs
-- running are exactly the ones the program says are
-- (`denotation.Running`).
module adequacy.Adequacy where

open import Data.List using (List; [])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; root)
open import denotation.EmissionSet using (Ev; enter; ⟦_⟧)
open import operation.driver.Pure using (PureObs; module Machine)
open Machine using (Shown; load; moved)
open import denotation.Stops using (StopOrder)
open import denotation.Read using (Meets)
open import adequacy.Rows using (conv; Steps)
open import adequacy.Driven using (driven; toEnd; loop-steps; steps-loop)
open import adequacy.Simulation using (sound)
open import adequacy.Simulated using (cursor)
open import adequacy.Complete using (complete)
open import adequacy.Path using (Path)
open import adequacy.Stops using (spots; stops-in-order)
open import adequacy.Running using (Leakless; leakless)

-- The rows a reader of `o`'s emission set, subscribed at the root, meets
-- first.
Met : ∀ {R} → PureObs [] R → List (Pos × Ev R) → Set
Met o rs = Meets (enter (⟦ o ⟧ []ᴬ) root) rs

Sound : ∀ {R} → PureObs [] R → Set
Sound o = ∀ n → Met o (conv (toEnd (driven n o)))

Complete : ∀ {R} → PureObs [] R → Set
Complete o = ∀ {rs} → Met o rs → Σ ℕ λ n → conv (toEnd (driven n o)) ≡ rs

-- Whatever inputs a step of `o`'s run stops, by where each was subscribed,
-- stop in an order the program allows.
Ordered : ∀ {R} → PureObs [] R → Set₁
Ordered o = ∀ {rs k k′ sh torn} → Path (load o) rs k → Machine.step k ≡ moved k′ sh torn → StopOrder o root (spots torn)

-- A run whose rows are the key-ordered chain's shows what the reader
-- meets.
by-steps : ∀ {R} (o : PureObs [] R) (run : ℕ → Shown R) → (∀ n → Steps (load o) (toEnd (run n))) → (∀ {rs} → Steps (load o) rs → Σ ℕ λ n → toEnd (run n) ≡ rs)
         → (∀ n → Met o (conv (toEnd (run n)))) × (∀ {rs} → Met o rs → Σ ℕ λ n → conv (toEnd (run n)) ≡ rs)
by-steps o run to from = (λ n → sound (cursor o) (to n)) , shown
  where
    shown : ∀ {rs} → Met o rs → Σ ℕ λ n → conv (toEnd (run n)) ≡ rs
    shown m with complete o (cursor o) m
    ... | rs′ , st , refl with from st
    ...   | n , refl = n , refl

adequacy : ∀ {R} (o : PureObs [] R) → Sound o × Complete o × Ordered o × Leakless o
adequacy o with by-steps o (λ n → driven n o) (loop-steps o) (steps-loop o)
... | sounds , completes = sounds , completes , stops-in-order o , leakless o
