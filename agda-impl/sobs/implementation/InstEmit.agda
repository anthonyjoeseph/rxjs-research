{-# OPTIONS --safe --guardedness #-}

-- THE INSTEMIT: what every SObs program emits.  An `SObservable<A>`
-- is an `Observable<InstEmit<A>>`, so an elaborated program is an
-- ordinary `Obs` tree at this element type, and the operators are blind
-- to it.
--
-- `begin` says that more may still come in this instant: a batch below
-- holds values, or a reader has just joined a shared run.  Only a batch
-- heeds it; to every other operator it is nothing.
module sobs.implementation.InstEmit where

open import Data.List using (List; []; _∷_)

data InstEmit (A : Set) : Set where
  begin : InstEmit A
  value : A → InstEmit A

-- The values an emit carries, in order.
valuesOf : ∀ {A} → InstEmit A → List A
valuesOf begin     = []
valuesOf (value a) = a ∷ []

-- The emits' type, by its short name.
IE : Set → Set
IE = InstEmit
