{-# OPTIONS --safe --guardedness #-}

-- THE INSTEMIT: what every srxjs observable emits.  An `SObservable<A>`
-- is an `Observable<InstEmit<A>>`, so an elaborated program is an
-- ordinary `Obs` tree at this element type, and the operators are blind
-- to it.
--
-- `begin` opens an instant and comes ahead of everything the instant
-- shows; whatever leaves after it, until the next `begin`, is of that
-- instant.  What leaves before any `begin` is of the subscribe burst.
--
-- A BEGIN CARRIES NOTHING HERE.  In srxjs it carries the instant's `over`,
-- which fires as the instant ends.  An observable is no `Set`, so a value
-- cannot hold one; but a begin is always read inside the instant it opens,
-- so its `over` is the leaf that emits as the instant it is subscribed in
-- ends, and `simultaneous.SObs` subscribes that leaf where srxjs
-- subscribes the `over`.
module simultaneous.InstEmit where

open import Data.List using (List; []; _∷_)

data InstEmit (A : Set) : Set where
  begin : InstEmit A
  value : A → InstEmit A

-- The values an emit carries, in order.
valuesOf : ∀ {A} → InstEmit A → List A
valuesOf begin     = []
valuesOf (value a) = a ∷ []
