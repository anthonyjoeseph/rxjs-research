{-# OPTIONS --safe --guardedness #-}

-- THE THEOREM, FOR THE LIVE DRIVER: the driver Haskell runs
-- (`operation.Live`), in a world whose cells are memory and whose colds
-- play scripts (`operation.driver.Scripted`), shows exactly what a
-- subscriber to the program's emission set is shown — as `adequacy`
-- says of the pure driver, and in the same words.
--
-- WHAT IS ASSUMED OF HASKELL.  That an `IORef` is a cell of memory
-- (`Memory`'s laws), that the lock lets one thread in at a time, that a
-- fixpoint unfolds, and that a cold reaches the machine only through the
-- callbacks it is handed.  A cold's own doings are then a script, and the
-- theorem holds of every script.
module adequacy.Live where

open import Data.List using (List; [])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import operation.driver.Pure using (PureObs)
open import operation.driver.Scripted using (Memory; module Scripted)
open import adequacy.Rows using (conv)
open import adequacy.Driven using (toEnd)
open import adequacy.Adequacy using (Met; by-steps)
import adequacy.Lived.Runs as Runs

LiveSound : ∀ {R} → Memory → PureObs [] R → Set
LiveSound {R} V o = ∀ n → Met o (conv (toEnd (Scripted.lived V R n o)))

LiveComplete : ∀ {R} → Memory → PureObs [] R → Set
LiveComplete {R} V o = ∀ {rs} → Met o rs → Σ ℕ λ n → conv (toEnd (Scripted.lived V R n o)) ≡ rs

live-adequacy : ∀ {R} (V : Memory) (o : PureObs [] R) → LiveSound V o × LiveComplete V o
live-adequacy {R} V o = by-steps o (λ n → Scripted.lived V R n o) (Runs.lived-steps V R o) (Runs.steps-lived V R o)
