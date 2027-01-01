{-# OPTIONS --guardedness #-}

-- THE LOOP IS THE STEPS.  `operation.Observable`'s loop, run by the pure
-- driver with fuel, is PUSHED every value its timelines make: a first
-- frame from inside its subscription, every later step by the world's
-- clock.  The emission set is read in key order (`adequacy.KeyOrder`):
-- the machine stepped with every tape keyed, each tape's turn taken
-- where its key is the least.  The two show the same rows, and that is
-- what is stated here, both ways.
--
-- The loop runs on past the root's completion, as a live run must to
-- tear down; a chain ends there.  So the loop's rows are read up to their
-- first completion (`toEnd`).
--
-- What the two orders agreeing comes to.  A value pushed inside a
-- subscription is followed by every mark keyed before the least mark
-- that was owed when it arrived; in key order it is followed by every
-- mark keyed before the tape's next step.  These are the same marks when
-- the tape's step is the least key as it is pushed, every mark its
-- delivery leaves is keyed under it, and every mark owed before is keyed
-- past the whole frame.  A step the clock pushes is followed by every
-- mark the machine owes; in key order those come first when no mark is
-- keyed in an instant later than the one the run is in, every other
-- tape's next step being in a later one.
--
-- RECOVERY: git show 6d6cd771:agda-impl/adequacy/Driven.agda restores the
--   same two facts proven, turn by turn, of a loop whose tapes are keyed.
module adequacy.Driven where

open import Data.List using ([]; _∷_; [_])
open import Data.Bool using (true)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import operation.driver.Pure using (PureObs; module Machine; module World)
open Machine using (Shown; load; nx; cp)
open import adequacy.Rows using (Steps)

-- What the loop shows of a program, with fuel: subscribed, then every
-- event the world's clock holds.
driven : ∀ {R} → ℕ → PureObs [] R → Shown R
driven {R} n o = Sim.rows (ended (λ _ → true) n o)
  where open World R using (Sim; ended)

-- A run's rows up to its first completion.
toEnd : ∀ {R} → Shown R → Shown R
toEnd []                = []
toEnd ((p , nx a) ∷ rs) = (p , nx a) ∷ toEnd rs
toEnd ((p , cp) ∷ rs)   = [ (p , cp) ]

------------------------------------------------------------------------
-- The two directions

postulate
  -- With any fuel, what the loop has shown is what a chain in key order
  -- shows.
  loop-steps : ∀ {R} (o : PureObs [] R) (n : ℕ) → Steps (load o) (toEnd (driven n o))

  -- Whatever a chain in key order shows, the loop shows at some fuel.
  steps-loop : ∀ {R} (o : PureObs [] R) {rs} → Steps (load o) rs → Σ ℕ λ n → toEnd (driven n o) ≡ rs
