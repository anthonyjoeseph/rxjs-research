{-# OPTIONS --safe --guardedness #-}

-- A JOIN'S CUT: the join of an outer's cut and its lanes'.
module simultaneous.JoinLanes where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (EmissionSet; At; Ended; Den; coldAt; module Joining; module Bounded)

------------------------------------------------------------------------
-- A bounded merge

-- A bounded merge's cut, each lane read where the schedule subscribes it.
module CcJ {A B : Set} (m : ℕ) (o : EmissionSet A) (L : A → Pos → EmissionSet B) where

  -- The lanes, each read off its cut wherever it is subscribed.
  fD : A → Den B
  fD a = coldAt (L a)

  module BN = Bounded m fD o

  Jc : EmissionSet B
  Jc = BN.JoinT

------------------------------------------------------------------------
-- A join's cut

-- The join of an outer's cut and its lanes', each value's lane
-- subscribed where its policy seats it, an end handing its place on
-- where `Hand` holds.
module JoinS {A B : Set} (o : EmissionSet A) (Lane : Pos → A → EmissionSet B)
  (Runs : Pos → Set) (Cut : Pos → Pos → Set) (Hand : Pos → Set) where

  module J = Joining Lane o (λ _ _ → ⊥) (Ended o) Runs Cut Hand

  Jc : EmissionSet B
  Jc = J.JoinT

-- The join of an outer's cut and its lanes', each value's lane
-- subscribed under its row, running and cut as the policy says.
module JoinJ {A B : Set} (o : EmissionSet A) (L : A → Pos → EmissionSet B)
  (Runs : Pos → Set) (Cut : Pos → Pos → Set) where

  Lane : Pos → A → EmissionSet B
  Lane = At L

  open JoinS o Lane Runs Cut (λ _ → ⊥) public

-- The merge: every lane runs, none is cut.
module MergeJ {A B : Set} (o : EmissionSet A) (L : A → Pos → EmissionSet B) = JoinJ o L (λ _ → ⊤) (λ _ _ → ⊥)
