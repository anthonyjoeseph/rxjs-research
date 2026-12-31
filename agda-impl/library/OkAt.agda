{-# OPTIONS --safe --guardedness #-}

-- A CUT A RECORD SPEAKS FOR (`OkAt`), and the records speaking for every
-- cut (`Every`).
module library.OkAt where

open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]) renaming (map₁ to ⊎-map₁)
open import Data.Unit using (⊤; tt)

import quickcheck.Tabled as Tb



-- A CUT A RECORD SPEAKS FOR (`Sp`): one where its subscription is
-- aligned with every hot in scope.  A record's facts about a cut's own
-- correspondence hold there only, each asking for it as an instance.
record OkAt (Sp : ℕ → Set) (N : ℕ) : Set where
  constructor okAt
  field at-ok : Sp N
open OkAt public

-- Every cut: a record with no hot in scope speaks for all.
Every : ℕ → Set
Every _ = ⊤

instance
  every : ∀ {N} → OkAt Every N
  every = okAt tt
