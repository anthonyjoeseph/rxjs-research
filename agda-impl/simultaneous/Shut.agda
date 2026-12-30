{-# OPTIONS --safe --guardedness #-}

-- THE EMPTY COUNT.  Every stream's emits are counted alike (`count`): a
-- begin adds a route, a stop takes one, an over ends them all, a begin
-- of a new name starts afresh, every count starting from none.
module simultaneous.Shut where

open import Data.Product using (_,_)

open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; ending)
open import simultaneous.SObs using (module Elaborate)

open Elaborate {C = Timeline} ending using (Routes)

-- No route yet.
r₀ : Routes
r₀ = root , 0
