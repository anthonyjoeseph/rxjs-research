{-# OPTIONS --safe --guardedness #-}

-- THE EMPTY COUNT.  Every stream's emits are counted alike (`count`): a
-- begin adds a route, a stop takes one, an over ends them all, a begin
-- of a new name starts afresh, every count starting from none.
module simultaneous.Shut where

open import Data.Product using (_,_)

open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (Routes)

-- No route yet.
r₀ : Routes
r₀ = root , 0
