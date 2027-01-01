{-# OPTIONS --safe --guardedness #-}

-- THE ROWS A LAYOUT IS OVER (`Rows`): positions with the events at them.
module library.LayoutRows where

open import Data.List using (List)
import Data.List as L
open import Data.Product using (_×_)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev)
open import adequacy.Simulated using () renaming (cursor to simulated)

------------------------------------------------------------------------
-- Layouts

Rows : Set → Set
Rows A = List (Pos × Ev A)
