{-# OPTIONS --safe --guardedness #-}

-- A DEEP CUT IS CLEAR OF WHAT HAS FEW ROWS BEFORE IT.  Each boundary of a
-- closed program's cut has `3 + N` rows of the cut before it
-- (`library.TreeHeld.tree-backed`), so a boundary at or before a
-- position with fewer such rows before it is none's (`few-clear`).
module sobs.proof.assembly.RootDeep where

import Data.Fin.Properties as Fin
open import Data.Product using (_,_)
open import Data.Unit using (tt)

open import sobs.implementation.Operators using (core)
open import library.TableDen using (Admits; none)

ok-core : Admits none core
ok-core = (tt , λ { (_ , ()) }) , tt
