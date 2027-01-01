{-# OPTIONS --safe --guardedness #-}

-- INSTANTS TO RANKS: a run's rows are read by position, the spec stamps
-- them by the rank of their instant.
--
-- A RANK IS READ OFF THE ROWS BEFORE IT, LISTED EXACTLY (`Listed`).  A
-- cover (`Few`) may hold positions with no row, and a rank counts only
-- instants some row lies in.  Listed, the instants are inserted in order,
-- the frame first, the row's own dropped.  Every visible row of a reading
-- has a cover, since a reading truncates at the first infinity, so a
-- reading whose covers are listed has its ranks, both ways.
--
-- ONE INSTANT, ONE RANK, by the order alone: rows of one instant have
-- the instants before them in common, and a row of a later instant has
-- every one an earlier row has, and that row's own.
module sobs.proof.assembly.Ranks where

open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.List.Relation.Binary.Pointwise using (Pointwise; [])
import Data.List.Relation.Binary.Pointwise as Pointwise
open import Data.List.Relation.Binary.Prefix.Heterogeneous using ([])
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Function using (Equivalence)

open import Tree using (ObsOf)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (⟦_⟧)
open import denotation.Read using ([])
open import library.MetAtEnd using (visible-unpinned)
open import library.EnterFew using (enter-few)
open import library.Programs using (Fixed; timed)
open import sobs.implementation.SObs using (module Elaborate)
open import sobs.implementation.Operators using (core)
open import sobs.proof.Relations using (elaborated)
open import library.CutLimit using (listed)
open import library.InstantRanks using (Ranks; ranks)

open Elaborate {C = Timeline} ending using (elaborate)
open Equivalence using (to; from)

ranks-x : ∀ {B A} (o : ObsOf B Fixed [] A) → Ranks (elaborated o)
ranks-x o = ranks (λ {q} {e} r v → enter-few (⟦ elaborate (timed o) ⟧ []) core {q} {e} r (visible-unpinned v)) (λ {q} → listed (elaborate (timed o)) core (tt , λ ()) {q})
