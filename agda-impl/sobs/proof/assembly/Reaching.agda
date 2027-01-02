{-# OPTIONS --safe --guardedness #-}

-- A VISIBLE ROW BEFORE EVERY END IS MET AT THE END OF A RUN.  Wherever
-- finitely many rows precede and they are listed, the last visible one
-- before the row is reached first, by well-founded induction on `Few`.
--
-- And its rows have ranks, both ways (`ranks-x`).
module sobs.proof.assembly.Reaching where

open import Data.List using ([]; _++_; [_])
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Unit using (tt)

open import Tree using (ObsOf)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (⟦_⟧)
open import denotation.Read using (Visible; [])
open import denotation.Laws using (inv-⟦⟧)
open import library.Programs using (Fixed; timed)
open import sobs.implementation.SObs using (module Elaborate)
open import library.Stamps using (Met)
open import sobs.implementation.Operators using (core)
open import sobs.proof.Relations using (elaborated)
open import library.CutLimit using (listed)
open import denotation.Laws.Worlds using (InvAt; Hots)
open import library.EnterFew using (enter-few)
open import library.Reach using (module Reached)
open import library.MetAtEnd using (visible-unpinned; module Reaching)
open import library.InstantRanks using (Ranks; ranks)

open Elaborate {C = Timeline} ending using (elaborate)

-- An elaborated program's visible row is met at the end of a run.
-- Opaque: a `with` on it would otherwise run the induction.
opaque
  reach-row : ∀ {B k A} (o : ObsOf B (Fixed k) [] A) {k e} → elaborated o k e → Visible e → Σ _ λ rs → Met (elaborated o) (rs ++ [ (k , e) ])
  reach-row o x v = RX.reach x (proj₂ (proj₁ (seen x v))) v
    where
      invᵉ : InvAt (Hots []ᴬ) core (elaborated o)
      invᵉ = inv-⟦⟧ (elaborate (timed o)) []ᴬ (λ ()) core (tt , λ ())
      open Reached (⟦ elaborate (timed o) ⟧ []ᴬ) core invᵉ using (seen)
      module RX = Reaching (InvAt.func invᵉ) (λ {q} {e} r v → enter-few (⟦ elaborate (timed o) ⟧ []ᴬ) core {q} {e} r (visible-unpinned v))
        (λ {q} → listed (elaborate (timed o)) core (tt , λ ()) {q})

ranks-x : ∀ {B k A} (o : ObsOf B (Fixed k) [] A) → Ranks (elaborated o)
ranks-x o = ranks (λ {q} {e} r v → enter-few (⟦ elaborate (timed o) ⟧ []ᴬ) core {q} {e} r (visible-unpinned v)) (λ {q} → listed (elaborate (timed o)) core (tt , λ ()) {q})
