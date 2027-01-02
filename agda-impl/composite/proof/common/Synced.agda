{-# OPTIONS --safe --guardedness #-}

-- LANES OVER AT ONCE: where each lane completes in the call that subscribed
-- it, one at a time is all at once, row for row.
module composite.proof.common.Synced where

open import Data.List using ([]; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using ([])

open import denotation.Position using (ix; _⊕_)
open import denotation.EmissionSet using (out)
open import denotation.Laws.Worlds using (InvAt; Ok; W; W⁼; step; timer; join; here; inW; ⊕-assoc; world-after) renaming (_⊑_ to _⊑ᵖ_; ⊑-refl to ⊑ᵖ-refl; ⊑-trans to ⊑ᵖ-trans; ⊑-snoc⁺ to ⊑ᵖ-snoc)
open import library.Programs using (steady; events; Unbatched)
open import library.Disjoint using (module Lanes)
open import composite.implementation.Operators using (mergeMap; concatMap)
open import library.SyncShapes using (SyncAt)
open import library.SyncRows using (truncated; sync-apart)

module Synced {A B : Set} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) (sy : ∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])) where
  private module B = Lanes.Same.Bd f s (sync-apart f s sy) 0

  all-at-once : ∀ {q e} → events (concatMap f s) q e → events (mergeMap f s) q e
  all-at-once = truncated B.to-merge B.from-merge

  one-by-one : ∀ {q e} → events (mergeMap f s) q e → events (concatMap f s) q e
  one-by-one = truncated B.from-merge B.to-merge
