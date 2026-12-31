{-# OPTIONS --safe --guardedness #-}

-- THE RELATIONS THE SIMULTANEOUS SPEC IS STATED IN: the plain run, the
-- elaborated run and the batcher's on top, each read by a subscriber at
-- the root with every value stamped by its instant, and the one relation
-- between a batched run and a plain one that the spec asserts.  A stamp is the instant's rank
-- (`library.Stamps`).
module sobs.proof.Relations where

open import Data.Bool using (Bool)
open import Data.List using (List; []; [_]; concat)
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (_×_; Σ; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (ObsOf)
open import denotation.Position using (Pos; root)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; EmissionSet; enter; ⟦_⟧)
open import library.Stamps using (ranked; Met; values; carried; stampedᴰ; Settles; Closes; Ends)
open import sobs.implementation.Operators using (core)
open import sobs.implementation.InstEmit using (valuesOf; IE)
open import sobs.implementation.SObs using (Fixed; Unbatched; timed; plain; module Elaborate)
import sobs.proof.Spec as Grouping
open import library.Readings using (closed)

open Grouping _≟_ using (batchSimultaneousᴰ)

open Elaborate {C = Timeline} ending using (E; elaborate; batchˢ)

-- The program the author's stands for: elaborated, batched on top.
batchedObs : ∀ {B A} → ObsOf B Fixed [] A → E [] (IE (List A))
batchedObs o = batchˢ (elaborate (timed o))

-- A program's emission set, its elaborated program's, and the batcher's on
-- top: the first and last subscribed at the root, the elaborated one where
-- the batcher subscribes it.
events : ∀ {A} → Unbatched [] A → EmissionSet A
events o = enter (⟦ plain o ⟧ []) root

elaborated : ∀ {B A} → ObsOf B Fixed [] A → EmissionSet (IE A)
elaborated o = enter (⟦ elaborate (timed o) ⟧ []) core

batched : ∀ {B A} → ObsOf B Fixed [] A → EmissionSet (IE (List A))
batched o = enter (⟦ batchedObs o ⟧ []) root

------------------------------------------------------------------------
-- The readings of an InstEmit run

-- The batcher's batches, each with its stamp; at element type `A`, the
-- elaborated run's values.
stampedᴮ : ∀ {A} → List (Pos × Ev (ℕ × IE A)) → List (ℕ × A)
stampedᴮ rs = L.map proj₂ (carried valuesOf rs)

-- The spec's grouping of stamped values, its last group kept only once
-- its instant is over: until then it may still grow.
grouped : ∀ {A} → Bool → List (ℕ × A) → List (ℕ × List A)
grouped ov ys = closed ov (batchSimultaneousᴰ ys)

-- The values an elaborated run carries, marks dropped.
vals : ∀ {A} → List (Pos × Ev (IE A)) → List A
vals rs = L.concatMap valuesOf (values rs)

-- The values the batches met carry, joined.
joined : ∀ {A} → List (Pos × Ev (IE (List A))) → List A
joined rs = concat (vals rs)

------------------------------------------------------------------------
-- The relation the spec asserts

-- `b` IS THE GROUPING OF `e`.  Whatever a subscriber to `b` has been
-- shown is within the grouping of what a subscriber to `e` has, the last
-- group counted only once no value of its instant is left; whatever that
-- grouping allows, once its instant is over, `b` shows; and `b` completes exactly
-- when `e` does, its values all out.  A run need not end, so the first
-- two are directions over prefixes; an instant that never ends is never
-- released, so `ones` batched shows nothing, as specified.  At the end
-- the values alone are compared: the stamps of an ended run are pinned by
-- the two prefix directions over it.
--
-- RECOVERY: git show d9f6134:agda-impl/simultaneous/Flatten.agda restores
--   the grouping-flattening lemmas (joining the grouping gives back what
--   it grouped; a closed grouping joins to a prefix of it) that a
--   values-only prefix corollary of `spec` would consume.
Groups : ∀ {A} → EmissionSet (IE (List A)) → EmissionSet A → Set
Groups b e =
  (∀ {rs} → Met (ranked b) rs → Σ _ λ rs′ → Σ Bool λ ov → Met (ranked e) rs′ × Settles [_] e rs′ ov × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴰ rs′))) ×
  (∀ {rs′ ov} → Met (ranked e) rs′ → Closes [_] e rs′ ov → Σ _ λ rs → Met (ranked b) rs × Prefix _≡_ (grouped ov (stampedᴰ rs′)) (stampedᴮ rs)) ×
  (∀ {rs} → Met b rs → Ends rs → Σ _ λ rs′ → Met e rs′ × Ends rs′ × joined rs ≡ values rs′) ×
  (∀ {rs′} → Met e rs′ → Ends rs′ → Σ _ λ rs → Met b rs × Ends rs × values rs′ ≡ joined rs)

------------------------------------------------------------------------
-- The pieces `spec` is assembled from

-- THE ERASURE: the elaborated run, marks dropped, is the plain run stamp
-- for stamp — a prefix of either, its last instant settled or over or
-- neither, is a prefix of the other with the same stamped values and the
-- same instant settled or over — and complete exactly when it is.
Erases : ∀ {A} → EmissionSet (IE A) → EmissionSet A → Set
Erases x e =
  (∀ {rx ov} → Met (ranked x) rx → Settles valuesOf x rx ov → Σ _ λ rs′ → Met (ranked e) rs′ × Settles [_] e rs′ ov × stampedᴮ rx ≡ stampedᴰ rs′) ×
  (∀ {rs′ ov} → Met (ranked e) rs′ → Closes [_] e rs′ ov → Σ _ λ rx → Met (ranked x) rx × Closes valuesOf x rx ov × stampedᴰ rs′ ≡ stampedᴮ rx) ×
  (∀ {rx} → Met x rx → Ends rx → Σ _ λ rs′ → Met e rs′ × Ends rs′ × vals rx ≡ values rs′) ×
  (∀ {rs′} → Met e rs′ → Ends rs′ → Σ _ λ rx → Met x rx × Ends rx × values rs′ ≡ vals rx)

-- THE BATCHER: the batches, each with its stamp, are the spec's grouping
-- of the elaborated run's stamped values: what is shown keeps the last
-- group only once no value of its instant is left, and the last group is
-- shown once its instant is over.
Batches : ∀ {A} → EmissionSet (IE (List A)) → EmissionSet (IE A) → Set
Batches b x =
  (∀ {rs} → Met (ranked b) rs → Σ _ λ rx → Σ Bool λ ov → Met (ranked x) rx × Settles valuesOf x rx ov × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴮ rx))) ×
  (∀ {rx ov} → Met (ranked x) rx → Closes valuesOf x rx ov → Σ _ λ rs → Met (ranked b) rs × Prefix _≡_ (grouped ov (stampedᴮ rx)) (stampedᴮ rs))

-- The batcher completes exactly when what it batches does, all of it out.
EndsWith : ∀ {A} → EmissionSet (IE (List A)) → EmissionSet (IE A) → Set
EndsWith b x =
  (∀ {rs} → Met b rs → Ends rs → Σ _ λ rx → Met x rx × Ends rx × joined rs ≡ vals rx) ×
  (∀ {rx} → Met x rx → Ends rx → Σ _ λ rs → Met b rs × Ends rs × vals rx ≡ joined rs)
