{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM OF PLAIN RXJS WITH ITS LEAVES FIXED, AND ITS RUN.  An author's
-- cold is a timeline fixed relative to its subscription (`Fixed`); a
-- program batching nothing (`Unbatched`) is read as plain rxjs runs it
-- (`plain`), and `events` is what a subscriber at the root is shown.
module library.Programs where

open import Data.Empty using (⊥)
open import Data.List using (List; [])
open import Data.List.Relation.Unary.All using ([])

open import Tree using (Obs; ObsOf; LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (root)
open import denotation.Events using (Timeline; From; fixed)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧)

-- An author's cold: a timeline fixed relative to its subscription.
data Fixed (A : Set) : Set₁ where
  fixedˢ : From A 0 → Fixed A

-- A program batching nothing.
Unbatched : List Set → Set → Set₁
Unbatched = ObsOf ⊥ Fixed

-- The program's leaves read as timelines, its batches kept.
mutual
  timed : ∀ {B Γ A} → ObsOf B Fixed Γ A → ObsOf B Timeline Γ A
  timed (cold (fixedˢ m))  = cold (fixed m)
  timed empty              = empty
  timed (of xs)            = of xs
  timed (map f s)          = map f (timed s)
  timed (scan f z s)       = scan f z (timed s)
  timed (takeWhile i p s)  = takeWhile i p (timed s)
  timed (flatMap op f s)   = flatMap op (λ a → timed (f a)) (timed s)
  timed (connect s b)      = connect (timed s) (timed b)
  timed (connected i)      = connected i
  timed (defer l)          = defer (timedˡ l)
  timed (batch-simultaneous {allowed = b} s) = batch-simultaneous {allowed = b} (timed s)

  timedˡ : ∀ {B Γ A} → LaterOf B Fixed Γ A → LaterOf B Timeline Γ A
  timedˡ l .LaterOf.force = timed (LaterOf.force l)

-- A program batching nothing, as plain rxjs runs it.
plain : ∀ {Γ A} → Unbatched Γ A → Obs Timeline Γ A
plain = timed

-- What a subscriber at the root is shown.
events : ∀ {A} → Unbatched [] A → EmissionSet A
events o = enter (⟦ plain o ⟧ []) root
