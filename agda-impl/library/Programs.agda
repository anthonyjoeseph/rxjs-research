{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM OF PLAIN RXJS WITH ITS LEAVES FIXED, AND ITS RUN.  An author's
-- cold is a timeline for each tick it may be subscribed at (`Fixed`); a
-- program batching nothing (`Unbatched`) is read as plain rxjs runs it
-- (`plain`), and `events` is what a subscriber at the root is shown.
module library.Programs where

open import Data.Empty using (⊥)
open import Data.List using (List; [])
open import Data.List.Relation.Unary.All using ([])
open import Data.Unit using (⊤; tt)

open import Tree using (Obs; ObsOf; LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (Time; root; tick)
open import denotation.Events using (Timeline; From; fixed)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧)

-- WHETHER A PROGRAM'S COLDS MAY DEPEND ON WHEN THEY ARE SUBSCRIBED.  A
-- `timely` one's may, as an HTTP request's does: this is an author's
-- program.  A `steady` one's may not, so the program shows the same rows,
-- moved, wherever it is subscribed (`library.Shifted`): a composite's law
-- that learns what an inner program does from its run alone needs this.
data Kind : Set where
  steady timely : Kind

-- What a cold is told of the tick it is subscribed at.
When : Kind → Set
When steady = ⊤
When timely = Time

when : ∀ k → Time → When k
when steady _ = tt
when timely t = t

-- An author's cold: a timeline, counted from its subscription, for each
-- tick it may be subscribed at.
data Fixed (k : Kind) (A : Set) : Set₁ where
  fixedˢ : (When k → From A 0) → Fixed k A

-- A program batching nothing.
Unbatched : Kind → List Set → Set → Set₁
Unbatched k = ObsOf ⊥ (Fixed k)

-- The program's leaves read as timelines, its batches kept.
mutual
  timed : ∀ {B k Γ A} → ObsOf B (Fixed k) Γ A → ObsOf B Timeline Γ A
  timed {k = k} (cold (fixedˢ m)) = cold (fixed λ p → m (when k (tick p)))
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

  timedˡ : ∀ {B k Γ A} → LaterOf B (Fixed k) Γ A → LaterOf B Timeline Γ A
  timedˡ l .LaterOf.force = timed (LaterOf.force l)

-- A program batching nothing, as plain rxjs runs it.
plain : ∀ {k Γ A} → Unbatched k Γ A → Obs Timeline Γ A
plain = timed

-- What a subscriber at the root is shown.
events : ∀ {k A} → Unbatched k [] A → EmissionSet A
events o = enter (⟦ plain o ⟧ []) root
