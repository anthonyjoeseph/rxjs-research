{-# OPTIONS --safe --guardedness #-}

-- THE AUTHOR'S PROGRAM AND ITS ELABORATION.  An `SObs` is what a user
-- writes: the primitives of plain rxjs, its leaves fixed
-- timelines, and `batch-simultaneous`, which may stand anywhere.  Where it
-- stands nowhere (`Unbatched`) the program has a plain reading (`plain`),
-- the tree itself.
--
-- `elaborate` is an SObs written in rxjs, one former at a time: each
-- primitive rebuilt over InstEmits, as `primitive-operators` builds it.
-- It is generic in the leaves, so every runtime runs the same elaboration.
--
-- AN INSTANT'S END IS HEARD, NOT COUNTED.  A batch subscribes the leaf
-- `ending`, which emits once the instant it is subscribed in is over.  So
-- nothing needs to survive the paths a cascade takes: a cut, a switch or a
-- queue loses only what plain rxjs would have lost.
--
-- ONE LIST PER INSTANT, batches of batches included.  A batch asks for the
-- instant's end again at every emit it hears, forgetting what it asked
-- before, and tells whoever batches its own output to do the same by a
-- `begin`, sent once it has asked.  Those who ask are answered in turn, so
-- a batch is answered after every batch it reads.
--
-- A READER SAYS `begin` AS IT JOINS: what it reads may hold a batch not
-- yet released, whose own `begin`s went by before it came.
--
-- A FLATMAP SENDS ITS OUTER'S BEGINS AROUND ITSELF.  Its outer is shared,
-- its begins read beside the real flatMap, so a switch, an exhaust or a
-- queue never holds one back.
--
-- A FLATMAP'S OUTER IS NOT A CONNECT'S SOURCE ITSELF (`shareˢ`): rxjs runs a source's
-- subscribe burst to its end whatever unsubscribed below, so a child the
-- plain run cuts mid-burst would run on elaborated, and a loop there
-- would hang the run past every later instant.  The child is a lane of
-- a flatMap over a one-row trigger, fired past the connect's own
-- subscribe, so a cut reaches it as it reaches the plain child.
module sobs.implementation.SObs where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)

open import Tree using (Obs; ObsOf; Later; LaterOf; FlatOp; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Events using (Timeline; From; fixed)
open import sobs.implementation.InstEmit using (IE)
open import sobs.implementation.Operators using (ext; module Operators)

-- An author's cold: a timeline fixed relative to its subscription.
data Fixed (A : Set) : Set₁ where
  fixedˢ : From A 0 → Fixed A

SObs : List Set → Set → Set₁
SObs = ObsOf ⊤ Fixed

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

-- `ending a` emits `a` as the instant it is subscribed in ends.
module Elaborate {C : Set → Set₁} (ending : ∀ {A} → A → C A) where

  open Operators ending public

  ------------------------------------------------------------------------
  -- The elaboration

  -- `elab`, one clause per former, each operator inlined around the
  -- elaborated child: Agda's productivity check accepts recursion through
  -- `defer` only under constructors, and sees through `INLINE`, nested
  -- too.  An opaque definition around any recursive call sinks the whole
  -- mutual block, and so does a pattern-matching lambda whose arm holds
  -- the child: Agda lifts it out as a definition of its own.  A
  -- definition of the mutual block itself may match on data and return
  -- the child (`srcLane`, `outLane`): its calls are seen.
  --
  -- The rule binds only the path down to a child.  Data may pass through
  -- anything, so an operator's logic stays opaque once it reads its child
  -- as a `connect`'s source through `connected`.  A child
  -- moved under a new binder is elaborated under a renaming, since
  -- `rename` is opaque.
  --
  -- DEAD ROUTE: postulated operators around the calls.  Measured: a
  --   postulate, or a definition without `INLINE`, in place of any
  --   constructor fails termination at every clause, `connect`'s included.
  mutual
    elab : ∀ {B Γ Δ A} → (∀ {Y} → Y ∈ L.map IE Γ → Y ∈ Δ) → ObsOf B C Γ A → E Δ (IE A)
    elab ρ (cold c)          = coldˢ c
    elab ρ empty             = empty
    elab ρ (of xs)           = ofˢ xs
    elab ρ (map f s)         = mapˢ f (elab ρ s)
    elab ρ (scan f z s)      = scanˢ f z (elab ρ s)
    elab ρ (takeWhile i p s) = takeWhileˢ i p (elab ρ s)
    elab ρ (flatMap op f s)  = flatMapˢ (λ c → srcLane ρ s c) (λ c → outLane ρ op f c)
    elab ρ (connect s b)     = connect (elab ρ s) (elab (ext ρ) b)
    elab ρ (connected i)     = joined (ρ (∈-map⁺ IE i))
    elab ρ (defer l)         = defer (elabˡ ρ l)
    elab ρ (batch-simultaneous s) = batchˢ (elab ρ s)

    -- A flatMap's outer, shared.
    srcLane : ∀ {B Γ Δ A} → (∀ {Y} → Y ∈ L.map IE Γ → Y ∈ Δ) → ObsOf B C Γ A → Bool → E (⊤ ∷ Δ) (IE A)
    srcLane ρ s true  = blockˢ
    srcLane ρ s false = elab (λ i → there (ρ i)) s

    -- What reads it: its begins, then the real flatMap.
    outLane : ∀ {B Γ Δ A X} → (∀ {Y} → Y ∈ L.map IE Γ → Y ∈ Δ) → FlatOp → (A → ObsOf B C Γ X) → Bool → E (IE A ∷ ⊤ ∷ Δ) (IE X)
    outLane ρ op f true  = begins
    outLane ρ op f false = flatMap op (λ a → elab (λ i → there (there (ρ i))) (f a)) values

    elabˡ : ∀ {B Γ Δ A} → (∀ {Y} → Y ∈ L.map IE Γ → Y ∈ Δ) → LaterOf B C Γ A → Later C Δ (IE A)
    elabˡ ρ l .LaterOf.force = elab ρ (LaterOf.force l)

  elaborate : ∀ {B Γ A} → ObsOf B C Γ A → E (L.map IE Γ) (IE A)
  elaborate = elab (λ i → i)
