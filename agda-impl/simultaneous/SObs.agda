{-# OPTIONS --safe --guardedness #-}

-- THE AUTHOR'S PROGRAM AND ITS ELABORATION.  An `SObs` is what a user
-- writes against srxjs: the primitives of plain rxjs, its leaves fixed
-- timelines, and `batch-simultaneous`, which may stand anywhere.  Where it
-- stands nowhere (`Unbatched`) the program has a plain reading (`plain`),
-- the tree itself.
--
-- `elaborate` is srxjs written in rxjs, one former at a time: each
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
module simultaneous.SObs where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _∷ʳ_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; ObsOf; Later; LaterOf; FlatOp; mergeᶠ; switchᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer; batch-simultaneous; merge)
open import denotation.Events using (Timeline; From; fixed)
open import simultaneous.InstEmit using (InstEmit; begin; value; valuesOf)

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

-- A renaming under one more binder.
ext : ∀ {X : Set} {Γ Δ : List Set} → (∀ {Y} → Y ∈ Γ → Y ∈ Δ) → ∀ {Y} → Y ∈ X ∷ Γ → Y ∈ X ∷ Δ
ext ρ (here p)  = here p
ext ρ (there i) = there (ρ i)

-- `ending a` emits `a` as the instant it is subscribed in ends.
module Elaborate {C : Set → Set₁} (ending : ∀ {A} → A → C A) where

  -- What the engine runs: the author's leaves.
  E : List Set → Set → Set₁
  E = Obs C

  IE : Set → Set
  IE = InstEmit

  ------------------------------------------------------------------------
  -- Plumbing, never around a child

  both : List Bool
  both = true ∷ false ∷ []

  concatˢ : ∀ {Γ X} → E Γ X → E Γ X → E Γ X
  concatˢ s t = flatMap (mergeᶠ (just 1)) (λ b → if b then s else t) (of both)

  each : ∀ {Γ X Y} → (X → List Y) → E Γ X → E Γ Y
  each f s = flatMap (mergeᶠ nothing) (λ x → of (f x)) s
  {-# INLINE each #-}

  -- A child shared by a body: the second lane of a concat whose first
  -- holds until the trigger ends, past the body's subscribe.  Within the
  -- connect's burst, never as its source, so a cut below stops it; queued
  -- past the concat's own outer, so the share ends as the child does, not
  -- once the child's subscribe returns.  The two lanes are `k true`, a
  -- `blockˢ`, and `k false`, the child, chosen by a definition of the
  -- mutual block of `elab` when the child is elaborated.
  shareˢ : ∀ {Γ X Y} → (Bool → E (⊤ ∷ Γ) X) → E (X ∷ ⊤ ∷ Γ) Y → E Γ Y
  shareˢ k b = connect empty (connect (flatMap (mergeᶠ (just 1)) k (of both)) b)
  {-# INLINE shareˢ #-}

  -- The trigger's lane: nothing, until the trigger ends.
  blockˢ : ∀ {Γ X} → E (⊤ ∷ Γ) X
  blockˢ = each (λ _ → []) (connected (here refl))

  ------------------------------------------------------------------------
  -- The leaves and the one-to-one formers

  -- A value of an async step needs no word ahead of it: a batch asks at
  -- every value.
  coldˢ : ∀ {Γ A} → C A → E Γ (IE A)
  coldˢ c = map value (cold c)
  {-# INLINE coldˢ #-}

  ofˢ : ∀ {Γ A} → List A → E Γ (IE A)
  ofˢ xs = of (L.map value xs)
  {-# INLINE ofˢ #-}

  mapIE : ∀ {A B} → (A → B) → IE A → IE B
  mapIE f begin     = begin
  mapIE f (value a) = value (f a)

  mapˢ : ∀ {Γ A B} → (A → B) → E Γ (IE A) → E Γ (IE B)
  mapˢ f s = map (mapIE f) s
  {-# INLINE mapˢ #-}

  scanIE : ∀ {A B} → (B → A → B) → B × IE B → IE A → B × IE B
  scanIE f (b , _) begin     = b , begin
  scanIE f (b , _) (value a) = f b a , value (f b a)

  scanˢ : ∀ {Γ A B} → (B → A → B) → B → E Γ (IE A) → E Γ (IE B)
  scanˢ f z s = map proj₂ (scan (scanIE f) (z , begin) s)
  {-# INLINE scanˢ #-}

  passes : ∀ {A} → (A → Bool) → IE A → Bool
  passes p begin     = true
  passes p (value a) = p a

  takeWhileˢ : ∀ {Γ A} → Bool → (A → Bool) → E Γ (IE A) → E Γ (IE A)
  takeWhileˢ i p s = takeWhile i (passes p) s
  {-# INLINE takeWhileˢ #-}

  ------------------------------------------------------------------------
  -- flatMap

  beginsOf : ∀ {A B} → IE A → List (IE B)
  beginsOf begin     = begin ∷ []
  beginsOf (value _) = []

  -- The outer `k`, shared: its begins and the real flatMap over its
  -- values, merged, the begins first.  The two lanes are `m true`, a
  -- `begins`, and `m false`, the flatMap, chosen as `shareˢ`'s are.
  flatMapˢ : ∀ {Δ A B} → (Bool → E (⊤ ∷ Δ) (IE A)) → (Bool → E (IE A ∷ ⊤ ∷ Δ) (IE B)) → E Δ (IE B)
  flatMapˢ k m = shareˢ k (flatMap (mergeᶠ nothing) m (of both))
  {-# INLINE flatMapˢ #-}

  begins : ∀ {Δ A B} → E (IE A ∷ Δ) (IE B)
  begins = each beginsOf (connected (here refl))

  values : ∀ {Δ A} → E (IE A ∷ Δ) A
  values = each valuesOf (connected (here refl))

  -- A reader of a shared run.
  joined : ∀ {Γ A} → IE A ∈ Γ → E Γ (IE A)
  joined i = merge (of (begin ∷ [])) (connected i)

  ------------------------------------------------------------------------
  -- A batch

  -- What its scan reads: an emit, an instant's end, or the run's.
  data Read (A : Set) : Set where
    emit : IE A → Read A
    over : Read A
    done : Read A

  -- The instant's end is asked for before the emit is passed on.
  heed : ∀ {Γ A} → Read A → E Γ (Read A)
  heed (emit e) = merge (cold (ending over)) (of (emit e ∷ []))
  heed r        = of (r ∷ [])

  going : ∀ {A} → Read A → Bool
  going done = false
  going _    = true

  -- The run, then its end.  The run is a connect's source, so its end is
  -- queued before it starts, and heard even where the burst it ends in
  -- loops for ever.  A batch shows no value while its run bursts, so
  -- nothing cuts the run there, and it may be the source itself.
  told : ∀ {Γ A} → E Γ (IE A) → E Γ (Read A)
  told s = connect s (concatˢ (map emit (connected (here refl))) (of (done ∷ [])))
  {-# INLINE told #-}

  -- Each emit forgets what the last asked.  The run's end ends the
  -- reading: its last instant may never end, where a source it left loops
  -- for ever.
  reads : ∀ {Γ A} → E Γ (IE A) → E Γ (Read A)
  reads s = takeWhile true going (flatMap switchᶠ heed (told s))
  {-# INLINE reads #-}

  release : ∀ {A} → List A → List (IE (List A))
  release []       = []
  release (v ∷ vs) = value (v ∷ vs) ∷ []

  -- The values held, and what the last step released.
  Batching : Set → Set
  Batching A = List A × List (IE (List A))

  bstep : ∀ {A} → Batching A → Read A → Batching A
  bstep (vs , _) (emit (value a)) = vs ∷ʳ a , begin ∷ []
  bstep (vs , _) (emit begin)     = vs , begin ∷ []
  bstep (vs , _) over             = [] , release vs
  bstep (vs , _) done             = [] , release vs

  batchˢ : ∀ {Γ A} → E Γ (IE A) → E Γ (IE (List A))
  batchˢ s = each proj₂ (scan bstep ([] , []) (reads s))
  {-# INLINE batchˢ #-}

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
