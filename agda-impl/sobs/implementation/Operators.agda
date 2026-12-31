{-# OPTIONS --safe --guardedness #-}

-- THE SOBS OPERATORS, EACH WRITTEN IN RXJS: one program over InstEmits per
-- primitive, taking its children already elaborated, as
-- `primitive-operators` builds them.  Generic in the leaves, so every
-- runtime runs the same operators.  `sobs.implementation.SObs` folds them over
-- an author's program.
module sobs.implementation.Operators where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _∷ʳ_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; mergeᶠ; switchᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected;
  merge)
open import denotation.Position using (Pos; frame; ix; _∙_)
open import sobs.implementation.InstEmit using (IE; begin; value; valuesOf)

-- A renaming under one more binder.
ext : ∀ {X : Set} {Γ Δ : List Set} → (∀ {Y} → Y ∈ Γ → Y ∈ Δ) → ∀ {Y} → Y ∈ X ∷ Γ → Y ∈ X ∷ Δ
ext ρ (here p)  = here p
ext ρ (there i) = there (ρ i)

-- Where a batch (`batchˢ`, below) subscribes what it batches: its
-- connect's source.
core : Pos
core = frame ∙ (ix 1 ∷ [])

-- `ending a` emits `a` as the instant it is subscribed in ends.
module Operators {C : Set → Set₁} (ending : ∀ {A} → A → C A) where

  -- What the engine runs: the author's leaves.
  E : List Set → Set → Set₁
  E = Obs C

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
