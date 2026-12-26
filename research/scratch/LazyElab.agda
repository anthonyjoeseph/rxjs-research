{-# OPTIONS --safe --guardedness #-}

-- RESEARCH SCRATCH (question 1): AN ELABORATION WITH NO ROUTE COUNTING.
-- Not wired to Main, not run against rxjs, and it does NOT meet today's
-- `simultaneous.Statement.Spec`: its batcher releases a batch when the
-- next instant begins, or when the run completes, never inside the
-- batch's own instant.
--
-- What it keeps of `simultaneous.SObs`: an async step mints its instant's
-- name and sends `begin` first; a reader that joins a connect late sends
-- the begin it missed; a flatMap's outer marks go around the real
-- flatMap; a child is shared as a lane, never as a connect's source.
--
-- What it drops: `over`, `stop`, every count of routes, the lane's
-- frame and its marks, the flatMap's scan and its trackers, the top's
-- subscribe mark.  A begin is idempotent here, so nothing is counted.
open import Relation.Binary.Definitions using (DecidableEquality)

module scratch.LazyElab where

open import Data.Bool using (Bool; true; false; _∨_)
open import Data.List using (List; []; _∷_; _∷ʳ_; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (does)

open import Tree using (Obs; Later; FlatOp; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer; merge)
open import simultaneous.InstEmit using (InstEmit; instEmit; value; mark; Mark; begin; completed; valuesOf)
open import simultaneous.SObs using (Tag; val; cdone; tick; ext)

module Lazy {C : Set → Set₁} {N : Set} (_≟_ : DecidableEquality N) (name : N) (mint : C N) where

  E : List Set → Set → Set₁
  E = Obs C

  IE : Set → Set
  IE = InstEmit N

  ------------------------------------------------------------------------
  -- Plumbing, never around a child

  concatˢ : ∀ {Γ X} → E Γ X → E Γ X → E Γ X
  concatˢ s t = flatMap (mergeᶠ (just 1)) (λ { true → s ; false → t }) (of (true ∷ false ∷ []))

  each : ∀ {Γ X Y} → (X → List Y) → E Γ X → E Γ Y
  each f s = flatMap (mergeᶠ nothing) (λ x → of (f x)) s

  blockˢ : ∀ {Γ X} → E (⊤ ∷ Γ) X
  blockˢ = each (λ _ → []) (connected (here refl))

  shareˢ : ∀ {Γ X Y} → (Bool → E (⊤ ∷ Γ) X) → E (X ∷ ⊤ ∷ Γ) Y → E Γ Y
  shareˢ k b = connect empty (connect (flatMap (mergeᶠ (just 1)) k (of (true ∷ false ∷ []))) b)
  {-# INLINE shareˢ #-}

  marksOf : ∀ {A B} → IE A → List (IE B)
  marksOf (instEmit (value _) _) = []
  marksOf (instEmit (mark m) n)  = instEmit (mark m) n ∷ []

  ------------------------------------------------------------------------
  -- Connect: a late reader sends the one begin it missed

  -- An emit of a connect source, or its end, beside the instant the
  -- source last began.
  AIE : Set → Set
  AIE X = N × Maybe (IE X)

  track : ∀ {A} → N → IE A → N
  track m (instEmit (mark begin) n) = n
  track m _                         = m

  annStep : ∀ {A} → N × AIE A → Maybe (IE A) → N × AIE A
  annStep (m , _) (just e) = track m e , (m , just e)
  annStep (m , _) nothing  = m , (m , nothing)

  annotate : ∀ {Γ A} → E Γ (IE A) → E Γ (AIE A)
  annotate s = map proj₂ (scan annStep (name , (name , nothing))
    (connect (map just s) (concatˢ (connected (here refl)) (of (nothing ∷ [])))))
  {-# INLINE annotate #-}

  joinStep : ∀ {A} → Bool × List (IE A) → AIE A → Bool × List (IE A)
  joinStep (true  , _) (m , just (instEmit (mark begin) n)) = false , instEmit (mark begin) n ∷ []
  joinStep (true  , _) (m , just e)                         = false , instEmit (mark begin) m ∷ e ∷ []
  joinStep (true  , _) (m , nothing)                        = false , instEmit (mark begin) m ∷ []
  joinStep (false , _) (m , just e)                         = false , e ∷ []
  joinStep (false , _) (m , nothing)                        = false , []

  reader : ∀ {Γ A} → E Γ (AIE A) → E Γ (IE A)
  reader s = each proj₂ (scan joinStep (true , []) s)

  ------------------------------------------------------------------------
  -- The leaves and the one-to-one formers

  phase : ∀ {A} → Bool × Tag A → Tag A → Bool × Tag A
  phase (late , _) tick = true , tick
  phase (late , _) t    = late , t

  -- An async step mints its instant's name and sends `begin` first.
  render : ∀ {Γ A} → Bool × Tag A → E Γ (IE A)
  render (false , val a) = of (instEmit (value a) name ∷ [])
  render (true  , val a) = flatMap (mergeᶠ nothing) (λ n → of (instEmit (mark begin) n ∷ instEmit (value a) n ∷ [])) (cold mint)
  render (true  , cdone) = map (λ n → instEmit (mark begin) n) (cold mint)
  render _               = empty

  coldˢ : ∀ {Γ A} → C A → E Γ (IE A)
  coldˢ c = flatMap (mergeᶠ nothing) render
    (scan phase (false , tick) (merge (concatˢ (map val (cold c)) (of (cdone ∷ []))) (of (tick ∷ []))))

  mapIE : ∀ {A B} → (A → B) → IE A → IE B
  mapIE f (instEmit (value a) n) = instEmit (value (f a)) n
  mapIE f (instEmit (mark m) n)  = instEmit (mark m) n

  scanIE : ∀ {A B} → (B → A → B) → B × IE B → IE A → B × IE B
  scanIE f (b , _) (instEmit (value a) n) = f b a , instEmit (value (f b a)) n
  scanIE f (b , _) (instEmit (mark m) n)  = b , instEmit (mark m) n

  passes : ∀ {A} → (A → Bool) → IE A → Bool
  passes p (instEmit (value a) _) = p a
  passes p (instEmit (mark _) _)  = true

  ------------------------------------------------------------------------
  -- The elaboration.  A flatMap is the real flatMap over its lanes,
  -- beside the outer's marks, which it would otherwise swallow.

  mutual
    elab : ∀ {Γ Δ A} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Obs C Γ A → E Δ (IE A)
    elab ρ (cold c)          = coldˢ c
    elab ρ empty             = empty
    elab ρ (of xs)           = of (L.map (λ x → instEmit (value x) name) xs)
    elab ρ (map f s)         = map (mapIE f) (elab ρ s)
    elab ρ (scan f z s)      = map proj₂ (scan (scanIE f) (z , instEmit (mark begin) name) (elab ρ s))
    elab ρ (takeWhile i p s) = takeWhile i (passes p) (elab ρ s)
    elab ρ (flatMap op f s)  =
      shareˢ (λ c → srcLane ρ s c) (flatMap (mergeᶠ nothing) (λ b → parts ρ op f b) (of (true ∷ false ∷ [])))
    elab ρ (connect s b)     = connect (annotate (elab ρ s)) (elab (ext ρ) b)
    elab ρ (connected i)     = reader (connected (ρ (∈-map⁺ AIE i)))
    elab ρ (defer l)         = defer (elabˡ ρ l)

    srcLane : ∀ {Γ Δ A} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Obs C Γ A → Bool → E (⊤ ∷ Δ) (IE A)
    srcLane ρ s true  = blockˢ
    srcLane ρ s false = elab (λ i → there (ρ i)) s

    -- The outer's marks, then the real flatMap over the outer's values.
    parts : ∀ {Γ Δ A B} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → FlatOp → (A → Obs C Γ B) → Bool → E (IE A ∷ ⊤ ∷ Δ) (IE B)
    parts ρ op f true  = each marksOf (connected (here refl))
    parts ρ op f false = flatMap op (λ a → elab (λ i → there (there (ρ i))) (f a)) (each valuesOf (connected (here refl)))

    elabˡ : ∀ {Γ Δ A} → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Later C Γ A → Later C Δ (IE A)
    elabˡ ρ l .Later.force = elab ρ (Later.force l)

  ------------------------------------------------------------------------
  -- The top and the batcher

  restamp : ∀ {A} → N × IE A → IE A → N × IE A
  restamp (n , _) (instEmit (mark begin) m) = m , instEmit (mark begin) m
  restamp (n , _) (instEmit ev _)           = n , instEmit ev n

  completing : ∀ {Δ A} → E Δ (IE A) → E Δ (IE A)
  completing s = connect s (concatˢ (connected (here refl)) (of (instEmit (mark completed) name ∷ [])))

  elaborate : ∀ {Γ A} → Obs C Γ A → E (L.map AIE Γ) (IE A)
  elaborate o = map proj₂ (scan restamp (name , instEmit (mark begin) name) (completing (elab (λ i → i) o)))

  -- The open instant and its values.
  Held : Set → Set
  Held A = N × List A

  release : ∀ {A} → Held A → List (IE (List A))
  release (n , [])     = []
  release (n , v ∷ vs) = instEmit (value (v ∷ vs)) n ∷ []

  onBegin : ∀ {A} → N → Held A → Held A × List (IE (List A))
  onBegin n (m , vs) with does (n ≟ m)
  ... | true  = (m , vs) , []
  ... | false = (n , []) , release (m , vs)

  -- A batch leaves when another instant begins, or the run completes.
  bstep : ∀ {A} → Held A × List (IE (List A)) → IE A → Held A × List (IE (List A))
  bstep ((n , vs) , _) (instEmit (value a) _)        = (n , vs ∷ʳ a) , []
  bstep (h , _)        (instEmit (mark begin) n)     = onBegin n h
  bstep ((n , vs) , _) (instEmit (mark completed) _) = (n , []) , release (n , vs)
  bstep (h , _)        (instEmit (mark _) _)         = h , []

  batchLazy : ∀ {Γ A} → E Γ (IE A) → E Γ (IE (List A))
  batchLazy s = each proj₂ (scan bstep ((name , []) , []) s)
