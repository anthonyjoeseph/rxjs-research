{-# OPTIONS --safe --guardedness #-}

-- THE PROGRAM TREE.  Shared by both semantics: `operation.AbstractObservable`
-- compiles it, `denotation.EmissionSet` gives it a meaning.  Neither half of this
-- module knows how a program runs.
module Tree where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; nothing)
open import Data.Nat using (ℕ)

------------------------------------------------------------------------
-- Programs

-- How `flatMap` handles a lane arriving while others are live: merge
-- (with an optional concurrency bound; `just 1` is concat), switch to it,
-- or ignore it.
data FlatOp : Set where
  mergeᶠ            : Maybe ℕ → FlatOp
  switchᶠ exhaustᶠ  : FlatOp

-- `C` is the cold leaf.  `Γ` lists the connects in scope.  `connect`
-- is rxjs's `connect(selector)`: subscribing it makes a fresh subject,
-- subscribes the body with that subject as its handle, then subscribes
-- the source into the subject, once.  The handle is BOUND by the body and
-- referred to by position (`connected`), so it is the one operator with
-- identity and still needs no names: the binder is the identity, and a
-- `connect` inside a lane is a fresh one per subscription, as in rxjs.
-- Every hot observable is a `connect`; a ref-counted `share` is not a
-- primitive.
--
-- Recursion is Agda's own, guarded by `defer`, which is SYNCHRONOUS as in
-- rxjs.  So a synchronous infinite loop is a legal program; the runtimes
-- report it as a burst that never closes, rather than refusing it.
--
-- THE PRIMITIVES, and nothing derivable: merge and filter are `flatMap`
-- (see Derived, below).
--
-- `flatMap` is rxjs's `mergeMap` (with its concurrency bound),
-- `switchMap` or `exhaustMap`.  It is the primitive rather than
-- `mergeAll` and kin, because `Obs` lives in `Set₁` and an element type
-- is a `Set`: the size of the universe, not taste, puts the `map` inside.
--
-- `takeWhile`'s flag is rxjs's `inclusive`: whether the first failing
-- value leaves before the completion.
--
-- `batch-simultaneous` gathers the values of one instant into one list.  It
-- is srxjs's own: rxjs has no such operator, so what rxjs runs (`Obs`) holds
-- none, and an author's program (`sobs.implementation.SObs`) is elaborated into a
-- tree without it.  `B` is where it may stand: a node carries a proof of it.
mutual
  data ObsOf (B : Set) (C : Set → Set₁) : List Set → Set → Set₁ where
    cold      : ∀ {Γ A} → C A → ObsOf B C Γ A
    empty     : ∀ {Γ A} → ObsOf B C Γ A
    of        : ∀ {Γ A} → List A → ObsOf B C Γ A
    map       : ∀ {Γ A X} → (A → X) → ObsOf B C Γ A → ObsOf B C Γ X
    scan      : ∀ {Γ A X} → (X → A → X) → X → ObsOf B C Γ A → ObsOf B C Γ X
    takeWhile : ∀ {Γ A} → Bool → (A → Bool) → ObsOf B C Γ A → ObsOf B C Γ A
    flatMap   : ∀ {Γ A X} → FlatOp → (A → ObsOf B C Γ X) → ObsOf B C Γ A → ObsOf B C Γ X
    connect   : ∀ {Γ A X} → ObsOf B C Γ A → ObsOf B C (A ∷ Γ) X → ObsOf B C Γ X
    connected : ∀ {Γ A} → A ∈ Γ → ObsOf B C Γ A
    defer     : ∀ {Γ A} → LaterOf B C Γ A → ObsOf B C Γ A
    batch-simultaneous : ∀ {Γ A} {allowed : B} → ObsOf B C Γ A → ObsOf B C Γ (List A)

  record LaterOf (B : Set) (C : Set → Set₁) (Γ : List Set) (A : Set) : Set₁ where
    coinductive
    field force : ObsOf B C Γ A

-- What rxjs runs.
Obs : (Set → Set₁) → List Set → Set → Set₁
Obs = ObsOf ⊥

Later : (Set → Set₁) → List Set → Set → Set₁
Later = LaterOf ⊥

-- Move a program to a larger scope (a `connect` bound around it).
-- Corecursive through `defer`: the renamed body is produced only when
-- forced.
mutual
  rename : ∀ {B C Γ Δ A} → (∀ {X} → X ∈ Γ → X ∈ Δ) → ObsOf B C Γ A → ObsOf B C Δ A
  rename r (cold c)         = cold c
  rename r empty            = empty
  rename r (of xs)          = of xs
  rename r (map f s)        = map f (rename r s)
  rename r (scan f z s)     = scan f z (rename r s)
  rename r (takeWhile i p s) = takeWhile i p (rename r s)
  rename r (flatMap op f s) = flatMap op (λ a → rename r (f a)) (rename r s)
  rename r (connect s b)    = connect (rename r s) (rename (ext r) b)
    where
      ext : ∀ {B Γ Δ} → (∀ {X} → X ∈ Γ → X ∈ Δ) → ∀ {X} → X ∈ B ∷ Γ → X ∈ B ∷ Δ
      ext r (here p)  = here p
      ext r (there i) = there (r i)
  rename r (connected i)   = connected (r i)
  rename r (defer l)        = defer (renameLater r l)
  rename r (batch-simultaneous {allowed = b} s) = batch-simultaneous {allowed = b} (rename r s)

  renameLater : ∀ {B C Γ Δ A} → (∀ {X} → X ∈ Γ → X ∈ Δ) → LaterOf B C Γ A → LaterOf B C Δ A
  renameLater r l .LaterOf.force = rename r (LaterOf.force l)

------------------------------------------------------------------------
-- Derived

merge : ∀ {B C Γ A} → ObsOf B C Γ A → ObsOf B C Γ A → ObsOf B C Γ A
merge s t = flatMap (mergeᶠ nothing) (λ b → if b then s else t) (of (true ∷ false ∷ []))

-- The motivating example: no μ, no binder, no restriction on where the
-- self-reference sits beyond `defer`.  Emits 1 forever, synchronously.
-- `merge (of [ 1 ]) (defer ones)` unfolded: Agda sees a guard only
-- under constructors, never through `merge` or `if`.
ones : ∀ {B C Γ} → ObsOf B C Γ ℕ
ones = flatMap (mergeᶠ nothing) (λ { true → of (1 ∷ []) ; false → defer (λ where .LaterOf.force → ones) }) (of (true ∷ false ∷ []))
