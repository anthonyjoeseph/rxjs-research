{-# OPTIONS --safe --guardedness #-}

-- THE COMPOSITE OPERATORS: rxjs's operators built from the primitives of
-- `Tree` alone, generic in the cold leaf, so every runtime runs the same
-- one.  `Main` imports what is true of them.  A law that is of every run
-- says so of what is shown so far; one that asks `Ends` speaks of a run
-- that completed.  None says a program completes unless in as many words
-- (`Finishes`, `Ends`): a notifier that never yields hangs `buffer` in
-- rxjs too, and a program can complete and then hang inside the call that
-- subscribed it, so what follows it is never reached: those laws ask that
-- it be `Live`.
--
-- A SOURCE'S COMPLETION IS READ AS A VALUE (`notices`) wherever rxjs acts
-- on it: `bufferCount` flushes, `debounceTime` shows what it holds,
-- `throttleTime` stops waiting on its timer.
--
-- A STREAM OF STREAMS IS NOT AN `Obs`: an element type is a `Set` and a
-- program is one universe up.  So `window` takes what each window is put
-- through, as `flatMap` takes its lanes.
module composite.implementation.Operators where

open import Data.Bool using (Bool; true; false; if_then_else_; not)
open import Data.List using (List; []; _∷_; _∷ʳ_; length; replicate)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (id)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (does)

open import Tree using (Obs; Later; LaterOf; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer; merge)

------------------------------------------------------------------------
-- What the operators keep and tell

-- `take(n)` completes at its n-th value.
counting : ∀ {A : Set} → ℕ × List A → A → ℕ × List A
counting (i , _) a = suc i , a ∷ []

-- A value beside the last one.
changed : ∀ {A : Set} → DecidableEquality A → Maybe A → A → Maybe A × List A
changed _≟_ nothing  a = just a , a ∷ []
changed _≟_ (just b) a = just a , (if does (b ≟ a) then [] else a ∷ [])

paired : ∀ {A : Set} → Maybe A → A → Maybe A × List (A × A)
paired nothing  a = just a , []
paired (just b) a = just a , (b , a) ∷ []

-- A buffer leaves at `suc n`, or with the completion if it holds any.
filled : ∀ {A : Set} → ℕ → List A → Maybe A → List A × List (List A)
filled n b       (just a) = if length (b ∷ʳ a) ≡ᵇ suc n then ([] , (b ∷ʳ a) ∷ []) else (b ∷ʳ a , [])
filled n []      nothing  = [] , []
filled n (x ∷ b) nothing  = [] , (x ∷ b) ∷ []

-- A value, a word from the notifier, or the source's completion.
data Token (A : Set) : Set where
  item : A → Token A
  cut  : Token A
  stop : Token A

going : ∀ {A} → Token A → Bool
going stop = false
going _    = true

held : ∀ {A} → List A → Token A → List A × List (List A)
held b (item a) = b ∷ʳ a , []
held b _        = [] , b ∷ []

-- A window shuts before the next opens, as in rxjs.
data Pane (A : Set) : Set where
  item      : A → Pane A
  shut open′ : Pane A

panes : ∀ {A} → Token A → List (Pane A)
panes (item a) = item a ∷ []
panes cut      = shut ∷ open′ ∷ []
panes stop     = shut ∷ []

opens : ∀ {A} → Pane A → Bool
opens open′ = true
opens _     = false

unshut : ∀ {A} → Pane A → Bool
unshut shut = false
unshut _    = true

inPane : ∀ {A} → Pane A → List A
inPane (item a) = a ∷ []
inPane _        = []

latest : ∀ {A B : Set} → Maybe A × Maybe B → A ⊎ B → (Maybe A × Maybe B) × List (A × B)
latest (_ , y) (inj₁ a) = (just a , y) , pair y
  where
    pair : Maybe _ → List _
    pair (just b) = (a , b) ∷ []
    pair nothing  = []
latest (x , _) (inj₂ b) = (x , just b) , pair x
  where
    pair : Maybe _ → List _
    pair (just a) = (a , b) ∷ []
    pair nothing  = []

isNothing : ∀ {A : Set} → Maybe A → Bool
isNothing nothing  = true
isNothing (just _) = false

present : ∀ {A : Set} → Maybe A → List A
present (just a) = a ∷ []
present nothing  = []

kept : ∀ {A : Set} → List A → Maybe (A ⊎ A) → List A × List (A ⊎ List A)
kept ys (just (inj₁ a)) = ys , inj₁ a ∷ []
kept ys (just (inj₂ b)) = ys ∷ʳ b , []
kept ys nothing         = [] , inj₂ ys ∷ []

-- A value waiting shows as the source completes, not at its next value.
settle : ∀ {A : Set} → A → Maybe A → List A
settle a nothing  = a ∷ []
settle a (just _) = []

-- A lane's start, a value it shows, or its completion, each with the
-- value it is for.
data Report (A B : Set) : Set where
  opened closed : A → Report A B
  said          : A → B → Report A B

------------------------------------------------------------------------
-- The operators

module _ {C : Set → Set₁} where

  ------------------------------------------------------------------------
  -- The four flattenings, by their rxjs names

  mergeMap concatMap switchMap exhaustMap : ∀ {Γ A B} → (A → Obs C Γ B) → Obs C Γ A → Obs C Γ B
  mergeMap   = flatMap (mergeᶠ nothing)
  concatMap  = flatMap (mergeᶠ (just 1))
  switchMap  = flatMap switchᶠ
  exhaustMap = flatMap exhaustᶠ

  ------------------------------------------------------------------------
  -- One value at a time

  -- Each value replaced by a list, at once.
  spread : ∀ {Γ A B} → (A → List B) → Obs C Γ A → Obs C Γ B
  spread f = mergeMap (λ a → of (f a))

  filter : ∀ {Γ A} → (A → Bool) → Obs C Γ A → Obs C Γ A
  filter p = spread (λ a → if p a then a ∷ [] else [])

  -- A state, and what each step shows.
  machine : ∀ {Γ S A B} → (S → A → S × List B) → S → Obs C Γ A → Obs C Γ B
  machine f z s = spread proj₂ (scan (λ st a → f (proj₁ st) a) (z , []) s)

  take : ∀ {Γ A} → ℕ → Obs C Γ A → Obs C Γ A
  take zero    s = empty
  take (suc n) s = spread proj₂ (takeWhile true (λ st → proj₁ st <ᵇ suc n) (scan counting (0 , []) s))

  distinctUntilChanged : ∀ {Γ A} → DecidableEquality A → Obs C Γ A → Obs C Γ A
  distinctUntilChanged _≟_ = machine (changed _≟_) nothing

  pairwise : ∀ {Γ A} → Obs C Γ A → Obs C Γ (A × A)
  pairwise = machine paired nothing

  ------------------------------------------------------------------------
  -- One after another

  concatᵒ : ∀ {Γ A} → Obs C Γ A → Obs C Γ A → Obs C Γ A
  concatᵒ s t = concatMap (λ b → if b then s else t) (of (true ∷ false ∷ []))

  -- The source subscribed n times, each once the last completes.
  repeat : ∀ {Γ A} → ℕ → Obs C Γ A → Obs C Γ A
  repeat n s = concatMap (λ _ → s) (of (replicate n tt))

  -- The values, then the completion as one more.
  notices : ∀ {Γ A} → Obs C Γ A → Obs C Γ (Maybe A)
  notices s = concatᵒ (map just s) (of (nothing ∷ []))

  ------------------------------------------------------------------------
  -- Buffers and windows

  -- Buffers of `suc n`, the rest as the source completes.
  bufferCount : ∀ {Γ A} → ℕ → Obs C Γ A → Obs C Γ (List A)
  bufferCount n s = machine (filled n) [] (notices s)

  -- The source and its notifier, over once the source is.
  tokens : ∀ {Γ A X} → Obs C Γ X → Obs C Γ A → Obs C Γ (Token A)
  tokens c s = takeWhile true going (merge (concatᵒ (map item s) (of (stop ∷ []))) (map (λ _ → cut) c))

  -- `buffer(c)`: what is held leaves at each word from `c`, and as the
  -- source completes.
  buffer : ∀ {Γ A X} → Obs C Γ X → Obs C Γ A → Obs C Γ (List A)
  buffer c s = machine held [] (tokens c s)

  -- `window(c)`, each window put through `F` and flattened by `op`.
  window : ∀ {Γ A B X} → FlatOp → (∀ {Δ} → Obs C Δ A → Obs C Δ B) → Obs C Γ X → Obs C Γ A → Obs C Γ B
  window op F c s = connect (concatᵒ (of (open′ ∷ [])) (spread panes (tokens c s)))
    (flatMap op (λ _ → F (spread inPane (takeWhile false unshut (connected (here refl))))) (filter opens (connected (here refl))))

  -- `partition(p)` of one shared source, the halves merged again.
  halves : ∀ {Γ A} → (A → Bool) → Obs C Γ A → Obs C Γ A
  halves p s = connect s (merge (filter p (connected (here refl))) (filter (λ a → not (p a)) (connected (here refl))))

  ------------------------------------------------------------------------
  -- combineLatest

  combineLatest : ∀ {Γ A B} → Obs C Γ A → Obs C Γ B → Obs C Γ (A × B)
  combineLatest s t = machine latest (nothing , nothing) (merge (map inj₁ s) (map inj₂ t))

  -- `combineLatest(a, a.pipe(map(f)))` over one shared `a`.
  diamond : ∀ {Γ A B} → (A → B) → Obs C Γ A → Obs C Γ (A × B)
  diamond f s = connect s (combineLatest (connected (here refl)) (map f (connected (here refl))))

  ------------------------------------------------------------------------
  -- Time: `t` is the timer, a cold that emits once and completes

  delay : ∀ {Γ A} → C ⊤ → Obs C Γ A → Obs C Γ A
  delay t = mergeMap (λ a → map (λ _ → a) (cold t))

  first-of : ∀ {Γ A} → C ⊤ → A → Obs C (Maybe A ∷ Γ) (List A)
  first-of t a = merge (map (settle a) (connected (here refl))) (map (λ _ → a ∷ []) (cold t))

  settling : ∀ {Γ A} → C ⊤ → Maybe A → Obs C (Maybe A ∷ Γ) A
  settling t nothing  = empty
  settling t (just a) = spread id (take 1 (first-of t a))

  -- Each value waits for its timer or the source's completion, whichever
  -- is first, unless the next value comes before both.
  debounceTime : ∀ {Γ A} → C ⊤ → Obs C Γ A → Obs C Γ A
  debounceTime t s = connect (notices s) (mergeMap (settling t) (connected (here refl)))

  -- A value leaves at once and starts the timer; those met while it runs
  -- are dropped.  The source's completion waits for no timer.
  shut-for : ∀ {Γ A} → C ⊤ → Obs C Γ (Maybe A)
  shut-for t = spread (λ _ → []) (take 1 (cold t))

  hold : ∀ {Γ A} → C ⊤ → A → Obs C Γ (Maybe A)
  hold t a = concatᵒ (of (just a ∷ [])) (shut-for t)

  let-through : ∀ {Γ A} → C ⊤ → Obs C (Maybe A ∷ Γ) (Maybe A)
  let-through t = exhaustMap (hold t) (spread present (connected (here refl)))

  told : ∀ {Γ A} → C ⊤ → Obs C (Maybe A ∷ Γ) (Maybe A)
  told t = merge (let-through t) (filter isNothing (connected (here refl)))

  until-over : ∀ {Γ A} → C ⊤ → Obs C (Maybe A ∷ Γ) (Maybe A)
  until-over t = takeWhile false (λ m → not (isNothing m)) (told t)

  throttled : ∀ {Γ A} → C ⊤ → Obs C (Maybe A ∷ Γ) A
  throttled t = spread present (until-over t)

  throttleTime : ∀ {Γ A} → C ⊤ → Obs C Γ A → Obs C Γ A
  throttleTime t s = connect (notices s) (throttled t)

  ------------------------------------------------------------------------
  -- Recursion

  -- `expand(f)`: each value shown, then run through `f`, its results too.
  mutual
    expand : ∀ {Γ A} → (A → Obs C Γ A) → Obs C Γ A → Obs C Γ A
    expand f s = flatMap (mergeᶠ nothing) (expandEach f) s

    expandEach : ∀ {Γ A} → (A → Obs C Γ A) → A → Obs C Γ A
    expandEach f a = flatMap (mergeᶠ nothing) (expandLane f a) (of (true ∷ false ∷ []))

    expandLane : ∀ {Γ A} → (A → Obs C Γ A) → A → Bool → Obs C Γ A
    expandLane f a true  = of (a ∷ [])
    expandLane f a false = defer (expandˡ f a)

    expandˡ : ∀ {Γ A} → (A → Obs C Γ A) → A → Later C Γ A
    expandˡ f a .LaterOf.force = expand f (f a)

  -- One level of the tree of results: each value shown, its results kept.
  level : ∀ {Γ A} → (A → Obs C Γ A) → List A → Obs C Γ (A ⊎ A)
  level f xs = concatMap (λ a → merge (of (inj₁ a ∷ [])) (map inj₂ (f a))) (of xs)

  -- `of(xs).pipe(expand(f, 1))` for one value: one at a time, results
  -- queued behind every value already waiting.
  mutual
    expandOne : ∀ {Γ A} → (A → Obs C Γ A) → List A → Obs C Γ A
    expandOne f xs = flatMap (mergeᶠ nothing) (expandNext f) (machine kept [] (notices (level f xs)))

    expandNext : ∀ {Γ A} → (A → Obs C Γ A) → A ⊎ List A → Obs C Γ A
    expandNext f (inj₁ a)        = of (a ∷ [])
    expandNext f (inj₂ [])       = empty
    expandNext f (inj₂ (y ∷ ys)) = defer (expandOneˡ f (y ∷ ys))

    expandOneˡ : ∀ {Γ A} → (A → Obs C Γ A) → List A → Later C Γ A
    expandOneˡ f ys .LaterOf.force = expandOne f ys

  ------------------------------------------------------------------------
  -- Lanes that announce themselves

  announced : ∀ {Γ A B} → (A → Obs C Γ B) → A → Obs C Γ (Report A B)
  announced f a = concatᵒ (of (opened a ∷ [])) (concatᵒ (map (said a) (f a)) (of (closed a ∷ [])))
