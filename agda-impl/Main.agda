{-# OPTIONS --guardedness #-}

-- MAIN IS THE TOP-LINE PROOF (Anthony).  Whatever it imports sticks
-- around; it names individual definitions, never a bare `open import`;
-- it is never touched without Anthony's explicit approval.  It is the
-- root `make wiring` traces from, and Agda checks exactly what it
-- reaches, so it is the build's coverage as well as its claim set.
module Main where

-- THE THEOREM: what the pure semantics shows is exactly what a reader of
-- the program's emission set meets, row by row in position order; and
-- whatever inputs it stops, it stops in an order the program allows;
-- and between instants it runs exactly the inputs the program says.
open import adequacy.Adequacy using (adequacy)

-- THE SAME OF THE LIVE DRIVER: the driver Haskell runs, in a world whose
-- cells are memory and whose colds play scripts, shows exactly that too.
-- Its one premise about memory can be met.
open import adequacy.Live using (live-adequacy)
open import adequacy.Memory using (memory)

-- THE MEANING IS COMPOSITIONAL: each operator's emission set is its
-- operator's rows over its children's emission sets.
-- MAP FUSES: `map (f ∘ g)` and `map f ∘ map g` mean the same, and so,
-- through adequacy, run the same.
open import denotation.Laws using (compositional; map-fusion)

-- THE SIMULTANEOUS SPEC: every program an author writes, batches at any
-- depth, runs what it means; a batch is the grouping by instant of what
-- it batches; and where nothing inside batches, that is plain rxjs's own
-- run.
open import sobs.proof.Statement using (spec)

-- THE INSTANT IS THE TIMESTAMP: the subscribe frame is one instant, and
-- each async emission is its own.  An effect runs in its cause's
-- instant, an async emission's instant is shared only beneath it, two
-- async emissions are never one instant, instants order the subscribe
-- frame first then by tick then by creator then by step, a cascade fires
-- after its creator, and an instant is an interval of positions.
open import denotation.Simultaneity using (effect-instant; cascade-own; frame-own; cascade-inj;
  frame-first; later-tick; same-tick; same-timer; after-creator; between)

-- THE ORDER IS THE CALL TREE'S PRE-ORDER: a position flattened to one
-- label list, its instant leading, orders and nests as that list does.
open import denotation.Flat using (flat-order; flat-inside; flat-onto)

-- THE ENGINE SCHEDULES IN THAT ORDER: a key, `after` read as one label
-- past every other, orders as its flat list does.
open import operation.Key using (flat-key)

-- THE LIBRARY: what a user writes programs with, beyond the primitives
-- the theorem's statement already reaches.
open import Tree using (merge; flatMap; ones)

-- THE COMPOSITE OPERATORS: rxjs's operators built from the primitives,
-- and what is true of them for every program: nothing lost or reordered,
-- every output obeying its rule, programs that are the same program,
-- glitch-freedom, how many lanes run, timing, recursion, and that an
-- operator never inspecting its values commutes with `map`.
open import composite.proof.oneSource.Through using
  ( scan-linked; distinct-neighbours; pairwise-chains; filter-holds; take-bounds
  ; mergeMap-of; filter-filter; takeWhile-takeWhile; pipeline-of
  ; map-instants; scan-instants; filter-instants; end-stops )
open import library.Alone using (alike)
open import composite.proof.flatMap.Flatten using (concatMap-sync; flatMap-of-left; flatMap-of-right)
open import composite.proof.flatMap.Nested using (mergeMap-assoc)
open import composite.proof.merge.Pair using (merge-comm)
open import composite.proof.buffer.Buffers using (buffer-joins; bufferCount-finishes; bufferCount-joins; bufferCount-sizes)
open import composite.proof.flatMap.Turns using (concatMap-assoc)
open import composite.proof.delay.Delay using (delay-finishes; delay-shifts)
open import composite.proof.expand.Recursion using (expand-depth; expand-finishes; expandOne-breadth)
open import composite.proof.repeat.Repeat using (repeat-concats)
open import composite.proof.partition.Halves using (partition-merges)
open import composite.proof.throttle.Throttle using (throttle-selects; throttle-spaced)
open import composite.proof.debounce.Debounce using (debounce-silence)
open import composite.proof.batchSimultaneous.Once using (batched-once)
open import composite.proof.window.Panes using (window-merges)
open import composite.proof.combineLatest.Diamond using (diamond-settles)
open import composite.proof.flatMap.Counted using (merge-bounded; exhaust-bounded; switch-latest; lanes-in-order)

-- THE TESTS: the property the theorem asserts, sampled — and the oracle
-- that renders one program's run on each runtime.
open import quickcheck.Quickcheck using (quickcheck)
open import quickcheck.Oracle using (oracle)

-- THE EMISSION SET'S LISTING: an uncut listing lists the emission set's
-- rows exactly, so the oracle comparing it with rxjs is testing the
-- emission set itself.
open import quickcheck.Tabled.Exact using (tabled-exact)

-- THE CLAIMS' STATEMENTS, PINNED: each claim restated at its own type, so
-- a hypothesis climbing into a claim's signature is a type error here.
module Pinned where
  open import Data.Bool using (true)
  open import Data.List using ([])
  open import Data.List.Relation.Unary.All using ([])
  open import Data.Maybe using (just)
  open import Data.Nat using (_<_)
  open import Data.Product using (Σ; _×_)
  open import Function using (_∘_; _∋_)
  open import Relation.Binary.PropositionalEquality using (_≡_)
  open import Tree using (Obs; map)
  open import denotation.Events using (Timeline)
  open import denotation.Position using (Pos; root; frame; cascade; fired; _▸_; path; _⊕_; inside; _<ᵖ_; _<ⁱ_; _<ˡ_; tick)
  open import denotation.EmissionSet using (DenEnv; ⟦_⟧; approx; enter)
  open import denotation.Laws using (Compositional; _≅_)
  open import denotation.Simultaneity using (Simultaneous)
  open import denotation.Flat using (Ok; Flat; flat; _<ᶠ_; insideᶠ)
  open import operation.Key using (flex; fkey; keyAt; _<ᴷ_)
  open import operation.driver.Pure using (PureObs)
  open import adequacy.Adequacy using (Sound; Complete; Ordered)
  open import adequacy.Running using (Leakless)
  open import adequacy.Live using (LiveSound; LiveComplete)
  open import operation.driver.Scripted using (Memory)
  open import sobs.proof.Statement using (Spec)
  open import quickcheck.Tabled using (listT)
  open import quickcheck.Tabled.Exact.Base using (Exactly)

  _ : ∀ {R} (o : PureObs [] R) → Sound o × Complete o × Ordered o × Leakless o
  _ = adequacy

  _ : ∀ {R} (V : Memory) (o : PureObs [] R) → LiveSound V o × LiveComplete V o
  _ = live-adequacy

  _ : Compositional
  _ = compositional

  _ : ∀ {Γ A B C} (f : B → C) (g : A → B) (s : Obs Timeline Γ A) {t} → t ≡ map g s → (ρ : DenEnv Γ) → ⟦ map (f ∘ g) s ⟧ ρ ≅ ⟦ map f t ⟧ ρ
  _ = map-fusion

  _ : Spec
  _ = spec

  _ : ∀ p q → Simultaneous (p ⊕ q) p
  _ = effect-instant

  _ : ∀ t e l p → Simultaneous p (fired t e ▸ l) → p ≡ (fired t e ▸ l) ⊕ path p
  _ = cascade-own

  _ : ∀ p → Simultaneous p root → p ≡ root ⊕ path p
  _ = frame-own

  _ : ∀ {t e l t′ e′ l′} → cascade t e l ≡ cascade t′ e′ l′ → t ≡ t′ × e ≡ e′ × l ≡ l′
  _ = cascade-inj

  _ : ∀ t e l → frame <ⁱ cascade t e l ≡ true
  _ = frame-first

  _ : ∀ {t t′} e e′ l l′ → t < t′ → cascade t e l <ⁱ cascade t′ e′ l′ ≡ true
  _ = later-tick

  _ : ∀ t {e e′} l l′ → e <ᵖ e′ ≡ true → cascade t e l <ⁱ cascade t e′ l′ ≡ true
  _ = same-tick

  _ : ∀ t e l l′ → (cascade t e l <ⁱ cascade t e l′) ≡ (l <ˡ l′)
  _ = same-timer

  _ : ∀ {t} e l → tick e < t → e <ᵖ (fired t e ▸ l) ≡ true
  _ = after-creator

  _ = (∀ {a b c} → a <ᵖ b ≡ true → b <ᵖ c ≡ true → Simultaneous a c → Simultaneous b a) ∋ λ {a} {b} {c} → between {a} {b} {c}

  _ : ∀ {a b} → Ok a → Ok b → (flat a <ᶠ flat b) ≡ (a <ᵖ b)
  _ = flat-order

  _ : ∀ {r k} → Ok r → Ok k → insideᶠ (flat r) (flat k) ≡ inside r k
  _ = flat-inside

  _ : ∀ {f} → Flat f → Σ Pos λ a → Ok a × flat a ≡ f
  _ = flat-onto

  _ : ∀ b b′ {a c} → Ok a → Ok c → flex (fkey b a) (fkey b′ c) ≡ keyAt b a <ᴷ keyAt b′ c
  _ = flat-key

  _ : ∀ {A} n (o : Obs Timeline [] A) p {l} → listT n o [] p ≡ just l → Exactly l (enter (approx n o []) p)
  _ = tabled-exact
