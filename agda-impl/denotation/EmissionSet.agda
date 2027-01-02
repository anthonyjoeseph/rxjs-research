{-# OPTIONS --safe --guardedness #-}

-- THE EMISSION SET: a program's meaning as every row of work it causes, each at
-- its position.  The positions (`denotation.Events`) are totally
-- ordered, so an emission set needs no order of its own: the n-th event is the
-- n-th row by position.  An operator is a function on emission sets, defined
-- all at once — a merge is a union, a joiner is a filter and a rekey.
--
-- Work that keeps running after whoever listens stops — a connect's
-- source still in its subscribe burst — stays in the emission set as `pin`
-- rows, so a cut can tell it from work it stops.  An emission set's PROPER
-- rows are those at or before its end; a hot shows only those.
--
-- TRUNCATED AT THE FIRST INFINITY: a row with infinitely many rows before
-- it is never reached, which is how a synchronous loop blocks everything
-- after it, so every reading of an observable (`enter`) keeps only the
-- rows with finitely many before them (`Truncate`).  A set could hold a row past infinity where a
-- stream cannot; the operator would decide it from rows nobody reaches, and
-- the limit and the operator would disagree on it.
--
-- A PIN IS REACHED THROUGH ITS OWN PAST: what came before its connect, and
-- the burst before it (`Dep`).  The body between them can be cut from
-- below, and rxjs then runs the burst, so a body that would never return
-- hides it only where nothing cuts it: the reader (`Seen`) counts every
-- row.  No operator decides anything from a pin.
module denotation.EmissionSet where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using () renaming (⊥ to Empty)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_)
open import Data.Product using (Σ; _×_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (Obs; LaterOf; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
import denotation.Events as E
open import denotation.Position using (Pos; _<ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; tape; seat; start; ofᴱ)

------------------------------------------------------------------------
-- Rows

-- `pin p`: unseen work of the connect subscribed at `p`, in its source's
-- subscribe burst.  A cut stops everything else, and this too unless it
-- fell before `p`: rxjs subscribes a connect's source whatever happened
-- to its body, and nothing can unsubscribe a source mid-subscribe.  A
-- kept pin lies under its connect, so a cut is read no later than it.
data Ev (A : Set) : Set where
  out  : A → Ev A
  skip : Ev A
  end  : Ev A
  pin  : Pos → Ev A

EmissionSet : Set → Set₁
EmissionSet A = Pos → Ev A → Set

_≺_ : Pos → Pos → Set
p ≺ q = T (p <ᵖ q)

-- At or before.
_≼_ : Pos → Pos → Set
p ≼ q = ¬ (q ≺ p)

-- Work that is not a completion.
Work : ∀ {A} → Ev A → Set
Work end = Empty
Work _   = ⊤

-- A subscriber's own work: not a completion, not a pin.
Bare : ∀ {A} → Ev A → Set
Bare (out _) = ⊤
Bare skip    = ⊤
Bare _       = Empty

-- Not a pin.
Unpinned : ∀ {A} → Ev A → Set
Unpinned (pin _) = Empty
Unpinned _       = ⊤

-- Work no subscriber is shown.
data Silent {A : Set} : Ev A → Set where
  hush : Silent skip
  held : ∀ {p} → Silent (pin p)

-- The rows a stream reaches, each at a finite index.
data InE {A : Set} : E.Events A → EmissionSet A where
  at-out  : ∀ {k a r} → InE (E.out k a r) k (out a)
  at-skip : ∀ {k r} → InE (E.skip k r) k skip
  at-end  : ∀ {k} → InE (E.end k) k end
  on-out  : ∀ {k a r q e} → InE (E.Events∞.force r) q e → InE (E.out k a r) q e
  on-skip : ∀ {k r q e} → InE (E.Events∞.force r) q e → InE (E.skip k r) q e

-- Rows at or before the end.
Proper : ∀ {A} → EmissionSet A → EmissionSet A
Proper t q e = t q e × (∀ {c} → t c end → q ≼ c)

-- Finitely many rows lie before `q`.
Few : ∀ {A} → EmissionSet A → Pos → Set
Few t q = Σ (List Pos) λ ks → ∀ {k e′} → t k e′ → k ≺ q → k ∈ ks

-- A pin's past: before its connect, or the connect's burst.
PDep : ∀ {A} → Pos → Pos → Ev A → Set
PDep r k e′ = k ≺ r ⊎ e′ ≡ pin r

-- What a row at `q` waits on: a pin under its connect, its past; any
-- other row, everything before it.
Dep : ∀ {A} → Pos → Ev A → Pos → Ev A → Set
Dep q (pin r) k e′ = T (inside r q) → PDep r k e′
Dep q _       k e′ = ⊤

-- Finitely many rows the row at `q` waits on.
Reach : ∀ {A} → EmissionSet A → Pos → Ev A → Set
Reach t q e = Σ (List Pos) λ ks → ∀ {k e′} → t k e′ → k ≺ q → Dep q e k e′ → k ∈ ks

-- The rows with finitely many rows they wait on.
Truncate : ∀ {A} → EmissionSet A → EmissionSet A
Truncate t q e = t q e × Reach t q e

-- What a subscriber reaches: a proper row with finitely many rows before it.
Seen : ∀ {A} → EmissionSet A → EmissionSet A
Seen t q e = Proper t q e × Few t q

------------------------------------------------------------------------
-- Observables

-- A hot is one emission set at absolute positions; a cold, an emission set for every
-- subscription position.  Only a `connect` makes a hot.
data Den (A : Set) : Set₁ where
  hot  : EmissionSet A → Den A
  coldAt : (Pos → EmissionSet A) → Den A

-- JOINING A HOT AT `p`: what comes after `p`, rekeyed under `sub p`; a
-- hot already ended at `p` ends at once.  Nothing is shown for what was
-- missed: the work was the source's, and the source shows it.  A pin is
-- the source's too: the joiner's copy of it is a plain skip.
data Rejoin {A : Set} (p : Pos) (t : EmissionSet A) : EmissionSet A where
  shown : ∀ {q e} → t q e → Bare e → p ≺ q → Rejoin p t (q ⊕ [ sub p ]) e
  heard : ∀ {q r} → t q (pin r) → p ≺ q → Rejoin p t (q ⊕ [ sub p ]) skip
  ended : ∀ {c} → t c end → p ≺ c → Rejoin p t (c ⊕ [ sub p ]) end
  late  : ∀ {c} → t c end → c ≼ p → Rejoin p t (p ⊕ [ last ]) end

enter : ∀ {A} → Den A → Pos → EmissionSet A
enter (hot t)  p = Truncate (Rejoin p t)
enter (coldAt f) p = Truncate (f p)

-- A LANE subscribed at `s`: its rows past `s`.  A lawful reading has no
-- other, and a joiner reading one before its subscription would hang its
-- rows on outer values past them (`flatMap-causal`).
After : ∀ {A} → Den A → Pos → EmissionSet A
After d s k e = enter d s k e × s ≺ k

------------------------------------------------------------------------
-- Leaves

-- No information yet: a subscription that spins and never closes.
data Spin {A : Set} (p : Pos) : EmissionSet A where
  spin : ∀ i → Spin p (p ⊕ [ ix i ]) skip

------------------------------------------------------------------------
-- One input

data MapT {A B : Set} (f : A → B) (t : EmissionSet A) : EmissionSet B where
  map-out  : ∀ {q a} → t q (out a) → MapT f t q (out (f a))
  map-skip : ∀ {q} → t q skip → MapT f t q skip
  map-pin  : ∀ {q r} → t q (pin r) → MapT f t q (pin r)
  map-end  : ∀ {q} → t q end → MapT f t q end

-- A `skip`, then the body: rxjs's own `defer`, synchronous.
data DeferT {A : Set} (s : Den A) (p : Pos) : EmissionSet A where
  guard : DeferT s p (p ⊕ [ ix 0 ]) skip
  body  : ∀ {q e} → enter s (p ⊕ [ ix 1 ]) q e → DeferT s p q e

-- An input's values in position order.
module Values {A : Set} (o : EmissionSet A) where

  -- `q′` is the first value after `q`.
  Next : Pos → Pos → Set
  Next q q′ = ∀ {k b} → o k (out b) → q ≺ k → q′ ≼ k

  -- The i-th value.
  data Nth : ℕ → Pos → A → Set where
    first : ∀ {q a} → o q (out a) → (∀ {k b} → o k (out b) → q ≼ k) → Nth 0 q a
    next  : ∀ {i q a q′ a′} → Nth i q a → o q′ (out a′) → q ≺ q′ → Next q q′ → Nth (suc i) q′ a′

-- SCAN: each value as the fold of every value up to it.
module Scan {A B : Set} (f : B → A → B) (z : B) (t : EmissionSet A) where
  open Values t using (Next)

  -- The fold up to the value at `q`.
  data Acc : Pos → B → Set where
    acc₀ : ∀ {q a} → t q (out a) → (∀ {k b} → t k (out b) → q ≼ k) → Acc q (f z a)
    acc  : ∀ {q b q′ a′} → Acc q b → t q′ (out a′) → q ≺ q′ → Next q q′ → Acc q′ (f b a′)

  data ScanT : EmissionSet B where
    sval  : ∀ {q b} → Acc q b → ScanT q (out b)
    sstep : ∀ {q} → t q skip → ScanT q skip
    spin  : ∀ {q r} → t q (pin r) → ScanT q (pin r)
    send  : ∀ {q} → t q end → ScanT q end

-- TAKEWHILE: values while they pass.  The first failing one leaves under
-- `ix 0` of its position if inclusive, and the completion under `last`
-- either way.  A pin stays unless the failure fell before its connect was
-- subscribed; the rest is unsubscribed.
module TakeWhile {A : Set} (incl : Bool) (keep : A → Bool) (t : EmissionSet A) where

  -- A failing value lies before `k`.
  Failed : Pos → Set
  Failed k = Σ Pos λ q → Σ A λ a → t q (out a) × T (not (keep a)) × q ≺ k

  data TakeT : EmissionSet A where
    pass  : ∀ {q a} → t q (out a) → T (keep a) → ¬ Failed q → TakeT q (out a)
    fail  : ∀ {q a} → t q (out a) → T (not (keep a)) → ¬ Failed q → T incl → TakeT (q ⊕ [ ix 0 ]) (out a)
    stop  : ∀ {q a} → t q (out a) → T (not (keep a)) → ¬ Failed q → TakeT (q ⊕ [ last ]) end
    step  : ∀ {q} → t q skip → ¬ Failed q → TakeT q skip
    tend  : ∀ {q} → t q end → ¬ Failed q → TakeT q end
    left  : ∀ {q r} → t q (pin r) → ¬ Failed r → T (inside r q) → TakeT q (pin r)

------------------------------------------------------------------------
-- Joiners

-- A value `a` at `q`'s lane, read by `L` at `q ⊕ [ ix 1 ]`: its rows
-- past that subscription.
At : ∀ {A B : Set} → (A → Pos → EmissionSet B) → Pos → A → EmissionSet B
At L q a k e = L a (q ⊕ [ ix 1 ]) k e × (q ⊕ [ ix 1 ]) ≺ k

LaneOf : ∀ {A B : Set} → (A → Den B) → Pos → A → EmissionSet B
LaneOf f = At (λ a → enter (f a))

-- `t` has ended by `c`.
Ended : ∀ {X : Set} → EmissionSet X → Pos → Set
Ended t c = Σ Pos λ c₀ → t c₀ end × c₀ ≼ c

-- A JOINER PART WAY THROUGH: what is left of the outer, `o`; each value
-- `a` at `q` it runs (`Runs q`), its first effect `q ⊕ [ ix 0 ]` silent,
-- read as the lane `Lane q a` wherever the policy subscribes it; and the
-- rows `Bg` of the lanes already begun, over by `c` where `Over c` holds
-- along with the outer.  A lane counts until it is cut (`Cut q k`, closed
-- upward in `k`); its pins stay whose connect it had subscribed by the
-- cut.  A lane's end at `c` where
-- `Hand c` holds hands its place to a queued lane: it shows silent at its
-- first effect `c ⊕ [ ix 0 ]`, the queued lane subscribing at its second.
-- The whole ends where the last part does; every other end is a skip.
module Joining {A B : Set} (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) (Bg : EmissionSet B) (Over : Pos → Set)
               (Runs : Pos → Set) (Cut : Pos → Pos → Set) (Hand : Pos → Set) where

  -- Every part running at `c` has ended by `c`.
  Done : Pos → Set
  Done c = Over c × (∀ {q a} → o q (out a) → Runs q → q ≺ c → ¬ Cut q c → Ended (Lane q a) c)

  data JoinT : EmissionSet B where
    val   : ∀ {q a} → o q (out a) → JoinT (q ⊕ [ ix 0 ]) skip
    step  : ∀ {q} → o q skip → JoinT q skip
    opin  : ∀ {q r} → o q (pin r) → JoinT q (pin r)
    oend  : ∀ {c} → o c end → Done c → JoinT c end
    opass : ∀ {c} → o c end → ¬ Done c → JoinT c skip
    lane  : ∀ {q a k e} → o q (out a) → Runs q → Lane q a k e → ¬ Cut q k → Work e → JoinT k e
    lend  : ∀ {q a c} → o q (out a) → Runs q → Lane q a c end → ¬ Cut q c → ¬ Hand c → Done c → JoinT c end
    lpass : ∀ {q a c} → o q (out a) → Runs q → Lane q a c end → ¬ Cut q c → ¬ Hand c → ¬ Done c → JoinT c skip
    hand  : ∀ {q a c} → o q (out a) → Runs q → Lane q a c end → ¬ Cut q c → Hand c → JoinT (c ⊕ [ ix 0 ]) skip
    left  : ∀ {q a k r} → o q (out a) → Runs q → Lane q a k (pin r) → ¬ Cut q r → T (inside r k) → JoinT k (pin r)
    run   : ∀ {k e} → Bg k e → Work e → JoinT k e
    rend  : ∀ {c} → Bg c end → ¬ Hand c → Done c → JoinT c end
    rpass : ∀ {c} → Bg c end → ¬ Hand c → ¬ Done c → JoinT c skip
    rhand : ∀ {c} → Bg c end → Hand c → JoinT (c ⊕ [ ix 0 ]) skip

-- A JOINER, freshly subscribed: each lane at its value's second child,
-- nothing begun, no hand-off, and over where its outer is.
module Joiner {A B : Set} (f : A → Den B) (o : EmissionSet A) (Runs : Pos → Set) (Cut : Pos → Pos → Set) where
  open Joining (LaneOf f) o (λ _ _ → Empty) (Ended o) Runs Cut (λ _ → Empty) public

-- MERGE: every value runs, and no lane is cut.
module Merge {A B : Set} (f : A → Den B) (o : EmissionSet A) where
  open Joiner f o (λ _ → ⊤) (λ _ _ → Empty) public

-- MERGE, BOUNDED BY n: a value arriving with n lanes running waits in a
-- queue, and the queue's first lane is subscribed where a lane ends, that
-- end shown silent at its first effect.  Lanes start in value order, so
-- lane i is running once i ∸ n + 1 of the lanes before it have ended: it
-- starts where its value arrives, or where the (i ∸ n + 1)-th of their
-- ends falls, whichever is later.  Each is decided by the ends before the
-- start, so a lane that never starts never ends and frees nothing.
-- `just 1` is concat.
module Bounded {A B : Set} (n : ℕ) (f : A → Den B) (o : EmissionSet A) where
  open Values o

  -- `k` and one more of the lanes `ls`, each given by its ends, end
  -- where `P` holds: for `P` closed downward, the lanes' k-th end in
  -- position order, from 0, is where `P` holds.
  Kth : (Pos → Set) → List (Pos → Set) → ℕ → Set
  Kth P []       k       = Empty
  Kth P (l ∷ ls) zero    = (Σ Pos λ c → l c × P c) ⊎ Kth P ls zero
  Kth P (l ∷ ls) (suc k) = ((Σ Pos λ c → l c × P c) × Kth P ls k) ⊎ Kth P ls (suc k)

  -- Where lane i, for the value at `q`, starts, given the lanes `ls`
  -- before it: at once, or at the end that frees it.
  data Starts (i : ℕ) (q : Pos) (ls : List (Pos → Set)) : Pos → Set where
    room   : i < n → Starts i q ls (q ⊕ [ ix 1 ])
    freed  : n ≤ i → Kth (_≺ q) ls (i ∸ n) → Starts i q ls (q ⊕ [ ix 1 ])
    queued : ∀ {c} → n ≤ i → q ≺ c → Kth (_≡ c) ls 0 → Kth (_≼ c) ls (i ∸ n)
           → ¬ Kth (_≺ c) ls (i ∸ n) → Starts i q ls (c ⊕ [ ix 1 ])

  -- Lane i's ends, given the lanes before it.
  Ends : ℕ → List (Pos → Set) → Pos → Set
  Ends i ls c = Σ Pos λ q → Σ A λ a → Σ Pos λ s → Nth i q a × Starts i q ls s × After (f a) s c end

  -- The lanes before lane i, the latest first.
  Sched : ℕ → List (Pos → Set)
  Sched zero    = []
  Sched (suc i) = Ends i (Sched i) ∷ Sched i

  -- Lane i, for the outer's value at `q`, subscribed at `s`.
  Sub : ℕ → Pos → Pos → A → Set
  Sub i q s a = Nth i q a × Starts i q (Sched i) s

  -- A queued lane starts past `c`.
  Queued : Pos → Set
  Queued c = Σ ℕ λ i → Σ Pos λ q → Σ A λ a → Sub i q (c ⊕ [ ix 1 ]) a

  -- The value at `q`'s lane, wherever the schedule subscribes it.
  Lane : Pos → A → EmissionSet B
  Lane q a k e = Σ ℕ λ i → Σ Pos λ s → Sub i q s a × After (f a) s k e

  -- A value with an index runs.
  Indexed : Pos → Set
  Indexed q = Σ ℕ λ i → Σ A λ a → Nth i q a

  open Joining Lane o (λ _ _ → Empty) (Ended o) Indexed (λ _ _ → Empty) Queued public

-- A value after `q` arrived before `k`.
Superseded : ∀ {A : Set} → EmissionSet A → Pos → Pos → Set
Superseded {A} o q k = Σ Pos λ q′ → Σ A λ a′ → o q′ (out a′) × q ≺ q′ × q′ ≺ k

-- SWITCH: a value's lane runs until the next value arrives.
module Switch {A B : Set} (f : A → Den B) (o : EmissionSet A) where

  Cut : Pos → Pos → Set
  Cut = Superseded o

  open Joiner f o (λ _ → ⊤) Cut public

-- EXHAUST: a value's lane runs only if the last lane run has ended by the
-- time it arrives; otherwise the value is dropped.
module ExhaustOn {A B : Set} (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) where
  open Values o using (Next)

  -- At the value at `q′`, the last lane run is the value at `q`'s.
  data Cur : Pos → Pos → Set where
    cur₀ : ∀ {q a} → o q (out a) → (∀ {k b} → o k (out b) → q ≼ k) → Cur q q
    run  : ∀ {q₁ q a c q₂ a₂} → Cur q₁ q → o q (out a) → Lane q a c end → c ≺ q₂
         → o q₂ (out a₂) → q₁ ≺ q₂ → Next q₁ q₂ → Cur q₂ q₂
    drop : ∀ {q₁ q a q₂ a₂} → Cur q₁ q → o q (out a) → (∀ {c} → Lane q a c end → q₂ ≼ c)
         → o q₂ (out a₂) → q₁ ≺ q₂ → Next q₁ q₂ → Cur q₂ q

  -- The value at `q` runs its lane.
  Run : Pos → Set
  Run q = Cur q q

module Exhaust {A B : Set} (f : A → Den B) (o : EmissionSet A) where
  open ExhaustOn (LaneOf f) o public

  open Joiner f o Run (λ _ _ → Empty) public

------------------------------------------------------------------------
-- Connect

-- Subscribed at `p`: the body at `p ⊕ [ ix 0 ]` over the source made hot,
-- then the source at `r = p ⊕ [ ix 1 ]`.  Each source step at `k` shows
-- silent at its first effect.  The subscribe burst is this connect's pins
-- and runs whatever the body did; past it, a step shows only while the
-- body runs, and the source's own pins only whose connect it subscribed
-- while the body ran.  The body's end ends the connect.
--
-- Liveness is read AT `k`, never at the shown row: a body end at
-- `k ⊕ [ ix 0 ]` lies in the source's world, which no lawful body
-- reaches, and reading there would make the connect hang on a row past
-- the one it produces (`connect-causal`).
--
-- `Connecting` joins any source's rows `σ`, subscribed at `p ⊕ [ ix 1 ]`,
-- to any body's rows `β`: a connect part way through is one too.
module Connecting {A B : Set} (p : Pos) (σ : EmissionSet A) (β : EmissionSet B) where

  r : Pos
  r = p ⊕ [ ix 1 ]

  -- The body has not ended by `q`.
  Alive : Pos → Set
  Alive q = ∀ {c} → β c end → q ≺ c

  data ConnT : EmissionSet B where
    body  : ∀ {k e} → β k e → ConnT k e
    burst : ∀ {k e} → σ k e → T (inside r k) → ConnT (k ⊕ [ ix 0 ]) (pin p)
    echo  : ∀ {k e} → σ k e → Alive k → Unpinned e → T (not (inside r k)) → ConnT (k ⊕ [ ix 0 ]) skip
    kept  : ∀ {k p′} → σ k (pin p′) → Alive p′ → T (not (inside r k)) → T (inside p′ k) → ConnT (k ⊕ [ ix 0 ]) (pin p′)

module Connect {A B : Set} (s : Den A) (F : Den A → Den B) (p : Pos) where

  σ : EmissionSet A
  σ = enter s (p ⊕ [ ix 1 ])

  β : EmissionSet B
  β = enter (F (hot (Proper σ))) (p ⊕ [ ix 0 ])

  open Connecting p σ β public

------------------------------------------------------------------------
-- FlatMap

------------------------------------------------------------------------
-- Each operator's emission set, from its inputs'

module Op where

  cold : ∀ {A} → Timeline A → Den A
  cold c = Den.coldAt λ p → InE (start (seat c p) (tape c p))

  empty : ∀ {A} → Den A
  empty = Den.coldAt λ p → InE (E.end (p ⊕ [ last ]))

  of : ∀ {A} → List A → Den A
  of xs = Den.coldAt λ p → InE (ofᴱ p 0 xs)

  ⊥ : ∀ {A} → Den A
  ⊥ = Den.coldAt Spin

  map : ∀ {A B} → (A → B) → Den A → Den B
  map f s = Den.coldAt λ p → MapT f (enter s p)

  defer : ∀ {A} → Den A → Den A
  defer s = Den.coldAt (DeferT s)

  scan : ∀ {A B} → (B → A → B) → B → Den A → Den B
  scan f z s = Den.coldAt λ p → Scan.ScanT f z (enter s p)

  takeWhile : ∀ {A} → Bool → (A → Bool) → Den A → Den A
  takeWhile i keep s = Den.coldAt λ p → TakeWhile.TakeT i keep (enter s p)

  connect : ∀ {A B} → Den A → (Den A → Den B) → Den B
  connect s F = Den.coldAt λ p → Connect.ConnT s F p

  flatMap : ∀ {A B} → FlatOp → (A → Den B) → Den A → Den B
  flatMap (mergeᶠ nothing)  f s = Den.coldAt λ p → Merge.JoinT f (enter s p)
  flatMap (mergeᶠ (just n)) f s = Den.coldAt λ p → Bounded.JoinT n f (enter s p)
  flatMap switchᶠ           f s = Den.coldAt λ p → Switch.JoinT f (enter s p)
  flatMap exhaustᶠ          f s = Den.coldAt λ p → Exhaust.JoinT f (enter s p)

------------------------------------------------------------------------
-- A program tree's emission set

open import Tree using (cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)

DenEnv : List Set → Set₁
DenEnv = All Den

-- APPROXIMANT n: every path through more than n `defer`s cut off at
-- `Op.⊥`.
approx : ∀ {Γ A} → ℕ → Obs Timeline Γ A → DenEnv Γ → Den A
approx n       (cold c)          ρ = Op.cold c
approx n       empty             ρ = Op.empty
approx n       (of xs)           ρ = Op.of xs
approx n       (map f s)         ρ = Op.map f (approx n s ρ)
approx n       (scan f z s)      ρ = Op.scan f z (approx n s ρ)
approx n       (takeWhile i p s) ρ = Op.takeWhile i p (approx n s ρ)
approx n       (flatMap op f s)  ρ = Op.flatMap op (λ a → approx n (f a) ρ) (approx n s ρ)
approx n       (connect s b)     ρ = Op.connect (approx n s ρ) λ h → approx n b (h ∷ ρ)
approx n       (connected i)     ρ = lookup ρ i
approx zero    (defer l)         ρ = Op.⊥
approx (suc n) (defer l)         ρ = Op.defer (approx n (LaterOf.force l) ρ)

-- THE LIMIT: a row every approximant has from some index on.
data Lim {A : Set} (c : ℕ → EmissionSet A) (q : Pos) (e : Ev A) : Set where
  from : ∀ N → (∀ n → N ≤ n → c n q e) → Lim c q e

-- THE MEANING: each operator applied to its children's meanings.  Only a
-- `defer`, the one recursion, is a limit: of its approximants.
⟦_⟧ : ∀ {Γ A} → Obs Timeline Γ A → DenEnv Γ → Den A
⟦ cold c ⟧          ρ = Op.cold c
⟦ empty ⟧           ρ = Op.empty
⟦ of xs ⟧           ρ = Op.of xs
⟦ map f s ⟧         ρ = Op.map f (⟦ s ⟧ ρ)
⟦ scan f z s ⟧      ρ = Op.scan f z (⟦ s ⟧ ρ)
⟦ takeWhile i p s ⟧ ρ = Op.takeWhile i p (⟦ s ⟧ ρ)
⟦ flatMap op f s ⟧  ρ = Op.flatMap op (λ a → ⟦ f a ⟧ ρ) (⟦ s ⟧ ρ)
⟦ connect s b ⟧     ρ = Op.connect (⟦ s ⟧ ρ) λ h → ⟦ b ⟧ (h ∷ ρ)
⟦ connected i ⟧     ρ = lookup ρ i
⟦ defer l ⟧         ρ = coldAt λ p → Lim λ n → enter (approx n (defer l) ρ) p
