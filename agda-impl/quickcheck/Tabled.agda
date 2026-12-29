{-# OPTIONS --safe --guardedness #-}

-- THE EMISSION SET, LISTED: the rows `denotation.EmissionSet` gives a program, as a
-- list, up to a horizon — what the oracle checks the emission set against rxjs
-- by, and the operators' clauses list the finite cut program a rank is
-- read off (`simultaneous.Listing`).  Each clause mirrors one of the
-- emission set's, over plain lists of rows.
module quickcheck.Tabled where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_]; foldr; length; null; deduplicate; reverse) renaming (map to mapL)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤ᵇ_; _≡ᵇ_; _<ᵇ_; _∸_)
open import Data.Product using (_×_; _,_)

open import Tree using (Obs; Later; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
import denotation.Events as E
open import denotation.Position using (tick; Pos; Time; _<ᵖ_; _≟ᵖ_; inside; ix; sub; last; root; _⊕_)
open import denotation.Events using (Timeline; timelineAt)
open import denotation.Events using (start; ofᴱ)
open import denotation.EmissionSet using (Ev; out; skip; pin; end)
open import Relation.Nullary using (does)
open import quickcheck.Trace using (Event; val; _▸_; Trace; completed; silent; cut; depth; showTrace)
open import quickcheck.Code using (Prog; toObs; timeline)
open import Data.String using (String)
import Data.String as S
open import Data.Nat.Show using () renaming (show to showℕ)
import quickcheck.Trace as O

------------------------------------------------------------------------
-- Listings

Row : Set → Set
Row A = Pos × Ev A

Table : Set → Set
Table A = List (Row A)

-- The rows a budget lists, and whether it cut them short anywhere.  An
-- uncut listing holds exactly its emission set's rows
-- (`quickcheck.Tabled.Exact`), so each decision is its emission set
-- predicate, read off the rows.
record Listed (A : Set) : Set where
  constructor _⊣_
  field
    rows  : Table A
    short : Bool
open Listed public

-- `concatMap`, `anyᵇ` and `allᵇ` recurse rather than fold, so a proof
-- (`quickcheck.Tabled.Exact`) can read the function back off a stuck call.
concatMap : ∀ {X Y : Set} → (X → List Y) → List X → List Y
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

when : ∀ {X : Set} → Bool → X → List X
when b x = if b then [ x ] else []

anyᵇ : ∀ {X : Set} → (X → Bool) → List X → Bool
anyᵇ p []       = false
anyᵇ p (x ∷ xs) = p x ∨ anyᵇ p xs

allᵇ : ∀ {X : Set} → (X → Bool) → List X → Bool
allᵇ p []       = true
allᵇ p (x ∷ xs) = p x ∧ allᵇ p xs

_≼ᵇ_ : Pos → Pos → Bool
p ≼ᵇ q = not (q <ᵖ p)

isEnd : ∀ {A} → Ev A → Bool
isEnd end = true
isEnd _   = false

-- An end row at or before `c`.
endBy : ∀ {A} → Table A → Pos → Bool
endBy rs c = anyᵇ (λ { (k , e) → isEnd e ∧ (k ≼ᵇ c) }) rs

-- An end row strictly before `c`.
endBefore : ∀ {A} → Table A → Pos → Bool
endBefore rs c = anyᵇ (λ { (k , e) → isEnd e ∧ (k <ᵖ c) }) rs

-- The positions of the end rows.
ends : ∀ {A} → Table A → List Pos
ends = concatMap λ { (k , e) → when (isEnd e) k }

-- `endBy` against the end positions, found once rather than per call.
endAmong : List Pos → Pos → Bool
endAmong es c = anyᵇ (_≼ᵇ c) es

-- `EmissionSet.Proper`: at or before every end.
properᵇ : ∀ {A} → Table A → Pos → Bool
properᵇ rs q = allᵇ (λ { (c , e) → not (isEnd e) ∨ (q ≼ᵇ c) }) rs

-- `properᵇ` against the end positions, found once rather than per row.
properAt : ∀ {A} → List Pos → Table A → Table A
properAt es = concatMap λ { (q , e) → when (allᵇ (q ≼ᵇ_) es) (q , e) }

proper : ∀ {A} → Table A → Table A
proper rs = properAt (ends rs) rs

values : ∀ {A} → Table A → List (Pos × A)
values []                  = []
values ((q , out a) ∷ rs)  = (q , a) ∷ values rs
values (_ ∷ rs)            = values rs

-- `EmissionSet.Values`, over an input's listed values.  A position may
-- hold several, and each is followed.
module Order {A : Set} (vs : List (Pos × A)) where
  -- No value before `q`.
  minᵇ : Pos → Bool
  minᵇ q = allᵇ (λ { (k , _) → q ≼ᵇ k }) vs

  -- `q′` is the first value after `q`.
  nextᵇ : Pos → Pos → Bool
  nextᵇ q q′ = (q <ᵖ q′) ∧ allᵇ (λ { (k , _) → not (q <ᵖ k) ∨ (q′ ≼ᵇ k) }) vs

  -- The values first after one of `prev`.
  after : List (Pos × A) → List (Pos × A)
  after prev = concatMap (λ { (q′ , a′) → when (anyᵇ (λ { (q , _) → nextᵇ q q′ }) prev) (q′ , a′) }) vs

  -- `Values.Nth`.
  nths : ℕ → List (Pos × A)
  nths zero    = concatMap (λ { (q , a) → when (minᵇ q) (q , a) }) vs
  nths (suc i) = after (nths i)

private
  -- Two runs in position order, merged; on a tie the left run's row first.
  mergeᴿ : ∀ {A} → Table A → Table A → Table A
  mergeᴿ []             ys             = ys
  mergeᴿ xs             []             = xs
  mergeᴿ ((p , d) ∷ xs) ((q , e) ∷ ys) =
    if q <ᵖ p then (q , e) ∷ mergeᴿ ((p , d) ∷ xs) ys else (p , d) ∷ mergeᴿ xs ((q , e) ∷ ys)

  pairs : ∀ {A} → List (Table A) → List (Table A)
  pairs (a ∷ b ∷ rs) = mergeᴿ a b ∷ pairs rs
  pairs rs           = rs

  -- Each pass halves the runs, so as many passes as rows always suffice.
  passes : ∀ {A} → ℕ → List (Table A) → Table A
  passes _       []       = []
  passes _       (r ∷ []) = r
  passes zero    rs       = foldr _++_ [] rs
  passes (suc n) rs       = passes n (pairs rs)

-- Rows in position order: the order a reader meets them, rows at one
-- position last-listed first.  A stable merge of the rows reversed.
sort : ∀ {A} → Table A → Table A
sort rs = passes (length rs) (mapL [_] (reverse rs))

------------------------------------------------------------------------
-- The operators

mapRow : ∀ {A B} → (A → B) → Row A → Row B
mapRow f (q , out a) = q , out (f a)
mapRow f (q , skip)  = q , skip
mapRow f (q , pin r) = q , pin r
mapRow f (q , end)   = q , end

mapRows : ∀ {A B} → (A → B) → Table A → Table B
mapRows f = mapL (mapRow f)

-- `EmissionSet.Rejoin`, over a hot's rows.
rejoinRow : ∀ {A} → Pos → Row A → Table A
rejoinRow p (q , end)   = if p <ᵖ q then [ q ⊕ [ sub p ] , end ] else [ p ⊕ [ last ] , end ]
rejoinRow p (q , pin _) = when (p <ᵖ q) (q ⊕ [ sub p ] , skip)
rejoinRow p (q , e)   = when (p <ᵖ q) (q ⊕ [ sub p ] , e)

rejoin : ∀ {A} → Pos → Table A → Table A
rejoin p = concatMap (rejoinRow p)

-- An outer's row at a flattening frame, given whether an end there ends
-- the whole.
outerRow : ∀ {A B : Set} → (Pos → Bool) → Row A → Table B
outerRow d (q , out _) = [ q ⊕ [ ix 0 ] , skip ]
outerRow d (q , skip)  = [ q , skip ]
outerRow d (q , pin r) = [ q , pin r ]
outerRow d (c , end)   = [ c , (if d c then end else skip) ]

-- `EmissionSet.After`: the rows past `s`.
pastRows : ∀ {A} → Pos → Table A → Table A
pastRows s []             = []
pastRows s ((k , e) ∷ rs) = if s <ᵖ k then (k , e) ∷ pastRows s rs else pastRows s rs

-- A lane's table, read past its subscription.
afterL : ∀ {A B : Set} → (A → Pos → Table B) → A → Pos → Table B
afterL ln a s = pastRows s (ln a s)

-- Each value's lane, listed at its subscription.
lanes : ∀ {A L : Set} → (A → Pos → L) → List (Pos × A) → List (Pos × A × L)
lanes ln = mapL λ { (q , a) → q , a , ln a (q ⊕ [ ix 1 ]) }

-- `EmissionSet.Merge.JoinT`, each value's lane listed at its subscription.
module MergeL {A B : Set} (o : Table A) (ls : List (Pos × A × Table B)) where
  -- The outer's ends, found once and passed on: read per lane end, a
  -- merge with a lane per value of a whole run is otherwise quadratic.
  module Ended (oe : List Pos) where
    done : Pos → Bool
    done c = endAmong oe c ∧ allᵇ (λ { (q , _ , l) → not (q <ᵖ c) ∨ endBy l c }) ls

    laneRow : Row B → Row B
    laneRow (c , end) = c , (if done c then end else skip)
    laneRow r         = r

    merged : Table B
    merged = concatMap (outerRow done) o ++ concatMap (λ { (_ , _ , l) → mapL laneRow l }) ls

  mergeRows : Table B
  mergeRows = Ended.merged (ends o)
open MergeL public using (mergeRows)

-- `EmissionSet.Scan.ScanT`: level by level, as `Values.Nth` counts, each
-- value with the folds ending at it, read off the level before.
module ScanL {A B : Set} (f : B → A → B) (z : B) (o : Table A) where
  vals : List (Pos × A)
  vals = values o
  open Order vals using (nextᵇ; after; nths)

  opening : Pos × A → Pos × A × List B
  opening (q , a) = q , a , [ f z a ]

  -- The folds ending at the value `a` at `q`, from the level before.
  step : List (Pos × A × List B) → Pos × A → Pos × A × List B
  step cur (q , a) = q , a , concatMap (λ { (q₀ , _ , bs) → if nextᵇ q₀ q then mapL (λ b → f b a) bs else [] }) cur

  -- Levels up to `k` on, from level `cur` holding the values `vs`; the
  -- next level's values are passed on rather than recomputed.
  mutual
    levels : ℕ → List (Pos × A) → List (Pos × A × List B) → List (Pos × A × List B)
    levels zero    vs cur = []
    levels (suc k) vs cur = cur ++ onward k (after vs) cur

    onward : ℕ → List (Pos × A) → List (Pos × A × List B) → List (Pos × A × List B)
    onward k vs cur = levels k vs (mapL (step cur) vs)

  table : List (Pos × A × List B)
  table = levels (length vals) (nths 0) (mapL opening (nths 0))

  folds : Pos × A × List B → Table B
  folds (q , _ , bs) = mapL (λ b → q , out b) bs

  others : Row A → Table B
  others (q , out _) = []
  others (q , skip)  = [ q , skip ]
  others (q , pin r) = [ q , pin r ]
  others (q , end)   = [ q , end ]

  scanRows : Table B
  scanRows = concatMap folds table ++ concatMap others o
open ScanL public using (scanRows)

-- `EmissionSet.TakeWhile.TakeT`.
module TakeL {A : Set} (incl : Bool) (keep : A → Bool) (o : Table A) where
  -- The failing values' positions, found once rather than per row: a
  -- takeWhile over a whole run is otherwise quadratic in it.
  failAt : Pos × A → List Pos
  failAt (q , a) = when (not (keep a)) q

  failures : List Pos
  failures = concatMap failAt (values o)

  failed : List Pos → Pos → Bool
  failed fs k = anyᵇ (_<ᵖ k) fs

  kept : Row A → Table A
  kept (q , out a) = if keep a then [ q , out a ] else when incl (q ⊕ [ ix 0 ] , out a) ++ [ q ⊕ [ last ] , end ]
  kept r           = [ r ]

  takeRow : List Pos → Row A → Table A
  takeRow fs (q , pin r) = when (not (failed fs r) ∧ inside r q) (q , pin r)
  takeRow fs (q , e)     = if failed fs q then [] else kept (q , e)

  takeWith : List Pos → Table A
  takeWith fs = concatMap (takeRow fs) o

  takeRows : Table A
  takeRows = takeWith failures
open TakeL public using (takeRows)

-- `EmissionSet.Switch.JoinT`, each value's lane listed at its subscription.
module SwitchL {A B : Set} (o : Table A) (ls : List (Pos × A × Table B)) where
  vals : List (Pos × A)
  vals = values o

  cutᵇ : Pos → Pos → Bool
  cutᵇ q k = anyᵇ (λ { (q′ , _) → (q <ᵖ q′) ∧ (q′ <ᵖ k) }) vals

  latest : Pos → Pos → Bool
  latest q c = allᵇ (λ { (q′ , _) → not (q′ <ᵖ c) ∨ (q′ ≼ᵇ q) }) vals

  done : Pos → Bool
  done c = endBy o c ∧ allᵇ (λ { (q , _ , l) → not (q <ᵖ c) ∨ (not (latest q c) ∨ endBy l c) }) ls

  live : Row B → Row B
  live (c , end) = c , (if done c then end else skip)
  live r         = r

  laneRow : Pos → Row B → Table B
  laneRow q (k , pin r) = if cutᵇ q k then when (not (cutᵇ q r) ∧ inside r k) (k , pin r) else [ k , pin r ]
  laneRow q (k , e)     = if cutᵇ q k then [] else [ live (k , e) ]

  switchRows : Table B
  switchRows = concatMap (outerRow done) o ++ concatMap (λ { (q , _ , l) → concatMap (laneRow q) l }) ls
open SwitchL public using (switchRows)

-- `EmissionSet.Exhaust.JoinT`, each value's lane listed at its
-- subscription: a merge of the lanes run.
module ExhaustL {A B : Set} (o : Table A) (ls : List (Pos × A × Table B)) where
  vals : List (Pos × A)
  vals = values o
  open Order vals using (minᵇ; nextᵇ)

  -- `Exhaust.Cur`'s step at the value at `q₂`, from a lane of the last
  -- run at `q`: ended before it, `q₂` runs; ended nowhere before it, `q`
  -- stays the last run.
  moves : Pos → Pos → Pos × A × Table B → List Pos
  moves q₂ q (q′ , _ , l) =
    if does (q′ ≟ᵖ q) then when (endBefore l q₂) q₂ ++ when (properᵇ l q₂) q else []

  -- `Exhaust.Cur`: the last runs at the value at `q₂`, through at most `n`
  -- values.
  mutual
    curs : ℕ → Pos → List Pos
    curs zero    q₂ = []
    curs (suc n) q₂ = when (minᵇ q₂) q₂ ++ concatMap (prior n q₂) vals

    prior : ℕ → Pos → Pos × A → List Pos
    prior n q₂ (q₁ , _) = if nextᵇ q₁ q₂ then concatMap (λ q → concatMap (moves q₂ q) ls) (curs n q₁) else []

  -- `Exhaust.Run`.
  runᵇ : Pos → Bool
  runᵇ q = anyᵇ (λ q′ → does (q′ ≟ᵖ q)) (curs (suc (length vals)) q)

  -- The lanes that run, found once and passed on.
  runs : List Pos
  runs = concatMap (λ { (q , _ , _) → when (runᵇ q) q }) ls

  module Ran (rs : List Pos) where
    ranᵇ : Pos → Bool
    ranᵇ q = anyᵇ (λ q′ → does (q′ ≟ᵖ q)) rs

    done : Pos → Bool
    done c = endBy o c ∧ allᵇ (λ { (q , _ , l) → not (q <ᵖ c) ∨ (not (ranᵇ q) ∨ endBy l c) }) ls

    laneRow : Row B → Row B
    laneRow (c , end) = c , (if done c then end else skip)
    laneRow r         = r

    ranRows : Table B
    ranRows = concatMap (outerRow done) o ++ concatMap (λ { (q , _ , l) → if ranᵇ q then mapL laneRow l else [] }) ls

  exhaustRows : Table B
  exhaustRows = Ran.ranRows runs
open ExhaustL public using (exhaustRows)

-- How many of the lanes, each by its ends, end where `p` holds:
-- `Bounded.Kth` holds at k when this is past k.
count : (Pos → Bool) → List (List Pos) → ℕ
count p []         = 0
count p (es ∷ ess) = if anyᵇ p es then suc (count p ess) else count p ess

-- `EmissionSet.Bounded.JoinT`: level by level, each value's lane at
-- every start `Starts` allows, and each level's ends passed on to the
-- next.  A lane is whatever its rows are read off by `read`.
module BoundedL {A B L : Set} (read : L → Table B) (n : ℕ) (lane : A → Pos → L) (o : Table A) where
  vals : List (Pos × A)
  vals = values o
  open Order vals using (after; nths)

  -- `Bounded.Starts`, given the lanes before.
  queuedAt : ℕ → Pos → List (List Pos) → Pos → List Pos
  queuedAt i q ess c =
    when ((q <ᵖ c) ∧ ((suc (i ∸ n) ≤ᵇ count (λ k → k ≼ᵇ c) ess) ∧ not (suc (i ∸ n) ≤ᵇ count (λ k → k <ᵖ c) ess))) (c ⊕ [ ix 1 ])

  starts : ℕ → Pos → List (List Pos) → List Pos
  starts i q ess =
    if i <ᵇ n then [ q ⊕ [ ix 1 ] ]
    else (if suc (i ∸ n) ≤ᵇ count (λ k → k <ᵖ q) ess then [ q ⊕ [ ix 1 ] ]
    else concatMap (concatMap (queuedAt i q ess)) ess)

  -- A value, and its lane at each start.
  Entry : Set
  Entry = Pos × A × List (Pos × L)

  entry : ℕ → List (List Pos) → Pos × A → Entry
  entry i ess (q , a) = q , a , mapL (λ s → s , lane a s) (starts i q ess)

  -- A level's lane ends.
  laneEnds : Pos × L → List Pos
  laneEnds (_ , l) = ends (read l)

  entryEnds : Entry → List Pos
  entryEnds (_ , _ , ss) = concatMap laneEnds ss

  endsOf : List Entry → List Pos
  endsOf = concatMap entryEnds

  -- Levels `i` up to `i + k`, from the lanes `ess` before level `i` and
  -- its values `vs` (`nths i`).
  levels : ℕ → ℕ → List (List Pos) → List (Pos × A) → List (ℕ × Entry)
  levels zero    i ess vs = []
  levels (suc k) i ess vs = onward (mapL (entry i ess) vs)
    where
    onward : List Entry → List (ℕ × Entry)
    onward gs = mapL (i ,_) gs ++ levels k (suc i) (endsOf gs ∷ ess) (after vs)

  -- Every value's level.
  grown : List (ℕ × Entry)
  grown = levels (length vals) 0 [] (nths 0)

  module _ (gs : List (ℕ × Entry)) where
    queued : Pos → Bool
    queued c = anyᵇ (λ { (_ , _ , _ , ss) → anyᵇ (λ { (s , _) → does (s ≟ᵖ (c ⊕ [ ix 1 ])) }) ss }) gs

    done : Pos → Bool
    done c = endBy o c ∧ allᵇ (λ { (_ , q , _ , ss) → not (q <ᵖ c) ∨ anyᵇ (λ { (_ , l) → endBy (read l) c }) ss }) gs

    laneRow : Row B → Row B
    laneRow (c , end) = if queued c then (c ⊕ [ ix 0 ] , skip) else (c , (if done c then end else skip))
    laneRow r         = r

    boundedRows : Table B
    boundedRows = concatMap (outerRow done) o
      ++ concatMap (λ { (_ , _ , _ , ss) → concatMap (λ { (_ , l) → mapL laneRow (read l) }) ss }) gs

-- `EmissionSet.Connect.ConnT`.
module ConnL {A B : Set} (p : Pos) (σ : Table A) (β : Table B) where
  r : Pos
  r = p ⊕ [ ix 1 ]

  -- Before every end of the body, its ends found once rather than per
  -- source row: a connect reading a whole run is otherwise quadratic in it.
  alive : List Pos → Pos → Bool
  alive es q = allᵇ (q <ᵖ_) es

  -- Unsubscribed, a source row shows only while the body runs, a pin
  -- only whose connect it subscribed while the body ran.
  unsub : List Pos → Row A → Table B
  unsub es (k , pin p′) = when (alive es p′ ∧ inside p′ k) (k ⊕ [ ix 0 ] , pin p′)
  unsub es (k , _)      = when (alive es k) (k ⊕ [ ix 0 ] , skip)

  shown : List Pos → Row A → Table B
  shown es (k , e) = if inside r k then [ k ⊕ [ ix 0 ] , pin p ] else unsub es (k , e)

  connWith : List Pos → Table B
  connWith es = β ++ concatMap (shown es) σ

  connRows : Table B
  connRows = connWith (ends β)
open ConnL public using (connRows)

------------------------------------------------------------------------
-- A program tree, listed

private
  cons : ∀ {A} → Row A → Listed A → Listed A
  cons x (rs ⊣ b) = (x ∷ rs) ⊣ b

-- How far a leaf is walked, and the tick it is read up to.
fuel : ℕ
fuel = 10000

horizon : Time
horizon = 100

-- A stream's rows, up to the horizon.
walk : ∀ {A} → ℕ → E.Events A → Listed A
walk zero    _             = [] ⊣ true
walk (suc n) (E.out k a r) = if tick k ≤ᵇ horizon then cons (k , out a) (walk n (E.Events∞.force r)) else [] ⊣ true
walk (suc n) (E.skip k r)  = if tick k ≤ᵇ horizon then cons (k , skip) (walk n (E.Events∞.force r)) else [] ⊣ true
walk (suc n) (E.end k)     = if tick k ≤ᵇ horizon then ((k , end) ∷ []) ⊣ false else [] ⊣ true
walk (suc n) E.hush        = [] ⊣ false

-- Each lane of a listed outer, listed past its subscription.
pastL : ∀ {A B : Set} → (A → Pos → Listed B) → A → Pos → Listed B
pastL ln a s = pastRows s (rows (ln a s)) ⊣ short (ln a s)

-- A lane's rows, and whether any lane is cut short.
laneRows : ∀ {A B : Set} → List (Pos × A × Listed B) → List (Pos × A × Table B)
laneRows = mapL λ { (q , a , l) → q , a , rows l }

lanesShort : ∀ {A B : Set} → List (Pos × A × Listed B) → Bool
lanesShort = anyᵇ λ { (_ , _ , l) → short l }

-- One table's rows, read on.
over : ∀ {A B : Set} → (Table A → Table B) → Listed A → Listed B
over f (rs ⊣ b) = f rs ⊣ b

-- A join of an outer and its lanes, each listed.
joined : ∀ {A B : Set} → (Table A → List (Pos × A × Table B) → Table B) → Listed A → List (Pos × A × Listed B) → Listed B
joined op o ls = op (rows o) (laneRows ls) ⊣ (short o ∨ lanesShort ls)

-- A bounded merge of a listed outer, its levels grown once.
module BoundedS {A B : Set} (k : ℕ) (ln : A → Pos → Listed B) (o : Listed A) where
  open BoundedL rows k (pastL ln) (rows o) public using (Entry; grown; boundedRows)

  entryShort : List (ℕ × Entry) → Bool
  entryShort = anyᵇ λ { (_ , _ , _ , ss) → anyᵇ (λ { (_ , l) → short l }) ss }

  listed : List (ℕ × Entry) → Listed B
  listed gs = boundedRows gs ⊣ (short o ∨ entryShort gs)

joinT : ∀ {A B : Set} → FlatOp → (A → Pos → Listed B) → Listed A → Listed B
joinT (mergeᶠ nothing)  ln o = joined mergeRows o (lanes (pastL ln) (values (rows o)))
joinT (mergeᶠ (just k)) ln o = BoundedS.listed k ln o (BoundedS.grown k ln o)
joinT switchᶠ           ln o = joined switchRows o (lanes (pastL ln) (values (rows o)))
joinT exhaustᶠ          ln o = joined exhaustRows o (lanes (pastL ln) (values (rows o)))

-- `EmissionSet.approx`'s clauses, approximant n, subscribed at `p`.
tableT : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → Listed A
connectT : ∀ {Γ A B} → ℕ → Obs Timeline (A ∷ Γ) B → All Listed Γ → Pos → Listed A → Listed B

tableT n       (cold c)          ρ p = walk fuel (start p (timelineAt c p))
tableT n       empty             ρ p = [ p ⊕ [ last ] , end ] ⊣ false
tableT n       (of xs)           ρ p = walk fuel (ofᴱ p 0 xs)
tableT n       (map f s)         ρ p = over (mapRows f) (tableT n s ρ p)
tableT n       (scan f z s)      ρ p = over (scanRows f z) (tableT n s ρ p)
tableT n       (takeWhile i q s) ρ p = over (takeRows i q) (tableT n s ρ p)
tableT n       (flatMap k f s)   ρ p = joinT k (λ a → tableT n (f a) ρ) (tableT n s ρ p)
tableT n       (connect s b)     ρ p = connectT n b ρ p (tableT n s ρ (p ⊕ [ ix 1 ]))
tableT n       (connected i)     ρ p = over (rejoin p) (lookup ρ i)
tableT zero    (defer l)         ρ p = [] ⊣ true
tableT (suc n) (defer l)         ρ p = cons (p ⊕ [ ix 0 ] , skip) (tableT n (Later.force l) ρ (p ⊕ [ ix 1 ]))

connectT n b ρ p σ = reads (tableT n b (over proper σ ∷ ρ) (p ⊕ [ ix 0 ]))
  where
  reads : _ → _
  reads β = connRows p (rows σ) (rows β) ⊣ (short σ ∨ short β)

-- What the oracle lists.
listT : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → Maybe (Listed A)
listT n o ρ p = just (tableT n o ρ p)

------------------------------------------------------------------------
-- The trace

-- Values in position order, a tick opening each frame; completed if the
-- emission set ends, cut if a budget cut it short, silent otherwise.
traceT : ∀ {A} → Listed A → Trace A
traceT {A} (rs ⊣ b) = go nothing (sort (proper rs)) ▸ finish
  where
    go : Maybe Time → Table A → List (Event A)
    go t []                   = []
    go t ((q , out a) ∷ xs) with t
    ... | just s = if s ≡ᵇ tick q then val a ∷ go t xs else O.tick (tick q) ∷ val a ∷ go (just (tick q)) xs
    ... | nothing = O.tick (tick q) ∷ val a ∷ go (just (tick q)) xs
    go t (_ ∷ xs)             = go t xs

    finish : O.End
    finish = if anyᵇ (λ { (_ , e) → isEnd e }) rs then completed else if b then cut else silent

-- A generated program's emission set, as the oracle reads it, unfolded as the
-- denotation's trace is.
tableJSON : ∀ {t} → ℕ → Prog t → String
tableJSON {t} u p = showTrace t (traceT (tableT (depth u p) (toObs timeline u p [] [] []) [] root))

------------------------------------------------------------------------
-- Where the listing spends its time

private
  nodeName : ∀ {Γ A} → Obs Timeline Γ A → String
  nodeName (cold _)                    = "cold"
  nodeName empty                       = "empty"
  nodeName (of _)                      = "of"
  nodeName (map _ _)                   = "map"
  nodeName (scan _ _ _)                = "scan"
  nodeName (takeWhile _ _ _)           = "takeWhile"
  nodeName (flatMap (mergeᶠ nothing) _ _)  = "merge"
  nodeName (flatMap (mergeᶠ (just k)) _ _) = "merge " S.++ showℕ k
  nodeName (flatMap switchᶠ _ _)       = "switch"
  nodeName (flatMap exhaustᶠ _ _)      = "exhaust"
  nodeName (connect _ _)               = "connect"
  nodeName (connected _)               = "connected"
  nodeName (defer _)                   = "defer"

  size : ∀ {A} → Listed A → String
  size l = showℕ (length (rows l)) S.++ " rows"

  laneSize : ∀ {A B : Set} → List (Pos × A × Listed B) → String
  laneSize ls = showℕ (length ls) S.++ " lanes, " S.++ showℕ (foldr (λ { (_ , _ , l) k → length (rows l) + k }) 0 ls) S.++ " rows"

  lanesOf : ∀ {Γ A B} → ℕ → (A → Obs Timeline Γ B) → Obs Timeline Γ A → All Listed Γ → Pos → List String
  lanesOf n f s ρ p = [ "lanes: " S.++ laneSize (lanes (pastL (λ a → tableT n (f a) ρ)) (values (rows (tableT n s ρ p)))) ]

-- Each node of `tableT`'s walk: a line opening it, its parts' lines, and a
-- line closing it with its rows; a flatMap's lanes get a line of their own.
mutual
  traceL : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → List String
  traceL n o ρ p = ("open " S.++ nodeName o) ∷ (parts n o ρ p ++ [ "close " S.++ nodeName o S.++ ": " S.++ size (tableT n o ρ p) ])

  parts : ∀ {Γ A} → ℕ → Obs Timeline Γ A → All Listed Γ → Pos → List String
  parts n (map _ s)                       ρ p = traceL n s ρ p
  parts n (scan _ _ s)                    ρ p = traceL n s ρ p
  parts n (takeWhile _ _ s)               ρ p = traceL n s ρ p
  parts n (flatMap (mergeᶠ (just _)) _ s) ρ p = traceL n s ρ p
  parts n (flatMap k f s)                 ρ p = traceL n s ρ p ++ lanesOf n f s ρ p
  parts n (connect s b)                   ρ p =
    traceL n s ρ (p ⊕ [ ix 1 ]) ++ traceL n b (over proper (tableT n s ρ (p ⊕ [ ix 1 ])) ∷ ρ) (p ⊕ [ ix 0 ])
  parts (suc n) (defer l)                 ρ p = traceL n (Later.force l) ρ (p ⊕ [ ix 1 ])
  parts _ _                               ρ p = []

-- A generated program's listing, traced node by node.
tableTrace : ∀ {t} → ℕ → Prog t → List String
tableTrace u p = traceL (depth u p) (toObs timeline u p [] [] []) [] root
