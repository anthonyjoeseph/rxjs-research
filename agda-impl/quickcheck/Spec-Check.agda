{-# OPTIONS --guardedness #-}

-- THE SIMULTANEOUS SPEC, TESTED.  Each generated program is listed three
-- ways, each subscribed at the root: its plain emission set, its
-- elaborated program's, and the batcher's on top.  Decided over those
-- listings: that the batches joined are the plain run's values, that the
-- batcher's grouping by the names the elaboration mints is the spec's
-- grouping of the elaborated run by those names, and that the names
-- agree with the instants pairwise.  Those are the route to `batchable`
-- in `simultaneous.Statement` and `erases` in `simultaneous.Erasure`,
-- read here by the elaboration's names rather than the spec's stamps.
--
-- `Groups` ITSELF, DECIDED: a stamp is a count of instants over a whole
-- listing, so on an uncut one it is computable, and `grouping` compares
-- the batched listing against the plain one directly, each batch stamped
-- by the instant its row leaves in.  A batch released past its instant
-- carries a later stamp; no statement above sees that.  `erasing` is
-- `simultaneous.Erasure.erases` on its own: the elaborated values,
-- marks dropped, are the plain ones stamp for stamp.
--
-- A WHOLE RUN, NOT ITS PREFIXES.  Each statement is two directions over
-- prefixes; on a run listed to its end, uncut, both directions say the
-- same as equality of the whole readings, and the run is over, so the
-- last group is kept.  A seed whose listing a budget cut is skipped, and
-- counted as skipped.
--
-- THE SELFTEST: each statement is decided again against a sabotage made
-- to break it alone, built over the same elaboration: the batcher
-- replaced by `empty`, the elaborated emits all restamped to one name,
-- every batch delivered twice, and one async instant of marks alone added
-- beside the elaborated run and beside the batched one.  A sabotage no seed catches is a checker
-- that cannot fire; it needs only to fire, so it runs over fewer seeds.
-- A probe for `make spec-check`: no proof reads it.
--
-- THE PINNED PROGRAMS: Anthony's examples, each with the batches it must
-- deliver, written out.  The statements say the batcher agrees with the
-- elaboration's instants; a pin says the instants are the intended ones.
module quickcheck.Spec-Check where

open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit using () renaming (⊤ to Unit)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; upTo; length; filter; foldr) renaming (map to mapL)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Nullary.Decidable using (T?)
open import Data.Nat using (ℕ; suc; _+_; _*_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String) renaming (_++_ to _+++_)
open import IO.Primitive.Core using (_>>=_; return)
open import IO.Primitive.Finite using (putStrLn)
open import IO.Primitive.Handle using (hSetBuffering; stdout; lineBuffering)
open import Relation.Nullary using (does)
import Data.Nat

open import Tree using (Obs; cold; empty; map; flatMap; of; mergeᶠ; connect; connected; takeWhile; merge)
open import denotation.Events using (Timeline; fixed; From∞; done; quiet; at; emit; close; fresh)
open import denotation.Position using (_≟ⁱ_; Instant; Pos; root; _≟ᵖ_; _<ᵖ_; frame)
open import denotation.EmissionSet using (Ev; end)
open import simultaneous.Readings using (instantOf; stamped)
open import simultaneous.InstEmit using (InstEmit; instEmit; value; mark; begin)
open import simultaneous.SObs using (lone; module Elaborate)
import simultaneous.Spec as Grouping
open Grouping _≟ᵖ_ using (batchSimultaneousᴰ)
open Grouping Data.Nat._≟_ using () renaming (batchSimultaneousᴰ to groupStamps)
open import simultaneous.Relations using (values; joined; outs)
open import quickcheck.Code using (toObs; timeline; showCode)
open import quickcheck.Quickcheck using (program)
open import quickcheck.Tabled using (Listed; rows; short; listT; sort; proper; allᵇ; anyᵇ; bind; lanes; afterL; mapRows; scanRows; mergeRows) renaming (values to valuesᵀ)
open import quickcheck.Trace using (depth)
open import quickcheck.Ty using (natᵗ)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elaborate; batchSimultaneous; bstep; bstart)

------------------------------------------------------------------------
-- Listings

Rows : Set → Set
Rows A = List (Pos × Ev A)

-- A listing in the order a reader meets it, unless a budget cut it.
whole : ∀ {A} → Maybe (Listed A) → Maybe (Rows A)
whole nothing  = nothing
whole (just l) with short l
... | true  = nothing
... | false = just (sort (proper (rows l)))

-- Every row of an uncut listing, met or not: what a stamp counts over.
everyRow : ∀ {A} → Maybe (Listed A) → Rows A
everyRow nothing  = []
everyRow (just l) = rows l

-- A listing read both ways.
Both : Set → Set
Both A = Rows A × Rows A

both : ∀ {A} → Maybe (Listed A) → Maybe (Both A)
both l with whole l
... | nothing = nothing
... | just rs = just (rs , everyRow l)

------------------------------------------------------------------------
-- Stamps

-- Every instant a listing meets, with the earliest position of its rows
-- there: grouped once per listing rather than once per value ranked, and
-- a row before `q` exactly when the earliest is.
Groups : Set
Groups = List (Instant × Pos)

byInstant : ∀ {A} → Rows A → Groups
byInstant = foldr (λ r → file (instantOf (proj₁ r)) (proj₁ r)) []
  where
    file : Instant → Pos → Groups → Groups
    file i q []             = (i , q) ∷ []
    file i q ((j , m) ∷ gs) = if does (i ≟ⁱ j) then (j , (if q <ᵖ m then q else m)) ∷ gs else (j , m) ∷ file i q gs

-- `Relations.Rank`: the subscribe frame and the instants of the rows
-- before `q`, its own excluded, counted once each.
rankIn : Groups → Pos → ℕ
rankIn gs q = (if does (frame ≟ⁱ instantOf q) then 0 else 1) + length (filter (λ g → T? (counted g)) gs)
  where
    counted : Instant × Pos → Bool
    counted (i , m) = not (does (i ≟ⁱ frame)) ∧ not (does (i ≟ⁱ instantOf q)) ∧ (m <ᵖ q)

-- `Relations.stampedᴰ`: the plain run's values, each with its stamp.
stampsᴰ : Both ℕ → List (ℕ × ℕ)
stampsᴰ (met , all) = stampsWith (byInstant all)
  where
    stampsWith : Groups → List (ℕ × ℕ)
    stampsWith gs = mapL (λ { (q , a) → rankIn gs q , a }) (outs met)

-- `Relations.stampedᴮ`: an elaborated run's values, marks dropped, or a
-- batched run's batches, each with the stamp of the row carrying it.
stampsᴮ : ∀ {A : Set} → Both (IE A) → List (ℕ × A)
stampsᴮ {A} (met , all) = go (byInstant all) (outs met)
  where
    go : Groups → List (Pos × IE A) → List (ℕ × A)
    go gs []                                = []
    go gs ((q , instEmit (value a) _) ∷ xs) = (rankIn gs q , a) ∷ go gs xs
    go gs (_ ∷ xs)                          = go gs xs

------------------------------------------------------------------------
-- The three statements, decided over whole runs

private
  eqℕs : List ℕ → List ℕ → Bool
  eqℕs []       []       = true
  eqℕs (a ∷ as) (b ∷ bs) = (a ≡ᵇ b) ∧ eqℕs as bs
  eqℕs _        _        = false

  eqBatches : List (Pos × List ℕ) → List (Pos × List ℕ) → Bool
  eqBatches []              []              = true
  eqBatches ((i , as) ∷ xs) ((j , bs) ∷ ys) = does (i ≟ᵖ j) ∧ eqℕs as bs ∧ eqBatches xs ys
  eqBatches _               _               = false

  iff : Bool → Bool → Bool
  iff a b = (a ∧ b) ∨ (not a ∧ not b)

  -- the batches met, each with the name it carries
  batchesOut : ∀ {A} → Rows (IE (List A)) → List (Pos × List A)
  batchesOut rs = stamped (values rs)

  -- the spec's grouping of an elaborated run's values by name, the run
  -- over, so the last group is kept
  groupedᴺ : ∀ {A} → Rows (IE A) → List (Pos × List A)
  groupedᴺ rs = batchSimultaneousᴰ (stamped (values rs))

  -- an emit read as its name and the instant of its position
  named : ∀ {A} → Pos × IE A → Pos × Instant
  named (p , x) = InstEmit.instant x , instantOf p

  -- names equal exactly when instants are
  sameInstant : Pos × Instant → Pos × Instant → Bool
  sameInstant (i , s) (j , t) = iff (does (i ≟ᵖ j)) (does (s ≟ⁱ t))

  same : Pos × Instant → Pos × Instant → Bool
  same (i , s) (j , t) = does (i ≟ᵖ j) ∧ does (s ≟ⁱ t)

  -- every pair agrees: each emit read against the distinct readings
  -- before it, which decide every pair it is in, so a run costs its
  -- length times its instants rather than its length squared
  agreeing : List (Pos × Instant) → List (Pos × Instant) → Bool
  agreeing seen []       = true
  agreeing seen (x ∷ xs) = allᵇ (sameInstant x) seen ∧ agreeing (if anyᵇ (same x) seen then seen else x ∷ seen) xs

-- every pair of emits met agrees
agreeᵇ : ∀ {A} → Rows (IE A) → Bool
agreeᵇ rs = agreeing [] (mapL named (outs rs))

-- `Relations.Ends`
endsᵇ : ∀ {A} → Rows A → Bool
endsᵇ []                = false
endsᵇ ((_ , end) ∷ _)   = true
endsᵇ (_ ∷ rs)          = endsᵇ rs

-- the batches joined are the plain run's values, over a whole run
joinsᵇ : Rows (IE (List ℕ)) → Rows ℕ → Bool
joinsᵇ b e = eqℕs (joined b) (values e) ∧ iff (endsᵇ b) (endsᵇ e)

-- the batches are the grouping by name, over a whole run
batchesᵇ : Rows (IE (List ℕ)) → Rows (IE ℕ) → Bool
batchesᵇ b x = eqBatches (batchesOut b) (groupedᴺ x)

private
  eqStamped : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  eqStamped []              []              = true
  eqStamped ((m , a) ∷ xs) ((n , b) ∷ ys) = (m ≡ᵇ n) ∧ (a ≡ᵇ b) ∧ eqStamped xs ys
  eqStamped _               _               = false

  eqGroups : List (ℕ × List ℕ) → List (ℕ × List ℕ) → Bool
  eqGroups []              []              = true
  eqGroups ((m , as) ∷ xs) ((n , bs) ∷ ys) = (m ≡ᵇ n) ∧ eqℕs as bs ∧ eqGroups xs ys
  eqGroups _               _               = false

-- `erases`, over a whole run: the elaborated values are the plain ones,
-- stamp for stamp
erasesᵇ : Both (IE ℕ) → Both ℕ → Bool
erasesᵇ x e = eqStamped (stampsᴮ x) (stampsᴰ e)

-- `Groups`, over a whole run: the batches, each stamped by its row, are
-- the plain run's grouping by stamp
groupsᵇ : Both (IE (List ℕ)) → Both ℕ → Bool
groupsᵇ b e = eqGroups (stampsᴮ b) (groupStamps (stampsᴰ e))

------------------------------------------------------------------------
-- One seed

-- `listT` of `each f` over a run already listed, as its `flatMap`
-- clause reads it at the root.
eachL : ∀ {X Y : Set} → ℕ → (X → List Y) → Listed X → Maybe (Listed Y)
eachL n f o = bind (lanes (afterL (λ a → listT n (of (f a)) [])) (valuesᵀ (rows o))) λ ls → just (mergeRows o ls)

-- `listT` of the batcher over an elaborated run already listed: the
-- elaboration, which costs most, is listed once for both readings.
batchL : ℕ → Listed (IE ℕ) → Maybe (Listed (IE (List ℕ)))
batchL n l = eachL n proj₂ (scanRows bstep bstart l)

-- A seed's programs: plain, and the elaboration, listed once, with the
-- elaborated and batched listings each read from that one.
record Three : Set₁ where
  constructor three
  field
    plain      : Obs Timeline [] ℕ
    core       : Obs Timeline [] (IE ℕ)
    elaborated : ℕ → Listed (IE ℕ) → Maybe (Listed (IE ℕ))
    batched    : ℕ → Listed (IE ℕ) → Maybe (Listed (IE (List ℕ)))

data Verdict : Set where
  skipped : Verdict
  -- left-to-right, coherent, batchable, erasing, grouping
  checked : Bool → Bool → Bool → Bool → Bool → Verdict

-- A seed's three listings, each found once.
record Listings : Set where
  constructor listings
  field
    lo : Maybe (Listed ℕ)
    lx : Maybe (Listed (IE ℕ))
    lb : Maybe (Listed (IE (List ℕ)))

-- The core's listing passed in, so it is found once.
listedOver : ℕ → Three → Maybe (Listed (IE ℕ)) → Listings
listedOver n (three o _ x b) lc = listings (listT n o [] root) (bind lc (x n)) (bind lc (b n))

listed : ℕ → Three → Listings
listed n t = listedOver n t (listT n (Three.core t) [] root)

judgeL : Listings → Verdict
judgeL (listings lo lx lb) with both lo | both lx | both lb
... | just ro | just rx | just rb =
  checked (joinsᵇ (proj₁ rb) (proj₁ ro)) (agreeᵇ (proj₁ rx) ∧ agreeᵇ (proj₁ rb)) (batchesᵇ (proj₁ rb) (proj₁ rx))
          (erasesᵇ rx ro) (groupsᵇ rb ro)
... | _       | _       | _       = skipped

judge : ℕ → Three → Verdict
judge n t = judgeL (listed n t)

private
  -- The batcher on top of the elaboration, as `simultaneous.Relations.batchedObs`
  -- builds it, over a generated program: its leaves are scripted, never
  -- fresh, so it is an author's program read plain.
  batchedOf : ∀ {A} → Obs Timeline [] A → Obs Timeline [] (IE (List A))
  batchedOf o = batchSimultaneous (elaborate o)

  plainOf : ℕ → Obs Timeline [] ℕ
  plainOf seed = toObs timeline 3 (program seed) [] [] []

  budget : ℕ → ℕ
  budget seed = depth 3 (program seed)

  asIs : ℕ → Listed (IE ℕ) → Maybe (Listed (IE ℕ))
  asIs _ = just

  real : ℕ → Three
  real seed = let o = plainOf seed in three o (elaborate o) asIs batchL

  restamp : ∀ {A} → IE A → IE A
  restamp x = record x { instant = root }

  twice : ∀ {A : Set} → A → List A
  twice a = a ∷ a ∷ []

  ended : ∀ {X t} → From∞ X t
  ended .From∞.force = done

  -- One async instant holding a mark alone.
  spare : ∀ {A} → Obs Timeline [] (IE A)
  spare = cold (fixed (at 1 z≤n (emit (instEmit (mark begin) root) (close ended))))

  -- The sabotages, each aimed at one statement.
  emptied unstamped doubled shiftedˣ shiftedᵇ : ℕ → Three
  emptied seed   = let o = plainOf seed in three o (elaborate o) asIs (λ n _ → listT n empty [] root)
  unstamped seed = let o = plainOf seed in three o (elaborate o) (λ _ l → just (mapRows restamp l)) batchL
  doubled seed   = let o = plainOf seed in three o (elaborate o) asIs (λ n l → bind (batchL n l) (eachL n twice))
  shiftedˣ seed  = let o = plainOf seed in three o (elaborate o) (λ n _ → listT n (merge (elaborate o) spare) [] root) batchL
  shiftedᵇ seed  = let o = plainOf seed in three o (elaborate o) asIs (λ n _ → listT n (merge (batchedOf o) spare) [] root)

------------------------------------------------------------------------
-- The pinned programs

private
  over : ∀ {A t} → From∞ A t
  over .From∞.force = done

  -- `timer(1).pipe(mergeMap(() => of(3, 4)))`: one async step, whose
  -- synchronous cascade is one instant
  -- [3, 4]
  timerOf : Obs Timeline [] ℕ
  timerOf = flatMap (mergeᶠ nothing) (λ _ → of (3 ∷ 4 ∷ [])) (cold (fixed (at 1 z≤n (emit 0 (close over)))))

  -- a raw source: next(1), next(2) as it is subscribed, then one timer
  -- callback calling next(3), next(4): every async `next` is an instant
  -- [1, 2] [3] [4]
  raw : Obs Timeline [] ℕ
  raw = cold (fixed (at 0 z≤n (emit 1 (emit 2 (close λ where
    .From∞.force → at 2 (s≤s z≤n) (emit 3 (emit 4 (close over))))))))

  -- `raw.pipe(mergeMap(e => of(e, e + 1, e + 2)))`
  -- [1, 2, 3, 2, 3, 4] [3, 4, 5] [4, 5, 6]
  spread : Obs Timeline [] ℕ
  spread = flatMap (mergeᶠ nothing) (λ e → of (e ∷ e + 1 ∷ e + 2 ∷ [])) raw

  -- `timerOf`, shared, its outer cut while lanes it started read on:
  -- `timer(1).pipe(mergeMap(() => of(1, 2, 3)),
  --    connect(h => h.pipe(takeWhile(v => v < 3), mergeMap(() => h))))`
  -- [2, 3, 3]
  cutShared : Obs Timeline [] ℕ
  cutShared = connect (flatMap (mergeᶠ nothing) (λ _ → of (1 ∷ 2 ∷ 3 ∷ [])) (cold (fixed (at 1 z≤n (emit 0 (close over))))))
    (flatMap (mergeᶠ nothing) (λ _ → connected (here refl)) (takeWhile false (λ v → v <ᵇ 3) (connected (here refl))))

  -- A late reader whose first event is its source's end, ending a lane
  -- whose successor's burst the batch must still cover; the timer's
  -- completion is an async call of its own, so its instant too:
  -- `timer(1).pipe(connect(h => merge(h.pipe(map(() => 5)),
  --    h.pipe(mergeMap(() => of(1, 2)), concatMap(v => v === 1 ? h : of(v * 10))))))`
  -- [5] [20]
  endHanded : Obs Timeline [] ℕ
  endHanded = connect (cold (fixed (at 1 z≤n (emit 0 (close over)))))
    (merge (map (λ _ → 5) (connected (here refl)))
      (flatMap (mergeᶠ (just 1)) (λ v → if v ≡ᵇ 1 then connected (here refl) else of (v * 10 ∷ []))
        (flatMap (mergeᶠ nothing) (λ _ → of (1 ∷ 2 ∷ [])) (connected (here refl)))))

  -- Every early reader of `h` cut while a lane reading it late is yet to
  -- meet its next emit:
  -- `timer(1).pipe(mergeMap(() => of(1, 2, 3)), connect(h => merge(
  --    h.pipe(takeWhile(v => v < 2), mergeMap(() => h)), h.pipe(takeWhile(v => v < 2)))))`
  -- [1, 2, 3]
  lazyCut : Obs Timeline [] ℕ
  lazyCut = connect (flatMap (mergeᶠ nothing) (λ _ → of (1 ∷ 2 ∷ 3 ∷ [])) (cold (fixed (at 1 z≤n (emit 0 (close over))))))
    (merge (flatMap (mergeᶠ nothing) (λ _ → connected (here refl)) (takeWhile false (λ v → v <ᵇ 2) (connected (here refl))))
           (takeWhile false (λ v → v <ᵇ 2) (connected (here refl))))

  -- The same, the late reader a queued lane, queued an instant before:
  -- `timer(3).pipe(mergeMap(() => of(1, 2, 3)), connect(h => merge(h.pipe(takeWhile(v => v < 2)),
  --    timer(1).pipe(mergeMap(() => of(0, 1)), concatMap(x => x === 0 ? h.pipe(takeWhile(v => v < 2)) : h)))))`
  -- [1, 1, 3]
  queueCut : Obs Timeline [] ℕ
  queueCut = connect (flatMap (mergeᶠ nothing) (λ _ → of (1 ∷ 2 ∷ 3 ∷ [])) (cold (fixed (at 3 z≤n (emit 0 (close over))))))
    (merge (takeWhile false (λ v → v <ᵇ 2) (connected (here refl)))
      (flatMap (mergeᶠ (just 1)) (λ x → if x ≡ᵇ 0 then takeWhile false (λ v → v <ᵇ 2) (connected (here refl)) else connected (here refl))
        (flatMap (mergeᶠ nothing) (λ _ → of (0 ∷ 1 ∷ [])) (cold (fixed (at 1 z≤n (emit 0 (close over))))))))

  -- A connect's body done before its source, its completion handing the
  -- concat on within the same instant: with `src` sending 0 at 1 and
  -- completing at 3,
  -- `of(0, 1).pipe(concatMap(v => v === 0
  --    ? src.pipe(connect(h => h.pipe(takeWhile(v => v < 0, true), mergeMap(() => of(5)))))
  --    : of(7)))`
  -- [5, 7]
  heldOpen : Obs Timeline [] ℕ
  heldOpen = flatMap (mergeᶠ (just 1)) (λ v → if v ≡ᵇ 0 then body else of (7 ∷ [])) (of (0 ∷ 1 ∷ []))
    where
      body : Obs Timeline [] ℕ
      body = connect (cold (fixed (at 1 z≤n (emit 0 (close λ where .From∞.force → at 3 (s≤s (s≤s z≤n)) (close over))))))
        (flatMap (mergeᶠ nothing) (λ _ → of (5 ∷ [])) (takeWhile true (λ v → v <ᵇ 0) (connected (here refl))))

  silent : ∀ {A t} → From∞ A t
  silent .From∞.force = quiet

  -- A flatMap's outer route stopped by a connect source that cannot see
  -- a connect bound in its body, which still holds the instant; a lane
  -- reading that connect joins it past the stop and carries a value of
  -- the instant on.  `wait`, `drop` and `never` are `timer(1)`,
  -- `mergeMap(() => EMPTY)` and `NEVER`:
  -- `timer(2).pipe(takeWhile(() => false, true), connect(k =>
  --    k.pipe(mergeMap(() => merge(of(1), never)), connect(d2 =>
  --      merge(d2.pipe(drop), wait.pipe(mergeMap(() => concat(k.pipe(drop), of(3))))).pipe(
  --        connect(d => d2.pipe(mergeMap(() => merge(of(2), d)))))))))`
  -- [2, 3]
  lateJoin : Obs Timeline [] ℕ
  lateJoin = connect (takeWhile true (λ v → v <ᵇ 0) (cold (fixed (at 2 z≤n (emit 0 (close silent))))))
    (connect (flatMap (mergeᶠ nothing) (λ _ → merge (of (1 ∷ [])) never) (connected (here refl)))
      (connect (merge (flatMap (mergeᶠ nothing) (λ _ → empty) (connected (here refl)))
                      (flatMap (mergeᶠ nothing) (λ _ → flatMap (mergeᶠ (just 1))
                                 (λ i → if i ≡ᵇ 0 then flatMap (mergeᶠ nothing) (λ _ → empty) (connected (there (here refl))) else of (3 ∷ []))
                                 (of (0 ∷ 1 ∷ [])))
                         (cold (fixed (at 1 z≤n (emit 0 (close silent)))))))
        (flatMap (mergeᶠ nothing) (λ _ → merge (of (2 ∷ [])) (connected (here refl))) (connected (there (here refl))))))
    where
      never : Obs Timeline (ℕ ∷ []) ℕ
      never = cold (fixed quiet)

  -- The same, the held connect bound inside the lane, where the flatMap
  -- watches no connect of it: its source waits on `k`'s completion,
  -- which follows the stop.
  -- `timer(2).pipe(takeWhile(() => false, true), connect(k =>
  --    k.pipe(mergeMap(() => merge(of(1), never)), connect(d2 =>
  --      d2.pipe(mergeMap(() => concat(k.pipe(drop), of(3)).pipe(
  --        connect(d => merge(of(2), d)))))))))`
  -- [2, 3]
  innerJoin : Obs Timeline [] ℕ
  innerJoin = connect (takeWhile true (λ v → v <ᵇ 0) (cold (fixed (at 2 z≤n (emit 0 (close silent))))))
    (connect (flatMap (mergeᶠ nothing) (λ _ → merge (of (1 ∷ [])) never) (connected (here refl)))
      (flatMap (mergeᶠ nothing)
        (λ _ → connect (flatMap (mergeᶠ (just 1))
                          (λ i → if i ≡ᵇ 0 then flatMap (mergeᶠ nothing) (λ _ → empty) (connected (there (here refl))) else of (3 ∷ []))
                          (of (0 ∷ 1 ∷ [])))
                 (merge (of (2 ∷ [])) (connected (here refl))))
        (connected (here refl))))
    where
      never : Obs Timeline (ℕ ∷ []) ℕ
      never = cold (fixed quiet)

  pins : List (String × Obs Timeline [] ℕ × List (List ℕ))
  pins = ("timer-of" , timerOf , (3 ∷ 4 ∷ []) ∷ [])
       ∷ ("late-join" , lateJoin , (2 ∷ 3 ∷ []) ∷ [])
       ∷ ("inner-join" , innerJoin , (2 ∷ 3 ∷ []) ∷ [])
       ∷ ("held-open" , heldOpen , (5 ∷ 7 ∷ []) ∷ [])
       ∷ ("cut-shared" , cutShared , (2 ∷ 3 ∷ 3 ∷ []) ∷ [])
       ∷ ("end-handed" , endHanded , (5 ∷ []) ∷ (20 ∷ []) ∷ [])
       ∷ ("lazy-cut" , lazyCut , (1 ∷ 2 ∷ 3 ∷ []) ∷ [])
       ∷ ("queue-cut" , queueCut , (1 ∷ 1 ∷ 3 ∷ []) ∷ [])
       ∷ ("raw" , raw , (1 ∷ 2 ∷ []) ∷ (3 ∷ []) ∷ (4 ∷ []) ∷ [])
       ∷ ("spread" , spread , (1 ∷ 2 ∷ 3 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ (3 ∷ 4 ∷ 5 ∷ []) ∷ (4 ∷ 5 ∷ 6 ∷ []) ∷ [])
       ∷ []

  pinBudget : ℕ
  pinBudget = 10

  eqAll : List (List ℕ) → List (List ℕ) → Bool
  eqAll []       []       = true
  eqAll (a ∷ as) (b ∷ bs) = eqℕs a b ∧ eqAll as bs
  eqAll _        _        = false

  showBatch : List ℕ → String
  showBatch []       = "[]"
  showBatch (a ∷ as) = "[" +++ showℕ a +++ go as
    where
      go : List ℕ → String
      go []       = "]"
      go (b ∷ bs) = ", " +++ showℕ b +++ go bs

  showBatches : List (List ℕ) → String
  showBatches []       = "(none)"
  showBatches (b ∷ []) = showBatch b
  showBatches (b ∷ bs) = showBatch b +++ " " +++ showBatches bs

  pinLine : String × Obs Timeline [] ℕ × List (List ℕ) → String
  pinLine (s , o , want) with whole (listT pinBudget (batchedOf o) [] root)
  ... | nothing = "spec-check: FAIL pinned " +++ s +++ " cut by its budget"
  ... | just rb with mapL proj₂ (batchesOut rb)
  ...   | got with eqAll got want
  ...     | true  = "spec-check: pinned " +++ s +++ " batches " +++ showBatches got
  ...     | false = "spec-check: FAIL pinned " +++ s +++ " batches " +++ showBatches got +++ ", wanted " +++ showBatches want

  pinned : List (String × Obs Timeline [] ℕ × List (List ℕ)) → IO Unit
  pinned []       = putStrLn "spec-check: pinned programs checked"
  pinned (p ∷ ps) = putStrLn ("spec-check: pinning " +++ proj₁ p) >>= λ _ → putStrLn (pinLine p) >>= λ _ → pinned ps

------------------------------------------------------------------------
-- The report

record Tally : Set where
  constructor tally
  field
    seen skip l2r coh bat era grp : ℕ

private
  bump : Bool → ℕ → ℕ
  bump true  k = k
  bump false k = suc k

  add : Verdict → Tally → Tally
  add skipped             (tally s k l c b r g) = tally (suc s) (suc k) l c b r g
  add (checked x y z u w) (tally s k l c b r g) = tally (suc s) k (bump x l) (bump y c) (bump z b) (bump u r) (bump w g)

  fails : Verdict → List String
  fails skipped             = []
  fails (checked x y z u w) = name x "left-to-right" (name y "coherent" (name z "batchable" (name u "erasing" (name w "grouping" []))))
    where
      name : Bool → String → List String → List String
      name true  _ r = r
      name false s r = s ∷ r

  words : List String → String
  words []       = ""
  words (s ∷ ss) = " " +++ s +++ words ss

  tallyOf : (ℕ → Three) → List ℕ → Tally
  tallyOf mk []          = tally 0 0 0 0 0 0 0
  tallyOf mk (seed ∷ ss) = add (judge (budget seed) (mk seed)) (tallyOf mk ss)

  -- a line as each seed starts, so a run cut short shows how far it got
  -- and the log's timestamps show what each seed cost
  progress : ℕ → IO Unit
  progress seed = putStrLn ("spec-check: seed " +++ showℕ seed +++ " " +++ showCode natᵗ (program seed))

  showTally : Tally → String
  showTally (tally s k l c b r g) =
    showℕ (s Data.Nat.∸ k) +++ " checked, " +++ showℕ k +++ " skipped; failing: left-to-right "
    +++ showℕ l +++ ", coherent " +++ showℕ c +++ ", batchable " +++ showℕ b
    +++ ", erasing " +++ showℕ r +++ ", grouping " +++ showℕ g

  fires : String → ℕ → String
  fires s 0 = "spec-check: selftest " +++ s +++ " SILENT"
  fires s k = "spec-check: selftest " +++ s +++ " fires on " +++ showℕ k +++ " seeds"

  -- the proof of the spec is what covers every program; these seeds are
  -- a smoke test of the elaboration while it is unproven
  seeds : List ℕ
  seeds = upTo 100

  -- a sabotage needs only to fire, so fewer seeds serve
  sabotaged : List ℕ
  sabotaged = upTo 100

  -- each seed judged once, its failures printed as met
  report : List ℕ → Tally → IO Unit
  report []          t = putStrLn ("spec-check: done " +++ showTally t)
  -- each listing and each check forced on its own line, so the log's
  -- timestamps show which of them a seed's cost went to
  report (seed ∷ ss) t = progress seed >>= λ _ → staged (listed (budget seed) (real seed))
    where
      failed : List String → IO Unit
      failed []       = return _
      failed (f ∷ fs) = putStrLn ("spec-check: FAIL seed " +++ showℕ seed +++ words (f ∷ fs) +++ " " +++ showCode natᵗ (program seed))

      stage : String → String → IO Unit
      stage s r = putStrLn ("spec-check:   " +++ s +++ " " +++ r)

      size : ∀ {A} → Maybe (Listed A) → String
      size (just l) = showℕ (length (rows l)) +++ " rows"
      size nothing  = "cut"

      bit : Bool → String
      bit true  = "ok"
      bit false = "no"

      checks : Verdict → IO Unit
      checks skipped             = stage "skipped" ""
      checks (checked x y z u w) =
        stage "left-to-right" (bit x) >>= λ _ → stage "coherent" (bit y) >>= λ _ → stage "batchable" (bit z) >>= λ _ →
        stage "erasing" (bit u) >>= λ _ → stage "grouping" (bit w)

      judged : Verdict → IO Unit
      judged v = checks v >>= λ _ → failed (fails v) >>= λ _ → report ss (add v t)

      staged : Listings → IO Unit
      staged ls =
        stage "plain" (size (Listings.lo ls)) >>= λ _ → stage "elaborated" (size (Listings.lx ls)) >>= λ _ →
        stage "batched" (size (Listings.lb ls)) >>= λ _ → judged (judgeL ls)

  selftest : IO Unit
  selftest =
    putStrLn (fires "left-to-right" (Tally.l2r (tallyOf emptied sabotaged))) >>= λ _ →
    putStrLn (fires "coherent" (Tally.coh (tallyOf unstamped sabotaged))) >>= λ _ →
    putStrLn (fires "batchable" (Tally.bat (tallyOf doubled sabotaged))) >>= λ _ →
    putStrLn (fires "erasing" (Tally.era (tallyOf shiftedˣ sabotaged))) >>= λ _ →
    putStrLn (fires "grouping" (Tally.grp (tallyOf shiftedᵇ sabotaged)))

main : IO Unit
main = hSetBuffering stdout lineBuffering >>= λ _ → pinned pins >>= λ _ → report seeds (tally 0 0 0 0 0 0 0) >>= λ _ → selftest
