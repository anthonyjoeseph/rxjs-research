{-# OPTIONS --guardedness #-}

-- THE PINNED PROGRAMS: Anthony's examples, each with the batches real rxjs
-- delivers, written out.  Run by `quickcheck.Bug-Cache-Runner`, so `make
-- bug-cache` refuses a pin whose batches move: a regression guard on the
-- batcher over the elaboration, never a proof's dependency.
module quickcheck.Pins where

open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit using () renaming (⊤ to Unit)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_) renaming (map to mapL)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_; _*_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.String using (String) renaming (_++_ to _+++_)
open import IO.Primitive.Core using (_>>=_)
open import IO.Primitive.Finite using (putStrLn)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; cold; map; flatMap; of; mergeᶠ; connect; connected; takeWhile; merge)
open import denotation.Events using (Timeline; fixed; From∞; done; at; emit; close; fresh)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.EmissionSet using (Ev)
open import simultaneous.Readings using (stamped)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (values)
open import quickcheck.Tabled using (Listed; rows; short; listT; sort; proper)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elaborate; batchSimultaneous)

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

  pins : List (String × Obs Timeline [] ℕ × List (List ℕ))
  pins = ("timer-of" , timerOf , (3 ∷ 4 ∷ []) ∷ [])
       ∷ ("held-open" , heldOpen , (5 ∷ 7 ∷ []) ∷ [])
       ∷ ("cut-shared" , cutShared , (2 ∷ 3 ∷ 3 ∷ []) ∷ [])
       ∷ ("end-handed" , endHanded , (5 ∷ []) ∷ (20 ∷ []) ∷ [])
       ∷ ("lazy-cut" , lazyCut , (1 ∷ 2 ∷ 3 ∷ []) ∷ [])
       ∷ ("queue-cut" , queueCut , (1 ∷ 1 ∷ 3 ∷ []) ∷ [])
       ∷ ("raw" , raw , (1 ∷ 2 ∷ []) ∷ (3 ∷ []) ∷ (4 ∷ []) ∷ [])
       ∷ ("spread" , spread , (1 ∷ 2 ∷ 3 ∷ 2 ∷ 3 ∷ 4 ∷ []) ∷ (3 ∷ 4 ∷ 5 ∷ []) ∷ (4 ∷ 5 ∷ 6 ∷ []) ∷ [])
       ∷ []

  pins : List (String × Obs Timeline [] ℕ × List (List ℕ))
  pins = ("timer-of" , timerOf , (3 ∷ 4 ∷ []) ∷ [])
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

  -- a listing in the order a reader meets it, unless the budget cut it
  whole : ∀ {A} → Maybe (Listed A) → Maybe (List (Pos × Ev A))
  whole nothing  = nothing
  whole (just l) with short l
  ... | true  = nothing
  ... | false = just (sort (proper (rows l)))

  eqℕs : List ℕ → List ℕ → Bool
  eqℕs []       []       = true
  eqℕs (a ∷ as) (b ∷ bs) = (a ≡ᵇ b) ∧ eqℕs as bs
  eqℕs _        _        = false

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

  -- MATCHED IN A HELPER, NEVER BY A `with` ON THE RUN: see the runner.
  judged : String → List (List ℕ) → Maybe (List (Pos × Ev (IE (List ℕ)))) → String
  judged s want nothing   = "bug-cache: FAIL pinned " +++ s +++ " cut by its budget"
  judged s want (just rb) = verdict (mapL proj₂ (stamped (values rb)))
    where
      verdict : List (List ℕ) → String
      verdict got = if eqAll got want then "bug-cache: pinned " +++ s +++ " batches " +++ showBatches got
                    else "bug-cache: FAIL pinned " +++ s +++ " batches " +++ showBatches got +++ ", wanted " +++ showBatches want

  pinLine : String × Obs Timeline [] ℕ × List (List ℕ) → String
  pinLine (s , o , want) = judged s want (whole (listT pinBudget (batchSimultaneous (elaborate o)) [] root))

  go : List (String × Obs Timeline [] ℕ × List (List ℕ)) → IO Unit → IO Unit
  go []       rest = rest
  go (p ∷ ps) rest = putStrLn (pinLine p) >>= λ _ → go ps rest

-- every pin's verdict line, then `rest`
pinned : IO Unit → IO Unit
pinned = go pins
