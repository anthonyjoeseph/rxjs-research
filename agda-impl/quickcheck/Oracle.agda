{-# OPTIONS --guardedness #-}

-- ONE PROGRAM, THREE SEMANTICS.  A `Prog` is handed to the denotation
-- (its emission set, listed by `quickcheck.Tabled`), the pure
-- operational semantics or the IO one, each through its one entry point,
-- the same `toObs` and the same unfolding budget, and the result is
-- rendered as JSON for whoever is comparing — `Quickcheck` here, the
-- TypeScript oracle through `Oracle-CLI`.
--
-- Each engine gives a `quickcheck.Trace`.  The IO engine's trace is its
-- log, read once nothing is left to wait for — a program that never
-- finishes never returns.
module quickcheck.Oracle where

open import Agda.Builtin.IO using (IO)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; reverse)
open import Data.List.Relation.Unary.All using ([])
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _*_; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import IO.Primitive.Core using (pure; _>>=_)
open import IO.Primitive.Finite using (putStrLn)

open import denotation.Position using (Time; root)
open import operation.driver.Pure using () renaming (run to runᴾ)
open import operation.driver.IO using (IORef; Source; cold; Emit; Observable; subscribe; forkIO; Signal; newSignal; raise; await; newIORef; readIORef; writeIORef)
open import quickcheck.Clock using (Clock; newClock; fire; asked; heard)
import Tree as T
open import Tree using (ObsOf)
open import denotation.Events using (Timeline; ending)
open import sobs.implementation.InstEmit using (valuesOf)
open import library.Programs using (timed)
open import sobs.implementation.SObs using (SObs; module Elaborate)
open import quickcheck.Ty using (listᵗ; ⟦_⟧ᵀ)
open import quickcheck.Code using (Code; Prog; Batched; Leaf; toObs; timeline; authored; plays)
open import quickcheck.Trace using (Event; tick; val; off; Trace; _▸_; completed; silent; cut; traceML; depth; showTrace)
open import quickcheck.Tabled using (listT)
open import quickcheck.Tabled.Json using (traceT)

-- The emission set's listing, `u` bounding each `μ`'s unfolding and the
-- approximant deep enough that no `defer` is cut; `cut` if it lists
-- nothing.
denoteTrace : ∀ {E t} → ℕ → Code ⊥ E [] [] [] [] t → Trace ⟦ t ⟧ᵀ
denoteTrace u p with listT (depth u p) (toObs timeline u p [] [] []) [] root
... | just l  = traceT l
... | nothing = [] ▸ cut

-- The tick a pure run is read up to.  A looping program works forever,
-- so it is read up to a time, as the rxjs side reads it; every finite
-- program is done well before.  A shorter read is only ever cut.
horizon : Time
horizon = 100

-- The pure semantics run for many more steps than the trace's budget:
-- each value or stall of a frame is several steps of work.
pureTrace : ∀ {E t} → ℕ → ℕ → Code ⊥ E [] [] [] [] t → Trace ⟦ t ⟧ᵀ
pureTrace u n p = traceML n (runᴾ (200 * n) horizon (toObs timeline u p [] [] []))

------------------------------------------------------------------------
-- The IO engine, logged

private
  logged : ∀ {A} → Maybe Time → List (Time × Event A) → List (Event A)
  logged _        []             = []
  logged nothing  ((t , e) ∷ xs) = tick t ∷ e ∷ logged (just t) xs
  logged (just s) ((t , e) ∷ xs) = if s ≡ᵇ t then e ∷ logged (just t) xs else tick t ∷ e ∷ logged (just t) xs

-- The program, run through the bare `subscribe` as any program is, with
-- the harness's clock behind its inputs.  Around it, three colds of the
-- harness's own: one per value, logging it with the clock's time; a
-- probe merged beside it, which forks the thread that fires the timers;
-- and a marker concatenated after it, recording its completion.  The
-- forked thread first asks the probe's `closed`, which waits out the
-- subscribe burst on the engine's lock; it then fires every timer, and
-- once none is left the log is read, newest first.  Each of the
-- program's own colds logs its teardown there too, numbered as they are
-- subscribed (`quickcheck.Clock.heard`).  Never `cut`: a
-- program that never finishes never returns.
ioTraceOf : ∀ {V} → (Clock → (∀ {A} → Source A → Source A) → Observable V) → IO (Trace V)
ioTraceOf {V} o =
  newClock >>= λ ck → newIORef false >>= λ fin → newIORef [] >>= λ log → newSignal >>= λ over → newIORef 0 >>= λ subs →
  forkIO (subscribe (wrapped ck fin log over (o ck (heard subs λ n → logs ck log (off n))))) >>= λ _ →
  await over >>= λ _ →
  readIORef log >>= λ xs → readIORef fin >>= λ c →
  pure (logged nothing (reverse xs) ▸ (if c then completed else silent))
  where
    doing : ∀ {A} → IO ⊤ → Source A
    doing m = cold record { Internal = ⊤ ; create = λ e → record
      { subscription = m >>= λ _ → Emit.complete e ; teardown = λ _ → pure tt } }

    logs : Clock → IORef (List (Time × Event V)) → Event V → IO ⊤
    logs ck log e = readIORef (Clock.now ck) >>= λ s → readIORef log >>= λ xs → writeIORef log ((s , e) ∷ xs)

    wrapped : Clock → IORef Bool → IORef (List (Time × Event V)) → Signal → Observable V → Observable ⊤
    wrapped ck fin log over o = T.flatMap (T.mergeᶠ (just 1)) (λ b → if b then body else T.cold (doing (writeIORef fin true)))
                                  (T.of (true ∷ false ∷ []))
      where
        tap : V → Source ⊤
        tap a = doing (logs ck log (val a))

        probe : Source ⊤
        probe = cold record { Internal = ⊤ ; create = λ e → record
          { subscription = forkIO (Emit.closed e >>= λ _ → fire ck >>= λ _ → raise over) >>= λ _ → Emit.complete e
          ; teardown = λ _ → pure tt } }

        body : Observable ⊤
        body = T.merge (T.flatMap (T.mergeᶠ nothing) (λ a → T.cold (tap a)) o) (T.cold probe)

------------------------------------------------------------------------
-- One engine's trace, printed

private
  leaves : ∀ {B E t} → ℕ → Code B E [] [] [] [] t → Clock → (∀ {A} → Source A → Source A) → ObsOf B Source [] ⟦ t ⟧ᵀ
  leaves {E = E} u p ck hear = toObs leaf u p [] [] []
    where
      leaf : Leaf E Source
      leaf (inj₁ s)       = hear (asked ck (plays s))
      leaf (inj₂ (_ , a)) = Source.ending a

ioTrace : ∀ {E t} → ℕ → Code ⊥ E [] [] [] [] t → IO (Trace ⟦ t ⟧ᵀ)
ioTrace u p = ioTraceOf (leaves u p)

-- The program elaborated and batched, its batches logged as they leave:
-- what srxjs's `batchSimultaneous` is compared with.
batchedIO : ∀ {t} → ℕ → Prog t → IO (Trace ⟦ listᵗ t ⟧ᵀ)
batchedIO u p = ioTraceOf λ ck hear → each valuesOf (batchˢ (elaborate (leaves u p ck hear)))
  where open Elaborate {C = Source} Source.ending using (each; elaborate; batchˢ)

------------------------------------------------------------------------
-- A program with batches inside, elaborated: rxjs has none to run, so its
-- trace is what srxjs is compared with.

nestedTrace : ∀ {t} → ℕ → Batched t → Trace ⟦ t ⟧ᵀ
nestedTrace {t} u p with listT (depth u p) (each valuesOf (elaborate (timed program))) [] root
  where
    open Elaborate {C = Timeline} ending using (each; elaborate)

    program : SObs [] ⟦ t ⟧ᵀ
    program = toObs authored u p [] [] []
... | just l  = traceT l
... | nothing = [] ▸ cut

nestedIO : ∀ {t} → ℕ → Batched t → IO (Trace ⟦ t ⟧ᵀ)
nestedIO u p = ioTraceOf λ ck hear → each valuesOf (elaborate (leaves u p ck hear))
  where open Elaborate {C = Source} Source.ending using (each; elaborate)

------------------------------------------------------------------------

data Engine : Set where
  denotational pureOp ioOp : Engine

-- `u` bounds each `μ`'s unfolding; `n` bounds a pure trace.
oracle : ∀ {E t} → Engine → ℕ → ℕ → Code ⊥ E [] [] [] [] t → IO ⊤
oracle {t = t} denotational u n p = putStrLn (showTrace t (denoteTrace u p))
oracle {t = t} pureOp       u n p = putStrLn (showTrace t (pureTrace u n p))
oracle {t = t} ioOp         u n p = ioTrace u p >>= λ tr → putStrLn (showTrace t tr)
