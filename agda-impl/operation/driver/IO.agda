{-# OPTIONS --guardedness #-}

-- THE LIVE DRIVER of `operation.Observable`: user-written colds that may
-- perform IO feed the run their emissions, and what it shows and tears
-- down is done for real.  The loop and every transition are the ones the
-- pure driver (`operation.driver.Pure`) runs, and what is decided about a
-- leaf is plain data's to decide (`operation.Live`).  This driver holds
-- that data in refs — one for the machine, one for each started cold —
-- and runs what the user wrote; only that is unproven, and it is checked
-- against the TypeScript by the oracle.
--
-- Nothing is coerced.  A cold's emissions wait in its own ref, and the
-- cold names its leaf by path, so each is read at the leaf's type.
--
-- The driver keeps no clock and no timers.  What happens later is a
-- cold's own business — its own thread, its own delays — and it reaches
-- the machine only through what it is handed: `produce`, `complete`,
-- `closed`.
--
-- DELIVERY IS ATOMIC PER SUBSCRIPTION.  A cold may `produce` from any
-- thread, and any interleaving of emissions is legal; a state no
-- interleaving produces is not.  So every entry into the loop — the
-- subscribe burst, a `produce`, a `complete` — runs whole under
-- one lock per `subscribe`, re-entrant on its own thread, since a
-- cascade emits again synchronously.  A thread arriving mid-cascade
-- blocks in `produce`, first come first served, and delivers after: as
-- a JavaScript `next` returns only once delivered, nothing is dropped.
-- The subscribing thread holds the lock through its burst, so a forked
-- thread's emissions always land after it.  Code that blocks INSIDE a
-- cascade waiting on another producer thread — a `subscription` awaiting
-- its own fork, a subscriber awaiting a producer — deadlocks.  An
-- emission made while the machine is mid-step, from a teardown, waits in
-- its inbox for the cold's next.
--
-- The loop is closed with `fixIO`, exported for colds that loop.  Every
-- fixpoint it takes is an IO action: one may run forever, but none is a
-- value of any other type, so nothing proves anything with it.
module operation.driver.IO where

open import Agda.Builtin.IO using (IO)
open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List using (List; _∷_; [])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import IO.Primitive.Core using (pure; _>>=_)

open import denotation.Position using (Pos; tick; shutAt)
open import operation.Live using (Inbox; Leaf; made; owed; due; shows; opened; queued; returned; stopped; oldest; told)
open import Level using () renaming (zero to lzero)
open import Tree using (Obs)

------------------------------------------------------------------------
-- Haskell's refs

postulate
  IORef      : Set → Set
  newIORef   : ∀ {A} → A → IO (IORef A)
  readIORef  : ∀ {A} → IORef A → IO A
  writeIORef : ∀ {A} → IORef A → A → IO ⊤

-- A lock, re-entrant on the thread holding it, released on any exit.
postulate
  Lock     : Set
  newLock  : IO Lock
  withLock : ∀ {a} {A : Set a} → Lock → IO A → IO A

-- Haskell's `fix` is untyped at the FFI, so it is bound at a simple
-- type — and is unsound at most of them.  Its scope is this module, whose
-- one export, `fixIO`, takes fixpoints of IO actions only.
private
  module FixIO where
    private
      postulate
        fixᴴ : ∀ {a} {A : Set a} → (A → A) → A
    {-# COMPILE GHC fixᴴ = \ _ _ -> Data.Function.fix #-}

    fixIO : ∀ {a b} {X : Set a} {Y : X → Set b} → ((∀ x → IO (Y x)) → ∀ x → IO (Y x)) → ∀ x → IO (Y x)
    fixIO = fixᴴ

open FixIO public using (fixIO)

{-# FOREIGN GHC import qualified Data.IORef #-}
{-# FOREIGN GHC import qualified Data.Function #-}
{-# COMPILE GHC IORef = type Data.IORef.IORef #-}
{-# COMPILE GHC newIORef = \ _ -> Data.IORef.newIORef #-}
{-# COMPILE GHC readIORef = \ _ -> Data.IORef.readIORef #-}
{-# COMPILE GHC writeIORef = \ _ -> Data.IORef.writeIORef #-}
{-# FOREIGN GHC
import qualified Control.Concurrent
import qualified Control.Concurrent.MVar
import qualified Control.Exception

data RxLock = RxLock (Control.Concurrent.MVar.MVar ()) (Data.IORef.IORef (Maybe Control.Concurrent.ThreadId))

rxLockNew :: IO RxLock
rxLockNew = do
  m <- Control.Concurrent.MVar.newMVar ()
  o <- Data.IORef.newIORef Nothing
  return (RxLock m o)

rxLockWith :: RxLock -> IO a -> IO a
rxLockWith (RxLock m o) act = do
  me  <- Control.Concurrent.myThreadId
  cur <- Data.IORef.readIORef o
  if cur == Just me then act else
    Control.Exception.mask (\restore -> do
      Control.Concurrent.MVar.takeMVar m
      Data.IORef.writeIORef o (Just me)
      restore act `Control.Exception.finally`
        (Data.IORef.writeIORef o Nothing >> Control.Concurrent.MVar.putMVar m ()))
#-}
{-# COMPILE GHC Lock = type RxLock #-}
{-# COMPILE GHC newLock = rxLockNew #-}
{-# COMPILE GHC withLock = \ _ _ -> rxLockWith #-}

-- A wake-up: raised any number of times, it is taken once.
postulate
  Signal    : Set
  newSignal : IO Signal
  raise     : Signal → IO ⊤
  await     : Signal → IO ⊤

{-# COMPILE GHC Signal = type Control.Concurrent.MVar.MVar () #-}
{-# COMPILE GHC newSignal = Control.Concurrent.MVar.newEmptyMVar #-}
{-# COMPILE GHC raise = \ s -> () <$ Control.Concurrent.MVar.tryPutMVar s () #-}
{-# COMPILE GHC await = Control.Concurrent.MVar.takeMVar #-}

-- A thread of its own, for a cold whose emissions come later.
postulate
  forkIO : IO ⊤ → IO ⊤

{-# COMPILE GHC forkIO = \ a -> () <$ Control.Concurrent.forkIO a #-}

private
  infixl 1 _>>_
  _>>_ : ∀ {A : Set} → IO ⊤ → IO A → IO A
  m >> n = m >>= λ _ → n

  modify : ∀ {A : Set} → IORef A → (A → A) → IO ⊤
  modify r f = readIORef r >>= λ a → writeIORef r (f a)

fixIO′ : ∀ {a b} {X : Set a} {Y : Set b} → ((X → IO Y) → X → IO Y) → X → IO Y
fixIO′ {Y = Y} = fixIO {Y = λ _ → Y}

------------------------------------------------------------------------
-- Colds

-- A cold, as the user writes it.  `subscription` runs when the cold is
-- subscribed; every `produce` it makes before returning is the
-- synchronous burst.  A `produce` from a thread it started is an async
-- emission.  `teardown` runs once, on completion or unsubscribe; after
-- it, `produce` and `complete` are ignored.
record Started (Internal : Set) : Set where
  field
    subscription : IO Internal
    teardown     : Internal → IO ⊤

-- What a cold is handed: rxjs's subscriber.  `closed` is
-- `subscriber.closed`, for a producer that would otherwise loop forever.
record Emit (A : Set) : Set where
  field
    produce  : A → IO ⊤
    complete : IO ⊤
    closed   : IO Bool

-- `create` takes an `Emit`, not its fields curried: with `Internal`
-- erased MAlonzo compiles this record to a `newtype`, and GHC rejects a
-- newtype whose field mentions `IO` bare — its kind-polymorphic
-- arguments become existentials.
record IOCold (A : Set) : Set₁ where
  field
    Internal : Set
    create   : Emit A → Started Internal

-- A leaf: a cold, or a value told as the instant its subscription is in
-- ends, and then a completion.
data Source (A : Set) : Set₁ where
  cold   : IOCold A → Source A
  ending : A → Source A

Observable : Set → Set₁
Observable = Obs Source []

-- The machine's configuration lives in `Set₁`, so its ref is one level up.
postulate
  IORef₁      : Set₁ → Set
  newIORef₁   : ∀ {A} → A → IO (IORef₁ A)
  readIORef₁  : ∀ {A} → IORef₁ A → IO A
  writeIORef₁ : ∀ {A} → IORef₁ A → A → IO ⊤

{-# COMPILE GHC IORef₁ = type Data.IORef.IORef #-}
{-# COMPILE GHC newIORef₁ = \ _ -> Data.IORef.newIORef #-}
{-# COMPILE GHC readIORef₁ = \ _ -> Data.IORef.readIORef #-}
{-# COMPILE GHC writeIORef₁ = \ _ -> Data.IORef.writeIORef #-}

-- What holds a started cold's inbox.
Made : Set → Set
Made A = IORef (Inbox (IO ⊤) A)

import operation.Observable as O
module Machine = O.Engine Source (Leaf Made) due shows
open Machine using (Conf; Shown; Torn; Ev; nx; cp; load; Poke; gone; leaf; spot)

-- The world of one `subscribe`: its lock, the machine's ref, and what its
-- root's completion does.
module World {R : Set} (lock : Lock) (conf : IORef₁ (Conf R)) (c : IO ⊤) where
  tells : Shown R → IO ⊤
  tells []               = pure tt
  tells ((_ , nx a) ∷ s) = tells s
  tells ((_ , cp) ∷ s)   = c >> tells s

  -- A cold's teardown, run once, when it is known.
  stop : ∀ {A} → Made A → IO ⊤
  stop r = readIORef r >>= λ b → run (Inbox.stop b)
    where
      run : Maybe (IO ⊤) → IO ⊤
      run nothing  = pure tt
      run (just t) = modify r stopped >> t

  tears : Torn → IO ⊤
  tears []                  = pure tt
  tears ((_ , made r) ∷ ls) = stop r >> tears ls
  tears (_ ∷ ls)            = tears ls

  delivered : ∀ {A} → (Ev A → Leaf Made A → Bool → Pos → Conf R) → Maybe A → Leaf Made A → Pos → Conf R
  delivered dv (just a) l p = dv (nx a) l true p
  delivered dv nothing  l p = dv cp l false p

  -- A cold subscribed: its leaf in the configuration before its
  -- `subscription` runs, so what it makes meanwhile finds it.  One closed
  -- before its teardown was known is torn down as soon as it is.
  begins : ∀ {A} → Source A → Pos → (Leaf Made A → Conf R) → (List ℕ → IO ⊤) → (List ℕ → IO Bool) → IO ⊤
  begins (ending a) u k pulse ask = writeIORef₁ conf (k (owed a (shutAt u)))
  begins (cold x)   u k pulse ask =
    newIORef (opened u) >>= λ r →
    let k′ = k (made r)
        π  = spot k′
        st = IOCold.create x (record
          { produce  = λ a → withLock lock (modify r (queued (just a)) >> pulse π)
          ; complete = withLock lock (modify r (queued nothing) >> pulse π >> stop r)
          ; closed   = withLock lock (ask π) })
    in writeIORef₁ conf k′ >>
       Started.subscription st >>= λ i →
       modify r (returned (Started.teardown st i)) >>
       ask π >>= λ d → if d then stop r else pure tt

  plays : Poke R → IO Bool
  plays gone = pure false
  plays (leaf v l cl dv st) with told (v ∧ not cl) l
  ... | nothing                   = pure false
  ... | just (nothing      , l′) = writeIORef₁ conf (st l′) >> pure true
  ... | just (just (e , p) , l′) = writeIORef₁ conf (delivered dv e l′ p) >> pure true

  -- The oldest thing a cold made, delivered if the cold is still live.
  takes : Poke R → IO Bool
  takes (leaf true l@(made r) cl dv st) =
    readIORef₁ conf >>= λ k → readIORef r >>= λ b → go (oldest (tick (Conf.pos k)) b)
    where
      go : _ → IO Bool
      go nothing             = pure false
      go (just (e , p , b′)) = writeIORef r b′ >> writeIORef₁ conf (delivered dv e l p) >> pure true
  takes _ = pure false

  world : O.Driver R lzero
  world = record
    { Cold   = Source
    ; Leaf   = Leaf Made
    ; due    = due
    ; peek   = shows
    ; M      = IO
    ; pure   = pure
    ; _>>=_  = _>>=_
    ; fix    = fixIO′
    ; get    = λ f → readIORef₁ conf >>= f
    ; put    = writeIORef₁ conf
    ; tells  = tells
    ; tears  = tears
    ; begins = begins
    ; plays  = plays
    ; takes  = takes
    }

-- THE ENTRY POINT: rxjs's `subscribe`.
subscribe : ∀ {A} → Observable A → IO ⊤
subscribe o =
  newLock >>= λ lk → newSignal >>= λ wk → newIORef false >>= λ fin → newIORef₁ (load o) >>= λ k →
  withLock lk (O.Run.subscribe (World.world lk k (writeIORef fin true >> raise wk)) o) >>
  readIORef fin >>= λ d → if d then pure tt else await wk
