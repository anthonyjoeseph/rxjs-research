{-# OPTIONS --guardedness #-}

-- THE LIVE DRIVER'S WORLD, IN HASKELL'S `IO`: user-written colds that may
-- perform IO feed the run their emissions, and what it shows and tears
-- down is done for real.  The driver itself is `operation.Live`, the same
-- code over the world proofs are about (`operation.driver.Scripted`); what
-- is trusted is what is bound here — that refs are memory, that the lock
-- lets one thread in, that the fixpoint unfolds.
--
-- A thread arriving mid-cascade blocks in `produce`, first come first
-- served, and delivers after: as a JavaScript `next` returns only once
-- delivered, nothing is dropped.  The subscribing thread holds the lock
-- through its burst, so a forked thread's emissions always land after it.
-- Code that blocks INSIDE a cascade waiting on another producer thread — a
-- `subscription` awaiting its own fork, a subscriber awaiting a producer —
-- deadlocks.  An emission made while the machine is mid-step, from a
-- teardown, waits in its inbox for the cold's next.
--
-- The loop is closed with `fixIO`, exported for colds that loop.  Every
-- fixpoint it takes is an IO action: one may run forever, but none is a
-- value of any other type, so nothing proves anything with it.
module operation.driver.IO where

open import Agda.Builtin.IO using (IO)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import IO.Primitive.Core using (pure; _>>=_)
open import Level using () renaming (zero to lzero)

open import Tree using (Obs)
open import operation.Live using (Inbox; Leaf; keeps; Host; module World)
import operation.Observable as O

------------------------------------------------------------------------
-- Haskell's refs

postulate
  IORef      : Set → Set
  newIORef   : ∀ {A} → A → IO (IORef A)
  readIORef  : ∀ {A} → IORef A → IO A
  writeIORef : ∀ {A} → IORef A → A → IO ⊤

-- A lock, re-entrant on the thread holding it, released on any exit; the
-- first action follows the outermost entry, the lock still held.
postulate
  Lock     : Set
  newLock  : IO Lock
  withLock : ∀ {a} {A : Set a} → Lock → IO ⊤ → IO A → IO A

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

rxLockWith :: RxLock -> IO () -> IO a -> IO a
rxLockWith (RxLock m o) leaving act = do
  me  <- Control.Concurrent.myThreadId
  cur <- Data.IORef.readIORef o
  if cur == Just me then act else
    Control.Exception.mask (\restore -> do
      Control.Concurrent.MVar.takeMVar m
      Data.IORef.writeIORef o (Just me)
      restore (act <* leaving) `Control.Exception.finally`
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

-- How to stop a cold, once that is known.
Stop : Set → Set
Stop _ = Maybe (IO ⊤)

open O.Shape Source (Leaf λ A → IORef (Inbox Stop A)) using (Conf; Shown; nx; cp; load)

private
  sorted : ∀ {A} → Source A → IOCold A ⊎ A
  sorted (cold x)   = inj₁ x
  sorted (ending a) = inj₂ a

  -- What a cold's own code is run with, and how it is stopped once it has
  -- returned.
  started : ∀ {A} → IOCold A → IORef (Inbox Stop A) → (Maybe A → IO ⊤) → IO Bool → IO ⊤
  started x r send closed =
    Started.subscription st >>= λ i → readIORef r >>= λ b → writeIORef r (keeps (just (Started.teardown st i)) b)
    where st = IOCold.create x (record { produce = λ a → send (just a) ; complete = send nothing ; closed = closed })

  stopped : Maybe (IO ⊤) → Maybe (IO ⊤) × IO ⊤
  stopped nothing  = nothing , pure tt
  stopped (just t) = nothing , t

-- The world of one `subscribe`: its lock, the machine's ref, and what its
-- root's completion does.
host : ∀ {R} → Lock → IORef₁ (Conf R) → IO ⊤ → Host R lzero
host {R} lock conf c = record
  { Source = Source
  ; Cold   = IOCold
  ; sort   = sorted
  ; Own    = Stop
  ; Ref    = IORef
  ; M      = IO
  ; pure   = pure
  ; _>>=_  = _>>=_
  ; fix    = fixIO′
  ; get    = λ f → readIORef₁ conf >>= f
  ; put    = writeIORef₁ conf
  ; tells  = tells
  ; new    = newIORef
  ; read   = readIORef
  ; write  = writeIORef
  ; entry  = withLock lock
  ; fresh  = λ _ _ → nothing
  ; start  = started
  ; stop   = stopped
  ; place  = λ _ p → p
  }
  where
    tells : Shown R → IO ⊤
    tells []               = pure tt
    tells ((_ , nx a) ∷ s) = tells s
    tells ((_ , cp) ∷ s)   = c >> tells s

-- THE ENTRY POINT: rxjs's `subscribe`.
subscribe : ∀ {A} → Observable A → IO ⊤
subscribe o =
  newLock >>= λ lk → newSignal >>= λ wk → newIORef false >>= λ fin → newIORef₁ (load o) >>= λ k →
  World.subscribe (host lk k (writeIORef fin true >> raise wk)) o >>
  readIORef fin >>= λ d → if d then pure tt else await wk
