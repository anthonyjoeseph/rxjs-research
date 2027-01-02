{-# OPTIONS --guardedness #-}

-- THE HARNESS'S CLOCK.  The IO runtime keeps no time, so the oracle keeps
-- it: a virtual clock and a queue of timers, handed to every input cold
-- it builds.  A run takes no wall-clock time, and two runs of one program
-- agree.
--
-- The queue is touched by one thread at a time: by the subscribing thread
-- during the subscribe burst, then by `fire`'s alone — which starts only
-- once the burst is over, and runs every timer to the end.  Timers due
-- together fire in the order they were set.
module quickcheck.Clock where

open import Agda.Builtin.IO using (IO)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; _∷_; [])
open import Data.Nat using (ℕ; suc; _+_; _∸_; _≤ᵇ_)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Unit using (⊤; tt)
open import IO.Primitive.Core using (pure; _>>=_)

open import denotation.Events using (From; Frame; Frame∞; From∞; done; quiet; at; emit; stall; close)
open import denotation.Position using (Time)
open import operation.driver.IO using (IORef; newIORef; readIORef; writeIORef; Source; cold; Emit; IOCold; Started; fixIO′)

private
  infixl 1 _>>_
  _>>_ : ∀ {A : Set} → IO ⊤ → IO A → IO A
  m >> n = m >>= λ _ → n

  unless : IORef Bool → IO ⊤ → IO ⊤
  unless r m = readIORef r >>= λ b → if b then pure tt else m

record Clock : Set where
  field
    now    : IORef Time
    timers : IORef (List (Time × IO ⊤))

newClock : IO Clock
newClock = newIORef 0 >>= λ n → newIORef [] >>= λ ts → pure (record { now = n ; timers = ts })

private
  -- After every timer due no later.
  insert : Time → IO ⊤ → List (Time × IO ⊤) → List (Time × IO ⊤)
  insert d a []              = (d , a) ∷ []
  insert d a ((e , b) ∷ ts) = if e ≤ᵇ d then (e , b) ∷ insert d a ts else (d , a) ∷ (e , b) ∷ ts

after : Clock → ℕ → IO ⊤ → IO ⊤
after ck d a = readIORef (Clock.now ck) >>= λ t → readIORef (Clock.timers ck) >>= λ ts →
               writeIORef (Clock.timers ck) (insert (t + d) a ts)

-- Every timer, earliest first, the clock set to each as it fires, until
-- none is left.
fire : Clock → IO ⊤
fire ck = fixIO′ (λ again _ → readIORef (Clock.timers ck) >>= λ where
  []             → pure tt
  ((t , a) ∷ ts) → writeIORef (Clock.timers ck) ts >> writeIORef (Clock.now ck) t >> a >> again tt) tt

------------------------------------------------------------------------
-- A timeline, played

-- Frame 0 inline, then each later frame on a timer set where the burst
-- before it ends.  A closed subscriber or a teardown stops the playing.
-- Which timeline is asked of the tick it is subscribed at.
asked : ∀ {A} → Clock → (Time → From A 0) → Source A
asked {A} ck m = cold record
  { Internal = IORef Bool
  ; create   = λ e → record
      { subscription = newIORef false >>= λ off → readIORef (Clock.now ck) >>= λ t → first e off (m t) >> pure off
      ; teardown     = λ off → writeIORef off true }
  }
  where
    -- `self` plays the frames after this burst.
    burst : Emit A → IORef Bool → (∀ t → From A (suc t) → IO ⊤) → ∀ t → Frame A t → IO ⊤
    burst e off self t = fixIO′ λ next′ b → Emit.closed e >>= λ c → if c then pure tt else step next′ b
      where
        step : (Frame A t → IO ⊤) → Frame A t → IO ⊤
        step next′ (emit a k) = Emit.produce e a >> unless off (next′ k)
        step next′ (stall k)  = next′ (Frame∞.force k)
        step next′ (close k)  = self t (From∞.force k)

    play : Emit A → IORef Bool → Time → ∀ {u} → From A u → IO ⊤
    play e off now m = fixIO′ step (now , _ , m)
      where
        step : (Time × Σ Time (From A) → IO ⊤) → Time × Σ Time (From A) → IO ⊤
        step self (now , _ , done)     = Emit.complete e
        step self (now , _ , quiet)    = pure tt
        step self (now , _ , at t _ b) = after ck (t ∸ now) (unless off (burst e off (λ t′ m′ → self (t′ , suc t′ , m′)) t b))

    first : Emit A → IORef Bool → From A 0 → IO ⊤
    first e off (at 0 _ b) = burst e off (λ t′ m′ → play e off t′ m′) 0 b
    first e off m        = play e off 0 m

-- A cold that says when it is torn down, by its number in the order the
-- program's colds are subscribed.
heard : IORef ℕ → (ℕ → IO ⊤) → ∀ {A} → Source A → Source A
heard subs torn (Source.ending a) = Source.ending a
heard subs torn (cold x)          = cold record
  { Internal = ℕ × IOCold.Internal x
  ; create   = λ e → let st = IOCold.create x e in record
      { subscription = readIORef subs >>= λ n → writeIORef subs (suc n) >> Started.subscription st >>= λ i → pure (n , i)
      ; teardown     = λ (n , i) → Started.teardown st i >> torn n }
  }
