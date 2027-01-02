{-# OPTIONS --safe --guardedness #-}

-- WHAT A LIVE RUN KEEPS OF A LEAF, and everything decided about it: the
-- order its deliveries are taken in, the position each is given, and what
-- an instant's end owes.  Plain data and plain functions, so the live
-- driver (`operation.driver.IO`) is left only to hold it in a ref and to
-- run what the user wrote.
--
-- It MAKES the positions a live world does not have.  A cold delivering
-- during its own `subscription`, begun at `u`, delivers its i-th at
-- `u ⊕ [ix i]`, as a pure cold's subscribe burst does.  Any other delivery
-- comes when the machine has nothing owed, so it is a cascade of its own:
-- the first step of the arrival after every one the machine has run, each
-- arrival a tick, since the one thing IO does not know is the clock.
module operation.Live where

open import Data.Bool using (Bool; true)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_)

open import denotation.Position using (Pos; Time; ix; last; fired; _▸_; _⊕_)
open import operation.Key using (Key) renaming (at to atᴷ)

------------------------------------------------------------------------
-- A started cold

-- What it has made and the machine has not taken in, oldest first — a
-- value, or `nothing` for its completion; where it was subscribed, and
-- while its `subscription` runs its next value's index; and how to stop
-- it, once that is known.
record Inbox (Stop A : Set) : Set where
  field
    waiting : List (Maybe A)
    base    : Pos
    burst   : Maybe ℕ
    stop    : Maybe Stop

module _ {Stop A : Set} where
  opened : Pos → Inbox Stop A
  opened u = record { waiting = [] ; base = u ; burst = just 0 ; stop = nothing }

  queued : Maybe A → Inbox Stop A → Inbox Stop A
  queued e b = record b { waiting = Inbox.waiting b ++ [ e ] }

  -- Its `subscription` has returned.
  returned : Stop → Inbox Stop A → Inbox Stop A
  returned t b = record b { burst = nothing ; stop = just t }

  stopped : Inbox Stop A → Inbox Stop A
  stopped b = record b { stop = nothing }

  -- The oldest it made, where it goes, and what is left, the machine last
  -- at tick `n`.
  oldest : Time → Inbox Stop A → Maybe (Maybe A × Pos × Inbox Stop A)
  oldest n b with Inbox.waiting b | Inbox.burst b
  ... | []     | _       = nothing
  ... | e ∷ es | just i  = just (e , Inbox.base b ⊕ [ ix i ] , record b { waiting = es ; burst = just (suc i) })
  ... | e ∷ es | nothing = just (e , fired (suc n) (Inbox.base b ⊕ [ last ]) ▸ ix 0 , record b { waiting = es })

------------------------------------------------------------------------
-- A leaf

-- What the machine keeps of one: a started cold, by whatever holds its
-- inbox; or the value, or the completion after it, an instant's end owes,
-- at its position; or nothing.
data Leaf (Held : Set → Set) (A : Set) : Set₁ where
  made : Held A → Leaf Held A
  owed : A → Pos → Leaf Held A
  done : Pos → Leaf Held A
  over : Leaf Held A

module _ {Held : Set → Set} {A : Set} where
  -- A cold is never due: what it makes is pushed.  An instant's end is due
  -- where the pure driver's tape has it, past everything the instant still
  -- owes.
  due : Leaf Held A → Maybe Key
  due (made _)   = nothing
  due (owed _ e) = just (atᴷ (e ⊕ [ ix 0 ]))
  due (done e)   = just (atᴷ (e ⊕ [ last ]))
  due over       = nothing

  shows : Leaf Held A → Maybe (Maybe A)
  shows (made _)   = nothing
  shows (owed a _) = just (just a)
  shows (done _)   = just nothing
  shows over       = nothing

  -- An instant's end told, unless its leaf is closed: its value, then its
  -- completion.  What is delivered, what the leaf is then, and where.
  told : Bool → Leaf Held A → Maybe (Maybe (Maybe A × Pos) × Leaf Held A)
  told live (made _)   = nothing
  told true (owed a e) = just (just (just a , e ⊕ [ ix 0 ]) , done e)
  told true (done e)   = just (just (nothing , e ⊕ [ last ]) , over)
  told _    _          = just (nothing , over)
