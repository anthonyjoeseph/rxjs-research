{-# OPTIONS --safe --guardedness #-}

-- THE LIVE DRIVER of `operation.Observable`: started colds make their
-- emissions when they like, from code this one does not know, and the run
-- is fed them one at a time.  Written once over what its world supplies
-- (`Host`): cells of memory, a lock, a fixpoint, and the running of what
-- the user wrote.  Haskell's `IO` is one such world
-- (`operation.driver.IO`); the other is the one proofs are about
-- (`operation.driver.Scripted`).
--
-- Nothing is coerced.  A cold's emissions wait in a cell of its own, and
-- the cold names its leaf by path, so each is read at the leaf's type.
--
-- The driver keeps no clock and no timers.  What happens later is a
-- cold's own business, and it reaches the machine only through what it is
-- handed: an emission sent, and whether its observer is closed.
--
-- It MAKES the positions a live world does not have.  A cold sending
-- during its own subscription, begun at `u`, has its i-th at `u ⊕ [ix i]`,
-- as a pure cold's first frame does.  Any other emission comes when the
-- machine has nothing owed, so it is a frame of its own: an arrival, the
-- tick after the last the machine was at.
--
-- DELIVERY IS ATOMIC PER SUBSCRIPTION: every entry into the loop — the
-- subscribe burst, an emission — runs whole under one lock, re-entrant on
-- its own thread, since a cascade emits again synchronously.  As the
-- outermost is left, what the instant's end owes is told (`drain`).
module operation.Live where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_|>′_)
open import Data.Unit using (⊤; tt)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to lzero)

open import denotation.Events using (ending; tape)
open import denotation.Position using (Pos; Time; Label; Root; ix; last; tick; nested; fired; shutAt; _▸_)
open import operation.Key using (Key)
open import operation.driver.Pure using (Tape; tell; opening) renaming (due to dueᵀ; peek to peekᵀ)
open import Tree using (Obs)
import operation.Observable as O

------------------------------------------------------------------------
-- A started cold

-- What it has sent and the machine has not taken in, oldest first — a
-- value, or `nothing` for its completion; the frame it is in, and its
-- next value's index there; whether its subscription still runs; and what
-- the world keeps of it.
record Inbox (Own : Set → Set) (A : Set) : Set where
  constructor inbox
  field
    waiting : List (Maybe A)
    root    : Root
    index   : ℕ
    burst   : Bool
    own     : Own A

module _ {Own : Set → Set} {A : Set} where
  opened : Pos → Own A → Inbox Own A
  opened u o = inbox [] (nested u) 0 true o

  sent : Maybe A → Inbox Own A → Inbox Own A
  sent e b = record b { waiting = Inbox.waiting b ++ [ e ] }

  -- Its subscription has returned.
  returned : Inbox Own A → Inbox Own A
  returned b = record b { burst = false }

  keeps : Own A → Inbox Own A → Inbox Own A
  keeps o b = record b { own = o }

  -- Where an emission sits in its frame.
  seat : Maybe A → ℕ → Label
  seat (just _) i = ix i
  seat nothing  i = last

  -- The oldest it sent, where it goes, and what is left, the machine last
  -- at tick `n`; `place` has the last word on where.
  oldest : (Own A → Pos → Pos) → Time → Inbox Own A → Maybe (Maybe A × Pos × Inbox Own A)
  oldest place n (inbox []       u i b     o) = nothing
  oldest place n (inbox (e ∷ es) u i true  o) = just (e , place o (u ▸ seat e i) , inbox es u (suc i) true o)
  oldest place n (inbox (e ∷ es) u i false o) = just (e , place o (v ▸ seat e 0) , inbox es v 1 false o)
    where v = fired (suc n) (u ▸ last)

------------------------------------------------------------------------
-- A leaf

-- What the machine keeps of one: a started cold, by whatever holds its
-- inbox; or what is told as its instant ends, a tape the machine plays
-- itself, as the pure driver plays every one.
data Leaf (Held : Set → Set) (A : Set) : Set where
  made : Held A → Leaf Held A
  told : Tape A → Leaf Held A

module _ {Held : Set → Set} {A : Set} where
  -- Only an instant's end is ever due: what a cold makes is sent.
  due : Leaf Held A → Maybe Key
  due (made _) = nothing
  due (told t) = dueᵀ t

  peek : Leaf Held A → Maybe (Maybe A)
  peek (made _) = nothing
  peek (told t) = peekᵀ t

------------------------------------------------------------------------
-- What the world supplies

record Host (R : Set) (ℓ : Level) : Set (lsuc (lsuc lzero) ⊔ lsuc ℓ) where
  infixl 1 _>>=_
  field
    -- a program's leaf: a cold, or a value told as the instant its
    -- subscription is in ends, and then a completion
    Source : Set → Set₁
    Cold   : Set → Set₁
    sort   : ∀ {A} → Source A → Cold A ⊎ A
    -- what the world keeps of a started cold, and a cell
    Own    : Set → Set
    Ref    : Set → Set

  Made : Set → Set
  Made A = Ref (Inbox Own A)

  open O.Shape Source (Leaf Made) using (Conf; Shown)

  field
    M      : Set → Set ℓ
    pure   : ∀ {X} → X → M X
    _>>=_  : ∀ {X Y} → M X → (X → M Y) → M Y
    fix    : ∀ {X : Set} → ((X → M ⊤) → X → M ⊤) → X → M ⊤
    -- the run's configuration, and what its root is shown
    get    : ∀ {X} → (Conf R → M X) → M X
    put    : Conf R → M ⊤
    tells  : Shown R → M ⊤
    new    : ∀ {A} → A → M (Ref A)
    read   : ∀ {A} → Ref A → M A
    write  : ∀ {A} → Ref A → A → M ⊤
    -- an entry, one thread at a time, and what follows the outermost
    entry  : ∀ {X} → M ⊤ → M X → M X
    -- a cold about to start; started, handed how to send and how to ask
    -- whether its observer is closed; stopped; and where what it sends
    -- goes, given where the driver counts it to be
    fresh  : ∀ {A} → Cold A → Pos → Own A
    start  : ∀ {A} → Cold A → Made A → (Maybe A → M ⊤) → M Bool → M ⊤
    stop   : ∀ {A} → Own A → Own A × M ⊤
    place  : ∀ {A} → Own A → Pos → Pos

------------------------------------------------------------------------
-- The driver

module World {R : Set} {ℓ : Level} (H : Host R ℓ) where
  open Host H

  -- The machine with an instant's ends keyed, for the one due next.
  module Ends = O.Engine Source (Leaf Made) due peek
  open Ends using (Conf; Torn; Poke; gone; leaf; nx; cp; spot)

  private
    infixl 1 _>>_
    _>>_ : ∀ {X} → M ⊤ → M X → M X
    m >> n = m >>= λ _ → n

  modify : ∀ {A} → Ref A → (A → A) → M ⊤
  modify r f = read r >>= λ a → write r (f a)

  -- A cold stopped; its world sees to it that it is stopped once.
  halt : ∀ {A} → Made A → M ⊤
  halt r = read r >>= λ b → stop (Inbox.own b) |>′ λ (o , t) → write r (keeps o b) >> t

  tears : Torn → M ⊤
  tears []                      = pure tt
  tears ((_ , _ , made r) ∷ ls) = halt r >> tears ls
  tears (_ ∷ ls)                = tears ls

  -- Each instant's end told, the earliest first, while any is owed.
  tells-end : (List ℕ → M ⊤) → (⊤ → M ⊤) → Maybe (List ℕ × Key) → M ⊤
  tells-end pulse self nothing        = pure tt
  tells-end pulse self (just (π , _)) = pulse π >> self tt

  drains : (List ℕ → M ⊤) → (⊤ → M ⊤) → ⊤ → M ⊤
  drains pulse self _ = get λ k → tells-end pulse self (Ends.ready k)

  drain : (List ℕ → M ⊤) → M ⊤
  drain pulse = fix (drains pulse) tt

  -- An emission of the cold at `π`: into its cell, and its leaf pushed.
  -- A completion stops it.
  send : ∀ {A} → (List ℕ → M ⊤) → Made A → List ℕ → Maybe A → M ⊤
  send pulse r π e = entry (drain pulse) (modify r (sent e) >> pulse π >> after e)
    where
      after : Maybe _ → M ⊤
      after (just _) = pure tt
      after nothing  = halt r

  asks : (List ℕ → M Bool) → List ℕ → M Bool
  asks ask π = entry (pure tt) (ask π)

  -- A cold subscribed: its leaf in the configuration before it is started,
  -- so what it sends meanwhile finds it.  One closed before it could be
  -- stopped is stopped as soon as it can.
  begins : ∀ {A} → Source A → Pos → (Leaf Made A → Conf R) → (List ℕ → M ⊤) → (List ℕ → M Bool) → M ⊤
  begins x u k pulse ask with sort x
  ... | inj₂ a = put (k (told (opening (shutAt u) (tape (ending a) u))))
  ... | inj₁ c = new (opened u (fresh c u)) >>= λ r →
                 let π = spot (k (made r)) in
                 put (k (made r)) >>
                 start c r (send pulse r π) (asks ask π) >>
                 modify r returned >>
                 ask π >>= λ d → if d then halt r else pure tt

  played : Maybe (Time × Conf R) → M Bool
  played nothing        = pure false
  played (just (_ , k)) = put k >> pure true

  -- A leaf pushed: the oldest its cold sent delivered, while it is live
  -- and its observer open, a completion whatever its observer; or an
  -- instant's end, its tape's next step.
  takes : Poke R → M Bool
  takes (leaf true l@(made r) cl dv st) = get λ k → read r >>= λ b → go cl (oldest place (tick (Conf.pos k)) b)
    where
      go : Bool → Maybe (Maybe _ × Pos × Inbox Own _) → M Bool
      go _     nothing                  = pure false
      go _     (just (nothing , p , b)) = write r b >> put (dv cp l false p) >> pure true
      go true  (just (just _ , _ , b))  = write r b >> pure false
      go false (just (just a , p , b))  = write r b >> put (dv (nx a) l true p) >> pure true
  takes (leaf b (told t) cl dv st) = played (tell b t cl (λ e t′ → dv e (told t′)) (λ t′ → st (told t′)))
  takes _ = pure false

  world : O.Driver R ℓ
  world = record
    { Cold   = Source
    ; Leaf   = Leaf Made
    ; M      = M
    ; pure   = pure
    ; _>>=_  = _>>=_
    ; fix    = fix
    ; get    = get
    ; put    = put
    ; tells  = tells
    ; tears  = tears
    ; begins = begins
    ; takes  = takes
    }

  module Loop = O.Run world

  -- The loop entered from outside any cascade: a leaf pushed.
  pulse : List ℕ → M ⊤
  pulse π = Loop.drive (Loop.pulse π)

  subscribe : Obs Source [] R → M ⊤
  subscribe o = entry (drain pulse) (Loop.subscribe o)
