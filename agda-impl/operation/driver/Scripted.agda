{-# OPTIONS --safe --guardedness #-}

-- THE LIVE DRIVER'S OTHER WORLD: a model of `IO`, for proofs.  The driver
-- is the one Haskell runs (`operation.Live`), line for line; here its
-- cells are any memory that behaves as memory does (`Memory`), its lock a
-- flag, its fixpoint fuel, and each cold plays a script.
--
-- WHY A SCRIPT IS ENOUGH.  A cold reaches the machine only through what it
-- is handed: it sends, and it asks whether its observer is closed.  So
-- whatever a live cold did in a run, for whatever reason, is a script: what
-- it sent during its subscription, and what it sent at each arrival after.
-- A program is given a script for every place a cold may be subscribed, so
-- a run where two subscriptions are answered differently is one of these.
--
-- Between arrivals the world's clock picks who is next, the script keyed
-- least; what a cold sends sits where its script has it (`place`), which
-- for a recorded run is where the driver counted it to be.  A cold asks
-- before it sends, as one that did not would only be ignored.
module operation.driver.Scripted where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Level using () renaming (suc to lsuc; zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import denotation.Events using (Timeline; fixed; seat; tape; ended; Frame; Frame∞; From∞; done; emit; stall; close)
  renaming (ending to endingᵀ)
open import denotation.Position using (Pos; root; Root; ix; last; tick; nested; _▸_)
open import operation.Key using (Key; after; _<ᴷ_)
open import operation.Live using (Inbox; keeps; Leaf; made; owed; Host; module World) renaming (done to doneᴸ; over to overᴸ)
open import operation.driver.Pure using (PureObs; Tape; play; ending; over; due; rest; opening; module Machine)
import operation.Leaves as Leaves
import operation.Observable as O

------------------------------------------------------------------------
-- Memory

-- What is asked of a cell: it holds what was last written to it; writing
-- one leaves every other alone; and a new one is none of those in use.
record Memory : Set₂ where
  field
    Mem   : Set₁
    Ref   : Set → Set
    blank : Mem
    size  : Mem → ℕ
    at    : ∀ {A} → Ref A → ℕ
    new   : ∀ {A} → A → Mem → Ref A × Mem
    read  : ∀ {A} → Ref A → Mem → A
    write : ∀ {A} → Ref A → A → Mem → Mem

    new-at     : ∀ {A} (a : A) m → at (proj₁ (new a m)) ≡ size m
    new-size   : ∀ {A} (a : A) m → size (proj₂ (new a m)) ≡ suc (size m)
    new-read   : ∀ {A} (a : A) m → read (proj₁ (new a m)) (proj₂ (new a m)) ≡ a
    new-else   : ∀ {A B} (a : A) m (r : Ref B) → at r < size m → read r (proj₂ (new a m)) ≡ read r m
    write-size : ∀ {A} (r : Ref A) a m → size (write r a m) ≡ size m
    write-read : ∀ {A} (r : Ref A) a m → read r (write r a m) ≡ a
    write-else : ∀ {A B} (r : Ref A) a m (r′ : Ref B) → at r ≢ at r′ → read r′ (write r a m) ≡ read r′ m

------------------------------------------------------------------------
-- A cold that plays a script

-- What the world keeps of one: where it was subscribed, where what it
-- last sent sits, and what is left of its script.
record Script (A : Set) : Set where
  constructor script
  field
    from : Pos
    put  : Pos
    left : Tape A

-- Whether its next step is of its subscription's own burst.
early : ∀ {A} → Script A → Bool
early (script p _ t) with due t
... | just κ  = κ <ᴷ after p
... | nothing = false

private
  sorted : ∀ {A} → Timeline A → Timeline A ⊎ A
  sorted (fixed m)   = inj₁ (fixed m)
  sorted (endingᵀ a) = inj₂ a

module Scripted (V : Memory) (R : Set) where
  open Memory V using (Mem; Ref; new; read; write)

  Made : Set → Set
  Made A = Ref (Inbox Script A)

  module Liveᴹ = O.Shape Timeline (Leaf Made)
  open Liveᴹ using (Conf; Shown; ⟨_,_,_,_⟩; top; doneS; absorbed; Poke; leaf; poke)

  ------------------------------------------------------------------------
  -- The run as a value

  record Sim : Set₁ where
    constructor sim
    field
      conf : Conf R
      mem  : Mem
      held : Bool
      rows : Shown R
      fuel : ℕ

  record Mˢ (X : Set) : Set₁ where
    no-eta-equality
    pattern
    constructor act
    field on : Sim → X × Sim

  open Mˢ using (on)

  still : ∀ {X : Set} → X → Mˢ X
  still x = act λ s → x , s

  infixl 1 _then_
  _then_ : ∀ {X Y : Set} → Mˢ X → (X → Mˢ Y) → Mˢ Y
  m then f = act λ s → on (f (proj₁ (on m s))) (proj₂ (on m s))

  -- A loop tied with fuel, a unit spent at each turn.
  private
    paid : ∀ {X : Set} → (X → Mˢ ⊤) → X → ℕ → Sim → ⊤ × Sim
    paid g x zero    s = tt , s
    paid g x (suc m) s = on (g x) (sim (Sim.conf s) (Sim.mem s) (Sim.held s) (Sim.rows s) m)

  spin : ∀ {X : Set} → ℕ → ((X → Mˢ ⊤) → X → Mˢ ⊤) → X → Mˢ ⊤
  spin zero    f x = still tt
  spin (suc n) f x = act λ s → paid (f (spin n f)) x (Sim.fuel s) s

  tied : ∀ {X : Set} → ((X → Mˢ ⊤) → X → Mˢ ⊤) → X → Mˢ ⊤
  tied f x = act λ s → on (spin (Sim.fuel s) f x) s

  reads : ∀ {X : Set} → (Conf R → Mˢ X) → Mˢ X
  reads f = act λ s → on (f (Sim.conf s)) s

  sets : Conf R → Mˢ ⊤
  sets k = act λ s → tt , sim k (Sim.mem s) (Sim.held s) (Sim.rows s) (Sim.fuel s)

  shown : Shown R → Mˢ ⊤
  shown r = act λ s → tt , sim (Sim.conf s) (Sim.mem s) (Sim.held s) (Sim.rows s ++ r) (Sim.fuel s)

  cell : ∀ {A} → A → Mˢ (Ref A)
  cell a = act λ s → proj₁ (new a (Sim.mem s)) , sim (Sim.conf s) (proj₂ (new a (Sim.mem s))) (Sim.held s) (Sim.rows s) (Sim.fuel s)

  load : ∀ {A} → Ref A → Mˢ A
  load r = act λ s → read r (Sim.mem s) , s

  store : ∀ {A} → Ref A → A → Mˢ ⊤
  store r a = act λ s → tt , sim (Sim.conf s) (write r a (Sim.mem s)) (Sim.held s) (Sim.rows s) (Sim.fuel s)

  -- The lock: taken already, an entry runs as it is; else what follows
  -- runs before it is let go.
  private
    holds : Bool → Sim → Sim
    holds h s = sim (Sim.conf s) (Sim.mem s) h (Sim.rows s) (Sim.fuel s)

    entered : ∀ {X : Set} → Mˢ ⊤ → Mˢ X → Bool → Sim → X × Sim
    entered leaving m true  s = on m s
    entered leaving m false s = proj₁ x , holds false (proj₂ (on leaving (proj₂ x)))
      where x = on m (holds true s)

  entry : ∀ {X : Set} → Mˢ ⊤ → Mˢ X → Mˢ X
  entry leaving m = act λ s → entered leaving m (Sim.held s) s

  ------------------------------------------------------------------------
  -- A script played

  -- One step: a value or a completion sent, unless its observer is
  -- closed; a stall or a frame's close passed in silence.
  turn : ∀ {A} → Made A → (Maybe A → Mˢ ⊤) → Mˢ Bool → Mˢ ⊤
  turn {A} r send closed = load r then λ b → go (Script.from (Inbox.own b)) (Script.left (Inbox.own b))
    where
      -- The script moved on, what it sends next sitting at `q`.
      moves : Pos → Pos → Tape A → Mˢ ⊤
      moves p q t = load r then λ b → store r (keeps (script p q t) b)

      plays : ∀ {t} → Pos → ℕ → Root → ℕ → Frame A t → Bool → Mˢ ⊤
      plays p τ u i fr         true  = moves p p over
      plays p τ u i (emit a k) false = moves p (u ▸ ix i) (play τ u (suc i) _ k) then λ _ → send (just a)
      plays p τ u i (stall k)  false = moves p p (play τ u (suc i) _ (Frame∞.force k))
      plays p τ u i (close k)  false = moves p p (rest τ (u ▸ last) (From∞.force k))

      go : Pos → Tape A → Mˢ ⊤
      go p over              = still tt
      go p (ending e)        = moves p e over then λ _ → send nothing
      go p (play τ u i t fr) = closed then plays p τ u i fr

  -- Its subscription: every step of its burst, one after another.
  bursts : ∀ {A} → Made A → (Maybe A → Mˢ ⊤) → Mˢ Bool → (⊤ → Mˢ ⊤) → ⊤ → Mˢ ⊤
  bursts r send closed self _ = load r then λ b → if early (Inbox.own b) then (turn r send closed then self) else still tt

  starts : ∀ {A} → Timeline A → Made A → (Maybe A → Mˢ ⊤) → Mˢ Bool → Mˢ ⊤
  starts c r send closed = tied (bursts r send closed) tt

  host : Host R (lsuc lzero)
  host = record
    { Source = Timeline
    ; Cold   = Timeline
    ; sort   = sorted
    ; Own    = Script
    ; Ref    = Ref
    ; M      = Mˢ
    ; pure   = still
    ; _>>=_  = _then_
    ; fix    = tied
    ; get    = reads
    ; put    = sets
    ; tells  = shown
    ; new    = cell
    ; read   = load
    ; write  = store
    ; entry  = entry
    ; fresh  = λ x p → script p p (opening (seat x p) (tape x p))
    ; start  = starts
    ; stop   = λ o → o , still tt
    ; place  = λ o _ → Script.put o
    }

  module Live = World host
  open Live using (module Loop)

  ------------------------------------------------------------------------
  -- The world's clock

  -- What a leaf has yet to play, its cell read.
  view : Mem → ∀ {A} → Leaf Made A → Tape A
  view m (made r)   = Script.left (Inbox.own (read r m))
  view m (owed a e) = opening e (tape (endingᵀ a) e)
  view m (doneᴸ e)  = play (tick e) (nested e) 1 0 (close ended)
  view m overᴸ      = over

  viewed : Mem → Conf R → Machine.Conf R
  viewed m k = Machine.⟨ Machine.top , Leaves.Read.st Timeline (λ {A} → view m {A}) (Liveᴹ.plug (Conf.ctx k) (Conf.foc k)) , Machine.absorbed , Conf.pos k ⟩

  -- A started cold's next step, taken from outside the machine; an
  -- instant's end is none of the clock's.
  wakes : List ℕ → Poke R → Mˢ ⊤
  wakes π (leaf _ (made r) _ _ _) = turn r (Live.send Live.pulse r π) (Live.asks Loop.ask π)
  wakes π _                       = still tt

  -- The script whose next step is keyed least goes next, while any is
  -- left.
  goes : (⊤ → Mˢ ⊤) → Conf R → Maybe (List ℕ × Key) → Mˢ ⊤
  goes self k nothing        = still tt
  goes self k (just (π , _)) = wakes π (poke π k) then self

  clocks : (⊤ → Mˢ ⊤) → ⊤ → Mˢ ⊤
  clocks self _ = act λ s → on (goes self (Sim.conf s) (Machine.ready (viewed (Sim.mem s) (Sim.conf s)))) s

  clock : ⊤ → Mˢ ⊤
  clock = tied clocks

  -- What a live run shows of a program, with fuel: subscribed, then every
  -- arrival its scripts hold.
  lived : ℕ → PureObs [] R → Shown R
  lived n o = Sim.rows (proj₂ (on (Live.subscribe o then clock) (sim ⟨ top , doneS , absorbed , root ⟩ (Memory.blank V) false [] n)))
