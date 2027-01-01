{-# OPTIONS --safe --guardedness #-}

-- THE PURE DRIVER of `operation.Observable`: colds are timelines, and the
-- run is a value.  A started cold keeps the frame it plays — the cascade
-- it sits in, its next index — or the completion it owes; that is its
-- mark's key.  A frame's later frames are the same leaf, rekeyed under
-- the timer cascade `denotation.EmissionSet` places them in.  So the
-- driver keeps no timers, no turns, no depths: the run's time is the tick
-- of the position it is at.
--
-- Its monad is state over `Sim`: the configuration, the clock, the rows
-- shown, and the fuel `fix` spends.  `step` is `operation.Observable`'s
-- own `Run.taken`, run on a blank `Sim` and read back (`seen`).
module operation.driver.Pure where


open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Level using () renaming (suc to lsuc; zero to lzero)

open import Tree using (Obs)
import operation.Observable as O
open import denotation.Events using (Timeline; seat; tape; ML; Burst; Burst∞; ML∞; From; Frame; Frame∞; From∞; done; quiet; at; emit; stall; close)
open import denotation.Position using (Time; Pos; ix; last; root; tick; Root; nested; fired; _▸_; tickᴿ; _⊕_)
open import operation.Key using (Key) renaming (at to atᴷ)

------------------------------------------------------------------------
-- Observing a run

-- `R` is the type the root observes.
module Pure (R : Set) where
  -- How the record of a run ends.
  data End : Set where
    finished : End
    dry      : End
    cutOff   : Time → End

  stalls : ∀ {A} → Burst∞ A
  stalls .Burst∞.force = stall stalls

  ending : ∀ {A} → End → ML A
  ending finished   = done
  ending dry        = quiet
  ending (cutOff t) = at t (stall stalls)

  sameFrame : ∀ {A} → Bool → Burst A → Burst A → Burst A
  sameFrame true  b _ = b
  sameFrame false _ c = c

  mutual
    -- The record, from a frame at tick t whose values so far are out.
    frames : ∀ {A} → List (Time × A) → End → ML A
    frames []             e = ending e
    frames ((t , a) ∷ xs) e = at t (emit a (within t xs e))

    within : ∀ {A} → Time → List (Time × A) → End → Burst∞ A
    within t xs e .Burst∞.force = inFrame t xs e

    inFrame : ∀ {A} → Time → List (Time × A) → End → Burst A
    inFrame t []               (cutOff c) = sameFrame (c ≡ᵇ t) (stall stalls) (close (later (ending (cutOff c))))
    inFrame t []               e          = close (later (ending e))
    inFrame t ((t′ , a) ∷ xs) e          = sameFrame (t′ ≡ᵇ t) (emit a (within t xs e)) (close (later (frames ((t′ , a) ∷ xs) e)))

    later : ∀ {A} → ML A → ML∞ A
    later m .ML∞.force = m

-- What a started cold keeps: the frame it plays, from the tick it was
-- subscribed at, at root `u`, its next index; the completion it owes
-- at a position; or nothing more.
data Tape (A : Set) : Set₁ where
  play   : Time → Root → ℕ → (t : Time) → Frame A t → Tape A
  ending : Pos → Tape A
  over   : Tape A

due : ∀ {A} → Tape A → Maybe Key
due (play τ u i t fr) = just (atᴷ (u ▸ ix i))
due (ending e)        = just (atᴷ e)
due over              = nothing

-- What it shows when due: a frame's value or its end; a stall or a
-- frame's close shows nothing.
peek : ∀ {A} → Tape A → Maybe (Maybe A)
peek (play τ u i t (emit a k)) = just (just a)
peek (play τ u i t _)          = nothing
peek (ending e)                = just nothing
peek over                      = nothing

-- After a frame ending at `e`: a completion owed, nothing, or the next
-- frame, under a cascade at its tick.
rest : ∀ {A t} → Time → Pos → From A t → Tape A
rest τ e done        = ending e
rest τ e quiet       = over
rest τ e (at t _ fr) = play τ (fired (τ + t) e) 0 t fr

-- A timeline subscribed at `p`: frame 0 played in place, or its frames
-- after it.
opening : ∀ {A} → Pos → From A 0 → Tape A
opening p (at zero _ b) = play (tick p) (nested p) 0 0 b
opening p m             = rest (tick p) (p ⊕ [ last ]) m

-- A program the pure runtime runs: colds are timelines.
PureObs : List Set → Set → Set₁
PureObs = Obs Timeline

module Machine = O.Engine Timeline Tape due peek
open Machine using (Conf; Stepped; Shown; Poke; gone; leaf; nx; cp; turn; load; top; doneS; absorbed; ⟨_,_,_,_⟩)
  renaming (step to stepᴹ)

module Driver (R : Set) where
  open Pure R using (End; finished; cutOff; frames) renaming (dry to dryᴱ)

  data Step : Set₁ where
    silent   : Time → Conf R → Step
    value    : Time → Pos → R → Conf R → Step
    complete : Pos → Step
    drained  : Step

  ------------------------------------------------------------------------
  -- The world, as a value

  record Sim : Set₁ where
    constructor sim
    field
      conf  : Conf R
      clock : Time
      rows  : Shown R
      fuel  : ℕ

  -- An action on the world.  A record, so that two copies of this module
  -- compare their monads by name.
  record Mᴾ (X : Set) : Set₁ where
    no-eta-equality
    pattern
    constructor act
    field on : Sim → X × Sim

  open Mᴾ using (on)

  -- The configuration replaced, at a time.
  set : Time → Conf R → Mᴾ Bool
  set t k = act λ s → true , sim k t (Sim.rows s) (Sim.fuel s)

  still : ∀ {X : Set} → X → Mᴾ X
  still x = act λ s → x , s

  -- A leaf's turn: a leaf gone or torn down stops; a completion owed is
  -- delivered; a closed leaf stops; else its frame's next value delivered,
  -- a stall skipped, a close rekeying it to its next frame.
  plays : Poke R → Mᴾ Bool
  plays gone = still false
  plays (leaf true (ending e) cl dv st) = set (tick e) (dv cp over false e)
  plays (leaf false l cl dv st) = set 0 (st over)
  plays (leaf true l true dv st) = set 0 (st over)
  plays (leaf true (play τ u i t (emit a k)) false dv st) =
    set (tickᴿ u) (dv (nx a) (play τ u (suc i) t k) true (u ▸ ix i))
  plays (leaf true (play τ u i t (stall k)) false dv st) = set (tickᴿ u) (st (play τ u (suc i) t (Frame∞.force k)))
  plays (leaf true (play τ u i t (close k)) false dv st) = set (tickᴿ u) (st (rest τ (u ▸ last) (From∞.force k)))
  plays (leaf true over false dv st) = set 0 (st over)

  -- The time a step showing rows is at: its first row's.
  stamp : Shown R → Time → Time
  stamp []            t = t
  stamp ((p , _) ∷ _) t = tick p

  -- The loop tied with fuel: a call past it does nothing.
  spin : ∀ {X : Set} → ℕ → ((X → Mᴾ ⊤) → X → Mᴾ ⊤) → X → Mᴾ ⊤
  spin zero    f x = still tt
  spin (suc n) f x = f (spin n f) x

  -- A timeline is never pushed (`takes`) and never stopped (`tears`): it
  -- is played where it is due.
  world : O.Driver R (lsuc lzero)
  world = record
    { Cold   = Timeline
    ; Leaf   = Tape
    ; due    = due
    ; peek   = peek
    ; M      = Mᴾ
    ; pure   = still
    ; _>>=_  = λ m f → act λ s → on (f (proj₁ (on m s))) (proj₂ (on m s))
    ; fix    = λ f x → act λ s → on (spin (Sim.fuel s) f x) s
    ; get    = λ f → act λ s → on (f (Sim.conf s)) s
    ; put    = λ k → act λ s → tt , sim k (tick (Conf.pos k)) (Sim.rows s) (Sim.fuel s)
    ; tells  = λ r → act λ s → tt , sim (Sim.conf s) (stamp r (Sim.clock s)) (Sim.rows s ++ r) (Sim.fuel s)
    ; tears  = λ _ → still tt
    ; begins = λ x p k _ _ → act λ s → tt , sim (k (opening (seat x p) (tape x))) (tick p) (Sim.rows s) (Sim.fuel s)
    ; plays  = plays
    ; takes  = λ _ → still false
    }

  module Loop = O.Run world

  -- Nothing run yet, with fuel.
  blank : ℕ → Sim
  blank n = sim ⟨ top , doneS , absorbed , root ⟩ 0 [] n

  -- A step's outcome, read off the world after it.
  outcome : Shown R → Time → Conf R → Step
  outcome []               t k = silent t k
  outcome ((p , nx a) ∷ _) t k = value t p a k
  outcome ((p , cp) ∷ _)   t k = complete p

  seen : Bool × Sim → Step
  seen (false , _) = drained
  seen (true , s)  = outcome (Sim.rows s) (Sim.clock s) (Sim.conf s)

  took : Stepped R → Step
  took x = seen (on (Loop.taken (λ _ → still tt) x) (blank 0))

  played : Poke R → Step
  played pk = took (turn pk)

  step : Conf R → Step
  step c = took (stepᴹ c)

  ------------------------------------------------------------------------
  -- The run, read a step at a time up to a horizon

  record Read : Set where
    constructor read
    field
      marks   : List Pos
      log     : List (Time × R)
      endedAs : End

  noted : Pos → Time × R → Read → Read
  noted p x r = read (p ∷ Read.marks r) (x ∷ Read.log r) (Read.endedAs r)

  later : Time → Time → Time
  later c t = if c <ᵇ t then t else c

  -- `c` the last time seen; a step past the horizon cuts the run there.
  reading : Time → ℕ → Time → Conf R → Read
  reading h zero    c k = read [] [] (cutOff c)
  reading h (suc n) c k with step k
  ... | silent t k′    = if h <ᵇ t then read [] [] (cutOff c) else reading h n (later c t) k′
  ... | value t p a k′ = if h <ᵇ t then read [] [] (cutOff c) else noted p (t , a) (reading h n t k′)
  ... | complete p     = read [ p ] [] finished
  ... | drained        = read [] [] dryᴱ

  prefix : ℕ → Time → PureObs [] R → ML R
  prefix n h o = frames (Read.log r) (Read.endedAs r)
    where r = reading h n 0 (load o)

-- THE PURE SEMANTICS: a program's first n steps up to tick h.
run : ∀ {R} → ℕ → Time → PureObs [] R → ML R
run {R} = Driver.prefix R
