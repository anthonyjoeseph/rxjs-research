{-# OPTIONS --safe --guardedness #-}

-- THE PURE DRIVER of `operation.Observable`: colds are timelines, the
-- world is a value, and every value a timeline makes is PUSHED into the
-- machine, as a live cold's is.
--
-- A started cold keeps its tape: the frame it plays — the cascade it sits
-- in, its next index — or the completion it owes.  The machine never asks
-- a tape when it is due.  A timeline's first frame is pushed from inside
-- its subscription, a value at a time, the machine run on between them;
-- every later one by the world's clock (`events`), once the machine has
-- nothing left to run: the tape whose next step is keyed least.
--
-- Its monad is state over `Sim`: the configuration, the latest time
-- seen, the rows shown, and the fuel every turn of a loop spends.
module operation.driver.Pure where


open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Level using () renaming (suc to lsuc; zero to lzero)
open import Relation.Nullary using (does)

open import Tree using (Obs)
import operation.Observable as O
open import denotation.Events using (Timeline; fixed; seat; tape; ML; Burst; Burst∞; ML∞; From; Frame; Frame∞; From∞; done; quiet; at; emit; stall; close)
  renaming (ending to endingᵀ)
open import denotation.Position using (Time; Pos; ix; last; root; tick; Root; nested; fired; _▸_; tickᴿ; _⊕_; instant; _≟ⁱ_)
open import operation.Key using (Key; after; never) renaming (at to atᴷ)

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

-- Where a tape's next step sits: the world's clock reads it, the machine
-- does not.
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

-- The machine with every tape keyed: the order the world's clock goes
-- by, and the one a proof steps in (`adequacy.KeyOrder`).  The loop runs
-- the same states with no tape keyed (`World.world`).
module Machine = O.Engine Timeline Tape due peek
open Machine using (Conf; Shown; Poke; gone; leaf; nx; cp; load; top; doneS; absorbed; ⟨_,_,_,_⟩; plug; dirs; spot; poke; found; leafM)

module World (R : Set) where
  open Pure R using (End; finished; dry; cutOff; frames)

  -- A tape's turn: a leaf gone has none; a completion owed is delivered;
  -- a leaf torn down or closed is over; else its frame's next value is
  -- delivered, a stall skipped, a close rekeying it to its next frame.
  -- With it, the time it is at.
  deliver : Poke R → Maybe (Time × Conf R)
  deliver gone = nothing
  deliver (leaf true (ending e) cl dv st) = just (tick e , dv cp over false e)
  deliver (leaf false l cl dv st) = just (0 , st over)
  deliver (leaf true l true dv st) = just (0 , st over)
  deliver (leaf true (play τ u i t (emit a k)) false dv st) =
    just (tickᴿ u , dv (nx a) (play τ u (suc i) t k) true (u ▸ ix i))
  deliver (leaf true (play τ u i t (stall k)) false dv st) = just (tickᴿ u , st (play τ u (suc i) t (Frame∞.force k)))
  deliver (leaf true (play τ u i t (close k)) false dv st) = just (tickᴿ u , st (rest τ (u ▸ last) (From∞.force k)))
  deliver (leaf true over false dv st) = just (0 , st over)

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

  later : Time → Time → Time
  later c t = if c <ᵇ t then t else c

  still : ∀ {X : Set} → X → Mᴾ X
  still x = act λ s → x , s

  infixl 1 _then_
  _then_ : ∀ {X Y : Set} → Mᴾ X → (X → Mᴾ Y) → Mᴾ Y
  m then f = act λ s → on (f (proj₁ (on m s))) (proj₂ (on m s))

  reads : ∀ {X : Set} → (Conf R → Mᴾ X) → Mᴾ X
  reads f = act λ s → on (f (Sim.conf s)) s

  -- The configuration replaced, at a time.
  set : Time → Conf R → Mᴾ ⊤
  set t k = act λ s → tt , sim k (later (Sim.clock s) t) (Sim.rows s) (Sim.fuel s)

  latest : Shown R → Time → Time
  latest []            t = t
  latest ((p , _) ∷ r) t = latest r (later t (tick p))

  -- A loop tied with fuel, a unit spent at each turn: a turn past it
  -- does nothing.
  private
    paid : ∀ {X : Set} → (X → Mᴾ ⊤) → X → ℕ → Sim → ⊤ × Sim
    paid g x zero    s = tt , s
    paid g x (suc m) s = on (g x) (sim (Sim.conf s) (Sim.clock s) (Sim.rows s) m)

  spin : ∀ {X : Set} → ℕ → ((X → Mᴾ ⊤) → X → Mᴾ ⊤) → X → Mᴾ ⊤
  spin zero    f x = still tt
  spin (suc n) f x = act λ s → paid (f (spin n f)) x (Sim.fuel s) s

  tied : ∀ {X : Set} → ((X → Mᴾ ⊤) → X → Mᴾ ⊤) → X → Mᴾ ⊤
  tied f x = act λ s → on (spin (Sim.fuel s) f x) s

  -- A key in a position's instant.
  within : Pos → Maybe Key → Bool
  within p (just (atᴷ q)) = does (instant q ≟ⁱ instant p)
  within p _              = false

  -- A live leaf whose next step is in the instant of its subscription
  -- at `p`: still in its first frame.
  sync : Pos → Poke R → Bool
  sync p gone                = false
  sync p (leaf b l cl dv st) = b ∧ within p (due l)

  -- A timeline's first frame pushed, a step at a time, the machine run
  -- on after each (`pulse`).  The value an instant's end owes is no part
  -- of a first frame: the clock pushes it.
  bursts : ∀ {A} → Timeline A → Bool
  bursts (fixed _)   = true
  bursts (endingᵀ _) = false

  burst : Pos → List ℕ → (List ℕ → Mᴾ ⊤) → (⊤ → Mᴾ ⊤) → ⊤ → Mᴾ ⊤
  burst p π pulse self tt = reads λ k → if sync p (poke π k) then (pulse π then λ _ → self tt) else still tt

  begins : ∀ {A} → Timeline A → Pos → (Tape A → Conf R) → (List ℕ → Mᴾ ⊤) → (List ℕ → Mᴾ Bool) → Mᴾ ⊤
  begins x p k pulse ask =
    set (tick p) k′ then λ _ → if bursts x then tied (burst p (spot k′) pulse) tt else still tt
    where k′ = k (opening (seat x p) (tape x))

  takes : Poke R → Mᴾ Bool
  takes pk with deliver pk
  ... | nothing      = still false
  ... | just (t , k) = set t k then λ _ → still true

  -- No tape is the machine's to play (`plays`), and none is stopped
  -- (`tears`): a tape torn down is passed over when its turn comes.
  world : O.Driver R (lsuc lzero)
  world = record
    { Cold   = Timeline
    ; Leaf   = Tape
    ; due    = λ _ → nothing
    ; peek   = λ _ → nothing
    ; M      = Mᴾ
    ; pure   = still
    ; _>>=_  = _then_
    ; fix    = tied
    ; get    = reads
    ; put    = λ k → set (tick (Conf.pos k)) k
    ; tells  = λ r → act λ s → tt , sim (Sim.conf s) (latest r (Sim.clock s)) (Sim.rows s ++ r) (Sim.fuel s)
    ; tears  = λ _ → still tt
    ; begins = begins
    ; plays  = λ _ → still false
    ; takes  = takes
    }

  module Loop = O.Run world

  ------------------------------------------------------------------------
  -- The world's clock

  -- The tape whose next step is keyed least, by its leaf's path, once
  -- the machine has nothing of its own left to run.
  queue : Conf R → Maybe (List ℕ × Key)
  queue ⟨ c , s , m , p ⟩ with Machine.search top (plug c s)
  ... | just (found (_ , _ , c′ , _) leafM k) = just (dirs c′ , k)
  ... | _                                     = nothing

  -- Each tape's turn pushed as it comes due, while the clock allows.
  events : (Key → Bool) → (⊤ → Mᴾ ⊤) → ⊤ → Mᴾ ⊤
  events ok self tt = reads λ k → turn (queue k)
    where
      turn : Maybe (List ℕ × Key) → Mᴾ ⊤
      turn nothing        = still tt
      turn (just (π , d)) = if ok d then (Loop.drive (Loop.pulse π) then λ _ → self tt) else still tt

  -- Nothing run yet, with fuel.
  blank : ℕ → Sim
  blank n = sim ⟨ top , doneS , absorbed , root ⟩ 0 [] n

  -- The world after a program's run: subscribed, then every event the
  -- clock allows.
  ended : (Key → Bool) → ℕ → PureObs [] R → Sim
  ended ok n o = proj₂ (on (Loop.subscribe o then λ _ → tied (events ok) tt) (blank n))

  ------------------------------------------------------------------------
  -- The run, read up to a horizon

  tickᴷ : Key → Time
  tickᴷ (atᴷ p)   = tick p
  tickᴷ (after p) = tick p
  tickᴷ never     = 0

  -- The values shown, each at its tick, up to the root's completion.
  log : Shown R → List (Time × R)
  log []                = []
  log ((p , nx a) ∷ rs) = (tick p , a) ∷ log rs
  log ((p , cp) ∷ rs)   = []

  over? : Shown R → Bool
  over? []                = false
  over? ((p , nx a) ∷ rs) = over? rs
  over? ((p , cp) ∷ rs)   = true

  -- How it ended: completed; nothing left to come; or cut, by the fuel or
  -- the horizon, at the latest time seen.
  endOf : Sim → End
  endOf s with over? (Sim.rows s) | Sim.fuel s | queue (Sim.conf s)
  ... | true  | _     | _       = finished
  ... | false | suc _ | nothing = dry
  ... | false | _     | _       = cutOff (Sim.clock s)

  prefix : ℕ → Time → PureObs [] R → ML R
  prefix n h o = frames (log (Sim.rows s)) (endOf s)
    where s = ended (λ d → not (h <ᵇ tickᴷ d)) n o

-- THE PURE SEMANTICS: a program's run up to tick h, with fuel n.
run : ∀ {R} → ℕ → Time → PureObs [] R → ML R
run {R} = World.prefix R
