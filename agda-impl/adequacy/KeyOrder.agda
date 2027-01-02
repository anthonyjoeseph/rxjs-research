{-# OPTIONS --safe --guardedness #-}

-- THE RUN IN KEY ORDER: the machine stepped with every tape keyed
-- (`operation.driver.Pure`'s `Machine`), a tape's turn taken where its
-- key is the least.  This is the order the emission set is read in, so
-- it is the one the simulation (`adequacy.Simulation`) is stated over.
-- The loop itself is pushed its tapes' values; that it shows the same
-- rows is `adequacy.Driven`.
module adequacy.KeyOrder where

open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)

open import denotation.Events using (seat; tape)
open import denotation.Position using (Time; Pos; tick)
open import operation.driver.Pure using (module Machine; module World; opening)
open Machine using (Conf; Stepped; Shown; Poke; nx; cp; moved; starting; turn; quiet) renaming (step to stepᴹ)

module Driver (R : Set) where
  open World R using (deliver)

  data Step : Set₁ where
    silent   : Time → Conf R → Step
    value    : Time → Pos → R → Conf R → Step
    complete : Pos → Step
    drained  : Step

  -- The time a step showing rows is at: its first row's.
  stamp : Shown R → Time → Time
  stamp []            t = t
  stamp ((p , _) ∷ _) t = tick p

  -- A step's outcome, read off what it showed.
  outcome : Shown R → Time → Conf R → Step
  outcome []               t k = silent t k
  outcome ((p , nx a) ∷ _) t k = value t p a k
  outcome ((p , cp) ∷ _)   t k = complete p

  private
    turned : Maybe (Time × Conf R) → Step
    turned nothing        = drained
    turned (just (t , k)) = silent t k

  -- A tape's turn.
  played : Poke R → Step
  played pk = turned (deliver pk)

  took : Stepped R → Step
  took (moved k s t)    = outcome s (stamp s (tick (Conf.pos k))) k
  took (starting x p k) = silent (tick p) (k (opening (seat x p) (tape x p)))
  took (turn pk)        = played pk
  took quiet            = drained

  step : Conf R → Step
  step c = took (stepᴹ c)
