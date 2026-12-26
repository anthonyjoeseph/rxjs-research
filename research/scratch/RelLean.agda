{-# OPTIONS --safe --guardedness #-}

-- RESEARCH SCRATCH (question 4): FIELDS OF `simultaneous.TableCorr.Rel`
-- THAT NO FORMER NEEDS TO SUPPLY.  Not wired to Main.
--
-- `bk` lists the plain rows a position images, and its one reader
-- (`simultaneous.RootErasure`, `bk-few`) asks only that an own row be in
-- the list.  A cut's table is finite, so its positions are such a list
-- for every image at once: any record's `bk` can be replaced by them
-- (`rebk`), and no former has to track preimages.  `pb-few` is read the
-- same way, with the row in hand (`pb-rows`).
module scratch.RelLean where

open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)

import quickcheck.Tabled as Tb
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableCorr using (Rel; keys; in-keys)

-- Any record, its preimages listed off the table alone.
rebk : ∀ {A Sp P Q s s*} → Rel {A} Sp P Q s s* → Rel {A} Sp P Q s s*
rebk {P = P} R = record R { bk = λ N _ → keys (P N) ; in-bk = λ x _ _ → in-keys x }

-- What `pb-few` is read for, with the placed row in hand: no `Put`
-- is consulted.
pb-rows : ∀ {A : Set} (P : ℕ → Maybe (Tb.Listed A)) (Put : ℕ → Pos → Pos → Set) N l
        → Σ (List Pos) λ ks → ∀ {k} {e : Ev A} → TR (P N) k e → Put N k l → k ∈ ks
pb-rows P Put N l = keys (P N) , λ x _ → in-keys x
