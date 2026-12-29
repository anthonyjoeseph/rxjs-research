{-# OPTIONS --safe --guardedness #-}

-- THE PROGRAM'S OWN RECORD (`Top`): its table and its elaboration's
-- at one cut, corresponding, with what a closed program adds.  The
-- elaboration is subscribed where the top's plumbing subscribes it
-- (`core₀`); the plumbing itself is no table's concern, since it keeps
-- the core's instants and shows its rows in order (`simultaneous.CoreRows`).
module simultaneous.TableTop where

open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; tick; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.Budget using (Budget; Run; Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The tables of a closed program and its elaboration

Plain : ∀ {A} → Budget → Obs Timeline [] A → Table A
Plain n o = Tab n o [] root

At : ∀ {A} → Budget → Obs Timeline [] (IE A) → Pos → Table (IE A)
At n e p = Tab n e [] p

-- Where the top subscribes the program: the completing connect's source,
-- in the merge's first lane.
core₀ : Pos
core₀ = root ⊕ (ix 0 ∷ ix 1 ∷ ix 1 ∷ [])

-- THE RECORD: the program's at the root, hearing nothing, no hot in
-- scope, each row's image at the row's tick.
record Top {A} (n : Budget) (o : Obs Timeline [] A) (e : Obs Timeline [] (IE A)) (p : Pos) : Set₁ where
  constructor topOf
  field
    rel   : Rel (Plain n o) (At n e p) (Run n o [] root) (Run n e [] p) root p
    deaf  : ∀ {m} → ¬ Rel.Hd rel m
    ticks : ∀ {k e} → TR (Plain n o) k e → Unpinned e → ¬ Rel.Late rel k → tick (Rel.φ rel k) ≡ tick k
