{-# OPTIONS --safe --guardedness #-}

-- THE PROGRAM'S OWN RECORD (`Top`): its tables and its elaboration's at
-- every cut, corresponding, with what a closed program adds.  The
-- elaboration is subscribed where the top's plumbing subscribes it
-- (`core₀`); the plumbing itself is no table's concern, since it keeps
-- the core's instants and shows its rows in order (`simultaneous.CoreRows`).
module simultaneous.TableTop where

open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; tick; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC)
open import simultaneous.Overrun using (Over)
open import simultaneous.TableCorr using (Rel; module Rel; Every)
open import simultaneous.TableKit using (TR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The tables of one closed program and its elaboration

Plain : ∀ {A} → ℕ → Obs Timeline [] A → ℕ → Maybe (Tb.Listed A)
Plain n o N = listC (3 + N) n o [] root

At : ∀ {A} → ℕ → Obs Timeline [] (IE A) → Pos → ℕ → Maybe (Tb.Listed (IE A))
At n e p N = listC (3 + N) n e [] p

-- Where the top subscribes the program: the completing connect's source,
-- in the merge's first lane.
core₀ : Pos
core₀ = root ⊕ (ix 0 ∷ ix 1 ∷ ix 1 ∷ [])

-- THE RECORD: the program's at the root, hearing nothing, no hot in
-- scope, each row's image at the row's tick.
record Top {A} (n : ℕ) (o : Obs Timeline [] A) (e : Obs Timeline [] (IE A)) (p : Pos) : Set₁ where
  constructor topOf
  field
    rel   : Rel Every (Plain n o) (At n e p) (λ N → Over (3 + N) n o [] root) (λ N → Over (3 + N) n e [] p) root p
    deaf  : ∀ {N m} → ¬ Rel.Hd rel N m
    ticks : ∀ {N k e} → TR (Plain n o N) k e → Unpinned e → ¬ Rel.Late rel N k → tick (Rel.φ rel N k) ≡ tick k
