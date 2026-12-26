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
open import Data.Product using (Σ; _×_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_)
import quickcheck.Tabled as Tb
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableDen using (none; dbd)
open import simultaneous.TableKit using (TR)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag)
open import simultaneous.Listing using (listC)
open import simultaneous.TableCorr using (Rel; module Rel; Every)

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
-- scope; its boundaries the trees'; and each plain boundary's partner, no
-- earlier than an own row's image where the boundary is no earlier than
-- the row, is in the image's instant only where the boundary is in the
-- row's.
record Top {A} (n : ℕ) (o : Obs Timeline [] A) (e : Obs Timeline [] (IE A)) (p : Pos) : Set₁ where
  constructor topOf
  field
    rel     : Rel Every (Plain n o) (At n e p) root p
    deaf    : ∀ {N m} → ¬ Rel.Hd rel N m
    bd-in   : ∀ {N b g} → Rel.Bd rel N b g → bdP n o (λ _ → []) (λ _ → tt) (dbd none) root N b g
    bd-in*  : ∀ {N b g} → Rel.Bd* rel N b g → bd n e (λ _ → []) (λ _ → tt) (dbd none) p N b g
    partner : ∀ {N b g} → Rel.Bd rel N b g → Σ Pos λ b* → Σ Tag λ g* → Rel.Bd* rel N b* g*
            × (∀ {k} → Own (TR (Plain n o N)) (Rel.Late rel N) k → (Rel.φ rel N k ≺ b* → k ≺ b) × (instantOf b* ≡ instantOf (Rel.φ rel N k) → instantOf b ≡ instantOf k))
