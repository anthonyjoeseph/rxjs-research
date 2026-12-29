{-# OPTIONS --safe --guardedness #-}

-- HELD UP TO THE FIRST FAILURE.  A take reads its source's idleness only
-- up to the first row it fails at, so what it needs of its source is
-- `Held` with `idle` claimed only there.
module simultaneous.HeldTo where

open import Data.Bool using (Bool; T; not)
open import Data.Empty using (⊥)
open import Data.List using (List; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; _⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; end; _≺_; _≼_)
open import denotation.Read using (Visible; After; cursor)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; completed)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (ToCome; Shut; ShutEnd; Held; Early; Ex; Carried; Routing; cnt; nameOf; Valued; opos)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A row failing `keep`, of the instant named `n`.
Failing : ∀ {X : Set} → (IE X → Bool) → EmissionSet (IE X) → Pos → Set
Failing {X} keep t n = Σ Pos λ f → Σ (IE X) λ a → t f (out a) × T (not (keep a)) × nameOf f ≡ n

-- IDLE UP TO THE FIRST FAILURE: an open route's instant has a row still
-- to come, or a row failing `keep`.  All a take reads of its source's
-- idleness.
IdleTo : ∀ {X : Set} → (IE X → Bool) → EmissionSet (IE X) → Set
IdleTo keep t = ∀ {rs} → Met t rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ¬ proj₂ (cnt rs) ≡ 0
              → ¬ ¬ (ToCome t rs (proj₁ (cnt rs)) ⊎ Failing keep t (proj₁ (cnt rs)))

-- HELD UP TO THE FIRST FAILURE: held, idle only up to the first row
-- failing `keep`.  What a take needs of its source.
record HeldTo {X : Set} (keep : IE X → Bool) (t : EmissionSet (IE X)) (cs : List Pos) : Set where
  field
    named   : ∀ {y n} → t y (out (instEmit (mark begin) n)) → n ≡ nameOf y
    covered : ∀ {rs} → Met t rs → ∀ r₁ {y e} r₂ → rs ≡ r₁ ++ (y , e) ∷ r₂ → Carried e → ¬ Ex cs y
            → Σ ℕ λ k → cnt r₁ ≡ (nameOf y , suc k)
    exact   : ∀ {rs} → Met t rs → ∀ r₁ {y n} r₂ → rs ≡ r₁ ++ (y , out (instEmit (mark stop) n)) ∷ r₂
            → Σ ℕ λ k → proj₂ (cnt r₁) ≡ suc k
    routing : ∀ {y m n} → t y (out (instEmit (mark m) n)) → Routing m
    shut    : Shut cs t
    shut-end : ShutEnd cs t
    early   : ∀ {y a n} → t y (out (instEmit (value a) n)) → Early y
    ends    : ∀ {y} → t y end → Early y
    done    : ∀ {y n} → t y (out (instEmit (mark completed) n)) → Early y
    late    : ∀ {y n} → t y (out (instEmit (mark over) n)) → Valued (rootOf y) × opos (rootOf y) ⊑ y
    idle    : IdleTo keep t

held-to : ∀ {X : Set} {keep : IE X → Bool} {t cs} → Held t cs → HeldTo keep t cs
held-to h = record
  { named = H.named ; covered = H.covered ; exact = H.exact ; routing = H.routing ; shut = H.shut ; shut-end = H.shut-end
  ; early = H.early ; ends = H.ends ; done = H.done ; late = H.late ; idle = λ m ne nz no → H.idle m ne nz λ r → no (inj₁ r) }
  where module H = Held h
