{-# OPTIONS --safe --guardedness #-}

-- WHAT THE COMPOSITE LAWS ARE STATED IN: a closed program as plain rxjs
-- runs it, subscribed at the root, and what its subscriber is shown.
--
-- THE LAWS ARE OVER AN AUTHOR'S PROGRAMS (`Unbatched`): their leaves cannot
-- show where they were subscribed.  A composite subscribes its source
-- somewhere other than the root, so over a `fresh` leaf most of them fail.
--
-- A RUN IS A PREFIX OF WHAT IS SHOWN, so a law over every run speaks of a
-- program that never completes, or hangs, as well as one that does.
module library.Runs where

open import Data.List using (List; [])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; suc; _≤_; z≤n)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import denotation.Position using (Pos; tick)
open import denotation.Events using (From∞; done; at; emit; close)
open import denotation.EmissionSet using (Ev)
open import library.Programs using (steady; Unbatched; Fixed; fixedˢ; events)
open import library.Stamps using (Met; outs; values; Ends)

-- What a subscriber is told, each thing at its tick.
heard : ∀ {A : Set} → List (Pos × Ev A) → List (ℕ × Ev A)
heard = L.map (λ r → tick (proj₁ r) , proj₂ r)

-- The values among it.
timed : ∀ {A : Set} → List (Pos × Ev A) → List (ℕ × A)
timed rs = L.map (λ r → tick (proj₁ r) , proj₂ r) (outs rs)

-- Every run of the one is a run of the other, tick for tick.
infix 4 _⊑_ _≈_
_⊑_ : ∀ {A} → Unbatched steady [] A → Unbatched steady [] A → Set
s ⊑ t = ∀ {rs} → Met (events s) rs → Σ _ λ rs′ → Met (events t) rs′ × heard rs ≡ heard rs′

_≈_ : ∀ {A} → Unbatched steady [] A → Unbatched steady [] A → Set
s ≈ t = (s ⊑ t) × (t ⊑ s)

-- The program completes, having shown exactly these.
Finishes : ∀ {A} → Unbatched steady [] A → List A → Set
Finishes s vs = Σ _ λ rs → Met (events s) rs × Ends rs × values rs ≡ vs

-- Finitely many steps up to any tick: the program never hangs.
Live : ∀ {A} → Unbatched steady [] A → Set
Live s = ∀ T → Σ (List Pos) λ ks → ∀ {k e} → events s k e → tick k ≤ T → k ∈ ks

-- `timer(d + 1)`.
wait : ℕ → Fixed steady ⊤
wait d = fixedˢ λ _ → (at (suc d) z≤n (emit tt (close over)))
  where
    over : ∀ {t} → From∞ ⊤ t
    over .From∞.force = done
