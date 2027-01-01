{-# OPTIONS --safe --guardedness #-}

-- A BOUNDED JOIN'S END, DECIDED off its listing's levels: each value's
-- lane is listed at every start its schedule allows, so a lane begun
-- before a position has ended by it exactly when some listed start's
-- rows say so.
module sobs.proof.flatMap.concat.BoundedDone where

open import Relation.Nullary.Decidable.Core using (T?)
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (Obs)
open import denotation.Position using (Pos; _<ᵖ_)
open import denotation.Events using (Timeline)
open import Data.List.Relation.Unary.All using (All)
open import denotation.EmissionSet using (Ended; out; _≺_; module Bounded)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (afterL)
open import library.Listing using (listC; UncutEnv)
open import library.ListTR using (laneD; bounded-entries)
open import library.TableKit using (TR)
open import library.LeastRow using (endedP?)
open import sobs.proof.flatMap.MergeCorr using (ended?)
open import library.QueuedDone using (module BoundedDone)

-- A listed bounded merge's: its entries are its listing's own levels.
bounded-done? : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p
              → (∀ {q a a′} → TR (listC K n s ρ p) q (out a) → TR (listC K n s ρ p) q (out a′) → a ≡ a′)
              → ∀ c → Dec (Ended (TR (listC K n s ρ p)) c
                  × (∀ {q a} → TR (listC K n s ρ p) q (out a) → Bounded.Indexed j (laneD K n f ρ) (TR (listC K n s ρ p)) q → q ≺ c → ¬ ⊥
                     → Ended (λ y e → Σ ℕ λ i → Σ Pos λ s′ → Bounded.Sub j (laneD K n f ρ) (TR (listC K n s ρ p)) i q s′ a × TR (listC K n (f a) ρ s′) y e × s′ ≺ y) c))
bounded-done? K n j f s {ρ} uρ p fu =
  BoundedDone.done? j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ))
    (proj₁ (proj₂ E)) (proj₂ (proj₂ (proj₂ (proj₂ E)))) fu
    (λ a s′ → TR (listC K n (f a) ρ s′)) (λ a s′ → endedP? (listC K n (f a) ρ s′) (s′ ≺_) (λ k → T? (s′ <ᵖ k)))
    (ended? (listC K n s ρ p))
  where E = bounded-entries K n j f s uρ p
