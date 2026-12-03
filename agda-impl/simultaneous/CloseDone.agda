{-# OPTIONS --guardedness #-}

-- THE CLOSER'S `outerDone` LIES IN THE OUTER END'S INSTANT: the closer is
-- a concat of `each closing` over the outer and `of [ outerDone ]`, so
-- `simultaneous.CatDone` reads it, `outerDone` the only item marked.
module simultaneous.CloseDone where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_; s≤s; z≤n)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; _⊕_; sub)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; EmissionSet; Den; DenEnv; hot; enter; module Op; _≺_)
open import denotation.Laws.Worlds using (Lawful)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.CombSent using (Clo)
open import simultaneous.CatDone using (module CatDone)
open import simultaneous.InstEmit using (instEmit; value; mark; outerDone)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; marked)

-- `closing` tells one item at most, and never `outerDone`.
Done : ∀ {B} → IE B → Set
Done u = Σ Pos λ n → u ≡ instEmit (mark outerDone) n

closing-one : ∀ {A B} (x : IE A) → length (closing {A} {B} x) ≤ 1
closing-one (instEmit (value _) _) = s≤s z≤n
closing-one (instEmit (mark _) _)  = z≤n

closing-quiet : ∀ {A B} (x : IE A) {u} → u ∈ closing {A} {B} x → Done u → ⊥
closing-quiet (instEmit (value _) _) (here refl) (_ , ())
closing-quiet (instEmit (value _) _) (there ())
closing-quiet (instEmit (mark _) _)  ()

module CloseDone (m : Maybe ℕ) {Δ A B} (t : EmissionSet (IE A)) (env : DenEnv Δ) (L : Lawful t) (s : Pos)
                 (past : ∀ zs {k e} → t k e → (s ⊕ zs) ≺ k) where

  ρ : DenEnv (IE A ∷ Δ)
  ρ = hot t ∷ env

  G : Bool → Den (IE B)
  G b = ev m (Clo {Δ} {A} {B} b) ρ

  private
    closer-op′ : ∀ m′ → ev m′ (closer {Δ} {A} {B}) ρ ≡ Op.flatMap (mergeᶠ (just 1)) (λ b → ev m′ (Clo {Δ} {A} {B} b) ρ) (Op.of (true ∷ false ∷ []))
    closer-op′ nothing  = refl
    closer-op′ (just _) = refl

    first-op′ : ∀ m′ → ev m′ (Clo {Δ} {A} {B} true) ρ ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.of (closing {A} {B} x)) (hot t)
    first-op′ nothing  = refl
    first-op′ (just _) = refl

    second-op′ : ∀ m′ → ev m′ (Clo {Δ} {A} {B} false) ρ ≡ Op.of (marked {B} outerDone ∷ [])
    second-op′ nothing  = refl
    second-op′ (just _) = refl

  first-op : G true ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.of (closing {A} {B} x)) (hot t)
  first-op = first-op′ m

  open CatDone (closing {A} {B}) closing-one (Done {B}) (marked {B} outerDone) closing-quiet t L s (λ zs → past zs)
               (ev m (closer {Δ} {A} {B}) ρ) G (closer-op′ m) first-op (second-op′ m) public
