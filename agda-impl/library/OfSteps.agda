{-# OPTIONS --safe --guardedness #-}

-- AN `of`'S ROWS, BY STEP: each row a value at the step of its index or
-- the end at the last step; steps keep their order whatever they are
-- steps past, and a leaf hangs nowhere.
module library.OfSteps where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; suc; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import denotation.Position using (Pos; Label; ix; last; _⊕_)
open import denotation.Events using (ofᴱ; <ᵖ-part)
open import denotation.EmissionSet using (out; end; pin; Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd)
open import denotation.Laws.Cut using (ix-asc; ix-back)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Row)
open import library.Listing using (walkN)
open import library.Horizon using (Tag)

------------------------------------------------------------------------
-- An `of`'s rows

W : ∀ {X : Set} → Pos → ℕ → List X → List (Row X)
W q i xs = walkN (suc (length xs)) (ofᴱ q i xs)

-- A row is a value at a step of its index, or the end at the last step.
shape : ∀ {X : Set} q i (xs : List X) {k e} → (k , e) ∈ W q i xs
      → (Σ ℕ λ j → i ≤ j × k ≡ q ⊕ [ ix j ] × Σ X λ x → e ≡ out x) ⊎ (k ≡ q ⊕ [ last ] × e ≡ end)
shape q i []       (here refl) = inj₂ (refl , refl)
shape q i (x ∷ xs) (here refl) = inj₁ (i , ≤-refl , refl , x , refl)
shape q i (x ∷ xs) (there m) with shape q (suc i) xs m
... | inj₁ (j , le , eq , v , ee) = inj₁ (j , ≤-trans (n≤1+n i) le , eq , v , ee)
... | inj₂ r                     = inj₂ r

-- The labels a leaf's rows lie at.
data Step : Label → Set where
  at-ix   : ∀ j → Step (ix j)
  at-last : Step last

step : ∀ {X : Set} q i (xs : List X) {k e} → (k , e) ∈ W q i xs → Σ Label λ a → Step a × k ≡ q ⊕ [ a ]
step q i xs m with shape q i xs m
... | inj₁ (j , _ , eq , _) = ix j , at-ix j , eq
... | inj₂ (eq , _)         = last , at-last , eq

unp : ∀ {X : Set} q i (xs : List X) {k e} → (k , e) ∈ W q i xs → Unpinned e
unp q i xs m with shape q i xs m
... | inj₁ (_ , _ , _ , _ , refl) = tt
... | inj₂ (_ , refl)             = tt

no-pin : ∀ {X : Set} q i (xs : List X) {k r} → (k , pin r) ∈ W q i xs → ⊥
no-pin q i xs m with shape q i xs m
... | inj₁ (_ , _ , _ , _ , ())
... | inj₂ (_ , ())

-- Steps keep their order whatever they are steps past.
shift : ∀ q q* {a b} → Step a → Step b → (q ⊕ [ a ]) ≺ (q ⊕ [ b ]) → (q* ⊕ [ a ]) ≺ (q* ⊕ [ b ])
shift q q* (at-ix i) (at-ix j) lt = ix-asc q* (ix-back q lt)
shift q q* (at-ix i) at-last   _  = Equivalence.from T-≡ (<ᵖ-part q* [] [] refl)
shift q q* at-last   (at-ix j) lt = ⊥-elim (≺-absurd {q ⊕ [ last ]} {q ⊕ [ ix j ]} lt (Equivalence.from T-≡ (<ᵖ-part q [] [] refl)))
shift q q* at-last   at-last   lt = ⊥-elim (≺-irrefl {q ⊕ [ last ]} lt)

-- A leaf hangs nowhere.
None : ℕ → Pos → Tag → Set
None _ _ _ = ⊥
