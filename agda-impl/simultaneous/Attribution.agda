{-# OPTIONS --safe --guardedness #-}

-- WHAT A READER IS TOLD, AND WHAT CARRIES IT: a row live before every end,
-- a value read off an element, a shown row and its carrier.  The
-- attribution they state is `simultaneous.Attributed`.
module simultaneous.Attribution where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Product using (Σ; _×_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≼_; module Values)

open Values using (Nth; Next; first; next)
open Equivalence using (to; from)

------------------------------------------------------------------------
-- A stream's values, one row at a time

-- At or before every end.
Live : ∀ {X : Set} → EmissionSet X → Pos → Set
Live t k = ∀ {c} → t c end → k ≼ c

-- `f` reads one value or none off each element.
Single : ∀ {X A : Set} → (X → List A) → Set
Single {A = A} f = ∀ x → f x ≡ [] ⊎ Σ A λ a → f x ≡ a ∷ []

-- The rows carrying one value through `f`.
data V {X A : Set} (f : X → List A) (t : EmissionSet X) : EmissionSet A where
  vrow : ∀ {k x a} → t k (out x) → f x ≡ a ∷ [] → V f t k (out a)

------------------------------------------------------------------------
-- Attribution

-- A row a reader is told of through `Sh`: a value it shows, or the end.
Shown : ∀ {X : Set} → (X → Set) → Ev X → Set
Shown Sh (out x) = Sh x
Shown Sh end     = ⊤
Shown Sh skip    = ⊥
Shown Sh (pin _) = ⊥

-- A shown row, carried on the other side.
Carried : ∀ {A B : Set} → (A → B → Set) → Ev A → Ev B → Set
Carried Val (out a) e′ = Σ _ λ x → e′ ≡ out x × Val a x
Carried Val end     e′ = e′ ≡ end
Carried Val skip    e′ = ⊥
Carried Val (pin _) e′ = ⊥

-- A row and its carrier: shown by one exactly as by the other.
Match : ∀ {A B : Set} → (A → Set) → (B → Set) → (A → B → Set) → Ev A → Ev B → Set
Match ShA ShB Val e e′ = (Shown ShA e → Carried Val e e′) × (¬ Shown ShA e → ¬ Shown ShB e′)

-- A plain run shows every value; an elaborated one, those `f` reads one
-- value off, and carries the value it reads.
Every : ∀ {A : Set} → A → Set
Every _ = ⊤

One : ∀ {X A : Set} → (X → List A) → X → Set
One {A = A} f x = Σ A λ a → f x ≡ a ∷ []

Reads : ∀ {X A : Set} → (X → List A) → A → X → Set
Reads f a x = f x ≡ a ∷ []
