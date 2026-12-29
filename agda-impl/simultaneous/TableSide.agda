{-# OPTIONS --safe --guardedness #-}

-- A TABLE'S OWN FACTS (`tab-side`), whatever it is related to: a
-- program's cuts, listed at an admissible subscription, are lawful.
-- One statement for every program, so for a plain one and its
-- elaboration alike.
module simultaneous.TableSide where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs)
open import denotation.Events using (Timeline)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Side)
open import simultaneous.TablePos using (Tab; pin-ok; after-ok; pin-after-ok)
open import simultaneous.TableDen using (DenOf; Admits; tab-func; tab-flat)

tab-side : ∀ {Γ A} n (o : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) (D : DenOf ρ)
         → ∀ p → Admits D p → Side (Tab n o ρ p) p
tab-side n o ρ D p a = record
  { func      = λ {N} → tab-func n o D a {N}
  ; flat      = λ {N} → tab-flat n o D a {N}
  ; pin-in    = λ {N} → pin-ok (3 + N) n o p
  ; after     = λ {N} → after-ok (3 + N) n o p
  ; pin-after = λ {N} → pin-after-ok (3 + N) n o p }

-- A table's facts, its cuts respelled.
side-at : ∀ {X : Set} {P P′ : ℕ → Table X} {s} → P ≡ P′ → Side P s → Side P′ s
side-at refl S = S
