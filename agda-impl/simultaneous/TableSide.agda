{-# OPTIONS --safe --guardedness #-}

-- A TABLE'S OWN FACTS (`tab-side`), whatever it is related to: a
-- program's cuts, listed at an admissible subscription, are lawful and
-- bounded by the program's own boundaries.  One statement for every
-- program, so for a plain one and its elaboration alike, in either
-- reading of its hangs (`bdM`).
module simultaneous.TableSide where

open import Data.Bool using (Bool)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Horizon using (Tag)
open import simultaneous.HorizonTree using (bdM)
open import simultaneous.TableCorr using (Side)
open import simultaneous.TablePos using (Tab; got-ok; pin-ok; after-ok; pin-after-ok)
open import simultaneous.TableDen using (DenOf; dbd; Admits; tab-func; tab-flat)
open import simultaneous.TreeBounded using (tree-bounded)

tab-side : (m : Bool) → ∀ {Γ A} n (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
         → ∀ p → Admits D p → Side (Tab n o ρ p) (bdM m n o ρ uρ (dbd D) p) p
tab-side m n o ρ uρ D p a = record
  { bounded   = tree-bounded m n o ρ uρ D p a
  ; func      = λ {N} → tab-func n o uρ D a {N}
  ; flat      = λ {N} → tab-flat n o uρ D a {N}
  ; pin-in    = λ {N} → pin-ok (3 + N) n o (uρ N) p
  ; got       = λ N → got-ok (3 + N) n o (uρ N) p
  ; after     = λ {N} → after-ok (3 + N) n o (uρ N) p
  ; pin-after = λ {N} → pin-after-ok (3 + N) n o (uρ N) p }

-- A table's facts, its cuts and its hangs respelled.
side-at : ∀ {X : Set} {P P′ : ℕ → Maybe (Tb.Listed X)} {H H′ : ℕ → Pos → Tag → Set} {s} → P ≡ P′ → H ≡ H′ → Side P H s → Side P′ H′ s
side-at refl refl S = S
