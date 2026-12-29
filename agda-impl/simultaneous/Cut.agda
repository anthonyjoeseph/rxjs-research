{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM'S CUTS (`Cut`), and the scope a connect's body reads: its
-- source's hot, listed at the same cut, then the rest (`bodyρ`).
module simultaneous.Cut where

open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Proper)
open import quickcheck.Tabled using (Table; proper)
open import quickcheck.Tabled.Exact using (proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import simultaneous.Listing using (listC)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (self-exact)

-- The cut at `N`: the listing at depth `N`, three rows deep at least.
Cut : ∀ {Γ A} → ℕ → Obs Timeline Γ A → (ℕ → All Table Γ) → Pos → ℕ → EmissionSet A
Cut n o ρ p N = TR (listC (3 + N) n o (ρ N) p)

-- A connect's source, listed in full under the connect's second label.
srcL : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) → Pos → ℕ → Table A
srcL n s ρ p N = listC (3 + N) n s (ρ N) (p ⊕ [ ix 1 ])

-- The scope a connect's body reads: the source's hot, then the rest.
bodyρ : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) → Pos → ℕ → All Table (A ∷ Γ)
bodyρ n s ρ p N = proper (srcL n s ρ p N) ∷ ρ N

-- A hot's rows are its source's proper rows.
hot-ex : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) p N
       → Exact (proper (srcL n s ρ p N)) (Proper (Cut n s ρ (p ⊕ [ ix 1 ]) N))
hot-ex n s ρ p N = proper-exact self-exact
