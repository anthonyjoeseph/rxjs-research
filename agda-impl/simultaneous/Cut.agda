{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM'S CUT (`Cut`), and the scope a connect's body reads: its
-- source's hot, listed at the same cut, then the rest (`bodyρ`).
module simultaneous.Cut where

open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Proper)
open import quickcheck.Tabled using (Table; proper)
open import quickcheck.Tabled.Exact using (proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (self-exact)
open import simultaneous.Budget using (Budget; Tab)

-- The rows listed within a budget.
Cut : ∀ {Γ A} → Budget → Obs Timeline Γ A → All Table Γ → Pos → EmissionSet A
Cut n o ρ p = TR (Tab n o ρ p)

-- A connect's source, listed in full under the connect's second label.
srcL : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : All Table Γ) → Pos → Table A
srcL n s ρ p = Tab n s ρ (p ⊕ [ ix 1 ])

-- The scope a connect's body reads: the source's hot, then the rest.
bodyρ : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : All Table Γ) → Pos → All Table (A ∷ Γ)
bodyρ n s ρ p = proper (srcL n s ρ p) ∷ ρ

-- A hot's rows are its source's proper rows.
hot-ex : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : All Table Γ) p
       → Exact (proper (srcL n s ρ p)) (Proper (Cut n s ρ (p ⊕ [ ix 1 ])))
hot-ex n s ρ p = proper-exact self-exact
