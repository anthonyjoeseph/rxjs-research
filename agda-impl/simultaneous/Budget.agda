{-# OPTIONS --safe --guardedness #-}

-- HOW FAR A CUT READS a program (`Budget`), what it lists there (`Tab`),
-- and where the program overruns it (`Run`).
module simultaneous.Budget where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; suc; _+_)

open import Tree using (Obs)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos)
open import quickcheck.Tabled using (Table)
open import simultaneous.Listing using (listC)
open import simultaneous.Overrun using (Over)

-- The rows a cut lists of each leaf, three more than `leaves`, and the
-- `defer`s it opens.
record Budget : Set where
  constructor budget
  field
    leaves : ℕ
    defers : ℕ
open Budget public

-- One number for both.
both : ℕ → Budget
both n = budget n n

-- One `defer` further.
deeper : Budget → Budget
deeper n = budget (leaves n) (suc (defers n))

-- A program's rows, listed at a cut.
Tab : ∀ {Γ A} → Budget → Obs Timeline Γ A → All Table Γ → Pos → Table A
Tab n o ρ p = listC (3 + leaves n) (defers n) o ρ p

-- Where it overruns its cut.
Run : ∀ {Γ A} → Budget → Obs Timeline Γ A → All Table Γ → Pos → Pos → Set
Run n o ρ p = Over (3 + leaves n) (defers n) o ρ p
