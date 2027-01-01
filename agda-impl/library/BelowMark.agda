{-# OPTIONS --safe --guardedness #-}

-- BEFORE A POSITION'S FIRST CHILD: before the position, or at it.
module library.BelowMark where

open import Data.List using ([_])
import Data.List as L
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import denotation.Position using (ix; _⊕_)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (first-child)
open import denotation.Laws.Modulus using (≼-split; ≼-or-≻)
import quickcheck.Tabled as Tb
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)

-- Before a position's first child: before the position, or it.
below-mark : ∀ {k c} → k ≺ (c ⊕ [ ix 0 ]) → k ≺ c ⊎ k ≡ c
below-mark {k} {c} lt with ≼-or-≻ k c
... | inj₁ le = ≼-split {k} {c} le
... | inj₂ gt = ⊥-elim (first-child c {k} gt lt)
