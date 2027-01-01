{-# OPTIONS --safe --guardedness #-}

-- NOTHING LIES BETWEEN A POSITION AND ITS FIRST CHILD: before the child is
-- before the position or at it, and past the position is past the child or
-- at it.
module library.BelowMark where

open import Data.Empty using (⊥-elim)
open import Data.List using (_∷_; []; [_])
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (ix; _⊕_)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≼-split; ≼-or-≻; ≺-ext)
open import denotation.Laws.Worlds using (first-child; ⊕-identityʳ)
open import library.HorizonCorr using (ix0-first)

-- Before a position's first child: before the position, or it.
below-mark : ∀ {k c} → k ≺ (c ⊕ [ ix 0 ]) → k ≺ c ⊎ k ≡ c
below-mark {k} {c} lt with ≼-or-≻ k c
... | inj₁ le = ≼-split {k} {c} le
... | inj₂ gt = ⊥-elim (first-child c {k} gt lt)

-- So, where it is no earlier than the position, it is the position.
at-mark : ∀ {k c} → c ≼ k → k ≺ (c ⊕ [ ix 0 ]) → k ≡ c
at-mark {k} {c} le lt with below-mark {k} {c} lt
... | inj₁ h  = ⊥-elim (le h)
... | inj₂ eq = eq

-- And it is no later.
to-mark : ∀ {k c} → k ≺ (c ⊕ [ ix 0 ]) → k ≼ c
to-mark {k} {c} lt gt = first-child c {k} gt lt

-- Past a position and not its first child: past that child.
mark≺ : ∀ {j z} → j ≺ z → ¬ z ≡ j ⊕ [ ix 0 ] → (j ⊕ [ ix 0 ]) ≺ z
mark≺ {j} {z} lt ne with ⊑? (j ⊕ [ ix 0 ]) z
... | no nu              = ix0-first lt nu
... | yes ([] , eq)      = ⊥-elim (ne (trans eq (⊕-identityʳ (j ⊕ [ ix 0 ]))))
... | yes (l ∷ ys , eq)  = subst ((j ⊕ [ ix 0 ]) ≺_) (sym eq) (≺-ext (j ⊕ [ ix 0 ]) ys)

-- One of two positions is first, or they are one.
cmp : ∀ a b → a ≺ b ⊎ a ≡ b ⊎ b ≺ a
cmp a b with ≼-or-≻ a b
... | inj₂ h = inj₂ (inj₂ h)
... | inj₁ le with ≼-split {a} {b} le
...   | inj₁ h = inj₁ h
...   | inj₂ e = inj₂ (inj₁ e)
