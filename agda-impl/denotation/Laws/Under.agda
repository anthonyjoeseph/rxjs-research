{-# OPTIONS --safe --guardedness #-}

-- A ROW PAST A ROW AND AT OR BEFORE A ROW UNDER IT LIES UNDER IT TOO.
module denotation.Laws.Under where

open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≼-split; ≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; conv)

under-c₀ : ∀ s y c₀ → s ⊑ y → s ≺ c₀ → c₀ ≼ y → s ⊑ c₀
under-c₀ s y c₀ sy sc le = at (≼-split {c₀} {y} le)
  where
    at : c₀ ≺ y ⊎ c₀ ≡ y → s ⊑ c₀
    at (inj₁ c₀y) = conv {s} {s} {c₀} {y} (⊑-refl s) (≺→≼ {s} {c₀} sc) c₀y sy
    at (inj₂ eq)  = subst (s ⊑_) (sym eq) sy
