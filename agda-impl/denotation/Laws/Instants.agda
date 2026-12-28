{-# OPTIONS --safe --guardedness #-}

-- POSITIONS BY THEIR INSTANT, and by the children of one position: a
-- position below another stays in its instant, siblings lead nothing in
-- common, and a subtree lies whole on one side of what is outside it.
module denotation.Laws.Instants where

open import Data.Bool using (T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (suc; z≤n; s≤s)
open import Data.Product using (Σ; _,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _∙_; ix; last; instant; _⊕_)
open import denotation.Events using (ix-<; <ᵖ-part; <ᵖ-step; <ᵖ-next)
open import denotation.EmissionSet using (EmissionSet; Few; _≺_; _≼_)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≺→≼; ≺-≼-≺; ≼-or-≻; ≼-split; ≺-ext)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊑-snoc; ⊕-assoc; ⊕-injʳ; conv)

-- Finitely many rows in all.
Finite : ∀ {A} → EmissionSet A → Set
Finite t = Σ (List Pos) λ ks → ∀ {k e} → t k e → k ∈ ks

-- Finitely many before, under an agreement: the same ones.
few-ag : ∀ {A Q} {t t′ : EmissionSet A} {q} → AgreeTo Q t t′ → q ≼ Q → Few t q → Few t′ q
few-ag {Q = Q} {q = q} ag qQ (ks , h) = ks , λ {k} x kq → h (proj₂ (upto ag {k} (≺→≼ {k} {Q} (≺-≼-≺ {k} {q} {Q} kq qQ))) x) kq

instant-⊑ : ∀ {w y} → w ⊑ y → instant y ≡ instant w
instant-⊑ {i ∙ _} (_ , refl) = refl

-- A step below a position stays in its instant.
instant-⊕ : ∀ s ys → instant (s ⊕ ys) ≡ instant s
instant-⊕ (i ∙ _) _ = refl

-- Under a position's first child, before everything under a later one.
first-before : ∀ s {i z y} → (s ⊕ [ ix 0 ]) ⊑ z → (s ⊕ [ ix (suc i) ]) ⊑ y → z ≺ y
first-before s {i} (u , refl) (v , refl) rewrite ⊕-assoc s [ ix 0 ] u | ⊕-assoc s [ ix (suc i) ] v =
  Equivalence.from T-≡ (<ᵖ-part s u v (ix-< {0} {suc i} (s≤s z≤n)))

-- Every numbered child lies before the last.
past : ∀ s i → (s ⊕ [ ix i ]) ≺ (s ⊕ [ last ])
past s i = Equivalence.from T-≡ (<ᵖ-part s [] [] refl)

-- Past a row of a subtree, and not in it: past all of it.
past-sub : ∀ {s w y z} → s ⊑ w → w ≺ y → ¬ s ⊑ y → s ⊑ z → z ≺ y
past-sub {s} {w} {y} {z} sw wy ny sz with ≼-or-≻ y z
... | inj₂ zy = zy
... | inj₁ yz with ≼-split {y} {z} yz
...   | inj₁ lt   = ⊥-elim (ny (conv sw (≺→≼ {w} {y} wy) lt sz))
...   | inj₂ refl = ⊥-elim (ny sz)

-- Past a row, its first child is no later than what lies past it.
step≼ : ∀ {k y} → k ≺ y → (k ⊕ [ ix 0 ]) ≼ y
step≼ {k} {y} ky yk = subst T (<ᵖ-step k y (Equivalence.to T-≡ ky)) yk

next≺ : ∀ {j z} → j ≺ z → (j ⊕ [ ix 0 ]) ≺ (z ⊕ [ ix 0 ])
next≺ {j} {z} h = Equivalence.from T-≡ (<ᵖ-next j z (ix 0) (Equivalence.to T-≡ h))

sib-row : ∀ k {a b} → (a ≡ b → ⊥) → (k ⊕ [ a ]) ⊑ (k ⊕ [ b ]) → ⊥
sib-row k {a} ne le with ⊑-snoc k le
... | inj₁ l  = ⊑-≼ l (≺-ext k {a} [])
... | inj₂ eq = ne (⊕-injʳ k k eq)
