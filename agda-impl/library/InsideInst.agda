{-# OPTIONS --safe --guardedness #-}

-- A ROW BETWEEN TWO OF ONE INSTANT LIES IN IT: rows inside another are of
-- its instant, and so is whatever falls between the two.
module library.InsideInst where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.Product using (proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst; cong)
open import Relation.Nullary using (yes; no)

open import denotation.Position using (inside; _≟ⁱ_)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≺-absurd; ≼-split)
open import denotation.Laws.Worlds using (inside-⊑)
open import library.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import library.Readings using (instantOf)
open import library.Readings using (inst-⊕)

-- A row inside another is of its instant.
inside-inst : ∀ r k → T (inside r k) → instantOf k ≡ instantOf r
inside-inst r k ins = trans (cong instantOf (proj₂ (inside-⊑ r k ins))) (inst-⊕ r (proj₁ (inside-⊑ r k ins)))

-- A row between two of one instant lies in it.
sw-inst-in : ∀ {m v l} → instantOf m ≡ instantOf l → m ≼ v → v ≺ l → instantOf v ≡ instantOf m
sw-inst-in {m} {v} {l} ml mv vl with ≼-split {m} {v} mv | instantOf v ≟ⁱ instantOf m
... | inj₂ eq | _     = cong instantOf (sym eq)
... | inj₁ _  | yes q = q
... | inj₁ lt | no ne = ⊥-elim (≺-absurd {v} {l} vl (instant-≺ l v (subst (_≺ⁱ instantOf v) ml (≺-instant m v lt (λ e → ne (sym e))))))

-- A row past a connect and before a row inside it: of the row's instant.
left-inst : ∀ {r v k} → T (inside r k) → r ≼ v → v ≺ k → instantOf v ≡ instantOf k
left-inst {r} {v} {k} ins rv vk = trans (sw-inst-in {r} {v} {k} (sym (inside-inst r k ins)) rv vk) (sym (inside-inst r k ins))

-- The same, the row between allowed to be the later one.
btw≼ : ∀ a x b → a ≺ x → x ≼ b → instantOf a ≡ instantOf b → instantOf x ≡ instantOf a
btw≼ a x b ax xb ab with instantOf x ≟ⁱ instantOf a
... | yes e = e
... | no ne = ⊥-elim (xb (instant-≺ b x (subst (_≺ⁱ instantOf x) ab (≺-instant a x ax (λ e → ne (sym e))))))
