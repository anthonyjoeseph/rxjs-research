{-# OPTIONS --safe --guardedness #-}

-- ONE LABEL UNDER A PAIR, AGAINST THE PAIR: what is ordered, timed and
-- apart as a pair is cut alike with it, and what is placed before a pair
-- is before its descendants.
module library.LevelsDown where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (sym)
open import Relation.Nullary using (¬_)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-absurd; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊑-snoc⁺)
open import denotation.Position using (sub; _⊕_)
import quickcheck.Tabled as Tb
open import library.PosDown using (Aside)
open import library.TableFair using (Fair; Good; LinkedOn; Prior; Seated; seat-of) renaming (under to lane-of)
open import library.TablePos using (Lvl; Placed; Twin; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; inst-ˡ; lt-up; other; ≺-ˡ)

-- Ordered, timed and apart as another pair: cut alike with it.
twin-lvl : ∀ {u u* y y*} → Twin u u* y y* → Lvl u u* y y*
twin-lvl (o , i , a , _ , c , d) =
  Equivalence.to o , Equivalence.from o , mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e))) , a , c , (λ u → ⊥-elim (d u))

-- One label under a pair, against the pair.
under-lvl : ∀ y y* {v v*} ws → Lvl (y ⊕ [ sub v ]) (y* ⊕ˡ (sub v* ∷ ws)) y y*
under-lvl y y* {v} {v*} ws =
    (λ lt → ⊥-elim (lt-up {y ⊕ [ sub v ]} {y} lt (⊑-snoc⁺ y)))
  , (λ lt → ⊥-elim (lt-up {y* ⊕ˡ (sub v* ∷ ws)} {y*} lt (⊑-⊕ˡ y* (sub v* ∷ ws))))
  , mk⇔ (λ _ → sym (inst-ˡ y* (sub v* ∷ ws))) (λ _ → sym (inst-ˡ y (sub v ∷ [])))
  , lt-up {y} {y ⊕ [ sub v ]} (≺-ext y [])
  , lt-up {y*} {y* ⊕ˡ (sub v* ∷ ws)} (≺-ˡ y* (sub v*) ws)
  , (λ _ → ⊑-snoc⁺ y)

-- Placed before a pair, and so before its descendants.
pl-down : ∀ {u u* y l} → u ≺ y → ¬ u ⊑ y → u* ≺ l → ¬ u* ⊑ l → ∀ ys ls → Placed u u* (y ⊕ˡ ys) (l ⊕ˡ ls)
pl-down {u} {u*} {y} {l} lt n lt* n* ys ls =
    (λ _ → ≺-≼-≺ {u*} {l} {l ⊕ˡ ls} lt* (⊑-≼ (⊑-⊕ˡ l ls)))
  , off lt n ys , off lt* n* ls
  , (λ _ → ≺-≼-≺ {u} {y} {y ⊕ˡ ys} lt (⊑-≼ (⊑-⊕ˡ y ys)))
  where
    off : ∀ {a b} → a ≺ b → ¬ a ⊑ b → ∀ zs → ¬ a ⊑ (b ⊕ˡ zs)
    off {a} {b} h ne zs le with ⊑-cmp {a} {b} {b ⊕ˡ zs} le (⊑-⊕ˡ b zs)
    ... | inj₁ ab = ne ab
    ... | inj₂ ba = lt-up {a} {b} h ba

-- A pair ahead of nothing and under nothing lies past what it is not
-- before.
as-past : ∀ {u u* y y*} → Aside u u* y y* → y ≺ u → y* ≺ u*
as-past {u} {u*} {y} {y*} (o , _ , _ , c , _) lt = other {u*} {y*} c (λ h → ≺-absurd {y} {u} lt (Equivalence.from o h))
