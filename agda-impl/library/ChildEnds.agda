{-# OPTIONS --safe --guardedness #-}

-- A POSITION AGAINST ANOTHER'S FIRST CHILD: a row compared with a position
-- one label off its first child compares as with the child, so a marker's
-- place against a pair is its row's.
module library.ChildEnds where

open import Data.List using ([]; _∷_; [_])
open import Data.Product using (_,_; proj₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)
open import denotation.Position using (ix; _⊕_)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (first-child; _⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≺-≼-≺; ≺-ext; ≼-split; ≼-or-≻)
import quickcheck.Tabled as Tb
open import library.TablePos using (_⊕ˡ_; Twin; twin-sym; ⊑-⊕ˡ)
open import library.BelowMark using (below-mark)

-- A row against a position off its first child: as the child.
child-lo : ∀ {b c} → ¬ c ⊑ (b ⊕ [ ix 0 ]) → b ≺ c → (b ⊕ [ ix 0 ]) ≺ c
child-lo {b} {c} n lt with ≼-or-≻ (b ⊕ [ ix 0 ]) c
... | inj₂ gt = ⊥-elim (first-child b {c} lt gt)
... | inj₁ le with ≼-split {b ⊕ [ ix 0 ]} {c} le
...   | inj₁ l    = l
...   | inj₂ refl = ⊥-elim (n (⊑-refl c))

child-hi : ∀ {b c} → ¬ c ⊑ (b ⊕ [ ix 0 ]) → c ≺ (b ⊕ [ ix 0 ]) → c ≺ b
child-hi {b} {c} n lt with below-mark {c} {b} lt
... | inj₁ l    = l
... | inj₂ refl = ⊥-elim (n ([ ix 0 ] , refl))

-- So a marker's place against a pair is its row's.
row-lo : ∀ {b b* c c*} → Twin (b ⊕ [ ix 0 ]) (b* ⊕ [ ix 0 ]) c c* → (b ≺ c ⇔ b* ≺ c*)
row-lo {b} {b*} {c} {c*} (o , _ , _ , n , _ , n*) =
  mk⇔ (λ h → ≺-trans {b*} {b* ⊕ [ ix 0 ]} {c*} (≺-ext b* []) (Equivalence.to o (child-lo {b} {c} n h)))
      (λ h → ≺-trans {b} {b ⊕ [ ix 0 ]} {c} (≺-ext b []) (Equivalence.from o (child-lo {b*} {c*} n* h)))

row-hi : ∀ {b b* c c*} → Twin (b ⊕ [ ix 0 ]) (b* ⊕ [ ix 0 ]) c c* → (c ≺ b ⇔ c* ≺ b*)
row-hi {b} {b*} {c} {c*} t@(_ , _ , _ , n , _ , n*) =
  mk⇔ (λ h → child-hi {b*} {c*} n* (Equivalence.to o (≺-trans {c} {b} {b ⊕ [ ix 0 ]} h (≺-ext b []))))
      (λ h → child-hi {b} {c} n (Equivalence.from o (≺-trans {c*} {b*} {b* ⊕ [ ix 0 ]} h (≺-ext b* []))))
  where o = proj₁ (twin-sym {b ⊕ [ ix 0 ]} {b* ⊕ [ ix 0 ]} {c} {c*} t)

-- A position before what lies under it.
past-ˡ : ∀ x {l ls} → x ≺ (x ⊕ˡ (l ∷ ls))
past-ˡ x {l} {ls} = ≺-≼-≺ {x} {x ⊕ [ l ]} {(x ⊕ [ l ]) ⊕ˡ ls} (≺-ext x []) (⊑-≼ (⊑-⊕ˡ (x ⊕ [ l ]) ls))
