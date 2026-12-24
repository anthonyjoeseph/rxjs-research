{-# OPTIONS --guardedness #-}

-- WHERE A CONNECT'S PARTS LIE UNDER IT.  An admitted subscription leads
-- no hot row in scope, so a position of its child's world under it lies
-- under the child (`low-child`); and a connect's body, its source's hot
-- in scope too, under itself or its source (`low-body`).
module simultaneous.ConnLow where

open import Data.Empty using (⊥-elim)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import denotation.Position using (Pos; ix; sub; _⊕_)
open import denotation.EmissionSet using (Ev)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; W⁼; here; Hots; not-up)
import quickcheck.Tabled as Tb
open import simultaneous.TableKit using (Rows)
open import simultaneous.TableDen using (DenOf; den; dlist; Admits; reader-free; under-w; HotD; den-cons)

low-child : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {p} → Admits D p → ∀ i N {k} → W⁼ (Hots (den D N)) (p ⊕ [ ix i ]) k → p ⊑ k → (p ⊕ [ ix i ]) ⊑ k
low-child D {p} a i N w pk with under-w w pk
... | inj₁ u         = u
... | inj₂ (inj₁ v)  = ⊥-elim (not-up (proj₁ (proj₁ a)) v (⊑-refl p))
... | inj₂ (inj₂ (h , _ , hh , ph , _)) with dlist D {N} hh
...   | _ , j , _ , r = ⊥-elim (reader-free D a j r {N} here ph)

low-body : ∀ {Γ A} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {t : ℕ → Tb.Listed A} (hD : HotD D t) {p} → Admits D p → ∀ N
         → (∀ {h} {e : Ev A} → Rows (t N) h e → W⁼ (Hots (den D N)) (p ⊕ [ ix 1 ]) h)
         → ∀ {k} → W⁼ (Hots (den (den-cons hD) N)) (p ⊕ [ ix 0 ]) k → p ⊑ k → (p ⊕ [ ix 0 ]) ⊑ k ⊎ (p ⊕ [ ix 1 ]) ⊑ k
low-body D hD {p} a N sw w pk with under-w w pk
... | inj₁ u         = inj₁ u
... | inj₂ (inj₁ v)  = ⊥-elim (not-up (proj₁ (proj₁ a)) v (⊑-refl p))
... | inj₂ (inj₂ (h , _ , hh , ph , hk)) with dlist (den-cons hD) {N} hh
...   | _ , here refl , _ , r = inj₂ (⊑-trans (low-child D a 1 N (sw r) ph) (⊑-trans (⊑-snoc⁺ h) hk))
...   | _ , there j , _ , r   = ⊥-elim (reader-free D a j r {N} here ph)
