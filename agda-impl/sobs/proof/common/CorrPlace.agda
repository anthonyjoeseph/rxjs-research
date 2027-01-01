{-# OPTIONS --safe --guardedness #-}

-- A CORRESPONDENCE'S PLACE, FROM ITS LEAST ROW OF AN INSTANT: a plain
-- row whose image shares `m`'s instant places `m`.  The least unpinned
-- plain row of that instant leads it, and is imaged in it, or is put,
-- homed only in the subscription's instant, which the image then shares.
-- With it, the least row of a listed table, and a listed table's end,
-- decided.
module sobs.proof.common.CorrPlace where

open import Data.Maybe using (Maybe)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; skip; Unpinned; EmissionSet; _≺_; _≼_)
import quickcheck.Tabled as Tb
open import sobs.implementation.InstEmit using (IE)
open import library.Readings using (instantOf)
open import library.TableKit using (TR)
open import sobs.proof.common.Matched using (M)
open import library.LeastRow using (least-tr; InInst; in-inst?)

module PlaceBy {A : Set} (s s* : Pos) (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late : Pos → Set)
               (t : Maybe (Tb.Listed A)) (L* : EmissionSet (IE A)) where
  Imaged : Pos → Ev A → Set
  Imaged k e = Σ (Ev (IE A)) λ e′ → L* (φ k) e′ × M e e′

  Homed : Pos → Set
  Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR t k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  PutAt : Pos → Set
  PutAt k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → L* l e′ × Put k l) × Homed k

  Leads : Pos → Set
  Leads k = ∀ {k′ e′} → TR t k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  Place : Pos → Set
  Place m = instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR t k e × Unpinned e × ¬ Late k × Imaged k e × (φ k ≼ m ⊎ Leads k) × instantOf (φ k) ≡ instantOf m

  place-by : (∀ {k e} → TR t k e → Unpinned e → (Imaged k e × ¬ Late k) ⊎ (e ≡ skip × Late k × PutAt k))
           → (∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′
              → (instantOf (φ k) ≡ instantOf (φ k′) ⇔ instantOf k ≡ instantOf k′))
           → (∀ {k e} → TR t k e → Unpinned e → ¬ Late k → (instantOf (φ k) ≡ instantOf s* ⇔ instantOf k ≡ instantOf s))
           → ∀ {k e m} → TR t k e → Unpinned e → ¬ Late k → instantOf (φ k) ≡ instantOf m → Place m
  place-by row→ inst home {k} {m = m} x₁ un₁ nl₁ ik = from-low (least-tr t (InInst k) (in-inst? k) x₁ (un₁ , refl))
    where
      Low : Set
      Low = Σ Pos λ m₀ → Σ (Ev A) λ e₀ → TR t m₀ e₀ × InInst k m₀ e₀ × (∀ {k′ e′} → TR t k′ e′ → InInst k k′ e′ → m₀ ≼ k′)

      at : ∀ {m₀ e₀} → TR t m₀ e₀ → Unpinned e₀ → instantOf m₀ ≡ instantOf k → (∀ {k′ e′} → TR t k′ e′ → InInst k k′ e′ → m₀ ≼ k′)
         → (Imaged m₀ e₀ × ¬ Late m₀) ⊎ (e₀ ≡ skip × Late m₀ × PutAt m₀) → Place m
      at {m₀} {e₀} x₀ un₀ i₀ lo (inj₁ (im₀ , nl₀)) =
        inj₂ (m₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ (λ x′ un′ i′ → lo x′ (un′ , trans i′ i₀))
             , trans (Equivalence.from (inst x₀ x₁ un₀ un₁ nl₀ nl₁) i₀) ik)
      at x₀ un₀ i₀ lo (inj₂ (_ , _ , _ , inj₁ ip)) =
        inj₁ (trans (sym ik) (Equivalence.from (home x₁ un₁ nl₁) (trans (sym i₀) ip)))
      at x₀ un₀ i₀ lo (inj₂ (_ , _ , _ , inj₂ (_ , _ , x′ , un′ , _ , _ , lt , i′))) = ⊥-elim (lo x′ (un′ , trans i′ i₀) lt)

      from-low : Low → Place m
      from-low (_ , _ , x₀ , (un₀ , i₀) , lo) = at x₀ un₀ i₀ lo (row→ x₀ un₀)
