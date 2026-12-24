{-# OPTIONS --guardedness #-}
module simultaneous.FairProbe where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
import quickcheck.Tabled as Tb
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt; Corr)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableEnv using (RestAt)
open import simultaneous.TableFair using (Fair; fair; mkFresh; mkClears; mkLanes)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

under-inst : ∀ {a b} → a ⊑ b → instantOf b ≡ instantOf a
under-inst {a} (ls , refl) = inst-⊕ a ls

no-later-row : ∀ {A} {Ψ : Maps []} {ρ : ℕ → All Tb.Listed []} {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
                 {R : Rel Sp P Q p p*} → RestAt Ψ ρ p p* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k
             → ¬ instantOf k ≡ instantOf p → ⊥
no-later-row {Ψ = Ψ} {ρ} {p = p} {p*} {R} Rs N {k} x un nl ni =
  proj₁ (proj₂ (proj₂ (RestAt.twin Rs N F (inj₂ (tt , mkFresh λ ())) x un nl))) (⊑-refl k)
  where
    H = Corr.home (Rel.corr R N) x un nl
    ni* : ¬ instantOf (Rel.φ R N k) ≡ instantOf p*
    ni* e = ni (Equivalence.to H e)
    F : Fair Ψ ρ N p p* true k (Rel.φ R N k)
    F = fair
      ( mk⇔ (λ lt → ⊥-elim (≺-irrefl {p} (≼-≺-≺ {p} {k} {p} (Rel.after R x) lt)))
            (λ lt → ⊥-elim (≺-irrefl {p*} (≼-≺-≺ {p*} {Rel.φ R N k} {p*} (Rel.after-φ R x un nl) lt)))
      , mk⇔ (Equivalence.from H) (Equivalence.to H)
      , (λ u → ni (sym (under-inst u))) , (λ u → ni (under-inst u))
      , (λ u → ni* (sym (under-inst u))) , (λ u → ni* (under-inst u)) )
      (RestAt.linked Rs N x un nl)
      (mkClears λ ()) (mkLanes λ ()) (λ ()) (λ ())
