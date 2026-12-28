{-# OPTIONS --safe --guardedness #-}

-- THE ROWS' CORRESPONDENCE CONFINES THE ELABORATION IN TIME.  Of two runs
-- whose rows correspond (`Corr`), every live elaborated row before a
-- plain row's image lies in the subscription's instant or in the instant
-- of the image of a plain row at or before that one (`confined`).
--
-- So where finitely many plain rows precede a row, the elaborated rows
-- before its image lie in finitely many instants, and what a termination
-- argument still owes is inside one instant: finitely many elaborated
-- rows of it before the image.  No hang and no cut is named.
module scratch.Confined where

open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _≟ᵖ_; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; EmissionSet; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-or-≻; ≺→≼; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.Attribution using (Live)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HeldSrc using (between-inst)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module _ {A : Set} {s s* : Pos} {φ : Pos → Pos} {Put : Pos → Pos → Set} {Late Hd : Pos → Set}
  {L : EmissionSet A} {L* : EmissionSet (IE A)} (C : Corr s s* φ Put Late Hd L L*) where

  open Corr C

  confined : ∀ {k e m e′} → L k e → Unpinned e → ¬ Late k → L* m e′ → Live L* m → ¬ Hd m → m ≺ φ k
           → instantOf m ≡ instantOf s* ⊎ Σ Pos λ k′ → Σ (Ev A) λ e₁ → L k′ e₁ × k′ ≼ k × instantOf (φ k′) ≡ instantOf m
  confined {k} {e} {m} x un nl y lv nh mk with place y lv
  ... | inj₂ hd = ⊥-elim (nh hd)
  ... | inj₁ (inj₁ at-s) = inj₁ at-s
  ... | inj₁ (inj₂ (k′ , e₁ , x′ , un′ , nl′ , _ , side , iq)) with ≼-or-≻ k′ k
  ...   | inj₁ le = inj₂ (k′ , e₁ , x′ , le , iq)
  ...   | inj₂ kk′ with side
  ...     | inj₁ after = ⊥-elim (after (≺-trans {m} {φ k} {φ k′} mk im))
    where im = mono x x′ un un′ nl nl′ kk′
  ...     | inj₂ leads = ⊥-elim (leads x un (Equivalence.to (inst x x′ un un′ nl nl′) (trans (sym same) (sym iq))) kk′)
    where
      im = mono x x′ un un′ nl nl′ kk′
      same : instantOf m ≡ instantOf (φ k)
      same = between-inst {m} {φ k} {φ k′} mk (≺→≼ {φ k} {φ k′} im) iq
