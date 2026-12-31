{-# OPTIONS --safe --guardedness #-}

-- `take(1)`, SUBSCRIBED ANYWHERE: the one value it shows is its source's
-- first, at once.
module composite.proof.debounce.First where

open import Data.Bool using (T; not)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; [_])
open import Data.Nat using (_<ᵇ_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (tt)

open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (out; at-out; on-out; DenEnv; EmissionSet; _≼_; enter; ⟦_⟧; module Joining; module TakeWhile;
  module Scan)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (reached; few-visible)
open import composite.implementation.Operators using (take; counting)

module _ {Γ : List Set} {A : Set} {ρ : DenEnv Γ} (s : Unbatched Γ A) {p : Pos} where
  private
    O : EmissionSet A
    O = enter (⟦ plain s ⟧ ρ) p

    Acc = Scan.Acc counting (0 , []) O

    -- Any count shuts it.
    shuts : ∀ {q st} → Acc q st → T (not (proj₁ st <ᵇ 1))
    shuts (Scan.acc₀ _ _)    = tt
    shuts (Scan.acc _ _ _ _) = tt

  first-only : ∀ {z a} → enter (⟦ plain (take 1 s) ⟧ ρ) p z (out a) → Σ Pos λ y → O y (out a) × (∀ {k b} → O k (out b) → y ≼ k) × y ⊑ z
  first-only (Joining.run () _ , _)
  first-only (Joining.lane (TakeWhile.pass (Scan.sval (Scan.acc₀ _ _) , _) () _ , _) _ _ _ _ , _)
  first-only (Joining.lane (TakeWhile.pass (Scan.sval (Scan.acc _ _ _ _) , _) () _ , _) _ _ _ _ , _)
  first-only (Joining.lane (TakeWhile.fail {q} (Scan.sval (Scan.acc₀ y mn) , _) _ _ _ , _) _ ((at-out , _) , _) _ _ , _) =
    q , y , mn , ⊑-trans {q} (⊑-snoc⁺ q) (⊑-trans {q ⊕ [ ix 0 ]} (⊑-snoc⁺ (q ⊕ [ ix 0 ])) (⊑-snoc⁺ ((q ⊕ [ ix 0 ]) ⊕ [ ix 1 ])))
  first-only (Joining.lane (TakeWhile.fail (Scan.sval (Scan.acc₀ _ _) , _) _ _ _ , _) _ ((on-out () , _) , _) _ _ , _)
  first-only (Joining.lane (TakeWhile.fail {q′} sc@(Scan.sval (Scan.acc {q} ac _ lt _) , _) _ nf _ , _) _ _ _ _ , _) =
    ⊥-elim (nf (q , _ , reached (few-visible sc tt) (≺→≼ {q} {q′} lt) (Scan.sval ac) , shuts ac , lt))
