{-# OPTIONS --safe --guardedness #-}

-- THE `of`'S ORDER FACTS: each row a step of the subscription's burst,
-- imaged at the same step; no boundary.
module sobs.proof.leaves.OfOrder where

open import Data.List using (List; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import denotation.Position using (_⊕_)
import quickcheck.Tabled as Tb
open import library.TableDen using (Maps; Aligned)
open import sobs.proof.common.TableEnv using (Rest)
open import library.TableFair using (LinkedOn)
open import library.SpinKit using (lastL; lastL-⊕)
open import library.OfSteps using (W; step)
open import sobs.proof.leaves.TableOf using (of-tab)
open import sobs.proof.common.BurstRest using (Both; both; burst-rest)

of-order : ∀ {Γ A} (xs : List A) v vals (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p* S S*
         → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (of-tab xs v vals p p* S S* {Sp})
of-order xs v vals Ψ ρ p p* S S* = burst-rest p p* Ψ ρ (of-tab xs v vals p p* S S*)
  (λ { _ (_ , refl , m) → rows m }) (λ _ ()) (λ _ → record { to = λ () ; from = λ () })
  where
    rows : ∀ {k e} → (k , e) ∈ W p 0 xs → Both p p* k (p* ⊕ [ lastL k ])
    rows m with step p 0 xs m
    ... | a , sa , refl = subst (λ l → Both p p* (p ⊕ [ a ]) (p* ⊕ [ l ])) (sym (lastL-⊕ p a)) (both sa)
