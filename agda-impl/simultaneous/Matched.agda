{-# OPTIONS --safe --guardedness #-}

-- A PLAIN EVENT AND THE ELABORATED EVENT SHOWING IT (`M`): a value by the
-- one value its image reads, an end by an end, a skip by a skip or by an
-- image reading nothing.
module simultaneous.Matched where

open import Data.List using ([]; _∷_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using ([_,_])
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; Unpinned)
import quickcheck.Tabled as Tb
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (module Elaborate)
open import library.Attribution using (Every; One; Reads; Match; Shown)

open Elaborate {C = Timeline} ending using (IE)

M : ∀ {A : Set} → Ev A → Ev (IE A) → Set
M = Match Every (One valuesOf) (Reads valuesOf)

-- A matched end is an end.
ends : ∀ {A : Set} {e : Ev A} → Unpinned e → M e end → e ≡ end
ends {e = out a} _ (c , _) with c tt
... | _ , () , _
ends {e = skip} _ (_ , d) = ⊥-elim (d (λ ()) tt)
ends {e = end} _ _ = refl

-- A shown elaborated value is matched by the value it reads.
m-back : ∀ {A : Set} {e : Ev A} {x : IE A} → Unpinned e → M e (out x) → Shown (One valuesOf) (out x)
       → Σ A λ a → e ≡ out a × valuesOf x ≡ a ∷ []
m-back {e = out a} _ (c , _) _ with c tt
... | _ , refl , rd = a , refl , rd
m-back {e = skip} _ (_ , d) sh = ⊥-elim (d (λ ()) sh)
m-back {e = end} _ (c , _) _ with c tt
... | ()

m-val : ∀ {A : Set} {a : A} {x : IE A} → valuesOf x ≡ a ∷ [] → M (out a) (out x)
m-val rd = (λ _ → _ , refl , rd) , (λ n → ⊥-elim (n tt))

m-ee : ∀ {A : Set} → M {A} end end
m-ee = (λ _ → refl) , (λ n → ⊥-elim (n tt))

m-ss : ∀ {A : Set} → M {A} skip skip
m-ss = (λ ()) , (λ _ ())
