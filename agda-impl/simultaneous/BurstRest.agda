{-# OPTIONS --safe --guardedness #-}

-- A LEAF OF ONE BURST: its rows are steps of its subscription's own
-- burst, each imaged at the same step, and its boundaries steps past
-- them.  Its timers none, every order fact is a leaf's (`leaf-rest`); an
-- `of` is one (`of-order`).
module simultaneous.BurstRest where

open import Data.List using (List; []; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (<-irrefl; ≤-<-trans)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; tick)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd)
open import denotation.Simultaneity using (effect-tick)
import quickcheck.Tabled as Tb
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.MadeOrd using (module Made; leaf-rest)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableEnv using (Rest)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableKit using (TR)
open import simultaneous.SpinKit using (lastL; lastL-⊕)
open import simultaneous.TableOf using (Step; at-ix; at-last; W; step; of-tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module _ (p p* : Pos) where
  open Made p p* []

  -- One step under each.
  data Both : Pos → Pos → Set where
    both : ∀ {a} → Step a → Both (p ⊕ [ a ]) (p* ⊕ [ a ])

  both-rw : ∀ {k k*} → Both k k* → Rw k k*
  both-rw (both (at-ix j)) = now [ ix j ] refl (stp j [])
  both-rw (both at-last)   = mk-rw base

  -- Nothing past the close, where the first timer would be created.
  closed : ∀ {k k* y y* c c*} → Both k k* → Both y y* → Mk c c* → c ≺ k → ¬ y ≡ c
  closed (both (at-ix j)) _ base        ck _ = ≺-absurd {p ⊕ [ last ]} {p ⊕ [ ix j ]} ck (Equivalence.from T-≡ (<ᵖ-part p [] [] refl))
  closed (both at-last)   _ base        ck _ = ≺-irrefl {p ⊕ [ last ]} ck
  closed _ (both {a} _) (next mk h _)   _  q = <-irrefl (trans (sym (effect-tick p [ a ])) (cong tick q)) (≤-<-trans (proj₁ (mk-tick mk)) h)

  burst-rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} (R : Rel Sp P Q H H* p p*)
    → (∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Both k (Rel.φ R N k))
    → (∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → ¬ Rel.Put R N k l)
    → (∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                                 (λ z z* → Both z z* × (∀ {y} → Own (TR (P N)) (Rel.Late R N) y → y ≺ z)))
    → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ R
  burst-rest Ψ ρ {P = P} R rows np bc = leaf-rest Ψ ρ [] R (λ N x _ _ → both-rw (rows N x)) np (λ N x y → closed (rows N x) (rows N y))
    (λ N → Inter.weakenX _ _ _ _ _ (λ { {z} (bz , lt) → both-rw bz , λ { {y} o@(_ , x , _) →
      mkPast (λ { refl → ≺-irrefl {y} (lt o) }) (closed bz (rows N x)) } }) (bc N))

-- THE `of`'S ORDER FACTS: each row a step of the subscription's burst,
-- imaged at the same step; no boundary.
of-order : ∀ {Γ A} (xs : List A) v vals (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p* S S*
         → ∀ {Sp} → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (of-tab xs v vals p p* S S* {Sp})
of-order xs v vals Ψ ρ p p* S S* = burst-rest p p* Ψ ρ (of-tab xs v vals p p* S S*)
  (λ { _ (_ , refl , m) → rows m }) (λ _ ()) (λ _ → record { to = λ () ; from = λ () })
  where
    rows : ∀ {k e} → (k , e) ∈ W p 0 xs → Both p p* k (p* ⊕ [ lastL k ])
    rows m with step p 0 xs m
    ... | a , sa , refl = subst (λ l → Both p p* (p ⊕ [ a ]) (p* ⊕ [ l ])) (sym (lastL-⊕ p a)) (both sa)
