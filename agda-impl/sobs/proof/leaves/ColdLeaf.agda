{-# OPTIONS --safe --guardedness #-}

-- A COLD'S STEPS AND THE ELABORATED COLD'S.  The cold's stream at `p` and
-- at `p*`, where the elaboration subscribes it, step together, at one
-- depth, their timers created alike (`Mk`).  So a step and its partner are
-- a leaf's row (`Rw`).
module sobs.proof.leaves.ColdLeaf where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Properties using (∷ʳ-injectiveʳ)
open import Data.Nat using (_<_)
open import Data.Nat.Properties using (<-irrefl; ≤-<-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; ix; last; cascade; _∙_; _⊕_; tick)
open import denotation.Events using (From; start)
open import denotation.EmissionSet using (Ev; end; InE)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Worlds using (∙-inj)
open import denotation.Simultaneity using (effect-tick)
open import library.ColdWalk using (Step; now; late; stop; module Walk)
open import sobs.proof.leaves.MadeOrd using (module Made)

-- A step is not the close.
step-off : ∀ x {i} → ¬ x ⊕ [ ix i ] ≡ x ⊕ [ last ]
step-off (_ ∙ xs) q with ∷ʳ-injectiveʳ xs xs (proj₂ (∙-inj q))
... | ()

module Steps {A : Set} (p p* : Pos) (tk : tick p* ≡ tick p) where
  open Made p p* [] hiding (now; late)
  private module M = Made p p* []

  St : Pos → Pos → Ev A → Set
  St = Step p p* Mk

  -- Each step at `p` has one at `p*`, and each at `p*` one at `p`.
  walk→ : ∀ (m : From A 0) {k e} (x : InE (start p m) k e) → Σ Pos λ k* → Σ (InE (start p* m) k* e) λ y → depth y ≡ depth x × St k k* e
  walk→ = Walk.walk p p* tk Mk base next

  walk← : ∀ (m : From A 0) {k* e} (y : InE (start p* m) k* e) → Σ Pos λ k → Σ (InE (start p m) k e) λ x → depth x ≡ depth y × St k k* e
  walk← m y = let (k , x , d , s) = Walk.walk p* p (sym tk) (λ a* a → Mk a a*) base (λ c h* h → next c h h*) m y in k , x , d , flip s
    where
      flip : ∀ {k* k e} → Step p* p (λ a* a → Mk a a*) k* k e → St k k* e
      flip (now i w)          = now i w
      flip (late i c h* h w)  = late i c h h* w
      flip (stop c)           = stop c

  -- The subscription's tick before a timer's.
  before : ∀ {a a* T} → Mk a a* → tick a < T → tick a* < T → tick p < T × tick p* < T
  before mk h h* = ≤-<-trans (proj₁ (mk-tick mk)) h , ≤-<-trans (proj₂ (mk-tick mk)) h*

  -- A step of the burst is at no timer's.
  apart : ∀ {l a a* T l′} → Mk a a* → tick a < T → tick a* < T → ¬ p ⊕ [ l ] ≡ (cascade T a l′ ∙ [])
  apart {l} mk h h* q = <-irrefl (trans (sym (effect-tick p [ l ])) (cong tick q)) (proj₁ (before mk h h*))

  -- A step at what makes a timer is the end.
  is-end : ∀ {k k* e a a*} → St k k* e → Mk a a* → k ≡ a → e ≡ end
  is-end (now i _)           base           q  = ⊥-elim (step-off p q)
  is-end (now i _)           (next mk h h*) q  = ⊥-elim (apart mk h h* q)
  is-end (late i mk h h* _)  base           q  = ⊥-elim (apart mk h h* (sym q))
  is-end (late i _ _ _ _)    (next _ _ _)   ()
  is-end (stop _)            _              _  = refl

  -- A step and its partner, a leaf's row.
  as-row : ∀ {k k* e} → St k k* e → Rw k k*
  as-row (now i _)          = M.now [ ix i ] refl (stp i [])
  as-row (late i mk h h* _) = M.late (ix i) mk h h* refl
  as-row (stop mk)          = mk-rw mk
