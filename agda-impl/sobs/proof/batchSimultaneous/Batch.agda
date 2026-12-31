{-# OPTIONS --safe --guardedness #-}

-- WHAT A BATCH MEANS, said of the run it batches and nothing else: the
-- values of an instant, held as they come (`Held`), leave as one list
-- when the instant is over, or when the run ends in it.  An instant with
-- no value has no list.
--
-- WHERE IN ITS INSTANT A LIST LEAVES: at the instant's end as told to its
-- last emit.  So it leaves after every plain value of the instant, and
-- after every list the run it batches lets go in that instant, each of
-- which is an emit of that run.
--
-- `begin` marks each emit for whoever batches the batch.  The work a
-- batch does unseen is given beforehand (`quiet`): it says nothing of
-- what is shown, only what a reader waits through.
module sobs.proof.batchSimultaneous.Batch where

open import Data.List using (List; _∷_; _++_; [_])
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import denotation.Position using (Pos; instant; ix; last; _⊕_)
open import denotation.EmissionSet using (EmissionSet; out; end; Silent; Few; _≺_; _≼_; module Values)
open import sobs.implementation.InstEmit using (InstEmit; begin; value; valuesOf)
open import sobs.proof.batchSimultaneous.Place using (module Place)

module _ {A : Set} (X : EmissionSet (InstEmit A)) where
  open Values X using (Next)

  -- The values of `q`'s instant, up to the emit at `q`.
  data Held : Pos → List A → Set where
    first : ∀ {q e} → X q (out e) → (∀ {k e′} → X k (out e′) → q ≼ k) → Held q (valuesOf e)
    more  : ∀ {q vs q′ e} → Held q vs → X q′ (out e) → q ≺ q′ → Next q q′ → instant q′ ≡ instant q → Held q′ (vs ++ valuesOf e)
    fresh : ∀ {q vs q′ e} → Held q vs → X q′ (out e) → q ≺ q′ → Next q q′ → instant q′ ≢ instant q → Held q′ (valuesOf e)

  -- No emit of `q`'s instant comes after it.
  Last : Pos → Set
  Last q = ∀ {k e} → X k (out e) → q ≺ k → instant k ≢ instant q

  -- The run does not end in `q`'s instant.
  Goes : Pos → Set
  Goes q = ∀ {c} → X c end → instant c ≢ instant q

  -- The batch subscribed at `p`, its unseen work `Q`.
  module _ (Q : EmissionSet (InstEmit (List A))) (p : Pos) where
    open Place p

    data BatchT : EmissionSet (InstEmit (List A)) where
      marks  : ∀ {q vs} → Held q vs → BatchT (shows (rq q)) (out begin)
      leaves : ∀ {q v vs} → Held q (v ∷ vs) → Last q → Goes q → Few X (oq q) → BatchT (shows (oq q)) (out (value (v ∷ vs)))
      closes : ∀ {q v vs c} → Held q (v ∷ vs) → Last q → X c end → instant c ≡ instant q → BatchT (shows (dq c ⊕ [ ix 0 ])) (out (value (v ∷ vs)))
      ends   : ∀ {c} → X c end → BatchT (dq c ⊕ [ last ]) end
      quiet  : ∀ {k e} → Q k e → Silent e → BatchT k e

  -- Held at an emit.
  held-val : ∀ {q vs} → Held q vs → Σ (InstEmit A) λ e → X q (out e)
  held-val (first x _)       = _ , x
  held-val (more _ x _ _ _)  = _ , x
  held-val (fresh _ x _ _ _) = _ , x
