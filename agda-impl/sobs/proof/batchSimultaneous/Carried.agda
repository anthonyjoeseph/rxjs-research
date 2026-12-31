{-# OPTIONS --safe --guardedness #-}

-- A BATCHER'S CLAIMS ASK ONLY FOR ROWS: what groups one run, and ends with
-- it, groups and ends with any run of the same rows.
module sobs.proof.batchSimultaneous.Carried where

open import Data.Bool using (true; false)
open import Data.Maybe using (just; nothing)
open import Data.List using (List)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (mk⇔; module Equivalence)

open import denotation.EmissionSet using (EmissionSet; out; skip; end; pin)
open import denotation.Laws.Alike using (_≐_; rows; to; ≐-sym)
open import denotation.Read using (Run; []; _∷_)
open import sobs.implementation.InstEmit using (InstEmit)
open import library.Stamps using (Rank; ranked; Before; Over; Settled; Closes; Settles)
open import sobs.proof.Relations using (Batches; EndsWith)

run-alike : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ∀ {c rs} → Run t c rs → Run t′ c rs
run-alike a [] = []
run-alike a ((((x , first) , ks , few) , v , past , least) ∷ r) =
  (((to a x , λ y → first (to (≐-sym a) y)) , ks , λ y → few (to (≐-sym a) y)) , v , past , λ y → least (to (≐-sym a) y)) ∷ run-alike a r

module _ {A : Set} {t t′ : EmissionSet A} (a : t ≐ t′) where
  private
    go : ∀ {k e} → t k e → t′ k e
    go = to a

    back : ∀ {k e} → t′ k e → t k e
    back = to (≐-sym a)

  rank-alike : ∀ {k n} → Rank t k n → Rank t′ k n
  rank-alike (is , ord , len , in-is) = is , ord , len , mk⇔
    (λ i → there (Equivalence.to in-is i))
    λ { (ne , inj₁ e) → Equivalence.from in-is (ne , inj₁ e) ; (ne , inj₂ (k , e , x , r)) → Equivalence.from in-is (ne , inj₂ (k , e , back x , r)) }

    where
      there : ∀ {k i} → Before t k i → Before t′ k i
      there (ne , inj₁ e)               = ne , inj₁ e
      there (ne , inj₂ (k , e , x , r)) = ne , inj₂ (k , e , go x , r)

  ranked-to : ∀ k e → ranked t k e → ranked t′ k e
  ranked-to _ (out _) (x , r) = go x , rank-alike r
  ranked-to _ (skip)  x       = go x
  ranked-to _ (end)   x       = go x
  ranked-to _ (pin _) x       = go x

  settles-alike : ∀ {B : Set} {f : A → List B} rs ov → Settles f t rs ov → Settles f t′ rs ov
  settles-alike     rs false _ = _
  settles-alike {f = f} rs true  s = at _ s
    where
      at : ∀ q → Settled f t q → Settled f t′ q
      at nothing  _    = _
      at (just q) left = λ x → left (back x)

  closes-alike : ∀ {B : Set} {f : A → List B} rs ov → Closes f t rs ov → Closes f t′ rs ov
  closes-alike     rs false _ = _
  closes-alike {f = f} rs true  s = at _ s
    where
      at : ∀ q → Over f t q → Over f t′ q
      at nothing  _ = _
      at (just q) (left , inj₁ (k , e , ((x , first) , ks , few) , r)) = (λ x → left (back x)) , inj₁ (k , e , ((go x , λ y → first (back y)) , ks , λ y → few (back y)) , r)
      at (just q) (left , inj₂ (ks , spent)) = (λ x → left (back x)) , inj₂ (ks , λ x past → let (i , y , first) = spent (back x) past in i , go y , λ z → first (back z))

ranked-alike : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ranked t ≐ ranked t′
ranked-alike a = rows λ {k} {e} → ranked-to a k e , ranked-to (≐-sym a) k e

module _ {A : Set} {b : EmissionSet (InstEmit (List A))} {x x′ : EmissionSet (InstEmit A)} (a : x ≐ x′) where

  batches-alike : Batches b x → Batches b x′
  batches-alike (sound , complete) =
      (λ m → let (rx , ov , mx , st , p) = sound m in rx , ov , run-alike (ranked-alike a) mx , settles-alike a rx ov st , p)
    , λ {rx} {ov} mx cl → complete (run-alike (ranked-alike (≐-sym a)) mx) (closes-alike (≐-sym a) rx ov cl)

  ends-alike : EndsWith b x → EndsWith b x′
  ends-alike (outs , into) =
      (λ m en → let (rx , mx , r) = outs m en in rx , run-alike a mx , r)
    , λ mx en → into (run-alike (≐-sym a) mx) en
