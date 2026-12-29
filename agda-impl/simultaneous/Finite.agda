{-# OPTIONS --safe --guardedness #-}

-- A CLOSED PROGRAM OF FINITE INSTANTS LISTS ITS ROWS (`listed`): before
-- any position, the rows of the cut that overruns by no instant up to it,
-- finitely many and every one.  So what a proof decides of a run up to a
-- position, it decides over a list.
--
-- What the elaboration adds never overruns, so the wrapped program
-- (`wrapped-finite`), its restamp, and the batcher over it
-- (`batched-finite`) are of finite instants where the core is.
module simultaneous.Finite where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_]; filter) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; _+_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; cold; of; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; _<ᵖ_; tick)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Few; _≺_; enter; ⟦_⟧; at-out; on-out; at-skip; on-skip)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≺→≼)
open import denotation.Laws.Worlds using (Ok; Hots)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.InstEmit using (completed)
open import simultaneous.Listing using (listC-ok; listC-exact)
open import simultaneous.ListTR using (of2; o₀; o₁)
open import simultaneous.Overrun using (Over; After; outer; lane; source; body)
open import simultaneous.OverrunAgree using (cut-ag)
open import simultaneous.OverStill using (still)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableTop using (core₀)

open Equivalence using (to)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; concatˢ; marked; wrapped; batchSimultaneous)

------------------------------------------------------------------------
-- Listed rows

-- The rows before `q`, every one and nothing else.
Listed : ∀ {A} → EmissionSet A → Pos → Set
Listed t q = Σ (List Pos) λ ks → (∀ {k e} → t k e → k ≺ q → k ∈ ks) × (∀ {k} → k ∈ ks → k ≺ q × Σ _ (t k))

Listing : ∀ {A} → EmissionSet A → Set
Listing t = ∀ q → Listed t q

listing-few : ∀ {A} {t : EmissionSet A} → Listing t → ∀ {q} → Few t q
listing-few l {q} = proj₁ (l q) , λ {k} → proj₁ (proj₂ (l q)) {k}

private
  -- An exact table lists its rows before any position.
  listed-exact : ∀ {A} {L : Tb.Listed A} {t : EmissionSet A} → Exact L t → Listing t
  listed-exact {L = L} {t} ex q = ks , cover , back
    where
      ks : List Pos
      ks = filter (λ k → T? (k <ᵖ q)) (mapL proj₁ (rows L))

      cover : ∀ {k e} → t k e → k ≺ q → k ∈ ks
      cover x kq = ∈-filter⁺ (λ k → T? (k <ᵖ q)) (∈-map⁺ proj₁ (complete ex x)) kq

      back : ∀ {k} → k ∈ ks → k ≺ q × Σ _ (t k)
      back mk with ∈-filter⁻ (λ k → T? (k <ᵖ q)) {xs = mapL proj₁ (rows L)} mk
      ... | mk′ , kq with ∈-map⁻ proj₁ mk′
      ...   | (k , e) , mr , refl = kq , e , sound ex mr

  -- Listed rows carry across an agreement up to the cut.
  listed-ag : ∀ {A} {t t′ : EmissionSet A} {q} → AgreeTo q t t′ → Listed t q → Listed t′ q
  listed-ag {q = q} ag (ks , cover , back) =
    ks , (λ {k} x kq → cover (proj₂ (upto ag {k} (≺→≼ {k} {q} kq)) x) kq)
       , λ {k} mk → proj₁ (back mk) , proj₁ (proj₂ (back mk)) , proj₁ (upto ag {k} (≺→≼ {k} {q} (proj₁ (back mk)))) (proj₂ (proj₂ (back mk)))

------------------------------------------------------------------------
-- Finite instants

-- Up to any instant some cut of the program at `p` never overruns.
Finite : ∀ {A} → Obs Timeline [] A → Pos → Set
Finite o p = ∀ T → Σ ℕ λ n → After (Over (3 + n) n o [] p) T

-- Sealed: consumers read its type, never its body.
opaque
  listed : ∀ {A} (o : Obs Timeline [] A) p → Ok (Hots []) p → Finite o p → Listing (enter (⟦ o ⟧ []) p)
  listed o p ok fin q with fin (tick q)
  ... | n , clear with listC-ok (3 + n) n o tt p
  ... | l , eq , u = listed-ag (cut-ag (3 + n) n o p ok clear) (listed-exact (listC-exact (3 + n) n o [] p eq u) q)

------------------------------------------------------------------------
-- What the elaboration adds

private
  -- A timer of one value never overruns.
  lone-over : ∀ {X : Set} {x : X} n p {b} → ¬ Over (3 + n) n (cold (lone x)) [] p b
  lone-over n p (_ , at-out , ())
  lone-over n p (_ , on-out at-skip , s≤s ())
  lone-over n p (_ , on-out (on-skip ()) , _)

  wrap-over : ∀ {A} n (s : Obs Timeline [] (IE A)) {b} → Over (3 + n) n (wrapped s) [] root b → Over (3 + n) n s [] core₀ b
  wrap-over n s (lane (x , refl) v) with to (of2 (3 + n) n true false root) x
  ... | o₁ = ⊥-elim (lone-over n _ v)
  ... | o₀ with v
  ...   | source w = w
  ...   | body _ w = ⊥-elim (still (3 + n) n (concatˢ (connected (here refl)) (of (marked completed ∷ []))) _ _ (tt , λ { true → tt ; false → tt }) w)

wrapped-finite : ∀ {A} (s : Obs Timeline [] (IE A)) → Finite s core₀ → Finite (wrapped s) root
wrapped-finite s fin T = proj₁ (fin T) , λ v → proj₂ (fin T) (wrap-over (proj₁ (fin T)) s v)

batched-finite : ∀ {A} (s : Obs Timeline [] (IE A)) → Finite s root → Finite (batchSimultaneous s) root
batched-finite s fin T = proj₁ (fin T) , λ { (outer v) → proj₂ (fin T) v ; (lane _ ()) }
