{-# OPTIONS --safe --guardedness #-}

-- A STREAM'S PROPER ROWS ARE IDLE WHERE THE STREAM IS: past an end only
-- silent rows lie, so every row told of is proper, every row before a
-- proper row is, and a run of the proper rows is a run of the stream.
module simultaneous.ProperIdle where

open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.EmissionSet using (Ev; end; EmissionSet; Proper; Few; Silent; _≺_)
open import denotation.Read using (Run; Visible; cursor; loud)
import denotation.Read as R
open import denotation.Laws.Modulus using (≺-trans; ≼-or-≻; ≼-split)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Idle)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module _ {A : Set} {S : EmissionSet (IE A)}
         (quiet : ∀ {c y e} → S c end → S y e → c ≺ y → Silent e)
         (func : ∀ {y e e′} → S y e → S y e′ → e ≡ e′) where

  private
    vis : ∀ {y e} → S y e → Visible e → Proper S y e
    vis r v = r , λ sc cy → loud v (quiet sc r cy)

    below : ∀ {q e k e′} → Proper S q e → S k e′ → k ≺ q → Proper S k e′
    below {q} {k = k} pq rk kq = rk , λ {c} sc ck → proj₂ pq sc (≺-trans {c} {k} {q} ck kq)

    few-up : ∀ {q e} → Proper S q e → Few (Proper S) q → Few S q
    few-up pq (ks , h) = ks , λ rk kq → h (below pq rk kq) kq

  -- A run of the proper rows is a run of the stream.
  run-up : ∀ {c rs} → Run (Proper S) c rs → Run S c rs
  run-up R.[] = R.[]
  run-up ((((pq , _) , fw) , v , a , l) R.∷ rest) = ((pq , few-up pq fw) , v , a , λ rk v′ ak → l (vis rk v′) v′ ak) R.∷ run-up rest

  proper-idle : Idle S → Idle (Proper S)
  proper-idle idle mt ne nz no = idle (run-up mt) ne nz λ (y , e , sy , vy , r) → no (y , e , vis sy vy , vy , r)
