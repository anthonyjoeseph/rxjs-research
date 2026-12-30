{-# OPTIONS --safe --guardedness #-}

-- A TAG'S RENDER LISTS ITS WRITTEN-OUT ROWS (`rend-rows`).  The render
-- is one `of`, subscribed one step under the tag: an early value alone,
-- a late value after its `begin`, a late completion's `begin`, nothing
-- for any other tag.
module simultaneous.ColdRend where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (of)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (end; Den; LaneOf; _≺_)
import quickcheck.Tabled as Tb
open import simultaneous.InstEmit using (InstEmit; value; begin)
open import simultaneous.SObs using (Tag; val; cdone; tick; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv; of-is)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (laneD; tr-at; at-tr; ent; Of1; Of2; o₀; o₁; oₑ; of1; of2)
open import simultaneous.ColdOrder using (down)
open import simultaneous.ColdRows using (module At)

open Elaborate {C = Timeline} ending using (render)

module Rnd {A : Set} (K n : ℕ) {Δ : List Set} (ρ : All Tb.Listed Δ) (uρ : UncutEnv ρ) (P : Pos) where
  open At {A} P using (Rend; r-end; r-sv; r-ab; r-av; r-cb)

  fR : Bool × Tag A → Den (InstEmit A)
  fR = laneD K n (λ x → of (render x)) ρ

  private
    one-to : ∀ {q a k e} → Of1 (q ⊕ [ ix 1 ]) (value a) k e → Rend q (false , val a) k e
    one-to o₀ = r-sv
    one-to oₑ = r-end

    one-fr : ∀ {q a k e} → Rend q (false , val a) k e → Of1 (q ⊕ [ ix 1 ]) (value a) k e
    one-fr r-sv  = o₀
    one-fr r-end = oₑ

    two-to : ∀ {q a k e} → Of2 (q ⊕ [ ix 1 ]) begin (value a) k e → Rend q (true , val a) k e
    two-to o₀ = r-ab
    two-to o₁ = r-av
    two-to oₑ = r-end

    two-fr : ∀ {q a k e} → Rend q (true , val a) k e → Of2 (q ⊕ [ ix 1 ]) begin (value a) k e
    two-fr r-ab  = o₀
    two-fr r-av  = o₁
    two-fr r-end = oₑ

    done-to : ∀ {q k e} → Of1 (q ⊕ [ ix 1 ]) begin k e → Rend q (true , cdone) k e
    done-to o₀ = r-cb
    done-to oₑ = r-end

    done-fr : ∀ {q k e} → Rend q (true , cdone) k e → Of1 (q ⊕ [ ix 1 ]) begin k e
    done-fr r-cb  = o₀
    done-fr r-end = oₑ

    -- No render.
    e-to : ∀ {q x k e} → TR (listC K n (of {A = InstEmit A} []) ρ (q ⊕ [ ix 1 ])) k e → Rend q x k e
    e-to {q} x with tr-at (of-is K n [] (q ⊕ [ ix 1 ])) x
    ... | here refl = r-end

    e-fr : ∀ {q} → TR (listC K n (of {A = InstEmit A} []) ρ (q ⊕ [ ix 1 ])) (q ⊕ [ ix 1 ] ⊕ [ last ]) end
    e-fr {q} = at-tr (of-is K n [] (q ⊕ [ ix 1 ])) (here refl)

  rend-to : ∀ q x {k e} → TR (listC K n (of (render x)) ρ (q ⊕ [ ix 1 ])) k e → Rend q x k e
  rend-to q (false , val a) t = one-to (Equivalence.to (of1 K n (value a) {ρ = ρ} (q ⊕ [ ix 1 ])) t)
  rend-to q (true  , val a) t = two-to (Equivalence.to (of2 K n begin (value a) {ρ = ρ} (q ⊕ [ ix 1 ])) t)
  rend-to q (true  , cdone) t = done-to (Equivalence.to (of1 K n begin {ρ = ρ} (q ⊕ [ ix 1 ])) t)
  rend-to q (false , cdone) t = e-to t
  rend-to q (true  , tick)  t = e-to t
  rend-to q (false , tick)  t = e-to t

  rend-fr : ∀ q x {k e} → Rend q x k e → TR (listC K n (of (render x)) ρ (q ⊕ [ ix 1 ])) k e
  rend-fr q (false , val a) r = Equivalence.from (of1 K n (value a) {ρ = ρ} (q ⊕ [ ix 1 ])) (one-fr r)
  rend-fr q (true  , val a) r = Equivalence.from (of2 K n begin (value a) {ρ = ρ} (q ⊕ [ ix 1 ])) (two-fr r)
  rend-fr q (true  , cdone) r = Equivalence.from (of1 K n begin {ρ = ρ} (q ⊕ [ ix 1 ])) (done-fr r)
  rend-fr q (false , cdone) r-end = e-fr
  rend-fr q (true  , tick)  r-end = e-fr
  rend-fr q (false , tick)  r-end = e-fr

  -- A render's rows lie under its subscription.
  rend-past : ∀ q {x k e} → Rend q x k e → (q ⊕ [ ix 1 ]) ≺ k
  rend-past q r-end = down (q ⊕ [ ix 1 ]) last
  rend-past q r-sv  = down (q ⊕ [ ix 1 ]) (ix 0)
  rend-past q r-ab  = down (q ⊕ [ ix 1 ]) (ix 0)
  rend-past q r-av  = down (q ⊕ [ ix 1 ]) (ix 1)
  rend-past q r-cb  = down (q ⊕ [ ix 1 ]) (ix 0)

  rend-rows : ∀ q x {k e} → LaneOf fR q x k e ⇔ Rend q x k e
  rend-rows q x = mk⇔ (λ l → rend-to q x (proj₁ (proj₁ l)))
                      (λ r → ent K n (of (render x)) uρ (q ⊕ [ ix 1 ]) (rend-fr q x r) , rend-past q r)
