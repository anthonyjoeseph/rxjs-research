{-# OPTIONS --guardedness #-}

-- A HELD STREAM KEEPS A BEGIN AHEAD OF ITS CARRIED ROWS: a carried row
-- outside the exempt instants is met, classically, at the end of some
-- run, whose count before it holds a route of the row's instant; only a
-- begin of that name starts one.
module simultaneous.OpensHeld where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Empty using (⊥)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; trans)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; instant)
open import denotation.EmissionSet using (EmissionSet; Den; enter; out; _≺_)
open import denotation.Laws.Worlds using (InvAt)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root; _≟ᵖ_)
open import simultaneous.Routed using (Held; ExI; ex-exI; nameOf; Carried)
open import simultaneous.Reach using (module Reached)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using (run-row)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.Shut using (r₀)
open import simultaneous.HeldBase using (carried-vis; EnvHeld; Begun; FirstBegun; exI-at)
open import denotation.Laws.Modulus using (≼-≺-≺)
import Data.List as L

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE)

-- A STREAM'S CARRIED ROW, outside the exempt instants, FOLLOWS A BEGIN OF
-- ITS INSTANT.
Opens : ∀ {A} → EmissionSet (IE A) → Pos → List Pos → Set
Opens t p cs = ∀ {y e} → t y e → Carried e → Nl.¬ ExI (p ∷ cs) y
  → Nl.¬ Nl.¬ Σ Pos λ w → t w (out (instEmit (mark begin) (nameOf y))) × w ≺ y × instant w ≡ instant y

opens-held : ∀ {A} {H : Pos → Set} (d : Den (IE A)) p → InvAt H p (enter d p) → ∀ {cs} → Held (enter d p) (p ∷ cs) → Opens (enter d p) p cs
opens-held d p IS hd {y} {e} x c nx k = Reached.reach d p IS x (carried-vis c) λ (rs , run) → from rs run
  where
    from : ∀ rs → Met (enter d p) (rs ++ [ (y , e) ]) → ⊥
    from rs run with Held.covered hd run rs [] refl c (λ ex → nx (ex-exI ex))
    ... | j , eq with cnt-begin r₀ rs (cong proj₂ eq)
    ...   | inj₂ (_ , _ , ())
    ...   | inj₁ (w , i) = k (w , xw , run-before rs run i′ , name-eq {w} {y} (sym (Held.named hd xw)))
      where
        i′ = subst (λ n → (w , out (instEmit (mark begin) n)) ∈ rs) (cong proj₁ eq) i
        xw = proj₁ (run-row run (∈-++⁺ˡ i′))

-- A STREAM THAT OPENS ITS CARRIED ROWS AND KEEPS ITS FIRST BEGIN AHEAD
-- OF A BINDER TIMER'S END BEGAN THOSE ROWS BEFORE THAT END.
begun-of : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} {eh : EnvHeld ρ env cs} {A} {t : EmissionSet (IE A)} {p}
         → Opens t p cs → FirstBegun eh t p → Begun eh t p
begun-of op fb {y} x c nx J wt {yE} aE iy iE κ =
  op x c nx λ (b , tb , by , ib) →
    fb tb (λ e → nx (exI-at {y = y} {b} (sym ib) e)) J wt aE (trans ib iy) iE λ (w , tw , wb , wE , iw) →
      κ (w , tw , ≼-≺-≺ {w} {b} {y} wb by , wE , trans iw ib)
