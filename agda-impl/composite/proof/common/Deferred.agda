{-# OPTIONS --safe --guardedness #-}

-- A DEFER UNFOLDED.  The program under a `defer` shows its rows one step
-- further down, and the guard shows nothing: the two run as one.
module composite.proof.common.Deferred where

open import Data.List using ([]; [_]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Tree using (Later; LaterOf; defer)
open import denotation.Position using (Pos; ix; _⊕_; root; tick)
open import denotation.EmissionSet using (EmissionSet; Reach; DeferT; guard; body; enter; ⟦_⟧)
open import denotation.Laws using (defer-lim)
open import denotation.Laws.Modulus using (entered-reach)
open import denotation.Laws.Worlds using (ok-step)
open import denotation.Read using (Visible)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; Fixed; plain; timedˡ)
open import composite.proof.flatMap.Flatten using (live-at)
open import composite.proof.common.Reading using (at-root; module Elsewhere; module Total; carries)
open import composite.proof.Runs using (_≈_; Live)
open import composite.proof.common.Shifted using (Moved; delayed; under)
open import composite.proof.common.Transfer using (module Shift)

module _ {A} (l : Later Fixed [] A) where
  private
    s : Unbatched [] A
    s = LaterOf.force l

    seat : Pos
    seat = root ⊕ [ ix 1 ]

    -- The body where the `defer` subscribes it.
    X : EmissionSet A
    X = enter (⟦ plain s ⟧ []) seat

    open Elsewhere s at-root (ok-step root at-root)

    on-time : ∀ {k k′} → Moved root seat k k′ → tick k ≡ tick k′
    on-time m = let (_ , a , b) = delayed m in trans a (sym b)

    -- The rows of a `defer`: the guard, and the body's.
    seated : ∀ {q e} → events (defer l) q e → DeferT (⟦ plain s ⟧ []) root q e
    seated x = proj₁ (proj₁ (defer-lim (timedˡ l) [] (λ ()) root at-root) x)

    reached : ∀ {q e} → X q e → events (defer l) q e
    reached {q} {e} x = proj₂ (defer-lim (timedˡ l) [] (λ ()) root at-root) (body x , past (entered-reach (⟦ plain s ⟧ []) seat x))
      where
        past : Reach X q e → Reach (DeferT (⟦ plain s ⟧ []) root) q e
        past (ks , h) = (root ⊕ [ ix 0 ]) ∷ ks , λ { guard _ _ → here refl ; (body y) lt d → there (h y lt d) }

    there-on : ∀ {q e} → events s q e → Visible e → Σ Pos λ q′ → Moved root seat q q′ × events (defer l) q′ e
    there-on x vi = let (q′ , m , y) = to-there x vi in q′ , m , reached y

    back-on : ∀ {q′ e} → events (defer l) q′ e → Visible e → Σ Pos λ q → Moved root seat q q′ × events s q e
    back-on y = go (seated y)
      where
        go : ∀ {q′ e} → DeferT (⟦ plain s ⟧ []) root q′ e → Visible e → Σ Pos λ q → Moved root seat q q′ × events s q e
        go guard    ()
        go (body y) vi = from-there y vi

    module T = Total there-on back-on (Shift.cmp (under root seat))

  unfolds : defer l ≈ s
  unfolds = carries (defer l) s (λ m → sym (on-time m)) T.back-on , carries s (defer l) on-time T.there-on

  live-defer : Live s → Live (defer l)
  live-defer lv T = let (ks , h) = live-at s lv (ok-step root at-root) T in (root ⊕ [ ix 0 ]) ∷ ks , λ x → covered h (seated x)
    where
      covered : ∀ {ks} → (∀ {k e} → X k e → tick k ≤ T → k ∈ ks) → ∀ {k e} → DeferT (⟦ plain s ⟧ []) root k e → tick k ≤ T → k ∈ ((root ⊕ [ ix 0 ]) ∷ ks)
      covered h guard    _  = here refl
      covered h (body y) le = there (h y le)

  -- What holds of the ticks a program shows at, wherever it is subscribed.
  tick-defer : (P : ℕ → Set) → P 0 → (∀ {k e} → X k e → P (tick k)) → ∀ {k e} → events (defer l) k e → P (tick k)
  tick-defer P z h x = go (seated x)
    where
      go : ∀ {k e} → DeferT (⟦ plain s ⟧ []) root k e → P (tick k)
      go guard    = z
      go (body y) = h y
