{-# OPTIONS --safe --guardedness #-}

-- A POSITION OF ONE LANE'S WORLD LEADS NO EARLIER ROW OF ANOTHER LANE:
-- two values' sibling subscriptions have worlds apart, and a lane queued
-- at another's end starts past all of that lane's rows.
module simultaneous.LaneTimer where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (<-cmp)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (yes; no)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (Den; Ev; enter; out; end; After; _≺_; module Bounded)
open import denotation.Laws.Worlds using (InvD; Ok; InvAt; PinBy; W; inW; _⊑_; nest; world-after; ⊕-injˡ; plain-ix)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
import denotation.Laws.JoinInv as JoinInv
open import denotation.Laws.BoundedInv using (module BoundedI)
open import simultaneous.RealView using (module View; lane-at)

private
  pin-out : ∀ {B : Set} {b : B} {c} → PinBy c (out b) → ⊥
  pin-out (_ , () , _)

  -- A functional set holds no value and end at one position.
  out-end : ∀ {B : Set} {t : Pos → Ev B → Set} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′) → ∀ {y b} → t y (out b) → t y end → ⊥
  out-end fn r x with fn r x
  ... | ()

-- One value per lane: sibling subscriptions.
module Unb {A B H p} (ok : Ok H p) (f : A → Den B) (fi : ∀ a → InvD H (f a)) {O} (Io : InvAt H p O) where
  open JoinInv.Join ok f fi Io using (kid-lane; lw)

  unb : ∀ {q q′ a a′ y′ e′ τ} → O q (out a) → O q′ (out a′) → After (f a′) (q′ ⊕ [ ix 1 ]) y′ e′ → W H (q ⊕ [ ix 1 ]) τ → τ ⊑ y′ → q ≡ q′
  unb {q} {q′} x x′ l′ wτ le with q ≟ᵖ q′
  ... | yes e = e
  ... | no ne = ⊥-elim (kid-lane x plain-ix (inW wτ) x′ (lw x′ l′) (λ eq → ne (⊕-injˡ q q′ eq)) le)

-- A bounded merge's lanes: apart, or one queued at the other's end, past
-- all of that one's rows.
module Bnd {A B H p} (ok : Ok H p) (n : ℕ) (f : A → Den B) (fi : ∀ a → InvD H (f a)) {O} (Io : InvAt H p O) where
  open Bounded n f O using (Sub)
  open BoundedI ok n f fi Io using (rel; apart; queued-in; apart-lead; nest-back; lr-row; LI; sub-fun; row-w)

  bnd : ∀ {i q s a i′ q′ s′ a′ y y′ b b′ τ} → Sub i q s a → Sub i′ q′ s′ a′ → After (f a) s y (out b) → After (f a′) s′ y′ (out b′)
      → W H s τ → τ ⊑ y′ → y′ ≺ y → q ≡ q′
  bnd {i} {i′ = i′} {y = y} {y′} sb sb′ r r′ wτ le y′y with <-cmp i i′
  ... | tri≈ _ refl _ = proj₁ (sub-fun sb sb′)
  ... | tri< lt _ _ with rel lt sb sb′
  ...   | apart xr xr′ ne rw rw′ = ⊥-elim (apart-lead xr xr′ ne (inW (nest rw wτ)) (nest rw′ (row-w sb′ r′)) le)
  ...   | queued-in {c} ac _ v =
          let c≺y′ = ≺-trans {c} {c ⊕ [ ix 1 ]} {y′} (≺-ext c []) (world-after (nest v (row-w sb′ r′)) (InvAt.real (LI sb′) (proj₁ r′)))
          in ⊥-elim (pin-out (InvAt.quiet (LI sb) (proj₁ ac) (proj₁ r) (≺-trans {c} {y′} {y} c≺y′ y′y)))
  bnd {i} {i′ = i′} sb sb′ r r′ wτ le y′y | tri> _ _ gt with rel gt sb′ sb
  ... | apart xr₁ xr₂ ne rw₁ rw₂ = ⊥-elim (apart-lead xr₂ xr₁ (λ e → ne (sym e)) (inW (nest rw₂ wτ)) (nest rw₁ (row-w sb′ r′)) le)
  ... | queued-in ac′ _ v =
        ⊥-elim (nest-back sb′ ac′ (inW (nest v wτ)) (lr-row r′ (λ x _ → out-end (λ {y} {e} {e′} → InvAt.func (LI sb′) {y} {e} {e′}) (proj₁ r′) (proj₁ x))) le)

-- A POSITION OF A LANE'S WORLD LEADING AN EARLIER ROW OF A LANE leads its
-- own lane's.
lane-lead : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
          → ∀ {q q′ a a′ y y′ b b′ τ} (x : enter d p q (out a)) → enter d p q′ (out a′)
          → (l : View.Lane f (enter d p) op q a y (out b)) → View.Lane f (enter d p) op q′ a′ y′ (out b′)
          → W H (proj₁ (lane-at op d f Id If p ok x l)) τ → τ ⊑ y′ → y′ ≺ y → q ≡ q′
lane-lead (mergeᶠ nothing)  d f Id If p ok x x′ l l′ wτ le _ = Unb.unb ok f If (Id p ok) x x′ l′ wτ le
lane-lead switchᶠ           d f Id If p ok x x′ l l′ wτ le _ = Unb.unb ok f If (Id p ok) x x′ l′ wτ le
lane-lead exhaustᶠ          d f Id If p ok x x′ l l′ wτ le _ = Unb.unb ok f If (Id p ok) x x′ l′ wτ le
lane-lead (mergeᶠ (just n)) d f Id If p ok x x′ (_ , _ , sb , r) (_ , _ , sb′ , r′) wτ le y′y = Bnd.bnd ok n f If (Id p ok) sb sb′ r r′ wτ le y′y
