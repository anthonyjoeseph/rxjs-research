{-# OPTIONS --safe --guardedness #-}

-- NO LISTED SUBSCRIPTION LIES OVER A HELD ROW, or a row under a join of
-- it, outside the older binder's exemptions: what the flatMap owns under a
-- held binder's row is clear as what it owns under the older end.
module simultaneous.FlatOwnHeld where

open import simultaneous.FlatCtx using (FlatCtx)
open import Data.List using ([_]; [])
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.FlatKept using (module KeptComb)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.Nat using (ℕ)
open import Data.Sum using ([_,_]′)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (enter; _≺_)
open import denotation.Laws.Worlds using (Hots; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼; world-after⁼; real-last;
  inside-⊑)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺-trans; ≺-ext)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (ExI; Ex; exI-root)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatDrop using (Drop; last-drop′) renaming (Dropped to Unheld)
open import simultaneous.HeldShut using (module CombShut)
open import simultaneous.HeldComb using (past)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatHold using (module CombHold)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; BEx; module Binds)
open import simultaneous.HeldFirst using (End; FirstBegun; IH; Own; OwnH; HeldRow)
open import simultaneous.BeginRead using (module BeginRead)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; holds; anyHolds; Input) renaming (past to routes-past)

module OwnCombH (Φ : FlatCtx) (let open FlatCtx Φ using (eh; env₀; m; p; s; trig; Γ) renaming (c to cₕ))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s) (T₁ : FirstBegun eh (enter (ev m trig env₀) (cₕ ⊕ [ ix 1 ])) (cₕ ⊕ [ ix 1 ])) (TO : Own eh (enter (ev m trig env₀) (cₕ ⊕ [ ix 1 ])) p) (TOH : OwnH eh (enter (ev m trig env₀) (cₕ ⊕ [ ix 1 ])) p) where
  open FlatCtx Φ using (ρ; op; f; env; cs; fr)

  open FlatCtx Φ using (scanned; σ₁; σ₃; M; P; p₀₀)
  open OwnComb Φ hs T₁ TO using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before)
  open CombLanes Φ using (RO; module RV; sub-at; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead Φ T₁ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin; last-of)
  open CombFirst Φ using (lane-own-shuts-h; lane-own-done-h; lane-own-shuts; lane-own-done; LaneOwn; sub-past)
  open OwnEnd Φ hs T₁ TO using (own-under; m-begun; own-src-end)
  open CombSrc Φ using (module LS; module OS; end-free; named; pP; met-before; I-M; I₁; outer-shown; toM; mq′)
  open CombShut Φ using (nc-of)
  open KeptComb Φ using (St)
  open OwnKeep Φ hs T₁ TO
    using (Began; KeptAt; module Queue; p⊑; outer-kept; seat-⊑; off-σ₁ʰ; p≺σ₁) renaming (T₀ to Tᵒ)
  open CombHold Φ hs T₁ TO using (Holding; kept-holds)
  open Binds eh using (BR; BH)
  open LaneFirst Φ using (begin-shown; snoc-≼)
  open BeginRead Φ hs T₁ using (kq; quiet-own; lt-outer; sub-late)
  open CombTrack Φ using (T₀; Tt; Td; module ReportPast; track-held; Report; track-row; IAn; Tr)
  open CombReal Φ using (row-clear)
  open CombBegun Φ T₁ using (off-σ₁)

  -- NO LISTED SUBSCRIPTION LIES OVER A HELD ROW outside the older
  -- binder's exemptions: one over it lies over the older end, exempt
  -- there.
  held-clear : ∀ {Y} {Js : Y ∈ Γ} {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {c} → c ∈ cs → c ⊑ HeldRow.g hr → ExI (BEx (EnvHeld.bound eh Js)) (HeldRow.g hr)
  held-clear {h = h} E hr {c} ci cg =
    exI-root (sym gh) (End.clear E ci (HeldRow.clear hr ci cg))
    where
      g : Pos
      g = HeldRow.g hr

      hg : h ⊑ g
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      gh : rootOf g ≡ rootOf h
      gh = let (ks , eq) = hg in trans (cong rootOf eq) (rootOf-ext h ks)

  -- NO LISTED SUBSCRIPTION LIES OVER A ROW UNDER A JOIN OF A HELD ROW
  -- outside the older binder's exemptions: one at or below the held row
  -- is exempt there (`held-clear`), and every other is a subscription
  -- before the flatMap's lying past the join.
  free-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
         → Real (HeldRow.g hr ⊕ [ sub e₁ ]) → ∀ {y} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y
         → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
  free-h Js {h} E hr {e₁} w lt rz {y} (zs , refl) nx ex =
    let (c , ci , iy , _) = find ex
    in [ (λ cz → [ (λ cg → nx (exI-root (sym ryg) (held-clear E hr ci cg)))
                 , (λ cZ → past-join ci (subst (Z ⊑_) (sym cZ) (⊑-refl Z))) ]′ (⊑-snoc g cz))
       , past-join ci ]′ (⊑-cmp c Z (inside-⊑ _ _ iy) (zs , refl))
    where
      g : Pos
      g = HeldRow.g hr

      Z : Pos
      Z = g ⊕ [ sub e₁ ]

      ryg : rootOf (Z ⊕ zs) ≡ rootOf g
      ryg = trans (rootOf-ext Z zs) (rootOf-ext g [ sub e₁ ])

      past-join : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
      past-join {c} ci zc =
        ≺-irrefl {c} (≺-≼-≺ {c} {Z} {c} (≺-trans {c} {g} {Z} (≺-trans {c} {e₁} {g} (≺-≼-≺ {c} {p} {e₁} (proj₁ (proj₂ fr) ci) (world-after⁼ w (real-last g rz))) lt)
                                                (≺-ext g [])) (⊑-≼ {Z} {c} zc))
