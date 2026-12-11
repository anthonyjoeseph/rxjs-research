{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT AS ITS SCAN DOES: a
-- leaving row of the scan under a join of the row lies under a source row
-- under that join, whose branch's begin before the older end the scan
-- passes on (`OwnComb.own-under`).  What differs from the end's own
-- instant is only which branch begins before the end: a lane subscribed
-- past the end began nothing before it, so the begin is its outer's or an
-- older lane's.
module simultaneous.FlatOwnHeld where

open import Data.List using (List; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; ⊑-trans; ⊑-snoc⁺)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE)

module OwnCombH (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                           ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                (TO : Own eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p)
                (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                          (FlatHots.p₀₀ m ρ op f s env p))
                (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                (ep₃ : Early (FlatHots.P m ρ op f s env p)) where

  open FlatHots m ρ op f s env p using (scanned)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; BegunOut; BegunEnd)

  postulate
    -- A BRANCH'S ROW OF THE SCAN'S SOURCE UNDER A JOIN OF A HELD ROW, in
    -- the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER
    -- END.
    src-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → BegunOut Js h (HeldRow.g hr ⊕ [ sub e₁ ])

    -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A HELD ROW in the
    -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END.
    end-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → BegunEnd Js h (HeldRow.g hr ⊕ [ sub e₁ ])

  own-comb-h : OwnH eh scanned p
  own-comb-h Js {h} aH hr w lt hy ry lv x nx =
    own-under Js aH (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)) (src-begun-h Js aH hr w lt) (end-begun-h Js aH hr w lt) hy ry lv x nx
