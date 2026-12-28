{-# OPTIONS --safe --guardedness #-}

-- WHERE A FLATMAP'S SCAN STANDS: its operator, source and scope, its
-- subscription, and what holds of its three connects.  One argument for
-- every module of the held tower that reasons there: a telescope is
-- copied onto the type of each definition beneath it.
module simultaneous.FlatCtx where

open import simultaneous.CutEnv using (GoodHot)
open import Data.Product using (proj₁)
open import Data.List using (List; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Nat using (ℕ)

open import Tree using (Obs; FlatOp; map)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early)
open import simultaneous.CutEnv using (GoodEnv; Cutoff; ev)
open import denotation.Laws.Worlds using (Hots; Ok; Lawful)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; src-stop; Where; Under; AllEnded) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
import denotation.Laws.ShowsJoin as SJ
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.Routed using (Placed)
open import denotation.Laws.Worlds using (plain-ix; widen; Anc; anc-trans; world-anc; up; self; plain; l-root; l-in; l-hot; inW) renaming (lead to w-lead; apart to anc-apart)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; Out; cut; left)
import Relation.Nullary as Nl
open import Data.Sum using ([_,_]′)
open import simultaneous.Layers using (run-tail; run-after) renaming (run-row to run-row∈)
open import denotation.Read using (Visible; After; cursor; Run; loud) renaming (_∷_ to _∷ᴿ_)
import denotation.Read as Run
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
import denotation.EmissionSet as ES

open import Tree using (Obs; FlatOp; map)

record FlatCtx : Set₁ where
  no-eta-equality
  constructor flatCtx
  field
    m   : Cutoff
    {Γ Δ} : List Set
    {A B} : Set
    ρ   : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ
    op  : FlatOp
    f   : A → Obs Timeline Γ B
    s   : Obs Timeline Γ A
    env : DenEnv Δ
    cs  : List Pos
    gd  : GoodEnv env
    eh  : EnvHeld ρ env cs
    hf  : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)
    p   : Pos
    ok  : Ok (Hots env) p
    fr  : Fresh eh p
    ep  : Early p
  open FlatHots m ρ op f s env p public
  field
    H₁  : Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs)
    tp  : Placed (Fresh eh) σ₁
    G₁  : GoodHot σ₁
    G₂  : GoodHot σ₂
    G₃  : GoodHot σ₃
    ok₁ : Ok (Hots (hot σ₁ ∷ env₀)) p₀
    ok₂ : Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
    ok₃ : Ok (Hots env′) P
    ep₃ : Early P

  L₁ : Lawful σ₁
  L₁ = proj₁ G₁

  L₂ : Lawful σ₂
  L₂ = proj₁ G₂

  L₃ : Lawful σ₃
  L₃ = proj₁ G₃
