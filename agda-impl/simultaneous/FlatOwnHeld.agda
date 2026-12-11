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
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; InvAt; ok-step; _⊑_; ⊑-inside; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Modulus using (≺→≼; ≼-trans)
open import simultaneous.SObs using (lone; module Elaborate; outerB; laneB; closeB)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; nameOf)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Counts using (s-done)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done; open-mark; open-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.OwnKit using (closing-opens; drop-sub; shuts-of)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; Leaves; lv-out; BEx)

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
                (ep₃ : Early (FlatHots.P m ρ op f s env p))
                (TOH : OwnH eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p) where

  open FlatHots m ρ op f s env p using (scanned; σ₁; σ₂; σ₃; M; c)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; BegunOut; BegunEnd)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (I₁; ok₀′; mq′; toM; m-rows; under; done; b-lane; b-close; outer-shown; module OS; module LS; close-sent; close-marks)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (shown-at)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁; mono-o; tg-inj)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Begun; outer-kept; off-Pʰ)

  -- A trigger row lies under no hot row.
  off-hot : ∀ {w a} → σ₁ w (out a) → ∀ {gr} → Hots env gr → Nl.¬ w ⊑ gr
  off-hot xw gh wE = proj₂ (ok-step c ok₀′) (inj₂ gh) (InvAt.world I₁ (proj₁ xw)) (⊑-inside wE)

  -- AN OUTER ROW LEAVING UNDER A JOIN OF A HELD ROW IS THE OUTER'S
  -- COMPLETION, which the trigger owns; the source shows the outer's
  -- begin.
  outer-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {y₀ x₀ x′} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub OS.J ]) → rootOf (y₀ ⊕ [ sub OS.J ]) ≡ rootOf p
                → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
                → Leaves {A} (out x₀) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub OS.J ])
  outer-begun-h Js {h} aH hr w lt {y₀} hz rq σy₀ mq lv nx κ =
    TOH Js aH hr w lt (drop-sub y₀ (off-hot σy₀ (HeldRow.g-hot hr)) hz) (trans (sym (rootOf-ext y₀ [ sub OS.J ])) rq) lv (proj₁ σy₀)
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , tb , yby₀ , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y₀)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {y₀} {c′} (≺→≼ {yb} {y₀} yby₀) (proj₂ σy₀ ce)
    in outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH)
      , outer-kept σy₀ kp (shown-at (toM mo) (pn refl)) mq)

  postulate
    -- A LANE ROW LEAVING UNDER A JOIN OF A HELD ROW, in the flatMap's own
    -- instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END.
    lane-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {y₀ x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
                 → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])

  -- A BRANCH'S ROW OF THE SCAN'S SOURCE UNDER A JOIN OF A HELD ROW, in the
  -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END:
  -- the outer's or a lane's; the closer opens nothing.
  src-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {q b x′} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p
              → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  src-begun-h Js aH hr w lt {b = outerB} hz rq mq o-value nx with OS.split (mq′ mq)
  ... | _ , ex , _ , refl , _ , _ = ⊥-elim (open-value (tg-inj ex))
  src-begun-h Js aH hr w lt {b = outerB} hz rq mq o-done nx with OS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with open-mark {A} {B} (tg-inj ex) (λ ())
  ...   | refl = outer-begun-h Js aH hr w lt hz rq σy₀ mq (lv-out s-done) nx
  src-begun-h Js aH hr w lt {b = laneB} hz rq mq ox nx with LS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with tg-inj ex
  ...   | refl = lane-begun-h Js aH hr w lt hz rq σy₀ mq (l-shuts (shuts-of ox)) nx
  src-begun-h Js aH hr w lt {b = closeB} hz rq mq ox nx = let (_ , _ , σc , _) = close-sent mq in ⊥-elim (closing-opens (close-marks σc) ox)

  postulate
    -- THE LANES' END UNDER A JOIN OF A HELD ROW, in the flatMap's own
    -- instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END.
    lanes-end-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {c′ w′} → σ₃ c′ end → ∀ zs → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)

    -- THE CLOSER'S END UNDER A JOIN OF A HELD ROW, in the flatMap's own
    -- instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END.
    close-end-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {c′ w′} → σ₂ c′ end → ∀ zs → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)

  -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A HELD ROW in the flatMap's
  -- own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END: it ends
  -- past the lanes' or the closer's end, never under its own subscription.
  end-begun-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → BegunEnd Js h (HeldRow.g hr ⊕ [ sub e₁ ])
  end-begun-h Js aH hr w lt hz rq mq nx with m-rows mq tt
  ... | under {zs}                  = ⊥-elim (off-Pʰ (HeldRow.g-hot hr) w lt zs hz)
  ... | done {zs = zs} (b-lane σc)  = lanes-end-h Js aH hr w lt σc zs hz rq mq nx
  ... | done {zs = zs} (b-close σc) = close-end-h Js aH hr w lt σc zs hz rq mq nx

  own-comb-h : OwnH eh scanned p
  own-comb-h Js {h} aH hr w lt hy ry lv x nx =
    own-under Js aH (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)) (src-begun-h Js aH hr w lt) (end-begun-h Js aH hr w lt) hy ry lv x nx
