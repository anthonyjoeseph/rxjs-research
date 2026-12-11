{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT ITS SCAN OWNS of a held binder's instant, read past
-- the four connects that share its outer (`own-conn`).  A leaving row of
-- the scan lies under a source row that leaves its branch, and a reader
-- joined above that row is a reader of the branch's own world
-- (`reader-moves`): the outer's, which owns it (`own-trigger`), or the
-- lane's, which owns it (`CombFirst.lane-own-shuts`).  The branch's begin
-- comes before the binder's end, and the scan passes it on.
module simultaneous.FlatOwn where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-∃++; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; hot; enter; DenEnv; out; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl; ≺-trans; ≺-ext; ≼-or-≻)
open import adequacy.Rows using (≼-≢)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm; cnt; Sync)
open import simultaneous.AnnHolds using (unflat)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.TakeKit using (ix<last)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Horizon using (past-sub; sub-between)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.HeldLive using (module LiveEnd)
open import simultaneous.FlatSim using (tot)
open import simultaneous.LaneHelp using (bproj-++)
open import simultaneous.FlatLanes using (BProj)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; laneStart)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.Routed using (opos)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldComb using (ev; init; past; outRows; Laid; laid; ended; laid-in; lay)
open import simultaneous.FlatSim using (react-sent)
open import simultaneous.EndDrop using (sent-opens)
open import simultaneous.FlatKept using (module KeptComb)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done; open-mark; open-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.RealView using (join-end)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.ReaderMoves using (sub≢last; sub≢ix; sub-up; reader-moves)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot)
open import simultaneous.LaneHelp using (timer-later)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Laws.Worlds using (inside-⊑)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; BEx; Leaves; lv-out; lv-end; ann-hot-end;
  root-inst; binder; module Binds)
open import simultaneous.OwnKit using (closing-opens; drop-sub; root-mid; shuts-lv; shuts-of; vis-lv)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; react; combined; opening)

module OwnComb (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (met-before; late; g₃; I-M; I₁; I₃; ok₀′; mq′; toM; m-rows; under; done; b-lane; b-close; outer-shown; lane-shown; module OS; module LS; module CD; close-sent; close-marks; σ₁-after; end-free; named; done-before-end; outer-held-at; outer-before-done; σ₁-run; outer-sent)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at; ro-row; ro-at; done-ends; LaneMark; DoneMark; act; OpenMark; lane-mark) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end; odx; y-mark; Last; done-x)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Idle; OuterRan; module OuterRan; outer-ran; end-idle-by; od-one; ⊑-name; ⊑-inst; last-done; last-held)
  open LiveEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (last-of; t-done)
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-floor-at)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-of; room-tot-at; room-opened; ro-inj)
  open Lanes {B} op LOwn (LaneMark laneStart) DoneMark act LaneEmit using (oc-total)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts; lane-own-done; LaneOwn; sub-past; module CH)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (bh-lh; lane-ok; lane-reads; kept-past; begun-at; outer-cut; LRow; l-shuts; l-end)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St; Kept; kept-run; own-spent; yO)

  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

  -- A JOIN AT OR PAST A BINDER'S END `h`: a hot row `u` at or past the end,
  -- joined to the flatMap's world, under which the trigger owns what it
  -- leaves, a lane row follows a branch's begin before the end, and no
  -- listed subscription lies outside the binder's exemptions.  What the
  -- scan's source rows owe there follows from these alone.
  record Foot {Y} (Js : Y ∈ Γ) (h : Pos) : Set where
    field
      u e₁ : Pos
      hot  : Hots env u
      hu   : h ⊑ u
      w    : W⁼ (Hots env) p e₁
      lt   : e₁ ≺ u
      to   : ∀ {y} {e : Ev (IE A)} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T₀ y e
           → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
           → Nl.¬ Nl.¬ Σ Pos λ yb → T₀ yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × yb ≺ h × KeepIn T₀ yb y e
      free : Real (u ⊕ [ sub e₁ ]) → ∀ {y} → (u ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
      lane : ∀ {y₀ x} → (u ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
           → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
           → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])

    Z : Pos
    Z = u ⊕ [ sub e₁ ]

    hZ : h ≺ Z
    hZ = ≼-≺-≺ {h} {u} {Z} (⊑-≼ hu) (≺-ext u [])

    off : ∀ zs → Nl.¬ Z ⊑ (P ⊕ zs)
    off = off-Pʰ hot w lt

  -- AN OUTER BEGIN BEFORE A BINDER'S END, OF THE INSTANT OF THE SCAN'S
  -- SOURCE'S END, IS SHOWN BEFORE THAT END: the closer's `outerDone`,
  -- before the end, follows every outer row's showing.
  shown-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
            → ∀ {yb nb q} → σ₁ yb (out (instEmit (mark begin) nb)) → nb ≡ nameOf q → yb ≺ h → (Foot.Z F) ⊑ q → M q end
            → (M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) nb)))) → KeptAt (yb ⊕ [ sub OS.J ]) q)
            → Nl.¬ Nl.¬ Begun h q
  shown-end Js {h} aH F {yb} {q = q} σyb nq ybh hz mq kq κ =
    [ (λ (us , eq) → Foot.off F us (subst (Foot.Z F ⊑_) eq hz))
    , (λ nn → nn λ (z , n , mz , zq) →
        let (z₁ , w₂ , σz₁ , zeq) = close-sent mz
            bz : (yb ⊕ [ sub OS.J ]) ≼ z
            bz = subst ((yb ⊕ [ sub OS.J ]) ≼_) (sym zeq)
                   (≺→≼ {yb ⊕ [ sub OS.J ]} {z₁ ⊕ [ sub w₂ ]} (CD.before-done σyb (proj₁ σz₁) (n , refl) OS.J w₂))
        in outer-shown σyb (mq′ mz) bz λ (_ , _ , mo , _ , _ , pn) →
        let mb = shown-at (toM mo) (pn refl) in
        κ ( yb ⊕ [ sub OS.J ] , outerB
          , subst (λ x → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) x))))) nq mb
          , ≼-≺-≺ {yb ⊕ [ sub OS.J ]} {z} {q} bz zq , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH) , kq mb)) ]′
    (done-before-end mq)

  -- A lane row lies under no binder's end.
  off-lane : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Nl.¬ k ⊑ h
  off-lane xo l Js aH le = proj₂ (lane-ok xo l) (bh-lh (binder Γ BR Js (end , ann-proper (EnvHeld.bound eh Js) aH tt)))
                             (w-map bh-lh (lane-reads xo l)) (⊑-inside le)

  -- No lane ends on or above a join of a binder's end.
  off-join : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ q a c}
           → RO q (out a) → RV.Lane op q a c end → Nl.¬ c ⊑ (h ⊕ [ sub e₁ ])
  off-join Js {h} aH xo lc ch with lane-end-at xo lc
  ... | w₀ , _ , _ , _ , refl with ⊑-snoc h ch
  ...   | inj₁ ch′ = off-lane xo lc Js aH ch′
  ...   | inj₂ eq  = sub≢last (sym (⊕-injʳ w₀ h eq))

  -- AN OUTER ROW LEAVING UNDER A JOIN OF A BINDER'S END IS THE OUTER'S
  -- COMPLETION, which the trigger owns; the source shows the outer's
  -- begin.
  outer-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
              → ∀ {y₀ x₀ x′} → (Foot.Z F) ⊑ (y₀ ⊕ [ sub OS.J ]) → rootOf (y₀ ⊕ [ sub OS.J ]) ≡ rootOf p
              → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
              → Leaves {A} (out x₀) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub OS.J ])
  outer-begun Js {h} aH F {y₀} hz rq σy₀ mq lv nx κ =
    Foot.to F (drop-sub y₀ (off-σ₁ʰ σy₀ (Foot.hot F)) hz) (trans (sym (rootOf-ext y₀ [ sub OS.J ])) rq) lv (proj₁ σy₀)
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , tb , yby₀ , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y₀)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {y₀} {c′} (≺→≼ {yb} {y₀} yby₀) (proj₂ σy₀ ce)
    in outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH)
      , outer-kept σy₀ kp (shown-at (toM mo) (pn refl)) mq)

  -- NO ROW UNDER A JOIN OF A BINDER'S END IS READ OFF A BINDER'S ROW BY A
  -- READER SUBSCRIBED UNDER THE JOIN: the reader, and the row it reads,
  -- come past the join, so the row's join lies neither over it nor under
  -- it, and no binder row lies under the join.
  no-hot : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
         → ∀ {s y} → (h ⊕ [ sub e₁ ]) ⊑ s → (h ⊕ [ sub e₁ ]) ⊑ y → Real y
         → ∀ {hh e′} → BH hh → W⁼ BH s e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ y → ⊥
  no-hot Js {h} aH {e₁} w lt {s} hs hz ry {hh} {e′} bh w′ lt′ hy =
    ≺-irrefl {Z} (≼-≺-≺ {Z} {e′} {Z} Ze′ (≺-trans {e′} {hh} {Z} lt′ (hhZ (⊑-cmp Z (hh ⊕ [ sub e′ ]) hz hy))))
    where
      Z = h ⊕ [ sub e₁ ]
      re′ : Real e′
      re′ = real-last hh (real-init (hh ⊕ [ sub e′ ]) (proj₁ hy) (subst Real (proj₂ hy) ry))
      Ze′ : Z ≼ e′
      Ze′ = ≼-trans {Z} {s} {e′} (⊑-≼ hs) (world-after⁼ w′ re′)
      atop : Z ⊑ hh ⊎ Z ≡ hh ⊕ [ sub e′ ] → hh ≺ Z
      atop (inj₁ le) = ⊥-elim (proj₂ ok (bh-env bh) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le))
      atop (inj₂ eq) = subst (hh ≺_) (sym eq) (≺-ext hh [])
      hhZ : Z ⊑ (hh ⊕ [ sub e′ ]) ⊎ (hh ⊕ [ sub e′ ]) ⊑ Z → hh ≺ Z
      hhZ (inj₁ a) = atop (⊑-snoc hh a)
      hhZ (inj₂ b) = ≺-≼-≺ {hh} {hh ⊕ [ sub e′ ]} {Z} (≺-ext hh []) (⊑-≼ b)

  -- A LANE SEATED AT ITS VALUE, SUBSCRIBED UNDER A JOIN OF A BINDER'S
  -- END, ITS ROW LEAVING in the flatMap's own instant, FOLLOWS A BRANCH'S
  -- BEGIN BEFORE THE END: the join lies over the outer value the lane
  -- answers, which the trigger owns; the source shows the outer's begin
  -- before the value, and the value before the lane's row.
  own-seated : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
             → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  own-seated {y = y} xo l se Js {h} aH {e₁} w lt hq hz ry mq nx κ with ro-row xo
  ... | r , n , σr , refl =
    let ry′ : r ≺ y
        ry′ = ≼-≺-≺ {r} {sub-at xo l} {y} (⊑-≼ (subst (r ⊑_) (sym se) (seat-⊑ r))) (sub-past xo l)
        rr : rootOf r ≡ rootOf p
        rr = root-mid {p} {r} {y} (p≺σ₁ σr) ry′ ry
        rq : rootOf r ≡ rootOf (y ⊕ [ sub LS.J ])
        rq = trans rr (sym (trans (rootOf-ext y [ sub LS.J ]) ry))
    in TO Js aH w lt (seat-join σr Js aH (subst ((h ⊕ [ sub e₁ ]) ⊑_) se hq)) rr (lv-out s-value) (proj₁ σr) (λ e → nx (exI-root rq e)) λ (yb , tb , ybr , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf r)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {r} {c′} (≺→≼ {yb} {r} ybr) (proj₂ σr ce)
        bz : (yb ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
        bz = ≺-trans {yb ⊕ [ sub OS.J ]} {r} {y ⊕ [ sub LS.J ]}
               (past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {r} ybr) (unflat I₁ (proj₁ σyb) (proj₁ σr) ybr))
               (≺-≼-≺ {r} {y} {y ⊕ [ sub LS.J ]} ry′ (⊑-≼ (⊑-snoc⁺ y)))
    in outer-shown σyb (mq′ mq) (≺→≼ {yb ⊕ [ sub OS.J ]} {y ⊕ [ sub LS.J ]} bz) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) (shown-at (toM mo) (pn refl))
      , bz , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH)
      , seat-kept σr kp (shown-at (toM mo) (pn refl)) xo l se (trans ry (sym (trans (seat-root xo l se) rr))) mq
          (λ {hh} {e′} bh w′ lt′ hy → no-hot Js aH w lt hq hz (InvAt.real I-M mq) bh w′ lt′ (⊑-trans {hh ⊕ [ sub e′ ]} hy (⊑-snoc⁺ y))))

  -- A CHAIN OF ENDS DOWN TO A SUBSCRIPTION UNDER A JOIN OF A BINDER'S END
  -- STARTS UNDER THE JOIN: a link subscribed over the join would lie over
  -- the binder's end, where no lane subscribes (`sub-cold`).
  chain-under : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ c s} → CH.Chain op c s
              → (h ⊕ [ sub e₁ ]) ⊑ s → (h ⊕ [ sub e₁ ]) ⊑ c
  chain-under Js {h} aH {e₁} {c} CH.from js = [ (λ le → le) , (λ eq → ⊥-elim (sub≢ix (⊕-injʳ h c eq))) ]′ (⊑-snoc c js)
  chain-under Js {h} aH {e₁} (CH.link {c′ = c′} x l _ (ins , _) ch) js =
    [ (λ Zc′ → [ chain-under Js aH ch
               , (λ sZ → [ (λ sh → ⊥-elim (CH.sub-cold op x l (bh-lh (binder Γ BR Js (end , ann-proper (EnvHeld.bound eh Js) aH tt))) sh))
                         , (λ eq → chain-under Js aH ch (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym eq) (⊑-refl (h ⊕ [ sub e₁ ])))) ]′ (⊑-snoc h sZ)) ]′
               (⊑-cmp (h ⊕ [ sub e₁ ]) (CH.subOf op x l) Zc′ (inside-⊑ (CH.subOf op x l) c′ ins)))
    , (λ eq → ⊥-elim (sub≢ix (⊕-injʳ h c′ eq))) ]′ (⊑-snoc c′ js)

  -- A LANE QUEUED AT ANOTHER LANE'S END, SUBSCRIBED UNDER A JOIN OF A
  -- BINDER'S END, its row leaving in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: its chain's base (`Queue`) ends under
  -- the join (`chain-under`), and owns its begin.  Its subscription lies
  -- off the join: under it, the base would read its `laneDone` from its
  -- own subscription, in sync with its end, which a base is not.
  own-queued : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ] → σ₃ y (out x)
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
             → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  own-queued {y = y} xo l ns σy Js {h} aH {e₁} w lt hq hz ry mq nx =
    [ (λ hs → ⊥-elim (base-off hs)) , owned ]′ (reader-moves (inW (lane-reads B.x₀ B.ld₀)) hz₀ nh)
    where
      module B = Queue xo l ns

      Z : Pos
      Z = h ⊕ [ sub e₁ ]

      nh : ∀ {h′} → BH h′ → Z ⊑ h′ → ⊥
      nh b le = proj₂ ok (bh-env b) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le)
      jw : Z ⊑ B.w₀
      jw = [ (λ le → le) , (λ eq → ⊥-elim (off-join Js aH B.x₀ B.l₀ (subst (_⊑ Z) (sym (trans B.ce (sym eq))) (⊑-refl Z)))) ]′
             (⊑-snoc B.w₀ (subst (Z ⊑_) B.ce (chain-under Js aH (CH.Base.chain B.B₀) hq)))
      hz₀ : Z ⊑ (B.w₀ ⊕ [ ix 0 ])
      hz₀ = ⊑-trans {Z} jw (⊑-snoc⁺ B.w₀)
      wy : (B.w₀ ⊕ [ ix 0 ]) ≺ y
      wy = ≺-trans {B.w₀ ⊕ [ ix 0 ]} {sub-at xo l} {y} B.before₀ (sub-past xo l)
      ps : p ≺ sub-at B.x₀ B.ld₀
      ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ B.ld₀} (⊑-≼ p⊑) (sub-late B.x₀ B.ld₀)
      rw : rootOf (B.w₀ ⊕ [ ix 0 ]) ≡ rootOf p
      rw = root-mid {p} {B.w₀ ⊕ [ ix 0 ]} {y} (≺-trans {p} {sub-at B.x₀ B.ld₀} {B.w₀ ⊕ [ ix 0 ]} ps (sub-past B.x₀ B.ld₀)) wy ry
      rs : rootOf (B.w₀ ⊕ [ ix 0 ]) ≡ rootOf (sub-at B.x₀ B.ld₀)
      rs = trans rw (sym (root-mid {p} {sub-at B.x₀ B.ld₀} {B.w₀ ⊕ [ ix 0 ]} ps (sub-past B.x₀ B.ld₀) rw))
      ryJ : rootOf (y ⊕ [ sub LS.J ]) ≡ rootOf p
      ryJ = trans (rootOf-ext y [ sub LS.J ]) ry

      in-c : sub-at B.x₀ B.ld₀ ⊑ B.w₀ ⊎ sub-at B.x₀ B.ld₀ ≡ B.w₀ ⊕ [ ix 0 ] → T (inside (sub-at B.x₀ B.ld₀) B.c₀)
      in-c (inj₁ sw) = ⊑-inside {sub-at B.x₀ B.ld₀} {B.c₀} (subst (sub-at B.x₀ B.ld₀ ⊑_) (sym B.ce) (⊑-trans {sub-at B.x₀ B.ld₀} sw (⊑-snoc⁺ B.w₀)))
      in-c (inj₂ eq) = ⊥-elim (≺-irrefl {B.w₀ ⊕ [ ix 0 ]} (subst (_≺ (B.w₀ ⊕ [ ix 0 ])) eq (sub-past B.x₀ B.ld₀)))

      cr : rootOf B.c₀ ≡ rootOf (sub-at B.x₀ B.ld₀)
      cr = trans (cong rootOf B.ce) (trans (rootOf-ext B.w₀ [ last ]) (trans (sym (rootOf-ext B.w₀ [ ix 0 ])) rs))

      base-off : Z ⊑ sub-at B.x₀ B.ld₀ → ⊥
      base-off hs with from (lane-reads B.x₀ B.ld₀)
      ... | f-root px _ = CH.Base.out₀ B.B₀ (subst (λ t → Sync t B.c₀) (sym (CH.sub-one op B.x₀ B.l₀ B.ld₀)) (in-c (⊑-snoc B.w₀ px) , cr))
      ... | f-timer w′ iy = timer-later w′ (trans (sym rs) (cong (_∙ []) iy))
      ... | f-hot bh w′ lt′ hy _ = no-hot Js aH w lt hs hz₀ (InvAt.real (CH.sub-inv op B.x₀ B.ld₀) (CH.sub-row op B.x₀ B.ld₀ B.ld₀)) bh w′ lt′ hy

      ys : rootOf y ≡ rootOf (sub-at xo l)
      ys = trans ry (sym (root-mid {p} {sub-at xo l} {y} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l)) (sub-past xo l) ry))

      sy : Sync (sub-at xo l) y
      sy with from (lane-reads xo l)
      ... | f-root px _ = ⊑-inside {sub-at xo l} {y} px , ys
      ... | f-timer w′ iy = ⊥-elim (timer-later w′ (trans (sym ys) (cong (_∙ []) iy)))
      ... | f-hot {hh} {e′} bh w′ lt′ hy _ = ⊥-elim (no-hot Js aH w lt hq hz (InvAt.real I-M mq) bh w′ lt′ (⊑-trans {hh ⊕ [ sub e′ ]} hy (⊑-snoc⁺ y)))

      rZ : Real Z
      rZ = real-init Z (proj₁ hz) (subst Real (proj₂ hz) (InvAt.real I-M mq))

      owned : W⁼ BH (sub-at B.x₀ B.ld₀) e₁ → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
      owned w′ κ =
        lane-own-done B.x₀ B.ld₀ Js aH w′ lt hz₀ rs B.ld₀ (λ e → nx (exI-root (trans rw (sym ryJ)) e)) λ (wb , lb , wby , wbh , kp) →
        let wy′ : wb ≺ y
            wy′ = ≺-trans {wb} {B.w₀ ⊕ [ ix 0 ]} {y} wby wy
            σwb = σ₃-before B.x₀ B.runs₀ lb B.uncut₀ wy′ σy (λ ())
            σd = σ₃-before B.x₀ B.runs₀ B.ld₀ B.uncut₀ wy σy (λ ())
        in lane-shown σwb (mq′ mq) (mono-l σwb σy (≺→≼ {wb} {y} wy′)) λ (_ , _ , mo , _ , _ , pn) →
           lane-shown σd (mq′ mq) (mono-l σd σy (≺→≼ {B.w₀ ⊕ [ ix 0 ]} {y} wy)) λ (_ , _ , mo′ , _ , _ , pn′) →
           κ ( wb ⊕ [ sub LS.J ] , laneB
             , subst (λ z → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (cong nm (trans rw (sym ryJ)))
                 (shown-at (toM mo) (pn refl))
             , LS.mono σwb σy wy′ , past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {h} wbh) (off-lane B.x₀ lb Js aH)
             , B.queue-kept lb kp (shown-at (toM mo) (pn refl)) (shown-at (toM mo′) (pn′ refl)) sy (own-cs-free Js aH w lt rZ hz nx) mq )

  -- A LANE ROW LEAVING UNDER A JOIN OF A BINDER'S END FOLLOWS ITS LANE'S
  -- BEGIN, which the lane owns and the source shows, or its lane is
  -- subscribed under the join.
  lane-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → ∀ {y₀ x} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
             → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
  lane-begun Js {h} aH {e₁} w lt {y₀} {x} hz rq σy₀ mq sx nx =
    let (Q , a , xo , rn , l , nc) = σ₃-lane σy₀
        hz₀ = drop-sub y₀ (off-lane xo l Js aH) hz
        ry₀ : rootOf y₀ ≡ rootOf p
        ry₀ = trans (sym (rootOf-ext y₀ [ sub LS.J ])) rq
        nh : ∀ {h′} → BH h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
        nh = λ b le → proj₂ ok (bh-env b) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le)
    in go xo rn l nc hz₀ ry₀ (reader-moves (inW (lane-reads xo l)) hz₀ nh)
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)

      go : ∀ {Q a} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
         → (h ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p
         → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l ⊎ W⁼ BH (sub-at xo l) e₁ → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
      go {Q} xo rn l nc hz₀ ry₀ (inj₁ hq) = seat (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
        where
          seat : Nl.Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
          seat (Nl.yes se) = own-seated xo l se Js aH w lt hq hz ry₀ mq nx
          seat (Nl.no ns)  = own-queued xo l ns σy₀ Js aH w lt hq hz ry₀ mq nx
      go xo rn l nc hz₀ ry₀ (inj₂ w′) κ =
        own sx λ (yb , lb , yby₀ , ybh , kp) →
        let σyb = σ₃-before xo rn lb nc yby₀ σy₀ (λ ()) in
        lane-shown σyb (mq′ mq) (mono-l σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
        κ ( yb ⊕ [ sub LS.J ] , laneB
          , subst (λ z → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
          , LS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-lane xo lb Js aH)
          , lane-kept xo l lb kp (shown-at (toM mo) (pn refl)) mq)
        where
          ps : p ≺ sub-at xo l
          ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l)
          sy : sub-at xo l ≺ y₀
          sy = world-after (lane-reads xo l) (Lawful.real L₃ σy₀)
          ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
          ry-sub = trans ry₀ (sym (root-mid {p} {sub-at xo l} {y₀} ps sy ry₀))
          own : LRow x → Nl.¬ Nl.¬ LaneOwn xo Js h y₀ (out x)
          own (l-shuts sx′) = lane-own-shuts xo l Js aH w′ lt hz₀ ry-sub sx′ l nx₀
          own l-end         = lane-own-done xo l Js aH w′ lt hz₀ ry-sub l nx₀

  -- A binder's end is a foot of the joins its readers make.
  foot : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h → Foot Js h
  foot Js {h} aH {e₁} w lt = record
    { u = h ; e₁ = e₁ ; hot = ann-hot-end eh Js aH ; hu = ⊑-refl h ; w = w ; lt = lt
    ; to = TO Js aH w lt ; free = own-cs-free Js aH w lt ; lane = lane-begun Js aH w lt }

  -- A SOURCE ROW THE SCAN LEAVES ON, UNDER A JOIN OF A BINDER'S END,
  -- FOLLOWS A BRANCH'S BEGIN OF ITS NAME before the end: its branch took
  -- one.
  m-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
          → ∀ {q b x′} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p
          → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  m-begun Js aH F {b = outerB} hz rq mq o-value nx with OS.split (mq′ mq)
  ... | _ , ex , _ , refl , _ , _ = ⊥-elim (open-value (tg-inj ex))
  m-begun Js aH F {b = outerB} hz rq mq o-done nx with OS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with open-mark {A} {B} (tg-inj ex) (λ ())
  ...   | refl = outer-begun Js aH F hz rq σy₀ mq (lv-out s-done) nx
  m-begun Js aH F {b = laneB} hz rq mq ox nx with LS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with tg-inj ex
  ...   | refl = Foot.lane F hz rq σy₀ mq (l-shuts (shuts-of ox)) nx
  m-begun Js aH F {b = closeB} hz rq mq ox nx = let (_ , _ , σc , _) = close-sent mq in ⊥-elim (closing-opens (close-marks σc) ox)

  -- A source row ahead of a row of a cut lies in the cut.
  ahead-in : ∀ rx₀ {rest k x d e′} → Met M (rx₀ ++ rest) → M k (out x) → (d , e′) ∈ rx₀ → k ≺ d → Σ _ λ e″ → (k , e″) ∈ rx₀
  ahead-in rx₀ {rest} mx mk di kd with ∈-∃++ di
  ... | A₀ , B₀ , refl with run-catch A₀ (subst (Met M) (++-assoc A₀ _ rest) mx) mk tt tt kd
  ...   | u , v , e″ , refl = e″ , ∈-++⁺ˡ (∈-++⁺ʳ u (here refl))

  -- The closer's mark lies under a reading of the outer's end.
  mark-under : ∀ {z n} → M z (out (odx n)) → Σ Pos λ y → σ₁ y end × (y ⊕ [ sub CD.s₁ ]) ⊑ z
  mark-under {n = n} mz =
    let (z₁ , w₂ , σz₁ , zeq) = close-sent mz
        (y , ry , eq) = CD.done-at (proj₁ σz₁) (n , refl)
    in y , ry , subst ((y ⊕ [ sub CD.s₁ ]) ⊑_) (sym zeq)
                  (⊑-trans {y ⊕ [ sub CD.s₁ ]} (ix 1 ∷ ix 0 ∷ [] , trans eq (sym (⊕-assoc y [ sub CD.s₁ ] (ix 1 ∷ ix 0 ∷ [])))) (⊑-snoc⁺ z₁))

  -- THE LANES' LAST `laneDone` LIES PAST THE CLOSER'S MARK, BEFORE THE
  -- END, AND NO EARLIER THAN ANY `laneDone` PAST THE MARK: nothing after it
  -- turns.
  last-place : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → (L : Last r₂)
             → z ≺ Last.dl L × Last.dl L ≺ Q × (∀ {d kd′ nl′} → (d , out (done-x kd′ nl′)) ∈ r₂ → d ≼ Last.dl L)
  last-place r₁ {z} {n} {r₂} {Q} {rx₂} mt L =
    met-before ra mt₂ (∈-++⁺ʳ r₁ (here refl)) , met-before rx₁ mt (subst (_ ∈_) (sym rx≡) (∈-++⁺ʳ ra (here refl))) , upto
    where
      open Last L

      rx₁ = r₁ ++ (z , out (odx n)) ∷ r₂
      ra  = r₁ ++ (z , out (odx n)) ∷ pre

      rx≡ : rx₁ ≡ ra ++ (dl , out (done-x kd nl)) ∷ post
      rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out (done-x kd nl)) ∷ post)))

      mt₂ : Met M (ra ++ (dl , out (done-x kd nl)) ∷ (post ++ (Q , end) ∷ rx₂))
      mt₂ = subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) rx≡) (++-assoc ra ((dl , out (done-x kd nl)) ∷ post) ((Q , end) ∷ rx₂))) mt

      upto : ∀ {d kd′ nl′} → (d , out (done-x kd′ nl′)) ∈ r₂ → d ≼ dl
      upto {d} di with ∈-++⁻ pre (subst (_ ∈_) split-l di)
      ... | inj₁ i         = ≺→≼ {d} {dl} (met-before ra mt₂ (∈-++⁺ʳ r₁ (there i)))
      ... | inj₂ (here eq) = λ dd → ≺-irrefl {dl} (subst (dl ≺_) (cong proj₁ eq) dd)
      ... | inj₂ (there j) = ⊥-elim (quiet j)

  -- PAST THE LANES' LAST `laneDone`, UNDER A JOIN OF A BINDER'S END in the
  -- flatMap's own instant, THE SCAN COUNTS UP TO THE SOURCE'S END: a cut
  -- holding the `laneDone` finds its routes held (`last-held`); one ahead
  -- of it finds the scan keeping the begin of its lane, which lies ahead
  -- of the cut (`lane-begun`).
  last-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
            → ∀ {q} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
            → ∀ r₁ {z n} v {A rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ (v ++ A)) ++ (q , end) ∷ rx₂)
            → (L : Last (v ++ A)) → (Foot.Z F) ⊑ Last.dl L
            → ∀ {k x} → (k , out x) ∈ (r₁ ++ (z , out (odx n)) ∷ v) → h ≺ k
            → Flat.at (St (r₁ ++ (z , out (odx n)) ∷ v)) ≡ nameOf q → Flat.spent (St (r₁ ++ (z , out (odx n)) ∷ v)) ≡ false
            → tot (St (r₁ ++ (z , out (odx n)) ∷ v)) ≡ 0 → ⊥
  last-kept Js {h} aH F {q} hq rq nx r₁ {z} {n} v {A} {rx₂} mt L hd {k} ki hk at sp t0 =
    split (++-split′ v A (Last.pre L) (Last.dl L , out (done-x (Last.kd L) (Last.nl L))) (Last.post L) (Last.split-l L))
    where
      open Last L

      Z = Foot.Z F
      xd = done-x kd nl
      X = (q , end) ∷ rx₂

      jr : ∀ {x} → Z ⊑ x → rootOf x ≡ rootOf Z
      jr (vs , refl) = rootOf-ext Z vs

      nu : ∀ zs → q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

      mx : Met M ((r₁ ++ (z , out (odx n)) ∷ v) ++ (A ++ X))
      mx = subst (Met M) (trans (++-assoc r₁ ((z , out (odx n)) ∷ (v ++ A)) X)
                           (trans (cong (λ u → r₁ ++ (z , out (odx n)) ∷ u) (++-assoc v A X))
                             (sym (++-assoc r₁ ((z , out (odx n)) ∷ v) (A ++ X))))) mt

      -- The `laneDone` past the cut: the begin of its lane lies ahead of
      -- the cut, and is kept to it.
      at-d : ∀ {y₀} → σ₃ y₀ (out (instEmit (mark (laneDone kd)) nl)) → M (y₀ ⊕ [ sub LS.J ]) (out xd) → Z ⊑ (y₀ ⊕ [ sub LS.J ])
           → (y₀ ⊕ [ sub LS.J ] , out xd) ∈ A → ⊥
      at-d {y₀} σd md hd′ di =
        Foot.lane F hd′ (trans rr rq) σd md l-end (λ e → nx (exI-root rr e)) λ (qb , _ , mqb , _ , qbh , kq) →
          let (e″ , qi) = ahead-in (r₁ ++ (z , out (odx n)) ∷ v) mx mqb ki (≺-trans {qb} {h} {k} qbh hk)
          in kq (r₁ ++ (z , out (odx n)) ∷ v) mx (e″ , qi) (∈-++⁺ˡ di) (trans at (trans (⊑-name hq) (sym (⊑-name hd′)))) sp t0
        where
          rr : rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf q
          rr = trans (jr hd′) (sym (jr hq))

      at-dl : ∀ {d y₀} → d ≡ y₀ ⊕ [ sub LS.J ] → σ₃ y₀ (out (instEmit (mark (laneDone kd)) nl)) → M d (out xd) → Z ⊑ d → (d , out xd) ∈ A → ⊥
      at-dl refl = at-d

      split : (Σ _ λ m → pre ≡ v ++ m × A ≡ m ++ (dl , out xd) ∷ post) ⊎ (Σ _ λ m → v ≡ pre ++ (dl , out xd) ∷ m × post ≡ m ++ A) → ⊥
      split (inj₁ (m , _ , am)) =
        let da = subst ((dl , out xd) ∈_) (sym am) (∈-++⁺ʳ m (here refl))
            dr = ∈-++⁺ʳ r₁ (there (∈-++⁺ʳ v da))
            (y₀ , eq , _ , σd) = lane-mark (run-prefix (r₁ ++ (z , out (odx n)) ∷ (v ++ A)) mt) dr (inj₂ (kd , refl))
        in at-dl eq σd (proj₁ (run-row∈ mt (∈-++⁺ˡ dr))) hd da
      split (inj₂ (m , vm , pm)) = 0≢suc (trans (sym t0′) (proj₂ (proj₂ et)))
        where
          st = last-state-own Js (Foot.free F) r₁ mt L hd hq rq nx
          et = last-held r₁ mt nu L (trans (⊑-inst hd) (sym (⊑-inst hq))) (proj₁ st) (proj₂ st) m pm
          t0′ : tot (St ((r₁ ++ (z , out (odx n)) ∷ pre) ++ (dl , out xd) ∷ m)) ≡ 0
          t0′ = subst (λ r → tot (St r) ≡ 0) (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) ((dl , out xd) ∷ m)))
                  (subst (λ u → tot (St (r₁ ++ (z , out (odx n)) ∷ u)) ≡ 0) vm t0)

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER TO ITS END OVER A JOIN OF A
  -- BINDER'S END, KEEPS THE SCAN COUNTING up to the source's end under the
  -- join in the flatMap's own instant: ahead of the closer's `outerDone`,
  -- the outer counts it (`outer-held-at`); past the mark, with no lane
  -- running or queued, the outer's route stays counted (`end-idle-by`),
  -- and else the lanes end past the mark (`last-kept`).
  mark-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
            → ∀ {yb y} → σ₁ yb (out (instEmit (mark begin) (nameOf y)))
            → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y)))))
            → σ₁ y end → yb ≺ y → KeepIn T₀ yb y end → (Foot.Z F) ⊑ y
            → ∀ {q} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
            → KeptAt (yb ⊕ [ sub OS.J ]) q
  mark-kept Js {h} aH F {yb} {y} σyb mb ry yby kp hy {q} hq rq mq nx rx₀ mx (e , ybi) {e₀} qi at sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl =
    [ (λ (us , eq) → Foot.off F us (subst (Foot.Z F ⊑_) eq hq))
    , (λ nn → nn λ (z , n , mz , zq) → at-mark mz zq) ]′ (done-before-end mq)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (q , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      e0 : e₀ ≡ end
      e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq

      Z = Foot.Z F

      nu : ∀ zs → q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      eb : e ≡ out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y))))
      eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

      nod : ∀ {z n} → M z (out (odx n)) → ∀ {k n′} → M k (out (odx n′)) → k ≺ z → instantOf k ≡ instantOf z → ⊥
      nod {z} mz mk kz _ = ≺-irrefl {z} (subst (_≺ z) (od-one mk mz) kz)

      at-y : ∀ {y′ rs} → y ≡ y′ → Met σ₁ (rs ++ [ (y′ , end) ]) → Σ ℕ λ k → cnt rs ≡ (nameOf y′ , suc k)
      at-y refl rn = ran-cov σyb yby kp rn

      cvr : ∀ {r z} (R′ : OuterRan r z) → Σ ℕ λ k → cnt (OuterRan.rs R′) ≡ (nameOf (OuterRan.y R′) , suc k)
      cvr R′ = at-y (end-uniq I₁ (proj₁ ry) (proj₁ (OuterRan.ry R′))) (OuterRan.ran R′)

      -- Past the mark: the outer's route stays counted with no lane
      -- running or queued, and else the lanes end past the mark.
      past-mark : ∀ a₀ w′ {z n e″} → rx₀ ≡ a₀ ++ (z , e″) ∷ w′ → e″ ≡ out (odx n) → M z (out (odx n)) → z ≺ q → ⊥
      past-mark a₀ w′ {z} {n} eq refl mz zq = idle (Idle a₀) refl
        where
          x = out (odx n)
          X = (q , end) ∷ r₂
          mt′ : Met M ((a₀ ++ (z , x) ∷ (w′ ++ r₁)) ++ X)
          mt′ = subst (Met M)
                  (trans (++-assoc a₀ ((z , x) ∷ w′) (r₁ ++ X))
                    (trans (cong (λ v → a₀ ++ (z , x) ∷ v) (sym (++-assoc w′ r₁ X))) (sym (++-assoc a₀ ((z , x) ∷ (w′ ++ r₁)) X))))
                  (subst (λ v → Met M ((a₀ ++ (z , x) ∷ w′) ++ r₁ ++ (q , v) ∷ r₂)) e0
                    (subst (λ r → Met M (r ++ r₁ ++ (q , e₀) ∷ r₂)) eq mx))
          cut = a₀ ++ (z , x) ∷ w′
          hz : Z ⊑ z
          hz = let (y′ , ry′ , yz) = y-mark mz in ⊑-trans {Z} hy (subst (_⊑ z) (end-uniq I₁ (proj₁ ry′) (proj₁ ry)) yz)
          at′ : Flat.at (St cut) ≡ nameOf q
          at′ = subst (λ r → Flat.at (St r) ≡ nameOf q) eq at
          sp′ : Flat.spent (St cut) ≡ false
          sp′ = subst (λ r → Flat.spent (St r) ≡ false) eq sp
          t0′ : tot (St cut) ≡ 0
          t0′ = subst (λ r → tot (St r) ≡ 0) eq t0
          idle : ∀ b → Idle a₀ ≡ b → ⊥
          idle true  h₀ = 0≢suc (trans (sym t0′) (proj₂ (proj₂ (end-idle-by a₀ mt′ mz zq cvr h₀ (trans (⊑-inst hz) (sym (⊑-inst hq))) w′ refl))))
          idle false h₀ = last-done a₀ mt′ nu h₀ λ L →
            let (zd , dq , _) = last-place a₀ mt′ L
            in last-kept Js aH F hq rq nx a₀ w′ mt′ L
                 (sub-between hq (≼-trans {Z} {z} {Last.dl L} (⊑-≼ hz) (≺→≼ {z} {Last.dl L} zd)) (≺→≼ {Last.dl L} {q} dq))
                 (∈-++⁺ʳ a₀ (here refl)) (≺-≼-≺ {h} {Z} {z} (Foot.hZ F) (⊑-≼ hz)) at′ sp′ t0′

      -- Ahead of the mark, the outer counts it.
      before-mark : ∀ a₁ b₁ {z n e″} → r₁ ≡ a₁ ++ (z , e″) ∷ b₁ → e″ ≡ out (odx n) → M z (out (odx n)) → ⊥
      before-mark a₁ b₁ {z} {n} eq refl mz = from-ran (OuterRan.pr OR) (OuterRan.ran OR) (end-uniq I₁ (proj₁ ry) (proj₁ (OuterRan.ry OR))) (OuterRan.yz OR)
        where
          x = out (odx n)
          mtA : Met M ((rx₀ ++ a₁) ++ (z , x) ∷ (b₁ ++ (q , e₀) ∷ r₂))
          mtA = subst (Met M)
                  (trans (cong (rx₀ ++_) (++-assoc a₁ ((z , x) ∷ b₁) ((q , e₀) ∷ r₂))) (sym (++-assoc rx₀ a₁ ((z , x) ∷ (b₁ ++ (q , e₀) ∷ r₂)))))
                  (subst (λ r → Met M (rx₀ ++ r ++ (q , e₀) ∷ r₂)) eq mx)
          OR = outer-ran (rx₀ ++ a₁) mtA mz
          from-ran : ∀ {rs y′} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ a₁) rs → Met σ₁ (rs ++ [ (y′ , end) ]) → y ≡ y′ → y′ ⊑ z → ⊥
          from-ran pr rn refl yz =
            let (rsa , rsb , eqr , pa , _) = bproj-++ rx₀ pr
                rn″ = subst (λ r → Met σ₁ (r ++ [ (y , end) ])) eqr rn
                (k , cov) = begun-at {rs₀ = rsa} {rs₁ = rsb} (subst (Met σ₁) (++-assoc rsa rsb _) rn″)
                              (outer-in pa (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)) refl
                              λ z′ b → kp rsa rsb (σ₁-run rn″) z′ b
                (_ , _ , o) = outer-held-at rx₀ ⊤ mx z (λ i → met-before (rx₀ ++ a₁) mtA (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) (nod mz) rsa pa
                                (trans cov (cong (_, suc k) (sym (⊑-name yz))))
            in 0≢suc (trans (sym t0) (cong (λ n′ → n′ + Flat.lanes (St rx₀) + Flat.held (St rx₀) + Flat.parked (St rx₀)) o))

      at-mark : ∀ {z n} → M z (out (odx n)) → z ≺ q → ⊥
      at-mark {z} {n} mz zq = caught (run-catch (rx₀ ++ r₁) mt mz tt tt zq)
        where
          caught : (Σ _ λ a → Σ _ λ b → Σ _ λ e″ → rx₀ ++ r₁ ≡ a ++ (z , e″) ∷ b) → ⊥
          caught (a , b , e″ , eqab) = split (∈-++⁻ rx₀ zi) (InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ zi))) mz)
            where
              zi : (z , e″) ∈ rx₀ ++ r₁
              zi = subst ((z , e″) ∈_) (sym eqab) (∈-++⁺ʳ a (here refl))
              split : (z , e″) ∈ rx₀ ⊎ (z , e″) ∈ r₁ → e″ ≡ out (odx n) → ⊥
              split (inj₁ i) ez = let (a₀ , w′ , eq) = ∈-∃++ i in past-mark a₀ w′ eq ez mz zq
              split (inj₂ i) ez = let (a₁ , b₁ , eq) = ∈-∃++ i in before-mark a₁ b₁ eq ez mz

  -- A LANE'S `laneDone` UNDER A JOIN OF A BINDER'S END, BEFORE THE
  -- SOURCE'S END UNDER IT in the flatMap's own instant, KEEPS THE SCAN
  -- COUNTING TO THE END: with the closer's mark past it, the outer's begin
  -- lies ahead, kept by the outer to its end over the join (`mark-kept`);
  -- with the mark ahead of it, the lanes end past the mark no earlier
  -- than it (`last-kept`).
  done-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
            → ∀ {d kd nl q} → M d (out (done-x kd nl)) → (Foot.Z F) ⊑ d
            → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → KeptAt d q
  done-kept Js {h} aH F {d} {kd} {nl} {q} md hd hq rq mq nx rx₀ {rest} mx (e , di) {e₀} qi at sp t0 =
    [ (λ (us , eq) → Foot.off F us (subst (Z ⊑_) eq hq))
    , (λ nn → nn λ (z , n , mz , zq) → at-mark mz zq) ]′ (done-before-end mq)
    where
      Z = Foot.Z F

      jr : ∀ {x} → Z ⊑ x → rootOf x ≡ rootOf Z
      jr (vs , refl) = rootOf-ext Z vs

      hd≺ : h ≺ d
      hd≺ = ≺-≼-≺ {h} {Z} {d} (Foot.hZ F) (⊑-≼ hd)

      ed : e ≡ out (done-x kd nl)
      ed = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ di))) md

      e0 : e₀ ≡ end
      e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ qi))) mq

      nu : ∀ zs → q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      -- The mark past the `laneDone`: the outer keeps its begin over the
      -- join.
      outer-way : ∀ {z n} → M z (out (odx n)) → z ≺ q → d ≺ z → ⊥
      outer-way {z} {n} mz zq dz =
        Foot.to F hy (trans (jr hy) (trans (sym (jr hq)) rq)) lv-end (proj₁ ry) (λ ex → nx (exI-root (trans (jr hy) (sym (jr hq))) ex))
          λ (yb , tb , yby , ybh , kp) →
        let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y)))
            σyb = tb , λ {c″} ce → ≼-trans {yb} {y} {c″} (≺→≼ {yb} {y} yby) (proj₂ ry ce)
            (z₁ , w₂ , σz₁ , zeq) = close-sent mz
            bz : (yb ⊕ [ sub OS.J ]) ≼ z
            bz = subst ((yb ⊕ [ sub OS.J ]) ≼_) (sym zeq)
                   (≺→≼ {yb ⊕ [ sub OS.J ]} {z₁ ⊕ [ sub w₂ ]} (CD.before-done σyb (proj₁ σz₁) (n , refl) OS.J w₂))
        in outer-shown σyb (mq′ mz) bz λ (_ , _ , mo , _ , _ , pn) →
        let mb = shown-at (toM mo) (pn refl)
            ybd = ≺-trans {yb ⊕ [ sub OS.J ]} {h} {d} (past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH)) hd≺
        in mark-kept Js aH F σyb mb ry yby kp hy hq rq mq nx rx₀ mx (ahead-in rx₀ mx mb di ybd) qi at sp t0
        where
          hz : Z ⊑ z
          hz = sub-between hq (≼-trans {Z} {d} {z} (⊑-≼ hd) (≺→≼ {d} {z} dz)) (≺→≼ {z} {q} zq)
          Y′ = mark-under mz
          y : Pos
          y = proj₁ Y′
          ry : σ₁ y end
          ry = proj₁ (proj₂ Y′)
          hy : Z ⊑ y
          hy = join-over y (off-σ₁ʰ ry (Foot.hot F)) hz (proj₂ (proj₂ Y′))

      -- The mark ahead of the `laneDone`: the lanes end past the mark no
      -- earlier than it.
      lane-at : ∀ r₁ v {z n e‴} A B → rx₀ ≡ r₁ ++ (z , e‴) ∷ v → rest ≡ A ++ (q , e₀) ∷ B → e‴ ≡ out (odx n) → M z (out (odx n)) → z ≺ d → ⊥
      lane-at r₁ v {z} {n} A B eqx eqr refl mz zd = last-of r₁ mt′ nu (Any.map (λ { refl → t-done }) dv) λ L →
        let (_ , dq , upto) = last-place r₁ mt′ L
        in last-kept Js aH F hq rq nx r₁ v mt′ L (sub-between hq (≼-trans {Z} {d} {Last.dl L} (⊑-≼ hd) (upto dv)) (≺→≼ {Last.dl L} {q} dq))
             dcut hd≺ at′ sp′ t0′
        where
          x = out (odx n)
          Y = (q , end) ∷ B
          cut = r₁ ++ (z , x) ∷ v

          mx₁ : Met M (cut ++ (A ++ (q , e₀) ∷ B))
          mx₁ = subst (λ r → Met M (cut ++ r)) eqr (subst (λ r → Met M (r ++ rest)) eqx mx)

          mt′ : Met M ((r₁ ++ (z , x) ∷ (v ++ A)) ++ Y)
          mt′ = subst (Met M)
                  (trans (++-assoc r₁ ((z , x) ∷ v) (A ++ Y))
                    (trans (cong (λ u → r₁ ++ (z , x) ∷ u) (sym (++-assoc v A Y))) (sym (++-assoc r₁ ((z , x) ∷ (v ++ A)) Y))))
                  (subst (λ u → Met M (cut ++ A ++ (q , u) ∷ B)) e0 mx₁)

          mtz : Met M (r₁ ++ (z , x) ∷ ((v ++ A) ++ Y))
          mtz = subst (Met M) (++-assoc r₁ ((z , x) ∷ (v ++ A)) Y) mt′

          dcut : (d , out (done-x kd nl)) ∈ cut
          dcut = subst ((d , out (done-x kd nl)) ∈_) eqx (subst (λ u → (d , u) ∈ rx₀) ed di)

          in-v : (d , out (done-x kd nl)) ∈ r₁ ⊎ (d , out (done-x kd nl)) ∈ (z , x) ∷ v → (d , out (done-x kd nl)) ∈ v
          in-v (inj₁ i)         = ⊥-elim (≺-irrefl {d} (≺-trans {d} {z} {d} (met-before r₁ mtz i) zd))
          in-v (inj₂ (here eq)) = ⊥-elim (≺-irrefl {z} (subst (z ≺_) (cong proj₁ eq) zd))
          in-v (inj₂ (there j)) = j

          dv : (d , out (done-x kd nl)) ∈ (v ++ A)
          dv = ∈-++⁺ˡ (in-v (∈-++⁻ r₁ dcut))

          at′ : Flat.at (St cut) ≡ nameOf q
          at′ = subst (λ r → Flat.at (St r) ≡ nameOf q) eqx at
          sp′ : Flat.spent (St cut) ≡ false
          sp′ = subst (λ r → Flat.spent (St r) ≡ false) eqx sp
          t0′ : tot (St cut) ≡ 0
          t0′ = subst (λ r → tot (St r) ≡ 0) eqx t0

      at-mark : ∀ {z n} → M z (out (odx n)) → z ≺ q → ⊥
      at-mark {z} {n} mz zq = [ (λ zd′ → lane (≼-≢ zd′ zne)) , outer-way mz zq ]′ (≼-or-≻ z d)
        where
          clash : out (odx n) ≡ out (done-x kd nl) → ⊥
          clash ()
          zne : z ≡ d → ⊥
          zne eq = clash (InvAt.func I-M (subst (λ u → M u (out (odx n))) eq mz) md)
          lane : z ≺ d → ⊥
          lane zd = let (e‴ , zi) = ahead-in rx₀ mx mz di zd
                        (r₁ , v , eqx) = ∈-∃++ zi
                        (A , B , eqr) = ∈-∃++ qi
                    in lane-at r₁ v A B eqx eqr (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ zi))) mz) mz zd

  -- THE SCAN'S SOURCE, ENDING UNDER A READING OF THE OUTER'S END UNDER A
  -- JOIN OF A BINDER'S END in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: the join lies over the outer's end,
  -- which the trigger owns; the closer's `outerDone`, before the source's
  -- end, shows the outer's begin.
  outer-end-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
                  → ∀ {y s′ q} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ q → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  outer-end-begun Js {h} aH F {y} {s′} {q} ry sq hz rq mq nx κ =
    let yq : y ⊑ q
        yq = ⊑-trans {y} (⊑-snoc⁺ y) sq
        ry′ : rootOf y ≡ rootOf p
        ry′ = trans (sym (rootOf-ext y (proj₁ yq))) (trans (cong rootOf (sym (proj₂ yq))) rq)
    in Foot.to F (join-over y (off-σ₁ʰ ry (Foot.hot F)) hz sq) ry′ lv-end (proj₁ ry)
         (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym (proj₂ yq)) (exI-ext (proj₁ yq) e)))
         λ (yb , tb , yby , ybh , kp) →
       let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y)))
           σyb = tb , λ {c″} ce → ≼-trans {yb} {y} {c″} (≺→≼ {yb} {y} yby) (proj₂ ry ce)
       in shown-end Js aH F {yb} σyb (sym (nameOf-rl yq)) ybh hz mq (λ mb → mark-kept Js aH F σyb mb ry yby kp (join-over y (off-σ₁ʰ ry (Foot.hot F)) hz sq) hz rq mq nx) κ

  -- THE CLOSER'S READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the closer ends under the outer's end.
  own-close-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
                → ∀ {c′ w′} → σ₂ c′ end → ∀ zs → (Foot.Z F) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-close-end Js aH F {c′} σc zs hz rq mq nx =
    let (y , ry , yc) = CD.end-under (proj₁ σc)
    in outer-end-begun Js aH F ry (⊑-trans {y ⊕ [ sub CD.s₁ ]} yc (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl))) hz rq mq nx

  -- A LANE ENDING THE LANES, ITS `laneDone` UNDER A JOIN OF A BINDER'S
  -- END in the flatMap's own instant, LEAVES THE SOURCE'S END FOLLOWING A
  -- BRANCH'S BEGIN BEFORE THE END: the `laneDone` follows one, kept up to
  -- it (`lane-begun`), and past it the scan keeps counting
  -- (`done-kept`).
  own-lane-done : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Runs op Q → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
                → σ₃ (w₀ ⊕ [ last ]) end → Nl.¬ RV.CutAt op Q (w₀ ⊕ [ last ])
                → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
                → (Foot.Z F) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  own-lane-done {Q} {w₀ = w₀} {kd} {n} xo rn ld σc nc Js {h} aH F hz {q} qw rq mq nx κ =
    lane-before-end mq nu σd yk λ (z , e″ , mz , zq , pr) →
      let md = shown-at mz (pr refl)
          dq : d ≺ q
          dq = subst (_≺ q) (proj₁ (pr refl)) zq
      in Foot.lane F hd (trans rd rq) σd md l-end (λ e → nx (exI-root rd e)) λ (qb , br , mqb , qbd , qbh , kqd) →
         κ ( qb , br , subst (λ k → M qb (out (just (inj₁ (br , instEmit (mark begin) k))))) nd mqb
           , ≺-trans {qb} {d} {q} qbd dq , qbh
           , keep-trans md dq nd kqd (done-kept Js aH F md hd hq rq mq nx) )
    where
      Z = Foot.Z F
      d = (w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]
      wE : (w₀ ⊕ [ ix 0 ]) ≺ (w₀ ⊕ [ last ])
      wE = ix<last w₀
      hq : Z ⊑ q
      hq = ⊑-trans {Z} hz (⊑-trans {w₀} (⊑-snoc⁺ w₀) qw)
      hd : Z ⊑ d
      hd = ⊑-trans {Z} hz (⊑-trans {w₀} (⊑-snoc⁺ w₀) (⊑-snoc⁺ (w₀ ⊕ [ ix 0 ])))
      jr : ∀ {x} → Z ⊑ x → rootOf x ≡ rootOf Z
      jr (vs , refl) = rootOf-ext Z vs
      rd : rootOf d ≡ rootOf q
      rd = trans (jr hd) (sym (jr hq))
      nd : nameOf d ≡ nameOf q
      nd = trans (⊑-name hd) (sym (⊑-name hq))
      σd : σ₃ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
      σd = σ₃-before xo rn ld nc wE σc (λ ())
      nu : ∀ zs → q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)
      yk : ∀ {k} → σ₃ k end → d ≺ k
      yk σk = subst (d ≺_) (end-uniq I₃ (proj₁ σc) (proj₁ σk))
                (past-sub (⊑-snoc⁺ (w₀ ⊕ [ ix 0 ])) (≺→≼ {w₀ ⊕ [ ix 0 ]} {w₀ ⊕ [ last ]} wE) (unflat I₃ (proj₁ σd) (proj₁ σc) wE))

  -- THE LANES' READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the lanes end at the outer's reading, under its end,
  -- or at a lane's end, beside its `laneDone`.
  own-lanes-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
                → ∀ {c′ w′} → σ₃ c′ end → ∀ zs → (Foot.Z F) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-lanes-end Js {h} aH F {c′} {w′} σc zs hz rq mq nx with join-end op fL RO (σ-join σc)
  ... | inj₁ oe = λ κ →
        [ (λ (us , eq) → Foot.off F us (subst (Foot.Z F ⊑_) eq hz))
        , (λ nn → nn λ (z , n , mz , _) →
            let (z₁ , _ , σz₁ , _) = close-sent mz
                (y , ry , _) = CD.done-under (proj₁ σz₁) (n , refl)
            in outer-end-begun Js aH F ry (subst (_⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)) (proj₂ (ro-under ry oe)) (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl)))
                 hz rq mq nx κ) ]′
        (done-before-end mq)
  ... | inj₂ (_ , _ , xo , rn , l , nc) with lane-end-at xo l
  ...   | w₀ , kd , n , ld , refl =
          own-lane-done xo rn ld σc nc Js aH F
            (sub-up (Foot.u F) w₀ (join-over (w₀ ⊕ [ last ]) (off-σ₃ʰ σc (Foot.hot F)) hz (zs , refl)) sub≢last)
            (⊑-trans {w₀ ⊕ [ last ]} (⊑-snoc⁺ (w₀ ⊕ [ last ])) (zs , refl)) rq mq nx

  -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A BINDER'S END in the
  -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE END: it
  -- ends past the lanes' or the closer's end, never under its own
  -- subscription.
  own-src-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (F : Foot Js h)
              → ∀ {q} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
              → Nl.¬ Nl.¬ Begun h q
  own-src-end Js aH F hz rq mq nx with m-rows mq tt
  ... | under {zs}                        = ⊥-elim (Foot.off F zs hz)
  ... | done {zs = zs} (b-lane σc)  = own-lanes-end Js aH F σc zs hz rq mq nx
  ... | done {zs = zs} (b-close σc) = own-close-end Js aH F σc zs hz rq mq nx

  -- What a reader of a binder's end owes a row the scan leaves on.
  Owned : Pos → Pos → Ev (IE B) → Set
  Owned h y e = Σ Pos λ yb → scanned yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × yb ≺ h × KeepIn scanned yb y e

  -- A begin the scan reacts to by passing it on is scanned under its row.
  scan-begin : ∀ r₁ {qb br n tl} → Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ tl)
             → proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ []
             → scanned (qb ⊕ (ix 1 ∷ ix 0 ∷ [])) (out (instEmit (mark begin) n))
  scan-begin r₁ {qb} {br} {n} {tl} mx eo =
    proj₁ (run-row∈ (comb-in m op src env′ P g₃ ok₃ mt₁) (subst (_ ∈_) (sym rows) (∈-++⁺ʳ (outRows op init r₁) (subst (λ zs → (qb ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) n)) ∈ lay qb 0 zs) (sym eo) (here refl)))))
    where
      ls = lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))

      mt₁ : Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ [])
      mt₁ = run-prefix (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ []) (subst (Met M) (sym (++-assoc r₁ [ (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ] tl)) mx)

      rows : outRows op init (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ []) ≡ outRows op init r₁ ++ ls
      rows = trans (outRows-++ op init r₁ ((qb , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ []) (end-free r₁ mx)) (cong (outRows op init r₁ ++_) (++-identityʳ ls))

  -- A BRANCH'S BEGIN BEFORE A SOURCE ROW OVER A LEAVING ROW IS PASSED ON:
  -- the scan sends it, or is spent at its instant; sent, it is kept up to
  -- the row (`kept-run`).
  scan-own : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end
           → ∀ {y e} → rootOf y ≡ rootOf p → Leaves e
           → ∀ rx₁ {q e₀ rx₂} → Met M (rx₁ ++ (q , e₀) ∷ rx₂) → M q e₀ → h ⊑ q → q ⊑ y
           → (y , e) ∈ outRows op init (rx₁ ++ (q , e₀) ∷ rx₂)
           → Begun h q → Nl.¬ Nl.¬ Owned h y e
  scan-own Js {h} aH {y} {e} ry lv rx₁ {q} {e₀} {rx₂} mx mq hq qy yi (qb , br , mqb , qbq , qbh , kq) κ
    with run-catch rx₁ mx mqb tt tt qbq
  ... | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mqb
  ...   | refl = pick (begun-out br n st)
    where
      n  = nameOf q
      st = proj₁ (past op init r₁)
      eb = out (just (inj₁ (br , instEmit (mark begin) n)))
      tl = r₂ ++ (q , e₀) ∷ rx₂

      mx′ : Met M (r₁ ++ (qb , eb) ∷ tl)
      mx′ = subst (Met M) (++-assoc r₁ ((qb , eb) ∷ r₂) ((q , e₀) ∷ rx₂)) mx

      qb-apart : Nl.¬ qb ⊑ q
      qb-apart ([] , refl)    = ≺-irrefl {qb} (subst (qb ≺_) (⊕-identityʳ qb) qbq)
      qb-apart (_ ∷ _ , refl) = InvAt.flat I-M mqb mq

      iqy : rootOf y ≡ rootOf q
      iqy = trans (cong rootOf (proj₂ qy)) (rootOf-ext q (proj₁ qy))

      rhq : rootOf q ≡ rootOf h
      rhq = trans (cong rootOf (proj₂ hq)) (rootOf-ext h (proj₁ hq))

      rqb : rootOf qb ≡ rootOf q
      rqb = root-inst {qb} {q} (name-eq {qb} {q} (sym (named mqb)))

      eh′ : Early h
      eh′ = ann-early Js aH

      rhp : rootOf h ≡ rootOf p
      rhp = trans (sym rhq) (trans (sym iqy) ry)

      hy : h ⊑ y
      hy = ⊑-trans {h} hq qy

      ey : Early y
      ey = subst Early (sym (proj₂ hy)) (early-inst (proj₁ hy) eh′)

      pick : (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ [])
           → ⊥
      pick (inj₂ eo) =
        κ ( v
          , subst (λ z → scanned v (out (instEmit (mark begin) z))) (sym (nameOf-rl qy)) (scan-begin r₁ mx′ eo)
          , ≺-≼-≺ {v} {q} {y} (past-sub {qb} {v} {q} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {q} qbq) qb-apart) (⊑-≼ qy)
          , past-sub {qb} {v} {h} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {h} qbh) (off-M mqb Js aH)
          , λ rs₁ rs₂ mt zc bi → comb-run m op src env′ P g₃ ok₃ mt λ (rx′ , mx″ , ext , eq) →
              kept-run (kept-at mq kq qy) lv ey ry (trans iqy (sym rqb)) mx″ rs₁ rs₂ ext eq zc bi)
        where
          v = qb ⊕ (ix 1 ∷ ix 0 ∷ [])
      pick (inj₁ (_ , sp)) =
        own-spent r₁ mx′ sp (trans rqb (trans (sym iqy) ry)) (λ vp → ≺-trans {qb} {h} {opos (rootOf p)} qbh (yO eh′ rhp vp))

  -- What a source row under a join owes the scan: a branch's begin before
  -- the end, for a branch's row and for the source's end.
  BegunOut : ∀ {Y} → Y ∈ Γ → Pos → Pos → Set
  BegunOut Js h z = ∀ {q b x′} → z ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (b , x′)))) → Opens x′
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q

  BegunEnd : ∀ {Y} → Y ∈ Γ → Pos → Pos → Set
  BegunEnd Js h z = ∀ {q} → z ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q

  -- What the scan leaves on, it left on under a source row, under a join
  -- `u ⊕ [ sub e₁ ]` at or past the end.
  own-at : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {u e₁} → h ⊑ u → BegunOut Js h (u ⊕ [ sub e₁ ]) → BegunEnd Js h (u ⊕ [ sub e₁ ])
         → ∀ {y e} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
         → ∀ {rx} → Met M rx → (y , e) ∈ outRows op init rx → Laid op init rx y e
         → Nl.¬ Nl.¬ Owned h y e
  own-at Js {h} aH {u} {e₁} hu mb _ hy ry lv nx mx yi (laid rx₁ {q} {x₁} rx₂ {j} refl vi) =
    let (b , x′ , ex₁ , ox) = sent-opens (react-sent op (past op init rx₁) x₁ vi) (shuts-lv lv)
        mq₀ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
        mq  = subst (λ z → M q (out z)) ex₁ mq₀
        hz  = sub-up u q (sub-up u (q ⊕ [ ix 1 ]) (subst ((u ⊕ [ sub e₁ ]) ⊑_) (sym (⊕-assoc q [ ix 1 ] [ ix j ])) hy) (λ ())) (λ ())
        rq  = trans (sym (rootOf-ext q (ix 1 ∷ ix j ∷ []))) ry
    in λ κ → mb hz rq mq ox (λ e → nx (exI-ext (ix 1 ∷ ix j ∷ []) e)) λ bg →
       scan-own Js aH ry lv rx₁ mx mq₀ (⊑-trans {h} hu (⊑-trans {u} (⊑-snoc⁺ u) hz)) (ix 1 ∷ ix j ∷ [] , refl) yi bg κ
  own-at Js {h} aH {u} hu _ se hy ry lv nx mx yi (ended rx₁ {q} rx₂ refl) κ =
    let mq = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl))) in
    se hy ry mq nx λ bg → scan-own Js aH ry lv rx₁ mx mq (⊑-trans {h} hu (⊑-trans {u} (⊑-snoc⁺ u) hy)) (⊑-refl q) yi bg κ

  -- WHAT THE SCAN OWNS UNDER A JOIN at or past a binder's end, given what
  -- its source rows there owe it.
  own-under : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {u e₁} → h ⊑ u → BegunOut Js h (u ⊕ [ sub e₁ ]) → BegunEnd Js h (u ⊕ [ sub e₁ ])
            → ∀ {y e} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → scanned y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
            → Nl.¬ Nl.¬ Owned h y e
  own-under Js aH hu mb se {y} {e} hy ry lv x nx κ =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) x (vis-lv lv) λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        let yi = subst ((y , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))) in
        own-at Js aH hu mb se hy ry lv nx mx yi (laid-in op init rx yi) κ

  own-comb : Own eh scanned p
  own-comb Js {h} aH {e₁} w lt hy ry lv x nx κ =
    own-under Js aH (⊑-refl h)
      (m-begun Js aH (foot Js aH w lt)) (own-src-end Js aH (foot Js aH w lt))
      hy ry lv x nx κ
