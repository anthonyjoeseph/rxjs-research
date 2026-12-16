{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT ITS SCAN OWNS of a held binder's instant, read past
-- the four connects that share its outer (`own-conn`).  A leaving row of
-- the scan lies under a source row that leaves its branch, and a reader
-- joined above that row is a reader of the branch's own world
-- (`reader-moves`): the outer's, which owns it (`own-trigger`), or the
-- lane's, which owns it (`CombFirst.lane-own-shuts`).  The branch's begin
-- comes before the binder's end, and the scan passes it on.
module simultaneous.FlatOwn where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (T)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; hot; enter; DenEnv; out; end; _≺_; _≼_)
open import denotation.Laws.Under using (under-c₀)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl; ≺-trans; ≺-ext; ≼-split; ≼-or-≻)
open import simultaneous.SObs using (lone; module Elaborate; outerB; laneB)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm; Sync; c-value)
open import simultaneous.AnnHolds using (unflat; between; flat-past)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.HeldLive using (module LiveEnd)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; laneStart; value)
open import simultaneous.Counts using (s-value)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (Src; Kind; FitsI; sbOf; each-at; Bound)
open import denotation.EmissionSet using (Proper; Silent)
open import simultaneous.HeldBack using (src-ann; ann-proper)
open import simultaneous.Routed using () renaming (s-value to sh-value)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatKept using (module KeptComb)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.WorldInst using (w-map)
open import denotation.Laws.HotBelow using (w-down)
open import simultaneous.ReaderMoves using (sub≢last; sub≢ix; reader-moves)
open import simultaneous.WorldInst using (from; from-case)
open import simultaneous.LaneHelp using (timer-later)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Laws.Worlds using (inside-⊑)
open import simultaneous.HeldBase using (EnvHeld; Fresh; module OffAt; Ann; BEx; Leaves; lv-out; binder; module Binds; binders)
open import simultaneous.HeldFirst using (FirstBegun; IH; Own; Begins; End; end-hot; end-bh; Before; before-past; shown-ext; LateRow; Through; ann-hot)
open import Data.Bool.Properties using (T?)
open import denotation.Position using (_<ᵖ_)
open import simultaneous.OwnKit using (drop-sub; root-mid)

open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Unit using (tt)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LastBegin using (kept-last)
open import simultaneous.ColdRuns using (run-order)
open import simultaneous.Layers using (pinby-vis)
open import simultaneous.FlatHold using (module CombHold)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.LaneFirst using (module LaneFirst)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; react; combined; opening) renaming (past to routes-past)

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
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; ro-sub; J≺ro; shown-at; ro-row; ro-at; done-ends; LaneMark; DoneMark; act; OpenMark; lane-mark) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end; odx; y-mark; Last; done-x)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Idle; OuterRan; module OuterRan; outer-ran; end-idle-by; od-one; ⊑-name; ⊑-inst; last-done; last-held)
  open LiveEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (last-of; t-done)
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-floor-at)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-of; room-tot-at; room-opened; ro-inj)
  open Lanes {B} op LOwn (LaneMark laneStart) DoneMark act LaneEmit using (oc-total)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts; lane-own-done; lane-done-kept; LaneOwn; sub-past; module CH)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (bh-lh; lane-ok; lane-reads; kept-past; begun-at; outer-cut; LRow; l-shuts; l-end)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late; outer-echo; lane-echo; cl-lane; begin-under; under-fits; quiet-own; kq; sq; no-fit)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St; Kept; kept-run; own-spent; yO)

  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombHold m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Holding; late-hold; held-keep; jt-before)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; IAn; Tr)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown)

  -- A JOIN AT OR PAST A BINDER'S END `h`: a hot row `u` at or past the end,
  -- joined to the flatMap's world, under which the trigger owns what it
  -- leaves, a lane row follows a branch's begin before the end, and no
  -- listed subscription lies outside the binder's exemptions.  What the
  -- scan's source rows owe there follows from these alone.
  record Foot {Y} (Js : Y ∈ Γ) (h : Pos) : Set where
    field
      u e₁ : Pos
      u-hot : Hots env u
      hu   : h ⊑ u
      w    : W⁼ (Hots env) p e₁
      lt   : e₁ ≺ u
      to   : ∀ {y} {e : Ev (IE A)} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → T₀ y e
           → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
           → Nl.¬ Nl.¬ Begins eh p T₀ y e h
      free : Real (u ⊕ [ sub e₁ ]) → ∀ {y} → (u ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
      bh   : BH u
      lane-out : ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
               → (u ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
               → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
      queue-out : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                → σ₃ y (out x) → (u ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (u ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
                → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])

    Z : Pos
    Z = u ⊕ [ sub e₁ ]

    hZ : h ≺ Z
    hZ = ≼-≺-≺ {h} {u} {Z} (⊑-≼ hu) (≺-ext u [])

    off : ∀ zs → Nl.¬ Z ⊑ (P ⊕ zs)
    off = off-Pʰ u-hot w lt

  -- AN OUTER BEGIN BEFORE A BINDER'S END, or below a row joined late, OF
  -- THE INSTANT OF THE SCAN'S SOURCE'S END, IS SHOWN BEFORE THAT END: the
  -- closer's `outerDone`, before the end, follows every outer row's
  -- showing.
  shown-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
            → ∀ {yb nb q} → σ₁ yb (out (instEmit (mark begin) nb)) → nb ≡ nameOf q → Before eh p h yb → (Foot.Z F) ⊑ q → M q end
            → (M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) nb)))) → KeptAt (yb ⊕ [ sub OS.J ]) q)
            → Nl.¬ Nl.¬ Began h q
  shown-end Js {h} E F {yb} {q = q} σyb nq ybh hz mq kq κ =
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
          , ≼-≺-≺ {yb ⊕ [ sub OS.J ]} {z} {q} bz zq
          , before-past eh {p} {h} {yb} [ sub OS.J ] (λ lt → past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} lt) (off-σ₁ σyb (End.K E) (End.ends E))) ybh , kq mb)) ]′
    (done-before-end mq)

  -- A lane row lies under no binder row.
  off-laneᵘ : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {u} → BH u → Nl.¬ k ⊑ u
  off-laneᵘ xo l bu le = proj₂ (lane-ok xo l) (bh-lh bu) (w-map bh-lh (lane-reads xo l)) (⊑-inside le)

  off-lane : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → Nl.¬ k ⊑ h
  off-lane xo l Js E = off-laneᵘ xo l (end-bh eh E)

  -- NOR DOES THE PARENT OF A LANE ROW ONE FIRST CHILD DOWN: it lies in the
  -- lane's world (`w-down`), or is the lane's subscription (`sub-cold`).
  off-up : ∀ {Q a k e} (xo : RO Q (out a)) → RV.Lane op Q a (k ⊕ [ ix 0 ]) e → ∀ {u} → BH u → Nl.¬ k ⊑ u
  off-up {k = k} xo l {u} bu = up (w-down (inW (lane-reads xo l)) refl ne)
    where
      ne : sub-at xo l ≡ k ⊕ [ ix 0 ] → ⊥
      ne eq = ≺-irrefl {k ⊕ [ ix 0 ]} (subst (_≺ (k ⊕ [ ix 0 ])) eq (sub-past xo l))

      up : ∀ {x} → W⁼ BH (sub-at xo l) x → Nl.¬ x ⊑ u
      up here⁼     le = CH.sub-cold op xo l (bh-lh bu) le
      up (inW w′) le = proj₂ (lane-ok xo l) (bh-lh bu) (w-map bh-lh w′) (⊑-inside le)

  -- No lane ends on or above a join of a binder row.
  off-join : ∀ {u} → BH u → ∀ {e₁ q a c} → RO q (out a) → RV.Lane op q a c end → Nl.¬ c ⊑ (u ⊕ [ sub e₁ ])
  off-join {u} bu xo lc ch with lane-end-at xo lc
  ... | w₀ , _ , _ , _ , refl with ⊑-snoc u ch
  ...   | inj₁ ch′ = off-laneᵘ xo lc bu ch′
  ...   | inj₂ eq  = sub≢last (sym (⊕-injʳ w₀ u eq))

  -- AN OUTER ROW LEAVING UNDER A JOIN OF A BINDER'S END IS THE OUTER'S
  -- COMPLETION, which the trigger owns; the source shows the outer's
  -- begin.
  outer-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
              → ∀ {y₀ x₀ x′} → (Foot.Z F) ⊑ (y₀ ⊕ [ sub OS.J ]) → rootOf (y₀ ⊕ [ sub OS.J ]) ≡ rootOf p
              → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
              → Leaves {A} (out x₀) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub OS.J ])
  outer-begun Js {h} E F {y₀} hz rq σy₀ mq lv nx κ =
    Foot.to F (drop-sub y₀ (off-σ₁ʰ σy₀ (Foot.u-hot F)) hz) (trans (sym (rootOf-ext y₀ [ sub OS.J ])) rq) lv (proj₁ σy₀)
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , tb , yby₀ , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y₀)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {y₀} {c′} (≺→≼ {yb} {y₀} yby₀) (proj₂ σy₀ ce)
    in outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , before-past eh {p} {h} {yb} [ sub OS.J ] (λ lt → past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} lt) (off-σ₁ σyb (End.K E) (End.ends E))) ybh
      , outer-kept σy₀ kp (shown-at (toM mo) (pn refl)) mq)

  -- NO ROW UNDER A JOIN OF A HOT ROW IS READ OFF A BINDER'S ROW BY A
  -- READER SUBSCRIBED UNDER THE JOIN: the reader, and the row it reads,
  -- come past the join, so the row's join lies neither over it nor under
  -- it, and no binder row lies under the join.
  no-hot : ∀ {u} → Hots env u → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ u
         → ∀ {s y} → (u ⊕ [ sub e₁ ]) ⊑ s → (u ⊕ [ sub e₁ ]) ⊑ y → Real y
         → ∀ {hh e′} → BH hh → W⁼ BH s e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ y → ⊥
  no-hot {u} uh {e₁} w lt {s} hs hz ry {hh} {e′} bh w′ lt′ hy =
    ≺-irrefl {Z} (≼-≺-≺ {Z} {e′} {Z} Ze′ (≺-trans {e′} {hh} {Z} lt′ (hhZ (⊑-cmp Z (hh ⊕ [ sub e′ ]) hz hy))))
    where
      Z = u ⊕ [ sub e₁ ]
      re′ : Real e′
      re′ = real-last hh (real-init (hh ⊕ [ sub e′ ]) (proj₁ hy) (subst Real (proj₂ hy) ry))
      Ze′ : Z ≼ e′
      Ze′ = ≼-trans {Z} {s} {e′} (⊑-≼ hs) (world-after⁼ w′ re′)
      atop : Z ⊑ hh ⊎ Z ≡ hh ⊕ [ sub e′ ] → hh ≺ Z
      atop (inj₁ le) = ⊥-elim (proj₂ ok (bh-env bh) (join (inj₁ uh) w lt) (⊑-inside le))
      atop (inj₂ eq) = subst (hh ≺_) (sym eq) (≺-ext hh [])
      hhZ : Z ⊑ (hh ⊕ [ sub e′ ]) ⊎ (hh ⊕ [ sub e′ ]) ⊑ Z → hh ≺ Z
      hhZ (inj₁ a) = atop (⊑-snoc hh a)
      hhZ (inj₂ b) = ≺-≼-≺ {hh} {hh ⊕ [ sub e′ ]} {Z} (≺-ext hh []) (⊑-≼ b)

  -- A LANE SEATED AT ITS VALUE, SUBSCRIBED UNDER A JOIN AT A FOOT, ITS
  -- ROW LEAVING in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the join lies over the outer value the lane answers,
  -- which the trigger owns; the source shows the outer's begin before the
  -- value, and the value before the lane's row.
  own-seated : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
             → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
             → (Foot.Z F) ⊑ sub-at xo l → (Foot.Z F) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
             → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  own-seated {y = y} xo l se Js {h} E F hq hz ry mq nx κ with ro-row xo
  ... | r , n , σr , refl =
    let ry′ : r ≺ y
        ry′ = ≼-≺-≺ {r} {sub-at xo l} {y} (⊑-≼ (subst (r ⊑_) (sym se) (seat-⊑ r))) (sub-past xo l)
        rr : rootOf r ≡ rootOf p
        rr = root-mid {p} {r} {y} (p≺σ₁ σr) ry′ ry
        rq : rootOf r ≡ rootOf (y ⊕ [ sub LS.J ])
        rq = trans rr (sym (trans (rootOf-ext y [ sub LS.J ]) ry))
    in Foot.to F (seat-join σr (Foot.u-hot F) (subst ((Foot.Z F) ⊑_) se hq)) rr (lv-out s-value) (proj₁ σr) (λ e → nx (exI-root rq e)) λ (yb , tb , ybr , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf r)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {r} {c′} (≺→≼ {yb} {r} ybr) (proj₂ σr ce)
        bz : (yb ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
        bz = ≺-trans {yb ⊕ [ sub OS.J ]} {r} {y ⊕ [ sub LS.J ]}
               (past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {r} ybr) (unflat I₁ (proj₁ σyb) (proj₁ σr) ybr))
               (≺-≼-≺ {r} {y} {y ⊕ [ sub LS.J ]} ry′ (⊑-≼ (⊑-snoc⁺ y)))
    in outer-shown σyb (mq′ mq) (≺→≼ {yb ⊕ [ sub OS.J ]} {y ⊕ [ sub LS.J ]} bz) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) (shown-at (toM mo) (pn refl))
      , bz , before-past eh {p} {h} {yb} [ sub OS.J ] (λ lt → past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} lt) (off-σ₁ σyb (End.K E) (End.ends E))) ybh
      , seat-kept σr kp (shown-at (toM mo) (pn refl)) xo l se (trans ry (sym (trans (seat-root xo l se) rr))) mq
          (λ {hh} {e′} bh w′ lt′ hy → no-hot (Foot.u-hot F) (Foot.w F) (Foot.lt F) hq hz (InvAt.real I-M mq) bh w′ lt′ (⊑-trans {hh ⊕ [ sub e′ ]} hy (⊑-snoc⁺ y))))

  -- A CHAIN OF ENDS DOWN TO A SUBSCRIPTION UNDER A JOIN OF A BINDER ROW
  -- STARTS UNDER THE JOIN: a link subscribed over the join would lie over
  -- the binder row, where no lane subscribes (`sub-cold`).
  chain-under : ∀ {u} → BH u → ∀ {e₁ c s} → CH.Chain op c s → (u ⊕ [ sub e₁ ]) ⊑ s → (u ⊕ [ sub e₁ ]) ⊑ c
  chain-under {u} bu {e₁} {c} CH.from js = [ (λ le → le) , (λ eq → ⊥-elim (sub≢ix (⊕-injʳ u c eq))) ]′ (⊑-snoc c js)
  chain-under {u} bu {e₁} (CH.link {c′ = c′} x l _ (ins , _) ch) js =
    [ (λ Zc′ → [ chain-under bu ch
               , (λ sZ → [ (λ sh → ⊥-elim (CH.sub-cold op x l (bh-lh bu) sh))
                         , (λ eq → chain-under bu ch (subst ((u ⊕ [ sub e₁ ]) ⊑_) (sym eq) (⊑-refl (u ⊕ [ sub e₁ ])))) ]′ (⊑-snoc u sZ)) ]′
               (⊑-cmp (u ⊕ [ sub e₁ ]) (CH.subOf op x l) Zc′ (inside-⊑ (CH.subOf op x l) c′ ins)))
    , (λ eq → ⊥-elim (sub≢ix (⊕-injʳ u c′ eq))) ]′ (⊑-snoc c′ js)

  -- A QUEUED LANE'S CHAIN, SUBSCRIBED UNDER A JOIN OF A BINDER ROW: its
  -- base ends under the join (`chain-under`), and the base's `laneDone`
  -- before the lane's row.
  module QueueAt {u} (bu : BH u) {e₁ Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                 (hq : (u ⊕ [ sub e₁ ]) ⊑ sub-at xo l) (ry : rootOf y ≡ rootOf p) where
    module B = Queue xo l ns

    Z : Pos
    Z = u ⊕ [ sub e₁ ]

    jw : Z ⊑ B.w₀
    jw = [ (λ le → le) , (λ eq → ⊥-elim (off-join bu B.x₀ B.l₀ (subst (_⊑ Z) (sym (trans B.ce (sym eq))) (⊑-refl Z)))) ]′
           (⊑-snoc B.w₀ (subst (Z ⊑_) B.ce (chain-under bu (CH.Base.chain B.B₀) hq)))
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

  -- A LANE QUEUED AT ANOTHER LANE'S END, SUBSCRIBED UNDER A JOIN AT A
  -- FOOT, its row leaving in the flatMap's own instant, FOLLOWS A BRANCH'S
  -- BEGIN BEFORE THE END: its chain's base is subscribed off the join, as
  -- the foot owes.  Under it, the base would read its `laneDone` from its
  -- own subscription, in sync with its end, which a base is not.
  own-queued : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]) → σ₃ y (out x)
             → ∀ {Y} (Js : Y ∈ Γ) {h} → (F : Foot Js h)
             → (Foot.Z F) ⊑ sub-at xo l → (Foot.Z F) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
             → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  own-queued {y = y} xo l ns σy Js F hq hz ry mq sx nx =
    [ (λ hs → ⊥-elim (base-off hs)) , Foot.queue-out F xo l ns σy hq hz ry mq sx nx ]′ (reader-moves (inW (lane-reads B.x₀ B.ld₀)) hz₀ nh)
    where
      open QueueAt (Foot.bh F) xo l ns hq ry

      nh : ∀ {h′} → BH h′ → Z ⊑ h′ → ⊥
      nh b le = proj₂ ok (bh-env b) (join (inj₁ (Foot.u-hot F)) (Foot.w F) (Foot.lt F)) (⊑-inside le)

      in-c : sub-at B.x₀ B.ld₀ ⊑ B.w₀ ⊎ sub-at B.x₀ B.ld₀ ≡ B.w₀ ⊕ [ ix 0 ] → T (inside (sub-at B.x₀ B.ld₀) B.c₀)
      in-c (inj₁ sw) = ⊑-inside {sub-at B.x₀ B.ld₀} {B.c₀} (subst (sub-at B.x₀ B.ld₀ ⊑_) (sym B.ce) (⊑-trans {sub-at B.x₀ B.ld₀} sw (⊑-snoc⁺ B.w₀)))
      in-c (inj₂ eq) = ⊥-elim (≺-irrefl {B.w₀ ⊕ [ ix 0 ]} (subst (_≺ (B.w₀ ⊕ [ ix 0 ])) eq (sub-past B.x₀ B.ld₀)))

      cr : rootOf B.c₀ ≡ rootOf (sub-at B.x₀ B.ld₀)
      cr = trans (cong rootOf B.ce) (trans (rootOf-ext B.w₀ [ last ]) (trans (sym (rootOf-ext B.w₀ [ ix 0 ])) rs))

      base-off : Z ⊑ sub-at B.x₀ B.ld₀ → ⊥
      base-off hs =
        from-case (λ px _ → CH.Base.out₀ B.B₀ (subst (λ t → Sync t B.c₀) (sym (CH.sub-one op B.x₀ B.l₀ B.ld₀)) (in-c (⊑-snoc B.w₀ px) , cr)))
                  (λ w′ iy → timer-later w′ (trans (sym rs) (cong (_∙ []) iy)))
                  (λ bh w′ lt′ hy _ → no-hot (Foot.u-hot F) (Foot.w F) (Foot.lt F) hs hz₀ (InvAt.real (CH.sub-inv op B.x₀ B.ld₀) (CH.sub-row op B.x₀ B.ld₀ B.ld₀)) bh w′ lt′ hy)
                  (from (lane-reads B.x₀ B.ld₀))

  -- A LANE ROW LEAVING UNDER A JOIN AT A FOOT FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: its lane is subscribed under the join, or off it in
  -- its world, as the foot owes.
  lane-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
             → ∀ {y₀ x} → (Foot.Z F) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
             → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-begun Js {h} E F {y₀} {x} hz rq σy₀ mq sx nx =
    let (Q , a , xo , rn , l , nc) = σ₃-lane σy₀
        hz₀ = drop-sub y₀ (off-laneᵘ xo l (Foot.bh F)) hz
        ry₀ : rootOf y₀ ≡ rootOf p
        ry₀ = trans (sym (rootOf-ext y₀ [ sub LS.J ])) rq
        nh : ∀ {h′} → BH h′ → (Foot.Z F) ⊑ h′ → ⊥
        nh = λ b le → proj₂ ok (bh-env b) (join (inj₁ (Foot.u-hot F)) (Foot.w F) (Foot.lt F)) (⊑-inside le)
    in go xo rn l nc hz₀ ry₀ (reader-moves (inW (lane-reads xo l)) hz₀ nh)
    where
      go : ∀ {Q a} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
         → (Foot.Z F) ⊑ y₀ → rootOf y₀ ≡ rootOf p
         → (Foot.Z F) ⊑ sub-at xo l ⊎ W⁼ BH (sub-at xo l) (Foot.e₁ F) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
      go {Q} xo rn l nc hz₀ ry₀ (inj₁ hq) = seat (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
        where
          seat : Nl.Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
          seat (Nl.yes se) = own-seated xo l se Js E F hq hz ry₀ mq nx
          seat (Nl.no ns)  = own-queued xo l ns σy₀ Js F hq hz ry₀ mq sx nx
      go xo rn l nc hz₀ ry₀ (inj₂ w′) = Foot.lane-out F xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx

  -- A lane subscribed off a join, in its world, lies before the join's row.
  sub-before : ∀ {s u e₁ y} → W⁼ BH s e₁ → e₁ ≺ u → (u ⊕ [ sub e₁ ]) ⊑ y → Real y → s ≺ u
  sub-before {s} {u} {e₁} w′ lt hz ry = ≼-≺-≺ {s} {e₁} {u} (world-after⁼ w′ (real-last u (real-init (u ⊕ [ sub e₁ ]) (proj₁ hz) (subst Real (proj₂ hz) ry)))) lt

  -- A LANE'S BEGIN BEFORE AN END, RELAYED BY THE FLATMAP: before the end,
  -- or below a row of a binder the flatMap joined late as well; else below
  -- a row of a binder that began the instant past the flatMap's
  -- subscription.
  relay : ∀ {s′ wb h} → Before eh s′ h wb → (wb ≺ h → (wb ⊕ [ sub LS.J ]) ≺ h) → (Before eh p h (wb ⊕ [ sub LS.J ]) → ⊥)
        → (∀ {X} (j : X ∈ Γ) {xj aj yj r} → Ann (EnvHeld.bound eh j) xj (out aj)
           → Ann (EnvHeld.bound eh j) yj (out (r , just (instEmit (mark begin) (nameOf xj)))) → yj ≼ s′ → yj ≺ xj → Through eh j yj xj → p ≺ yj → xj ⊑ wb → ⊥)
        → ⊥
  relay (inj₁ lt) f fin late = fin (inj₁ (f lt))
  relay {s′} {wb} (inj₂ (x , bx , xw)) f fin late = binders {P = λ z → z ⊑ wb → ⊥} Γ (LateRow eh s′) k bx xw
    where
      k : ∀ {X} (j : X ∈ Γ) {z} → LateRow eh s′ j z → z ⊑ wb → ⊥
      k j {z} (a , ax , yj , r , ab , np , va , th) zw with T? (p <ᵖ yj)
      ... | Nl.yes py = late j ax ab np va th py zw
      ... | Nl.no ny  = fin (inj₂ (shown-ext eh {p} {wb} [ sub LS.J ] (z , binder Γ (LateRow eh p) j (a , ax , yj , r , ab , ny , va , th) , zw)))

  -- A binder row past the subscription lies under no row of the trigger.
  off-trig : ∀ {X} (k : X ∈ Γ) {ya e} → Ann (EnvHeld.bound eh k) ya e → p ≺ ya → Nl.¬ ya ⊑ (c ⊕ [ ix 1 ])
  off-trig k {ya} an py yc with ⊑-cmp p ya (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ c)) yc
  ... | inj₁ pya = OffAt.fresh-row eh fr k an pya
  ... | inj₂ yap = ≺-irrefl {p} (≺-≼-≺ {p} {ya} {p} py (⊑-≼ yap))

  -- NO OUTER VALUE LIES UNDER A BINDER'S BEGIN PAST THE SUBSCRIPTION:
  -- every binder row there fits the begin's kind (`begin-under`), so the
  -- outer echoes it (`outer-echo`), and a value fits no kind.
  begin-ann : ∀ {X} (k : X ∈ Γ) {ya ra nb r a n} → Ann (EnvHeld.bound eh k) ya (out (ra , just (instEmit (mark begin) nb))) → p ≺ ya
            → σ₁ r (out (instEmit (value a) n)) → ya ⊑ r → ⊥
  begin-ann k {ya} an py σr yr = no-value (proj₁ (outer-echo (Kind.begins _) (binder Γ BR k (_ , pr)) (off-trig k an py) (begin-under k pr py) σr yr))
    where
      pr = ann-proper (EnvHeld.bound eh k) an tt

      no-value : ∀ {κ n} {a : A} → FitsI κ (out (instEmit (value a) n)) → ⊥
      no-value ()

  -- NO LANE'S `laneDone` LIES UNDER A BINDER'S BEGIN PAST THE
  -- SUBSCRIPTION: the lane echoes the begin's kind there (`lane-echo`),
  -- whose rows close nothing.
  begin-done : ∀ {X} (k : X ∈ Γ) {ya ra nb} → Ann (EnvHeld.bound eh k) ya (out (ra , just (instEmit (mark begin) nb))) → p ≺ ya
             → ∀ {Q a y kd n′} (xo : RO Q (out a)) → RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)) → ya ⊑ y → ⊥
  begin-done k an py xo l yl =
    proj₂ (lane-echo xo (Kind.begins _) (binder Γ BR k (_ , pr)) (off-trig k an py) (begin-under k pr py) l yl) cl-lane
    where
      pr = ann-proper (EnvHeld.bound eh k) an tt

  -- NO OUTER ROW OUT LIES UNDER A BINDER'S SILENT ROW PAST THE
  -- SUBSCRIPTION: every binder row there fits its quiet kind
  -- (`under-fits`), so the outer echoes it, and no row out fits it.
  silent-ann : ∀ {X} (k : X ∈ Γ) {ya e r x} → Proper (Ann (EnvHeld.bound eh k)) ya e → Silent e → p ≺ ya
             → σ₁ r (out x) → ya ⊑ r → ⊥
  silent-ann k {ya} pr sl py σr yr =
    no-fit sl (proj₁ (outer-echo (kq (sq sl)) (binder Γ BR k (_ , pr)) (off-trig k (proj₁ pr) py) (under-fits (kq (sq sl)) k pr not-at (quiet-own k pr (sq sl))) σr yr))
    where
      not-at : ∀ {Z} (j : Z ∈ Γ) → Nl.¬ (ya ⊑ Bound.at (EnvHeld.bound eh j))
      not-at j ya′ = ≺-irrefl {p} (≺-trans {p} {Bound.at (EnvHeld.bound eh j)} {p} (≺-≼-≺ {p} {ya} {Bound.at (EnvHeld.bound eh j)} py (⊑-≼ ya′)) (OffAt.fresh-at eh fr j))

  -- NO OUTER VALUE LIES UNDER A BEGIN OF A BINDER'S SOURCE PAST THE
  -- SUBSCRIPTION: the begin's reading lies at or above the value
  -- (`OffAt` readings), a binder's begin past the subscription.
  begin-over : ∀ {X} (k : X ∈ Γ) {yb nb r a n} → Src (EnvHeld.bound eh k) yb (out (instEmit (mark begin) nb)) → p ≺ yb
             → σ₁ r (out (instEmit (value a) n)) → yb ⊑ r → ⊥
  begin-over k {yb} sy py σr yr with each-at (proj₂ (proj₂ (proj₂ (proj₂ (tp σr sh-value))))) k sy yr
  ... | inj₁ rd =
    src-ann (EnvHeld.bound eh k) sy λ (_ , an) →
      begin-ann k an (≺-trans {p} {yb} {yb ⊕ [ sub (sbOf (EnvHeld.bound eh k)) ]} py (≺-ext yb [])) σr rd
  ... | inj₂ (_ , pr , sl , sr) = silent-ann k pr sl (≺-trans {p} {yb} {yb ⊕ [ ix 0 ]} py (≺-ext yb [])) σr sr

  -- AN OUTER VALUE OFF THE SUBSCRIPTION, BEFORE AN END, IS OWNED: a begin
  -- of its instant the outer keeps to it comes before the end, unless the
  -- value lies in a listed burst.  Off the bursts, the outer's count holds
  -- the value's route (`Held.covered`), from the last begin of its name
  -- (`kept-last`).
  outer-ahead : ∀ {h r a n} → σ₁ r (out (instEmit (value a) n)) → Nl.¬ p ⊑ r → r ≺ h
              → Nl.¬ Nl.¬ (Begins eh p T₀ r (out (instEmit (value a) n)) h ⊎ Σ Pos λ c′ → c′ ∈ cs × Sync c′ r)
  outer-ahead {h} {r} σr npr rh κ =
    Reached.reach (ev m trig env₀) (c ⊕ [ ix 1 ]) I₁ (proj₁ σr) tt λ (rs , run) →
      ¬¬-excluded-middle {A = Ex ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) r} λ where
        (Nl.yes (here (ins , _)))         → npr (⊑-trans {p} (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ c)) (inside-⊑ _ r ins))
        (Nl.yes (there (here (ins , _)))) → npr (inside-⊑ p r ins)
        (Nl.yes (there (there ex)))       → κ (inj₂ (find ex))
        (Nl.no nex) →
          let (_ , eq) = Held.covered H₁ run rs [] refl c-value nex
              (yb , mem , kt) = kept-last (λ x _ y _ → InvAt.func I₁ x y) run eq
              yr = run-order rs run mem (here refl)
          in κ (inj₁ (yb , proj₁ (run-row∈ run (∈-++⁺ˡ mem)) , yr , inj₁ (≺-trans {yb} {r} {h} yr rh) , kt))

  -- A begin past a branch's begin, kept from a row of its instant on, is
  -- past the branch's begin.
  began-ext : ∀ {h w q xw} → Began h w → M w (out xw) → w ≺ q → nameOf w ≡ nameOf q → KeptAt w q → Began h q
  began-ext {w = w} {q} (qb , br , mb , qw , bf , kw) mw wq nw kq =
    qb , br , subst (λ z → M qb (out (just (inj₁ (br , instEmit (mark begin) z))))) nw mb , ≺-trans {qb} {w} {q} qw wq , bf
    , keep-trans mw wq nw kw kq

  -- THE BINDER HOLDS THE INSTANT OF A LANE'S BEGIN BELOW ITS ROW FROM ITS
  -- BEGIN'S REPORT THROUGH THE LANE'S BEGIN (`late-hold`): its rows before
  -- the lane's begin lie at or before the row, which comes before its end.
  joined-hold : ∀ {X} (j : X ∈ Γ) {xj aj yj rj wb} → Ann (EnvHeld.bound eh j) xj (out aj)
              → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) (nameOf xj)))) → Through eh j yj xj → (jy : Jt j Tt ≺ yj)
              → M (yj ⊕ [ sub (Jt j Tt) ]) (Tr (pos j) (routes-past {X} (rj , just (instEmit (mark begin) (nameOf xj)))))
              → xj ⊑ wb → Holding (yj ⊕ [ sub (Jt j Tt) ]) (wb ⊕ [ sub LS.J ])
  joined-hold j {xj} {aj} {wb = wb} ax ab th jy mt xw = late-hold j {xj} {q} ab jy mt th at-x end-q nq
    where
      bj = EnvHeld.bound eh j
      q  = wb ⊕ [ sub LS.J ]

      xq : xj ⊑ q
      xq = ⊑-trans {xj} xw (⊑-snoc⁺ wb)

      nq : nameOf q ≡ nameOf xj
      nq = nameOf-rl xq

      at-x : ∀ {ya a′} → Ann bj ya (out a′) → ya ≺ q → ya ≼ xj
      at-x {ya} an yq xy = unflat (IAn j) ax an xy (between (proj₁ xq) xy (subst (ya ≺_) (proj₂ xq) yq))

      end-q : ∀ {yE} → Ann bj yE end → q ≺ yE
      end-q {yE} aE = subst (_≺ yE) (sym (proj₂ xq)) (flat-past (IAn j) ax aE xE (proj₁ xq))
        where
          no-out : end ≡ out aj → ⊥
          no-out ()

          xE : xj ≺ yE
          xE = [ (λ le → [ (λ lt′ → ⊥-elim (pinby-vis tt (InvAt.quiet (IAn j) aE ax lt′)))
                         , (λ eq → ⊥-elim (no-out (InvAt.func (IAn j) aE (subst (λ v → Ann bj v (out aj)) (sym eq) ax)))) ]′ (≼-split {yE} {xj} le))
               , (λ lt′ → lt′) ]′ (≼-or-≻ yE xj)

  -- A LANE OF A ROOM, SUBSCRIBED AT `s`, BEGUN BELOW A ROW OF A BINDER
  -- THAT BEGAN THE INSTANT PAST THE FLATMAP'S SUBSCRIPTION, at or before
  -- `s`, FOLLOWS A BRANCH'S BEGIN BEFORE THE END `h`.
  Joins : ∀ Q a → Pos → Pos → Set₁
  Joins Q a s h = ∀ {wb nb xw} → RV.Lane op Q a wb (out (instEmit (mark begin) nb)) → σ₃ wb (out (instEmit (mark begin) nb))
                → rootOf wb ≡ rootOf p → M (wb ⊕ [ sub LS.J ]) (out xw)
                → ∀ {X} (j : X ∈ Γ) {xj aj yj rj} → Ann (EnvHeld.bound eh j) xj (out aj)
                → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) (nameOf xj)))) → yj ≼ s → Through eh j yj xj
                → p ≺ yj → xj ⊑ wb → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])

  -- A LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT PAST
  -- THE FLATMAP'S SUBSCRIPTION, AHEAD OF AN OWNED VALUE SEATING THE LANE,
  -- FOLLOWS THE VALUE'S BEGIN: the scan keeps it to the value, past the
  -- binder's begin, whose instant the binder's tracker holds from there
  -- through the lane's begin (`late-hold`).
  value-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → Begins eh p T₀ r (out (instEmit (value a) n)) h
             → ∀ (xo : RO (ro-at r) (out a)) {wb nb xw} → RV.Lane op (ro-at r) a wb (out (instEmit (mark begin) nb)) → rootOf wb ≡ rootOf p
             → M (wb ⊕ [ sub LS.J ]) (out xw)
             → ∀ {X} (j : X ∈ Γ) {xj aj yj rj} → Ann (EnvHeld.bound eh j) xj (out aj)
             → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) (nameOf xj)))) → yj ≺ r → Through eh j yj xj
             → p ≺ yj → xj ⊑ wb
             → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])
  value-held Js {h} E {r} σr (yo , to , yor , yoh , kp) xo {wb} lb rwb mw j {xj} {aj} {yj} ax ab yr th py xw κ =
    outer-shown σyo (mq′ mw) (≺→≼ {yo ⊕ [ sub OS.J ]} {q} (≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq)) λ (_ , _ , mo , _ , _ , pn) →
    outer-shown σr (mq′ mw) (≺→≼ {u} {q} uq) λ (_ , _ , mo′ , _ , _ , pn′) →
    begin-shown j ab jy (shown-at (toM mo′) (pn′ refl)) tu λ mt →
    let mb  = shown-at (toM mo) (pn refl)
        mu  = shown-at (toM mo′) (pn′ refl)
        mbq = subst (λ z → M (yo ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) mb
    in κ ( yo ⊕ [ sub OS.J ] , outerB , mbq , ≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq
         , before-past eh {p} {h} {yo} [ sub OS.J ] (λ lt′ → past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {h} lt′) (off-σ₁ σyo (End.K E) (End.ends E))) yoh
         , held-keep mbq (outer-kept σr kp mb mu) mu nu mt tu uq (joined-hold j ax ab th jy mt xw) )
    where
      q  = wb ⊕ [ sub LS.J ]
      u  = r ⊕ [ sub OS.J ]
      t  = yj ⊕ [ sub (Jt j Tt) ]

      σyo : σ₁ yo (out (instEmit (mark begin) (nameOf r)))
      σyo = to , λ {c′} ce → ≼-trans {yo} {r} {c′} (≺→≼ {yo} {r} yor) (proj₂ σr ce)

      bz : (yo ⊕ [ sub OS.J ]) ≺ u
      bz = ≺-trans {yo ⊕ [ sub OS.J ]} {r} {u} (past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {r} yor) (unflat I₁ (proj₁ σyo) (proj₁ σr) yor)) (≺-ext r [])

      nyr : Nl.¬ yj ⊑ r
      nyr = begin-ann j ab py σr

      jy : Jt j Tt ≺ yj
      jy = jt-before j λ zs → past-sub {p} {p ⊕ zs} {yj} (zs , refl) (≺→≼ {p} {yj} py) (OffAt.fresh-row eh fr j ab)

      tu : t ≺ u
      tu = ≺-trans {t} {r} {u} (past-sub (⊑-snoc⁺ yj) (≺→≼ {yj} {r} yr) nyr) (≺-ext r [])

      uw : u ≺ wb
      uw = ≺-trans {u} {ro-at r} {wb} (J≺ro r) (≺-trans {ro-at r} {sub-at xo lb} {wb} (ro-sub xo lb) (sub-past xo lb))

      uq : u ≺ q
      uq = ≺-trans {u} {wb} {q} uw (≺-ext wb [])

      rr : rootOf r ≡ rootOf p
      rr = root-mid {p} {r} {wb} (p≺σ₁ σr) (≺-trans {r} {u} {wb} (≺-ext r []) uw) rwb

      rq : rootOf r ≡ rootOf q
      rq = trans rr (sym (trans (rootOf-ext wb [ sub LS.J ]) rwb))

      nu : nameOf u ≡ nameOf q
      nu = cong nm (trans (rootOf-ext r [ sub OS.J ]) rq)

  -- NO OUTER VALUE PAST A BINDER'S BEGIN PAST THE SUBSCRIPTION LIES IN A
  -- LISTED BURST: the listed subscription, before the flatMap's, would
  -- lie over the begin.
  value-unlisted : ∀ {r a n} → σ₁ r (out (instEmit (value a) n))
                 → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj))) → yj ≺ r → p ≺ yj
                 → ∀ {c′} → c′ ∈ cs → c′ ⊑ r → ⊥
  value-unlisted {r} σr j {yj} ab yr py {c′} ci cr = EnvHeld.unlisted eh ci j ab cy
    where
      cp : c′ ⊑ p
      cp = between (proj₁ cr) (proj₁ (proj₂ fr) ci) (subst (p ≺_) (proj₂ cr) (p≺σ₁ σr))

      cy : c′ ⊑ yj
      cy = between (proj₁ cr) (≼-≺-≺ {c′} {p} {yj} (⊑-≼ cp) py) (subst (yj ≺_) (proj₂ cr) yr)

  -- A LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT PAST
  -- THE FLATMAP'S SUBSCRIPTION, AHEAD OF THE VALUE SEATING THE LANE,
  -- FOLLOWS A BRANCH'S BEGIN BEFORE THE END: the value, before the end,
  -- comes past an outer begin the flatMap keeps to it (`outer-ahead`),
  -- which the lane's begin follows (`value-held`).  No such value lies in
  -- a listed burst (`value-unlisted`).
  value-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → ∀ {y e} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y e) → sub-at xo l ≺ h
               → ∀ {wb nb xw} → RV.Lane op (ro-at r) a wb (out (instEmit (mark begin) nb)) → rootOf wb ≡ rootOf p → M (wb ⊕ [ sub LS.J ]) (out xw)
               → ∀ {X} (j : X ∈ Γ) {xj aj yj rj} → Ann (EnvHeld.bound eh j) xj (out aj)
               → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) (nameOf xj)))) → yj ≺ r → Through eh j yj xj
               → p ≺ yj → xj ⊑ wb
               → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])
  value-joined Js {h} E {r} σr xo l sh {wb} lb rwb mw j {xj} {aj} {yj} ax ab yr th py xw κ =
    outer-ahead σr npr rh λ where
      (inj₂ (c′ , ci , sy′)) → value-unlisted σr j ab yr py ci (inside-⊑ c′ _ (proj₁ sy′))
      (inj₁ bg) → value-held Js E σr bg xo lb rwb mw j ax ab yr th py xw κ
    where
      rh : r ≺ h
      rh = ≺-trans {r} {ro-at r} {h} (≺-trans {r} {r ⊕ [ sub OS.J ]} {ro-at r} (≺-ext r []) (J≺ro r)) (≺-trans {ro-at r} {sub-at xo l} {h} (ro-sub xo l) sh)

      npr : Nl.¬ p ⊑ r
      npr pr = OffAt.fresh-row eh fr j ab (between (proj₁ pr) py (subst (yj ≺_) (proj₂ pr) yr))

  -- A BINDER'S BEGIN AT OR BEFORE A QUEUED LANE'S SUBSCRIPTION LIES
  -- BEFORE ITS BASE'S `laneDone`: not past the base's row, which leads the
  -- subscription, nor under it.
  begin-before-done : ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                    → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj)))
                    → yj ≼ sub-at xo l → yj ≺ (Queue.w₀ xo l ns ⊕ [ ix 0 ])
  begin-before-done xo l ns j {yj} ab yjs =
    [ (λ wy → ⊥-elim (≺-irrefl {yj} (≼-≺-≺ {yj} {sub-at xo l} {yj} yjs
        (past-sub w₀s wy (off-up B.x₀ B.ld₀ (binder Γ BR j (_ , ann-proper (EnvHeld.bound eh j) ab tt)))))))
    , (λ yw → ≺-trans {yj} {B.w₀} {B.w₀ ⊕ [ ix 0 ]} yw (≺-ext B.w₀ [])) ]′ (≼-or-≻ B.w₀ yj)
    where
      module B = Queue xo l ns

      w₀s : B.w₀ ⊑ sub-at xo l
      w₀s = ⊑-trans {B.w₀} (⊑-snoc⁺ B.w₀) (subst (_⊑ sub-at xo l) B.ce (CH.chain-⊑ (CH.Base.chain B.B₀)))

  -- No listed subscription lies over a position past a binder's begin
  -- past the flatMap's subscription: it would lie over the begin.
  past-under : ∀ {X} (j : X ∈ Γ) {yj rj nj d} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj)))
             → p ≺ yj → yj ≺ d → ∀ {c} → c ∈ cs → c ⊑ d → ⊥
  past-under j {yj} ab py yd {c} ci cd =
    EnvHeld.unlisted eh ci j ab (between (proj₁ cd) (≺-trans {c} {p} {yj} (proj₁ (proj₂ fr) ci) py) (subst (yj ≺_) (proj₂ cd) yd))

  past-unlisted : ∀ {X} (j : X ∈ Γ) {yj rj nj d} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj)))
                → p ≺ yj → yj ≺ d → Nl.¬ Ex cs d
  past-unlisted j {d = d} ab py yd ex =
    let (c′ , ci , ins , _) = find ex in past-under j ab py yd ci (inside-⊑ c′ d ins)

  -- A QUEUED LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT
  -- PAST THE FLATMAP'S SUBSCRIPTION, at or before the lane's subscription,
  -- FOLLOWS A BRANCH'S BEGIN BEFORE THE END WHEN ITS BASE'S BEGIN DOES,
  -- the base owning a begin to its `laneDone`: the binder began before
  -- that `laneDone` (`begin-before-done`), lying under no `laneDone`
  -- (`begin-done`), and its tracker holds the instant from there through
  -- the lane's begin (`joined-hold`).
  chain-via : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
            → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
            → Nl.¬ Nl.¬ LaneOwn (Queue.x₀ xo l ns) (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h (Queue.w₀ xo l ns ⊕ [ ix 0 ])
                  (out (instEmit (mark (laneDone (Queue.kd₀ xo l ns))) (Queue.n₀ xo l ns)))
            → (∀ {w} → RV.Lane op (Queue.q₀ xo l ns) (Queue.a₀ xo l ns) w (out (instEmit (mark begin) (nameOf (Queue.w₀ xo l ns ⊕ [ ix 0 ]))))
               → σ₃ w (out (instEmit (mark begin) (nameOf (Queue.w₀ xo l ns ⊕ [ ix 0 ])))) → rootOf w ≡ rootOf p
               → M (w ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf (Queue.w₀ xo l ns ⊕ [ ix 0 ]))))))
               → w ≺ (Queue.w₀ xo l ns ⊕ [ ix 0 ]) → Before eh (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h w
               → Nl.¬ Nl.¬ (Before eh p h (w ⊕ [ sub LS.J ]) ⊎ Began h (w ⊕ [ sub LS.J ])))
            → Joins Q a (sub-at xo l) h
  chain-via Js {h} E xo l ns own via {wb} lb σwb rwb mw j {xj} {aj} {yj} ax ab yjs th py xw κ =
    own λ (w , lw , wd , bf₀ , kp) →
    let wwb = ≺-trans {w} {d} {wb} wd dwb
        σw  = σ₃-before B.x₀ B.runs₀ lw B.uncut₀ wwb σwb (λ ())
    in lane-shown σw (mq′ mw) (mono-l σw σwb (≺→≼ {w} {wb} wwb)) λ (_ , _ , mo , _ , _ , pn) →
       lane-shown σd (mq′ mw) (mono-l σd σwb (≺→≼ {d} {wb} dwb)) λ (_ , _ , mo′ , _ , _ , pn′) →
    let md = shown-at (toM mo′) (pn′ refl)
    in begin-shown j ab jy md td λ mt →
    let mb  = shown-at (toM mo) (pn refl)
        mbq = subst (λ z → M (w ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) nd mb
        wq  = ≺-trans {w ⊕ [ sub LS.J ]} {dJ} {q} (LS.mono σw σd wd) dq
        kq  = held-keep mbq (lane-kept B.x₀ B.ld₀ lw kp mb md) md nu mt td dq (joined-hold j ax ab th jy mt xw)
        rw : rootOf w ≡ rootOf p
        rw = root-mid {p} {w} {d}
               (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {w} (⊑-≼ p⊑) (≺-trans {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ lw} {w} (sub-late B.x₀ lw) (sub-past B.x₀ lw))) wd rd
        nw : nameOf (w ⊕ [ sub LS.J ]) ≡ nameOf q
        nw = cong nm (trans (rootOf-ext w [ sub LS.J ]) (trans rw (sym rq)))
    in via lw σw rw mb wd bf₀ λ where
         (inj₁ bf) → κ (w ⊕ [ sub LS.J ] , laneB , mbq , wq , bf , kq)
         (inj₂ bg) → κ (began-ext bg mb wq nw kq)
    where
      so : sub-at xo l ≡ sub-at xo lb
      so = CH.sub-one op xo l lb

      module B = Queue xo l ns

      d q dJ t : Pos
      d  = B.w₀ ⊕ [ ix 0 ]
      q  = wb ⊕ [ sub LS.J ]
      dJ = d ⊕ [ sub LS.J ]
      t  = yj ⊕ [ sub (Jt j Tt) ]

      dwb : d ≺ wb
      dwb = ≺-trans {d} {sub-at xo l} {wb} B.before₀ (subst (_≺ wb) (sym so) (sub-past xo lb))

      σd = σ₃-before B.x₀ B.runs₀ B.ld₀ B.uncut₀ dwb σwb (λ ())

      dq : dJ ≺ q
      dq = LS.mono σd σwb dwb

      ps : p ≺ sub-at B.x₀ B.ld₀
      ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ B.ld₀} (⊑-≼ p⊑) (sub-late B.x₀ B.ld₀)

      rd : rootOf d ≡ rootOf p
      rd = root-mid {p} {d} {wb} (≺-trans {p} {sub-at B.x₀ B.ld₀} {d} ps (sub-past B.x₀ B.ld₀)) dwb rwb

      rq : rootOf q ≡ rootOf p
      rq = trans (rootOf-ext wb [ sub LS.J ]) rwb

      nd : nameOf d ≡ nameOf q
      nd = cong nm (trans rd (sym rq))

      nu : nameOf dJ ≡ nameOf q
      nu = trans (nameOf-rl (⊑-snoc⁺ d)) nd

      yjd : yj ≺ d
      yjd = begin-before-done xo l ns j ab yjs

      td : t ≺ dJ
      td = ≺-trans {t} {d} {dJ} (past-sub (⊑-snoc⁺ yj) (≺→≼ {yj} {d} yjd) (begin-done j ab py B.x₀ B.ld₀)) (≺-ext d [])

      jy : Jt j Tt ≺ yj
      jy = jt-before j λ zs → past-sub {p} {p ⊕ zs} {yj} (zs , refl) (≺→≼ {p} {yj} py) (OffAt.fresh-row eh fr j ab)

  -- A QUEUED LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT
  -- PAST THE FLATMAP'S SUBSCRIPTION, at or before the lane's subscription,
  -- ITS BASE DONE BEFORE THE END, FOLLOWS A BRANCH'S BEGIN BEFORE THE END:
  -- the base ends in the instant past its own burst, so its `laneDone`
  -- follows a begin of the instant the base keeps to it
  -- (`lane-done-kept`), before the end.
  chain-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
               → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
               → (Queue.w₀ xo l ns ⊕ [ ix 0 ]) ≺ h → Joins Q a (sub-at xo l) h
  chain-joined Js {h} E xo l ns dh lb σwb rwb mw j ax ab yjs th py xw =
    chain-via Js E xo l ns
      (λ k → lane-done-kept B.x₀ B.ld₀ ns₀ (past-unlisted j ab py (begin-before-done xo l ns j ab yjs)) λ (w , lw , wd , kp) →
               k (w , lw , wd , inj₁ (≺-trans {w} {d} {h} wd dh) , kp))
      (λ {w} lw _ _ _ wd _ k → k (inj₁ (inj₁ (past-sub (⊑-snoc⁺ w) (≺→≼ {w} {h} (≺-trans {w} {d} {h} wd dh)) (off-lane B.x₀ lw Js E)))))
      lb σwb rwb mw j ax ab yjs th py xw
    where
      module B = Queue xo l ns

      d : Pos
      d = B.w₀ ⊕ [ ix 0 ]

      -- The base's `laneDone` lies past its burst, as its end does.
      ns₀ : Nl.¬ Sync (sub-at B.x₀ B.ld₀) d
      ns₀ (ins , rt) = CH.Base.out₀ B.B₀ (subst (λ z → Sync z B.c₀) (sym (CH.sub-one op B.x₀ B.l₀ B.ld₀)) (in-c (⊑-snoc B.w₀ (inside-⊑ _ d ins)) , cr))
        where
          in-c : sub-at B.x₀ B.ld₀ ⊑ B.w₀ ⊎ sub-at B.x₀ B.ld₀ ≡ d → T (inside (sub-at B.x₀ B.ld₀) B.c₀)
          in-c (inj₁ sw) = ⊑-inside {sub-at B.x₀ B.ld₀} {B.c₀} (subst (sub-at B.x₀ B.ld₀ ⊑_) (sym B.ce) (⊑-trans {sub-at B.x₀ B.ld₀} sw (⊑-snoc⁺ B.w₀)))
          in-c (inj₂ eq) = ⊥-elim (≺-irrefl {d} (subst (_≺ d) eq (sub-past B.x₀ B.ld₀)))

          cr : rootOf B.c₀ ≡ rootOf (sub-at B.x₀ B.ld₀)
          cr = trans (cong rootOf B.ce) (trans (rootOf-ext B.w₀ [ last ]) (trans (sym (rootOf-ext B.w₀ [ ix 0 ])) rt))

  -- A QUEUED LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT
  -- PAST THE FLATMAP'S SUBSCRIPTION, at or before the lane's subscription,
  -- FOLLOWS A BRANCH'S BEGIN BEFORE THE END WHEN ITS BASE OWNS ONE at its
  -- `laneDone`: that begin is the branch's, or it lies below a binder row
  -- that began later, which the base's lane joins.
  chain-owned : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
              → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
              → Joins (Queue.q₀ xo l ns) (Queue.a₀ xo l ns) (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h
              → Nl.¬ Nl.¬ LaneOwn (Queue.x₀ xo l ns) (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h (Queue.w₀ xo l ns ⊕ [ ix 0 ])
                    (out (instEmit (mark (laneDone (Queue.kd₀ xo l ns))) (Queue.n₀ xo l ns)))
              → Joins Q a (sub-at xo l) h
  chain-owned Js {h} E xo l ns joins own =
    chain-via Js E xo l ns own λ {w} lw σw rw mb _ bf₀ k →
      relay {sub-at B.x₀ B.ld₀} {w} {h} bf₀ (λ lt → past-sub (⊑-snoc⁺ w) (≺→≼ {w} {h} lt) (off-lane B.x₀ lw Js E)) (λ bf → k (inj₁ bf))
        (λ j ax ab np _ th py xw → joins lw σw rw mb j ax ab np th py xw λ bg → k (inj₂ bg))
    where
      module B = Queue xo l ns

  -- A LANE'S BEGIN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT PAST THE
  -- FLATMAP'S SUBSCRIPTION, AT OR BEFORE THE LANE'S, FOLLOWS A BRANCH'S
  -- BEGIN BEFORE THE END: the binder began ahead of the value
  -- (`value-joined`), as a seated lane's value lies over its subscription
  -- and no binder row lies under a value; or past it, the lane queued
  -- (`chain-joined`).
  joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
         → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → sub-at xo l ≺ h → Joins Q a (sub-at xo l) h
  joined Js E xo l sh lb σwb rwb mw j {yj = yj} ax ab yjs th py xw with ro-row xo
  ... | r , n , σr , refl = order (≼-or-≻ yj r)
    where
      yh : Hots env yj
      yh = ann-hot eh j ab

      seated : r ≺ yj → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ] → ⊥
      seated ry se = off-σ₁ʰ σr yh (under-c₀ r (sub-at xo l) yj rs ry yjs)
        where
          rs : r ⊑ sub-at xo l
          rs = subst (r ⊑_) (sym se) (seat-⊑ r)

      order : yj ≼ r ⊎ r ≺ yj → Nl.¬ Nl.¬ Began _ _
      order (inj₁ le) = [ (λ yr → value-joined Js E σr xo l sh lb rwb mw j ax ab yr th py xw)
                        , (λ eq _ → off-σ₁ʰ σr yh (subst (r ⊑_) (sym eq) (⊑-refl r))) ]′ (≼-split {yj} {r} le)
      order (inj₂ ry) = chain-joined Js E xo l (seated ry) (≺-trans {Queue.w₀ xo l (seated ry) ⊕ [ ix 0 ]} {sub-at xo l} {_} (Queue.before₀ xo l (seated ry)) sh)
                          lb σwb rwb mw j ax ab yjs th py xw

  -- A LANE QUEUED AT ANOTHER LANE'S END, SUBSCRIBED UNDER A JOIN OF A
  -- BINDER ROW, ITS CHAIN'S BASE OWNING A BEGIN BEFORE THE END at its
  -- `laneDone`, FOLLOWS THAT BEGIN: the source shows it, and the queue
  -- keeps it.
  queue-owned : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
              → ∀ {u} → BH u → Hots env u → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ u
              → (Real (u ⊕ [ sub e₁ ]) → ∀ {y} → (u ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y)
              → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
              → σ₃ y (out x) → (u ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (u ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
              → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
              → Joins (Queue.q₀ xo l ns) (Queue.a₀ xo l ns) (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h
              → Nl.¬ Nl.¬ LaneOwn (Queue.x₀ xo l ns) (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h (Queue.w₀ xo l ns ⊕ [ ix 0 ])
                    (out (instEmit (mark (laneDone (Queue.kd₀ xo l ns))) (Queue.n₀ xo l ns)))
              → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-owned Js {h} E bu uh {e₁} w lt free {y = y} xo l ns σy hq hz ry mq nx joins own κ =
    own λ (wb , lb , wby , wbh , kp) →
    let wy′ : wb ≺ y
        wy′ = ≺-trans {wb} {B.w₀ ⊕ [ ix 0 ]} {y} wby wy
        σwb = σ₃-before B.x₀ B.runs₀ lb B.uncut₀ wy′ σy (λ ())
        σd = σ₃-before B.x₀ B.runs₀ B.ld₀ B.uncut₀ wy σy (λ ())
    in lane-shown σwb (mq′ mq) (mono-l σwb σy (≺→≼ {wb} {y} wy′)) λ (_ , _ , mo , _ , _ , pn) →
       lane-shown σd (mq′ mq) (mono-l σd σy (≺→≼ {B.w₀ ⊕ [ ix 0 ]} {y} wy)) λ (_ , _ , mo′ , _ , _ , pn′) →
    let mw = shown-at (toM mo) (pn refl)
        ww = LS.mono σwb σy wy′
        kq = B.queue-kept lb kp mw (shown-at (toM mo′) (pn′ refl)) sy (free rZ hz nx) mq
        rwb : rootOf wb ≡ rootOf p
        rwb = root-mid {p} {wb} {B.w₀ ⊕ [ ix 0 ]}
                (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {wb} (⊑-≼ p⊑) (≺-trans {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ lb} {wb} (sub-late B.x₀ lb) (sub-past B.x₀ lb))) wby rw
        nw = cong nm (trans (rootOf-ext wb [ sub LS.J ]) (trans rwb (sym ryJ)))
        fin : Before eh p h (wb ⊕ [ sub LS.J ]) → ⊥
        fin bf =
          κ ( wb ⊕ [ sub LS.J ] , laneB
            , subst (λ z → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (cong nm (trans rw (sym ryJ))) mw
            , ww , bf , kq )
    in relay {sub-at B.x₀ B.ld₀} {wb} {h} wbh (λ lt′ → past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {h} lt′) (off-lane B.x₀ lb Js E)) fin
         (λ j ax ab np _ th py xw → joins lb σwb rwb mw j ax ab np th py xw λ bg → κ (began-ext bg mw ww nw kq))
    where
      open QueueAt bu xo l ns hq ry

      ryJ : rootOf (y ⊕ [ sub LS.J ]) ≡ rootOf p
      ryJ = trans (rootOf-ext y [ sub LS.J ]) ry

      ys : rootOf y ≡ rootOf (sub-at xo l)
      ys = trans ry (sym (root-mid {p} {sub-at xo l} {y} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l)) (sub-past xo l) ry))

      sy : Sync (sub-at xo l) y
      sy = from-case (λ px _ → ⊑-inside {sub-at xo l} {y} px , ys)
                     (λ w″ iy → ⊥-elim (timer-later w″ (trans (sym ys) (cong (_∙ []) iy))))
                     (λ {hh} {e′} bh w″ lt′ hy _ → ⊥-elim (no-hot uh w lt hq hz (InvAt.real I-M mq) bh w″ lt′ (⊑-trans {hh ⊕ [ sub e′ ]} hy (⊑-snoc⁺ y))))
                     (from (lane-reads xo l))

      rZ : Real Z
      rZ = real-init Z (proj₁ hz) (subst Real (proj₂ hz) (InvAt.real I-M mq))

  -- A LANE QUEUED AT ANOTHER LANE'S END, ITS CHAIN'S BASE SUBSCRIBED OFF A
  -- JOIN OF A BINDER'S END in its world, its row leaving under the join:
  -- the base owns its begin before the end (`lane-own-done`).
  queue-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
            → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
            → σ₃ y (out x) → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ]) → rootOf y ≡ rootOf p
            → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
            → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-end Js {h} E {e₁} w lt {y = y} xo l ns σy hq hz ry mq _ nx w′ =
    queue-owned Js E bu (end-hot eh E) w lt (own-cs-free Js E w lt) xo l ns σy hq hz ry mq nx
      (joined Js E B.x₀ B.ld₀ (sub-before w′ lt hz (InvAt.real I-M mq)))
      (lane-own-done B.x₀ B.ld₀ Js E w′ lt hz₀ rs B.ld₀ (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e)))
    where
      bu : BH h
      bu = end-bh eh E
      open QueueAt bu xo l ns hq ry

  -- A lane row lies in its subscription's instant.
  lane-root : ∀ {Q a y₀ x} (xo : RO Q (out a)) (l : RV.Lane op Q a y₀ (out x)) → σ₃ y₀ (out x) → rootOf y₀ ≡ rootOf p
            → rootOf y₀ ≡ rootOf (sub-at xo l)
  lane-root {y₀ = y₀} xo l σy₀ ry₀ =
    trans ry₀ (sym (root-mid {p} {sub-at xo l} {y₀} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))
                     (world-after (lane-reads xo l) (Lawful.real L₃ σy₀)) ry₀))

  -- A LANE ROW OF A LANE OWNING A BEGIN BEFORE THE END FOLLOWS THAT
  -- BEGIN, which the source shows and the lane keeps; a begin below a row
  -- of a binder that began the instant past the flatMap's subscription,
  -- at or before the lane's, is the caller's (`joined` before the end).
  lane-owned : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
             → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
             → rootOf y₀ ≡ rootOf p → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y₀ (out x) → Joins Q a (sub-at xo l) h
             → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-owned Js {h} E {y₀ = y₀} {x} xo rn l nc ry₀ σy₀ mq own joins κ =
    own λ (yb , lb , yby₀ , ybh , kp) →
    let σyb = σ₃-before xo rn lb nc yby₀ σy₀ (λ ())
    in lane-shown σyb (mq′ mq) (mono-l σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    let mw = shown-at (toM mo) (pn refl)
        yq = LS.mono σyb σy₀ yby₀
        kq = lane-kept xo l lb kp mw mq
        rwb : rootOf yb ≡ rootOf p
        rwb = root-mid {p} {yb} {y₀}
                (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {yb} (⊑-≼ p⊑) (≺-trans {p₀₀ ⊕ [ ix 1 ]} {sub-at xo lb} {yb} (sub-late xo lb) (sub-past xo lb))) yby₀ ry₀
        nw = cong nm (trans (rootOf-ext yb [ sub LS.J ]) (trans rwb (sym (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀))))
        fin : Before eh p h (yb ⊕ [ sub LS.J ]) → ⊥
        fin bf =
          κ ( yb ⊕ [ sub LS.J ] , laneB
            , subst (λ z → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) mw
            , yq , bf , kq )
    in relay {sub-at xo l} {yb} {h} ybh (λ lt → past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} lt) (off-lane xo lb Js E)) fin
         (λ j ax ab np _ th py xw → joins lb σyb rwb mw j ax ab np th py xw λ bg → κ (began-ext bg mw yq nw kq))

  -- A LANE ROW LEAVING UNDER A JOIN OF A BINDER'S END, ITS LANE
  -- SUBSCRIBED OFF THE JOIN in its world: the lane owns its begin before
  -- the end (`lane-own-shuts`, `lane-own-done`).
  lane-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → e₁ ≺ h
           → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
           → (h ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
           → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
           → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-end Js {h} E {e₁} lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx =
    lane-owned Js E xo rn l nc ry₀ σy₀ mq (own sx) (joined Js E xo l (sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)))
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : LRow x → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y₀ (out x)
      own (l-shuts sx′) = lane-own-shuts xo l Js E w′ lt hz₀ ry-sub sx′ l nx₀
      own l-end         = lane-own-done xo l Js E w′ lt hz₀ ry-sub l nx₀

  -- A binder's end is a foot of the joins its readers make.
  foot : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h → Foot Js h
  foot Js {h} E {e₁} w lt = record
    { u = h ; e₁ = e₁ ; u-hot = end-hot eh E ; hu = ⊑-refl h ; w = w ; lt = lt
    ; to = TO Js E w lt ; free = own-cs-free Js E w lt
    ; bh = end-bh eh E
    ; lane-out = lane-end Js E lt ; queue-out = queue-end Js E w lt }
