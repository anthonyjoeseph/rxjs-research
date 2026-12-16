{-# OPTIONS --guardedness #-}

-- A FLATMAP'S SCAN'S SOURCE ROWS OWE, AT A FOOT OF A BINDER'S READERS'
-- JOINS (`OwnComb.Foot`), A BRANCH'S BEGIN BEFORE THE END, KEPT TO THEM:
-- each row leaving a branch follows its branch's begin, and the scan
-- keeps the count open between them.
module simultaneous.FlatOwnEnd where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-∃++; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Data.Nat.Properties using (0≢1+n)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Function using (_|>′_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong; cong₂)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer; nest⁼) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.Routed using (Held; Early; Placed; Ex; ExI; exI-ext; exI-root; nameOf; cnt)
open import simultaneous.AnnHolds using (unflat)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.TakeKit using (ix<last)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Horizon using (past-sub; sub-between)
open import denotation.Laws.HotBelow using (off-hot; w-down)
open import denotation.Laws.JoinInv using (module Kids)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.HeldLive using (module LiveEnd)
open import simultaneous.FlatSim using (tot)
open import simultaneous.LaneHelp using (bproj-++)
open import simultaneous.FlatLanes using (BProj)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; laneDone; laneStart)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.Routed using (opos)
open import simultaneous.Counts using (s-done)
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
open import simultaneous.ReaderMoves using (sub≢last; sub-up)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldBase using (EnvHeld; Fresh; KeptTo; BEx; Leaves; lv-out; lv-end; module Binds)
open import simultaneous.HeldFirst using (End; FirstBegun; IH; Own; Begins; before-past; root-inst)
open import simultaneous.OwnKit using (closing-opens; shuts-lv; shuts-of; vis-lv)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; react; combined; opening)

open import simultaneous.FlatOwn using (module OwnComb)

module OwnEnd  (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
    using (met-before; met-after; module OuterRow; late; g₃; I-M; I₁; I₃; ok₀′; mq′; toM; m-rows; under; done; b-lane; b-close; outer-shown; lane-shown; module OS; module LS; module CD; close-sent; close-marks; σ₁-after; end-free; named; done-before-end; outer-held-at; outer-before-done; σ₁-run; outer-sent)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at; ro-row; ro-at; done-ends; LaneMark; DoneMark; act; OpenMark; lane-mark; I-RO; done-one) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end; odx; y-mark; Last; done-x; Unstopped)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Idle; OuterRan; module OuterRan; outer-ran; end-idle-by; od-one; ⊑-name; ⊑-inst; last-done; last-held; last-state)
  open LiveEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (last-of; Turn; t-done)
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-floor-at)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-of; room-tot-at; room-opened; ro-inj)
  open Lanes {B} op LOwn (LaneMark laneStart) DoneMark act LaneEmit using (oc-total)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts; lane-own-done; LaneOwn; sub-past; module CH)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LH; bh-lh; lane-ok; lane-reads; kept-past; begun-at; outer-cut; LRow; l-shuts; l-end)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St; Kept; kept-run; own-spent; yO)

  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

  -- A SOURCE ROW THE SCAN LEAVES ON, UNDER A JOIN OF A BINDER'S END,
  -- FOLLOWS A BRANCH'S BEGIN OF ITS NAME before the end: its branch took
  -- one.
  m-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
          → ∀ {q b x′} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p
          → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q
  m-begun Js E F {b = outerB} hz rq mq o-value nx = ⊥-elim (open-value (tg-inj (proj₁ (proj₂ (OS.split (mq′ mq))))))
  m-begun Js {h} E F {b = outerB} hz rq mq o-done nx =
    OS.split (mq′ mq) |>′ λ (_ , ex , y₀ , eq , σy₀ , _) →
      subst (λ w → Nl.¬ Nl.¬ Began h w) (sym eq)
        (outer-begun Js E F (subst (Foot.Z F ⊑_) eq hz) (subst (λ w → rootOf w ≡ rootOf p) eq rq) σy₀
          (subst (λ w → M w (out (just (inj₁ (outerB , _))))) eq mq)
          (subst (λ w → Leaves {A} (out w)) (sym (open-mark {A} {B} (tg-inj ex) (λ ()))) (lv-out s-done))
          (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym eq) e)))
  m-begun Js {h} E F {b = laneB} hz rq mq ox nx =
    LS.split (mq′ mq) |>′ λ (_ , ex , y₀ , eq , σy₀ , _) →
      subst (λ w → Nl.¬ Nl.¬ Began h w) (sym eq)
        (lane-begun Js E F (subst (Foot.Z F ⊑_) eq hz) (subst (λ w → rootOf w ≡ rootOf p) eq rq)
          (subst (λ w → σ₃ y₀ (out w)) (tg-inj ex) σy₀) (subst (λ w → M w (out (just (inj₁ (laneB , _))))) eq mq)
          (l-shuts (shuts-of ox)) (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym eq) e)))
  m-begun Js E F {b = closeB} hz rq mq ox nx = let (_ , _ , σc , _) = close-sent mq in ⊥-elim (closing-opens (close-marks σc) ox)

  -- NO LANE ROW LIES UNDER THE OUTER'S END: a lane's world joins only
  -- binders' rows (`lane-reads`), and it subscribes at its value's `ix 1`,
  -- the value's own row apart from the end, or one step below the end of
  -- a lane earlier in the queue (`CH.prev`), a lane row itself.
  -- A seated lane's subscription is its value's `ix 1`, apart from the end.
  seat-on : ∀ {y} → σ₁ y end → ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Nl.¬ y ⊑ sub-at xo l
  seat-on {y} ry {a = a} xo l eq ys = so-at (ro-row xo) eq ys
    where
      so-rv : ∀ r → r ⊑ (ro-at r ⊕ [ ix 1 ])
      so-rv r = (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) L.++ [ ix 1 ] , ⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) [ ix 1 ]
      so-end≢val : ∀ {v} → end ≡ out v → ⊥
      so-end≢val ()
      so-own : ∀ {r e′} → σ₁ r e′ → y ⊑ r ⊎ r ⊑ y → r ≡ y
      so-own σr (inj₁ yr) = OuterRow.σ₁-lead ry σr yr
      so-own σr (inj₂ ry′) = sym (OuterRow.σ₁-lead σr ry ry′)
      so-at : ∀ {Q} → (Σ Pos λ r → Σ _ λ n → σ₁ r (out (instEmit (value a) n)) × Q ≡ ro-at r) → sub-at xo l ≡ Q ⊕ [ ix 1 ] → y ⊑ sub-at xo l → ⊥
      so-at (r , _ , σr , refl) eq′ ys′ =
        so-end≢val (InvAt.func I₁ (proj₁ ry) (proj₁ (subst (λ w → σ₁ w _) (so-own σr (⊑-cmp y r (subst (y ⊑_) eq′ ys′) (so-rv r))) σr)))

  mutual
    lane-off-end : ∀ {y} → σ₁ y end → ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → Acc _<_ (CH.rank op l) → Nl.¬ y ⊑ k
    lane-off-end {y} ry xo l ac yk =
      off-hot (λ b yh → OuterRow.env-apart ry (inj₂ (bh-env b)) yh)
        (λ ww eq → proj₂ (lane-ok xo l) (inj₂ (inj₁ (_ , ry))) (w-map bh-lh ww) (⊑-inside (subst (_⊑ y) (sym eq) (⊑-refl y))))
        (seat-off ry xo l ac) (lane-reads xo l) yk

    seat-off : ∀ {y} → σ₁ y end → ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → Acc _<_ (CH.rank op l) → Nl.¬ y ⊑ sub-at xo l
    seat-off {y} ry {Q} xo l (acc rs) ys = off-seat (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
      where
        off-under : ∀ {c′} → y ⊑ (c′ ⊕ [ ix 1 ]) → ∀ {q′ a′} (x′ : RO q′ (out a′)) (l′ : RV.Lane op q′ a′ c′ end) → CH.rank op l′ < CH.rank op l → ⊥
        off-under {c′} yc x′ l′ lt = off-beside (⊑-snoc c′ yc)
          where
            off-beside : y ⊑ c′ ⊎ y ≡ c′ ⊕ [ ix 1 ] → ⊥
            off-beside (inj₁ yc′) = lane-off-end ry x′ l′ (rs lt) yc′
            off-beside (inj₂ e)   = proj₂ (lane-ok x′ l′) (inj₂ (inj₁ (_ , ry))) (w-map bh-lh (lane-reads x′ l′)) (⊑-inside ([ ix 1 ] , e))

        off-prev : (Σ Pos λ q′ → Σ _ λ a′ → Σ Pos λ c′ → Σ (RO q′ (out a′)) λ x′ → Σ (RV.Lane op q′ a′ c′ end) λ l′
                 → sub-at xo l ≡ c′ ⊕ [ ix 1 ] × CH.rank op l′ < CH.rank op l) → ⊥
        off-prev (_ , _ , c′ , x′ , l′ , eq , lt) = off-under (subst (y ⊑_) eq ys) x′ l′ lt

        off-seat : Nl.Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → ⊥
        off-seat (Nl.yes eq) = seat-on ry xo l eq ys
        off-seat (Nl.no ne)  = off-prev (CH.prev op xo l ne)

  -- No row the lanes show lies under the outer's end.
  shown-off-end : ∀ {y y₀ b} → σ₁ y end → σ₃ y₀ (out b) → Nl.¬ y ⊑ (y₀ ⊕ [ sub LS.J ])
  shown-off-end {y} {y₀} ry σy yk with σ₃-lane σy
  ... | _ , _ , xo , _ , l , _ with ⊑-snoc y₀ yk
  ...   | inj₁ yy = lane-off-end ry xo l (<-wellFounded _) yy
  ...   | inj₂ e  = proj₂ (lane-ok xo l) (inj₂ (inj₁ (_ , ry))) (w-map bh-lh (lane-reads xo l)) (⊑-inside ([ sub LS.J ] , e))

  -- PAST THE CLOSER'S `outerDone`, AHEAD OF THE SOURCE'S END UNDER THE
  -- OUTER'S END, THE SCAN COUNTS: a lane left running or queued at the
  -- mark ends with a `laneDone` between the mark and the end, so under the
  -- outer's end (`shown-off-end`); with none, the end finds the outer's
  -- begin still counted (`end-idle-by`).
  mark-past : ∀ {yb y} → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y)))))
            → σ₁ y end → KeptTo T₀ yb y end
            → ∀ {q} → y ⊑ q → Unstopped q
            → ∀ ra {z n} rb rest {rx₂} → Met M (((ra ++ (z , out (odx n)) ∷ rb) ++ rest) ++ (q , end) ∷ rx₂)
            → (Σ _ λ e → (yb ⊕ [ sub OS.J ] , e) ∈ (ra ++ (z , out (odx n)) ∷ rb))
            → tot (St (ra ++ (z , out (odx n)) ∷ rb)) ≡ 0 → ⊥
  mark-past {yb} {y} mb ry kp {q} yq nu ra {z} {n} rb rest {rx₂} mt (e , ybi) t0 = idle-or (Idle ra) refl
    where

      mt₂ : Met M ((ra ++ (z , out (odx n)) ∷ (rb ++ rest)) ++ (q , end) ∷ rx₂)
      mt₂ = subst (λ r → Met M (r ++ (q , end) ∷ rx₂)) (++-assoc ra ((z , out (odx n)) ∷ rb) rest) mt

      mz : M z (out (odx n))
      mz = proj₁ (run-row∈ mt₂ (∈-++⁺ˡ (∈-++⁺ʳ ra (here refl))))

      zq : z ≺ q
      zq = met-before (ra ++ (z , out (odx n)) ∷ (rb ++ rest)) mt₂ (∈-++⁺ʳ ra (here refl))

      yz : y ⊑ z
      yz = let (y′ , ry′ , y′z) = y-mark mz in subst (_⊑ z) (end-uniq I₁ (proj₁ ry′) (proj₁ ry)) y′z

      busy : Last (rb ++ rest) → ⊥
      busy L = shown-off-end ry σl (subst (y ⊑_) k≡ (sub-between yq (≺→≼ {y} {dl} (≼-≺-≺ {y} {z} {dl} (⊑-≼ yz) zd)) (≺→≼ {dl} {q} dq)))
        where
          open Last L
          mt₃ : Met M ((ra ++ (z , out (odx n)) ∷ pre) ++ (dl , out (done-x kd nl)) ∷ (post ++ (q , end) ∷ rx₂))
          mt₃ = subst (Met M)
                  (trans (++-assoc ra ((z , out (odx n)) ∷ (pre ++ (dl , out (done-x kd nl)) ∷ post)) ((q , end) ∷ rx₂))
                    (trans (cong (λ w → ra ++ (z , out (odx n)) ∷ w) (++-assoc pre ((dl , out (done-x kd nl)) ∷ post) ((q , end) ∷ rx₂)))
                      (sym (++-assoc ra ((z , out (odx n)) ∷ pre) ((dl , out (done-x kd nl)) ∷ (post ++ (q , end) ∷ rx₂))))))
                  (subst (λ w → Met M ((ra ++ (z , out (odx n)) ∷ w) ++ (q , end) ∷ rx₂)) split-l mt₂)
          zd : z ≺ dl
          zd = met-before (ra ++ (z , out (odx n)) ∷ pre) mt₃ (∈-++⁺ʳ ra (here refl))
          dq : dl ≺ q
          dq = met-after (ra ++ (z , out (odx n)) ∷ pre) mt₃ (∈-++⁺ʳ post (here refl))
          lm = lane-mark mt₃ (∈-++⁺ʳ (ra ++ (z , out (odx n)) ∷ pre) (here refl)) (inj₂ (kd , refl))
          σl : σ₃ (proj₁ lm) (out (instEmit (mark (laneDone kd)) nl))
          σl = proj₂ (proj₂ (proj₂ lm))
          k≡ : dl ≡ proj₁ lm ⊕ [ sub LS.J ]
          k≡ = proj₁ (proj₂ lm)

      izQ : instantOf z ≡ instantOf q
      izQ = trans (⊑-inst yz) (sym (⊑-inst yq))

      eb : e ≡ out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y))))
      eb = InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ˡ ybi)))) mb

      -- The begin lies ahead of the mark, every outer row the source
      -- meets lying before it.
      ybra : (yb ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y))))) ∈ ra
      ybra with ∈-++⁻ ra (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ _) eb ybi)
      ... | inj₁ i              = i
      ... | inj₂ (here ())
      ... | inj₂ (there i)      = ⊥-elim (≺-irrefl {z} (≺-trans {z} {yb ⊕ [ sub OS.J ]} {z}
                                     (met-after ra (run-prefix (ra ++ (z , out (odx n)) ∷ rb) (run-prefix ((ra ++ (z , out (odx n)) ∷ rb) ++ rest) mt)) i) (outer-before-done mb mz)))

      cv-at : ∀ {y′ rs} → y ≡ y′ → Met σ₁ (rs ++ (y′ , end) ∷ []) → BProj outerB (opening {A} {B}) OS.J ra rs
            → Σ ℕ λ k → cnt rs ≡ (nameOf y′ , suc k)
      cv-at {rs = rs} refl rn pr =
        begun-at {rs₀ = rs} {rs₁ = []} rn (outer-in pr ybra) refl
          (λ z′ b → kp rs [] (subst (λ r → Met T₀ (r ++ [ (y , end) ])) (sym (++-identityʳ rs)) (σ₁-run rn)) z′ b)

      cvr : ∀ (R : OuterRan ra z) → Σ ℕ λ k → cnt (OuterRan.rs R) ≡ (nameOf (OuterRan.y R) , suc k)
      cvr R = cv-at (end-uniq I₁ (proj₁ ry) (proj₁ (OuterRan.ry R))) (OuterRan.ran R) (OuterRan.pr R)

      idle-or : ∀ b → Idle ra ≡ b → ⊥
      idle-or true  hi = let (_ , k , o) = end-idle-by ra mt₂ mz zq cvr hi izQ rb refl in 0≢1+n (trans (sym t0) o)
      idle-or false hi = last-done ra mt₂ nu hi busy

  -- The body of `mark-kept`, with the source's end located.
  mark-at : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
          → ∀ {yb y} → σ₁ yb (out (instEmit (mark begin) (nameOf y)))
          → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y)))))
          → σ₁ y end → yb ≺ y → KeptTo T₀ yb y end → (Foot.Z F) ⊑ y
          → ∀ {q} → y ⊑ q → M q end
          → ∀ rx₀ r₁ r₂ {e₀} → Met M (rx₀ ++ r₁ ++ (q , e₀) ∷ r₂) → (Σ _ λ e → (yb ⊕ [ sub OS.J ] , e) ∈ rx₀)
          → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥
  mark-at Js {h} E F {yb} {y} σyb mb ry yby kp hy {q} yq mq rx₀ r₁ r₂ {e₀} mx (e , ybi) sp t0 =
    [ (λ (us , eq) → Foot.off F us (subst (Foot.Z F ⊑_) eq hq))
    , (λ nn → nn λ (z , n , mz , zq) → at-mark mz zq) ]′ (done-before-end mq)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (q , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      Z = Foot.Z F

      hq : Z ⊑ q
      hq = ⊑-trans {Z} hy yq

      e₀≡ : e₀ ≡ end
      e₀≡ = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq

      nu : Unstopped q
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      eb : e ≡ out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y))))
      eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb


      nod : ∀ {z n} → M z (out (odx n)) → ∀ {k n′} → M k (out (odx n′)) → k ≺ z → instantOf k ≡ instantOf z → ⊥
      nod {z} mz mk kz _ = ≺-irrefl {z} (subst (_≺ z) (od-one mk mz) kz)

      -- Past the mark, the scan counts (`mark-past`).
      past-mark : ∀ {z n e″} → (z , e″) ∈ rx₀ → M z (out (odx n)) → ⊥
      past-mark {z} {n} i mz =
        ∈-∃++ i |>′ λ (ra , rb , eqr₀) →
        let eqr = trans eqr₀ (cong (λ v → ra ++ (z , v) ∷ rb) (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ i))) mz))
        in mark-past mb ry kp yq nu ra rb r₁
             (subst (λ r → Met M ((r ++ r₁) ++ (q , end) ∷ r₂)) eqr (subst (λ v → Met M ((rx₀ ++ r₁) ++ (q , v) ∷ r₂)) e₀≡ mt))
             (e , subst ((yb ⊕ [ sub OS.J ] , e) ∈_) eqr ybi) (subst (λ r → tot (St r) ≡ 0) eqr t0)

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
          split-ran : ∀ {rs} → (Σ _ λ rsa → Σ _ λ rsb → rs ≡ rsa ++ rsb × BProj outerB (opening {A} {B}) OS.J rx₀ rsa × BProj outerB (opening {A} {B}) OS.J a₁ rsb)
                    → Met σ₁ (rs ++ [ (y , end) ]) → y ⊑ z → ⊥
          split-ran (rsa , rsb , refl , pa , _) rn yz =
            fin (begun-at {rs₀ = rsa} {rs₁ = rsb} (subst (Met σ₁) (++-assoc rsa rsb _) rn)
                   (outer-in pa (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)) refl
                   λ z′ b → kp rsa rsb (σ₁-run rn) z′ b)
            where
              fin : Σ ℕ (λ k → cnt rsa ≡ (nameOf y , suc k)) → ⊥
              fin (k , cov) =
                let (_ , _ , o) = outer-held-at rx₀ ⊤ mx z (λ i → met-before (rx₀ ++ a₁) mtA (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) (nod mz) rsa pa
                                    (trans cov (cong (_, suc k) (sym (⊑-name yz))))
                in 0≢1+n (trans (sym t0) (cong (λ n′ → n′ + Flat.lanes (St rx₀) + Flat.held (St rx₀) + Flat.parked (St rx₀)) o))
          from-ran : ∀ {rs y′} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ a₁) rs → Met σ₁ (rs ++ [ (y′ , end) ]) → y ≡ y′ → y′ ⊑ z → ⊥
          from-ran pr rn refl yz = split-ran (bproj-++ rx₀ pr) rn yz

      at-mark : ∀ {z n} → M z (out (odx n)) → z ≺ q → ⊥
      at-mark {z} {n} mz zq = caught (run-catch (rx₀ ++ r₁) mt mz tt tt zq)
        where
          caught : (Σ _ λ a → Σ _ λ b → Σ _ λ e″ → rx₀ ++ r₁ ≡ a ++ (z , e″) ∷ b) → ⊥
          caught (a , b , e″ , eqab) = split (∈-++⁻ rx₀ zi) (InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ zi))) mz)
            where
              zi : (z , e″) ∈ rx₀ ++ r₁
              zi = subst ((z , e″) ∈_) (sym eqab) (∈-++⁺ʳ a (here refl))
              split : (z , e″) ∈ rx₀ ⊎ (z , e″) ∈ r₁ → e″ ≡ out (odx n) → ⊥
              split (inj₁ i) _  = past-mark i mz
              split (inj₂ i) ez = let (a₁ , b₁ , eq) = ∈-∃++ i in before-mark a₁ b₁ eq ez mz

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO ITS END, KEEPS THE SCAN
  -- COUNTING up to the source's end under the outer's end, along every
  -- cut: ahead of the closer's `outerDone`, the outer counts it
  -- (`outer-held-at`); past it, `mark-past`.
  mark-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
            → ∀ {yb y} → σ₁ yb (out (instEmit (mark begin) (nameOf y)))
            → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y)))))
            → σ₁ y end → yb ≺ y → KeptTo T₀ yb y end → (Foot.Z F) ⊑ y
            → ∀ {q} → y ⊑ q → M q end
            → KeptAt (yb ⊕ [ sub OS.J ]) q
  mark-kept Js E F σyb mb ry yby kp hy yq mq rx₀ mx bi qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl = mark-at Js E F σyb mb ry yby kp hy yq mq rx₀ r₁ r₂ mx bi sp t0

  -- A lane's row, in the lanes' hots.
  lane-w : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → W LH (sub-at xo l) k
  lane-w xo l = w-map bh-lh (lane-reads xo l)

  -- NO HOT OF THE LANES LIES UNDER A LANE'S WORLD: not under its
  -- subscription, nor under a row of it.
  hot-off-lane : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {w} → W⁼ LH (sub-at xo l) w
               → ∀ {hh} → LH hh → w ⊑ hh → ⊥
  hot-off-lane xo l here⁼   hh wh = CH.sub-cold op xo l hh wh
  hot-off-lane xo l (inW v) hh wh = proj₂ (lane-ok xo l) hh v (⊑-inside wh)

  -- A lane's `laneDone` reads in the lane's world.
  done-base : ∀ {Q a w₀ x} (xo : RO Q (out a)) (l : RV.Lane op Q a (w₀ ⊕ [ ix 0 ]) x) → W⁼ LH (sub-at xo l) w₀
  done-base {w₀ = w₀} xo l =
    w-down (inW (lane-w xo l)) refl λ e → ≺-irrefl {w₀ ⊕ [ ix 0 ]} (subst (_≺ (w₀ ⊕ [ ix 0 ])) e (sub-past xo l))

  module K = Kids (ok-step p₀₀ ok₂) I-RO

  -- Two lanes at one `ix 1` are of one value.
  lane-eq : ∀ {Q Q″ a a″} (xo : RO Q (out a)) (x″ : RO Q″ (out a″)) → Q ≡ Q″ → Q″ ≡ Q × a″ ≡ a
  lane-eq xo x″ refl = refl , out-inj (InvAt.func I-RO x″ xo)

  lane-same : ∀ {Q Q″ a a″} (xo : RO Q (out a)) (x″ : RO Q″ (out a″)) {R : Set}
            → (Nl.¬ (Q ⊕ [ ix 1 ]) ≡ (Q″ ⊕ [ ix 1 ]) → ⊥) → Nl.Dec ((Q ⊕ [ ix 1 ]) ≡ (Q″ ⊕ [ ix 1 ]))
            → (Q″ ≡ Q × a″ ≡ a) ⊎ R
  lane-same _ _ k (Nl.no ne′) = ⊥-elim (k ne′)
  lane-same {Q} {Q″} xo x″ k (Nl.yes e) = inj₁ (lane-eq xo x″ (⊕-injˡ Q Q″ e))

  -- A LANE'S ROW UNDER AN ENDED LANE'S WORLD IS OF THAT LANE'S VALUE, OR
  -- OF A LANE SUBSCRIBED UNDER ITS END: lanes at their values' `ix 1` are
  -- apart, and a bounded merge queues the rest at ends.
  lane-or-past : ∀ {Q a c} (xo : RO Q (out a)) (le : RV.Lane op Q a c end) → ∀ {w} → W⁼ LH (sub-at xo le) w
               → ∀ {Q″ a″ k e} (x″ : RO Q″ (out a″)) (l″ : RV.Lane op Q″ a″ k e) → Nl.¬ e ≡ end → w ⊑ k
               → (Q″ ≡ Q × a″ ≡ a) ⊎ W⁼ LH (c ⊕ [ ix 1 ]) (sub-at x″ l″)
  lane-or-past {Q} {a} {c} xo le v {Q″} {a″} {k} x″ l″ ne wk =
    at (sub-at x″ l″ ≟ᵖ (Q″ ⊕ [ ix 1 ])) (sub-at xo le ≟ᵖ (Q ⊕ [ ix 1 ]))
    where
      at : Nl.Dec (sub-at x″ l″ ≡ Q″ ⊕ [ ix 1 ]) → Nl.Dec (sub-at xo le ≡ Q ⊕ [ ix 1 ])
         → (Q″ ≡ Q × a″ ≡ a) ⊎ W⁼ LH (c ⊕ [ ix 1 ]) (sub-at x″ l″)
      at (Nl.no n″)  _          = CH.under-ended op (proj₂ (CH.bounded op x″ l″ n″)) xo le x″ l″ ne v wk
      at (Nl.yes _)  (Nl.no n₀) = CH.under-ended op (proj₂ (CH.bounded op xo le n₀)) xo le x″ l″ ne v wk
      at (Nl.yes y″) (Nl.yes y₀) = lane-same xo x″ (λ ne′ → K.kid-lane xo plain-ix (subst (λ s′ → W⁼ LH s′ _) y₀ v) x″
                                     (subst (λ s′ → W LH s′ k) y″ (lane-w x″ l″)) ne′ wk) ((Q ⊕ [ ix 1 ]) ≟ᵖ (Q″ ⊕ [ ix 1 ]))

  -- The cut of a list past one of its rows.
  split-past : ∀ {X : Set} (xs ys pre : List X) {c post} → xs ++ ys ≡ pre ++ c ∷ post
             → (Σ (List X) λ m → pre ≡ xs ++ m) ⊎ (Σ (List X) λ w → xs ≡ pre ++ c ∷ w × post ≡ w ++ ys)
  split-past []       ys pre      eq = inj₁ (pre , refl)
  split-past (x ∷ xs) ys []       refl = inj₂ (xs , refl , refl)
  split-past (x ∷ xs) ys (p′ ∷ pre) eq with split-past xs ys pre (proj₂ (∷-injective eq))
  ... | inj₁ (m , e)      = inj₁ (m , cong₂ _∷_ (sym (proj₁ (∷-injective eq))) e)
  ... | inj₂ (w , e , e′) = inj₂ (w , cong₂ _∷_ (proj₁ (∷-injective eq)) e , e′)

  -- THE LANE ENDING THE REAL FLATMAP KEEPS THE SCAN COUNTING FROM ITS
  -- `laneDone` TO THE SOURCE'S END under its end: past the closer's
  -- `outerDone`, which the outer's end, over no row of the lane, leaves
  -- ahead of it, the `laneDone` is the lanes' last before the end, so
  -- leaves its routes held to it (`last-held`). Any later `laneDone` would
  -- lie under the lane's reading, so be the lane's own (`done-one`) or a
  -- lane's subscribed past the real flatMap's end.
  -- The body of `done-kept`, with the source's end located.
  done-at : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
          → RV.Lane op Q a′ (w₀ ⊕ [ last ]) end → σ₃ (w₀ ⊕ [ last ]) end → σ₃ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
          → M ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark (laneDone kd)) n))))
          → ∀ {Y} (Js : Y ∈ Γ) {h} (F : Foot Js h) → (Foot.Z F) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → M q end
          → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
          → ∀ rx₀ r₁′ r₂′ {e₀} → Met M (rx₀ ++ r₁′ ++ (q , e₀) ∷ r₂′) → (Σ _ λ e → ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ] , e) ∈ rx₀)
          → tot (St rx₀) ≡ 0 → ⊥
  done-at {Q} {a′} {w₀} {kd₀} {n₀} xo ld le σc σd md Js F hz {q} qw mq nx rx₀ r₁′ r₂′ {e₀} mx (e , di) t0 =
    [ (λ (us , eq) → Foot.off F us (subst (Z ⊑_) eq hq))
    , (λ nn → nn λ (z , _ , mz , zq) → at-mark mz zq) ]′ (done-before-end mq)
    where
      Z = Foot.Z F
      d = (w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]

      w₀q : w₀ ⊑ q
      w₀q = ⊑-trans {w₀} (⊑-snoc⁺ w₀) qw
      w₀d : w₀ ⊑ d
      w₀d = ⊑-trans {w₀} (⊑-snoc⁺ w₀) (⊑-snoc⁺ (w₀ ⊕ [ ix 0 ]))
      hq : Z ⊑ q
      hq = ⊑-trans {Z} hz w₀q
      hd : Z ⊑ d
      hd = ⊑-trans {Z} hz w₀d

      jr : ∀ {x} → Z ⊑ x → rootOf x ≡ rootOf Z
      jr (vs , refl) = rootOf-ext Z vs
      rd : rootOf d ≡ rootOf q
      rd = trans (jr hd) (sym (jr hq))

      rZ : Real Z
      rZ = real-init Z (proj₁ hq) (subst Real (proj₂ hq) (InvAt.real I-M mq))

      nd : Nl.¬ Ex cs d
      nd = Foot.free F rZ hd (λ ex → nx (exI-root rd ex))

      nu : Unstopped q
      nu zs eq = Foot.off F (zs ++ [ last ]) (subst (Z ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      e₀≡ : e₀ ≡ end
      e₀≡ = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁′ (here refl))))) mq

      mt : Met M ((rx₀ ++ r₁′) ++ (q , end) ∷ r₂′)
      mt = subst (λ v → Met M ((rx₀ ++ r₁′) ++ (q , v) ∷ r₂′)) e₀≡ (subst (Met M) (sym (++-assoc rx₀ r₁′ _)) mx)

      ed : e ≡ out (just (inj₁ (laneB , instEmit (mark (laneDone kd₀)) n₀)))
      ed = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ di))) md

      wb : W⁼ LH (sub-at xo ld) w₀
      wb = done-base xo ld

      -- The closer's `outerDone` lies ahead of the `laneDone`: the outer's
      -- end over it, under the lane's reading, would lie over the
      -- `laneDone` or under the lane's world.
      not-before : ∀ {z n′} → M z (out (odx n′)) → z ≺ q → d ≼ z → ⊥
      not-before {z} mz zq dz with y-mark mz
      ... | y , ry , yz with ⊑-cmp y w₀ yz (sub-between w₀q (≼-trans {w₀} {d} {z} (⊑-≼ w₀d) dz) (≺→≼ {z} {q} zq))
      ...   | inj₁ yw = shown-off-end ry σd (⊑-trans {y} yw w₀d)
      ...   | inj₂ wy = hot-off-lane xo ld wb (inj₂ (inj₁ (_ , ry))) wy

      -- No `laneDone` of the lanes lies between this one and the end.
      last-only : ∀ {k″ kd″ n″} → σ₃ k″ (out (instEmit (mark (laneDone kd″)) n″)) → d ≺ (k″ ⊕ [ sub LS.J ]) → (k″ ⊕ [ sub LS.J ]) ≺ q → ⊥
      last-only {k″} σk dk kq
        with ⊑-snoc k″ (sub-between w₀q (≼-trans {w₀} {d} {k″ ⊕ [ sub LS.J ]} (⊑-≼ w₀d) (≺→≼ {d} {k″ ⊕ [ sub LS.J ]} dk)) (≺→≼ {k″ ⊕ [ sub LS.J ]} {q} kq))
      ... | inj₂ eq = ≺-irrefl {d} (≺-≼-≺ {d} {k″ ⊕ [ sub LS.J ]} {d} dk (subst (_≼ d) eq (⊑-≼ w₀d)))
      ... | inj₁ wk with σ₃-lane σk
      ...   | _ , _ , x″ , _ , l″ , _ with lane-or-past xo le (subst (λ s′ → W⁼ LH s′ w₀) (CH.sub-one op xo ld le) wb) x″ l″ (λ ()) wk
      ...     | inj₁ (refl , refl) = ≺-irrefl {d} (subst (λ k′ → d ≺ (k′ ⊕ [ sub LS.J ])) (sym (done-one xo ld l″)) dk)
      ...     | inj₂ v = InvAt.under I₃ (proj₁ σc) (proj₁ σk) plain-ix (nest⁼ v (inW (lane-w x″ l″))) (⊑-refl k″)

      at-mark : ∀ {z n′} → M z (out (odx n′)) → z ≺ q → ⊥
      at-mark {z} {n′} mz zq = caught (run-catch (rx₀ ++ r₁′) mt mz tt tt zq)
        where
          caught′ : ∀ a b → rx₀ ++ r₁′ ≡ a ++ (z , out (odx n′)) ∷ b → ⊥

          caught : (Σ _ λ a → Σ _ λ b → Σ _ λ e″ → rx₀ ++ r₁′ ≡ a ++ (z , e″) ∷ b) → ⊥
          caught (a , b , e″ , eqab) =
            caught′ a b (subst (λ v → rx₀ ++ r₁′ ≡ a ++ (z , v) ∷ b)
              (InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (subst ((z , e″) ∈_) (sym eqab) (∈-++⁺ʳ a (here refl)))))) mz) eqab)
          caught′ a b eqab = place-b (∈-++⁻ a (subst ((d , e) ∈_) eqab (∈-++⁺ˡ di)))
            where
              mt₂ : Met M ((a ++ (z , out (odx n′)) ∷ b) ++ (q , end) ∷ r₂′)
              mt₂ = subst (λ r → Met M (r ++ (q , end) ∷ r₂′)) eqab mt

              mt₃ : Met M (a ++ (z , out (odx n′)) ∷ (b ++ (q , end) ∷ r₂′))
              mt₃ = subst (Met M) (++-assoc a ((z , out (odx n′)) ∷ b) ((q , end) ∷ r₂′)) mt₂

              with-last : (d , e) ∈ b → Last b → ⊥
              with-last i L = place (∈-++⁻ pre (subst ((d , e) ∈_) split-l i))
                where
                  open Last L

                  X = a ++ (z , out (odx n′)) ∷ pre

                  mtL : Met M (X ++ (dl , out (done-x kd nl)) ∷ (post ++ (q , end) ∷ r₂′))
                  mtL = subst (Met M)
                          (trans (++-assoc a ((z , out (odx n′)) ∷ (pre ++ (dl , out (done-x kd nl)) ∷ post)) ((q , end) ∷ r₂′))
                            (trans (cong (λ w → a ++ (z , out (odx n′)) ∷ w) (++-assoc pre ((dl , out (done-x kd nl)) ∷ post) ((q , end) ∷ r₂′)))
                              (sym (++-assoc a ((z , out (odx n′)) ∷ pre) ((dl , out (done-x kd nl)) ∷ (post ++ (q , end) ∷ r₂′))))))
                          (subst (λ w → Met M ((a ++ (z , out (odx n′)) ∷ w) ++ (q , end) ∷ r₂′)) split-l mt₂)

                  eqX : rx₀ ++ r₁′ ≡ X ++ (dl , out (done-x kd nl)) ∷ post
                  eqX = trans eqab (trans (cong (λ w → a ++ (z , out (odx n′)) ∷ w) split-l)
                          (sym (++-assoc a ((z , out (odx n′)) ∷ pre) ((dl , out (done-x kd nl)) ∷ post))))

                  lapse-at : d ≡ dl → (Σ (List _) λ m′ → X ≡ rx₀ ++ m′)
                       ⊎ (Σ (List _) λ w → rx₀ ≡ X ++ (dl , out (done-x kd nl)) ∷ w × post ≡ w ++ r₁′) → ⊥
                  lapse-at d≡ (inj₁ (m′ , X≡)) = ≺-irrefl {d}
                    (subst (d ≺_) (sym d≡) (met-before X mtL (subst ((d , e) ∈_) (sym X≡) (∈-++⁺ˡ di))))
                  lapse-at d≡ (inj₂ (w , rx≡ , post≡)) = 0≢1+n (trans (sym (subst (λ r → tot (St r) ≡ 0) rx≡ t0)) lp-tk)
                    where
                      lp-il : instantOf dl ≡ instantOf q
                      lp-il = subst (λ x → instantOf x ≡ instantOf q) d≡ (trans (⊑-inst w₀d) (sym (⊑-inst w₀q)))
                      lp-ls = last-state a mt₂ L (subst (λ x → Nl.¬ Ex cs x) d≡ nd) lp-il
                      lp-nq : nameOf dl ≡ nameOf q
                      lp-nq = subst (λ x → nameOf x ≡ nameOf q) d≡ (trans (⊑-name w₀d) (sym (⊑-name w₀q)))
                      lp-tk = proj₂ (proj₂ (last-held a mt₂ nu L lp-il (trans (proj₁ lp-ls) lp-nq) (proj₂ lp-ls) w post≡))

                  -- At the last `laneDone`, the scan is at the end's instant and
                  -- holds routes; past it, through the cut, they stay held.
                  at-last : d ≡ dl → ⊥
                  at-last d≡ = lapse-at d≡ (split-past rx₀ r₁′ X eqX)

                  place : (d , e) ∈ pre ⊎ (d , e) ∈ (dl , out (done-x kd nl)) ∷ post → ⊥
                  place (inj₁ ip) = last-only (proj₂ (proj₂ (proj₂ pl-lm))) (subst (d ≺_) (proj₁ (proj₂ pl-lm)) pl-dd) (subst (_≺ q) (proj₁ (proj₂ pl-lm)) pl-dq)
                    where
                      pl-dd : d ≺ dl
                      pl-dd = met-before X mtL (∈-++⁺ʳ a (there ip))
                      pl-dq : dl ≺ q
                      pl-dq = met-after X mtL (∈-++⁺ʳ post (here refl))
                      pl-lm = lane-mark mtL (∈-++⁺ʳ X (here refl)) (inj₂ (kd , refl))
                  place (inj₂ (here eq)) = at-last (cong proj₁ eq)
                  place (inj₂ (there ip)) = quiet (subst (λ v → (d , v) ∈ post) ed ip)

              place-b : (d , e) ∈ a ⊎ (d , e) ∈ (z , out (odx n′)) ∷ b → ⊥
              place-b (inj₁ i) = not-before mz zq (≺→≼ {d} {z} (met-before a mt₃ i))
              place-b (inj₂ (here eq)) = not-before mz zq (subst (d ≼_) (cong proj₁ eq) (⊑-≼ (⊑-refl d)))
              place-b (inj₂ (there i)) =
                last-of a mt₂ nu (Any.map (λ eq → subst Turn eq (subst (λ v → Turn (d , v)) (sym ed) t-done)) i) (with-last i)


  done-kept : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
            → RV.Lane op Q a′ (w₀ ⊕ [ last ]) end → σ₃ (w₀ ⊕ [ last ]) end → σ₃ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
            → M ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark (laneDone kd)) n))))
            → ∀ {Y} (Js : Y ∈ Γ) {h} (F : Foot Js h) → (Foot.Z F) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → M q end
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → KeptAt ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]) q
  done-kept xo ld le σc σd md Js F hz qw mq nx rx₀ mx bi qi _ _ t0 with ∈-∃++ qi
  ... | r₁′ , r₂′ , refl = done-at xo ld le σc σd md Js F hz qw mq nx rx₀ r₁′ r₂′ mx bi t0

  -- THE SCAN'S SOURCE, ENDING UNDER A READING OF THE OUTER'S END UNDER A
  -- JOIN OF A BINDER'S END in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: the join lies over the outer's end,
  -- which the trigger owns; the closer's `outerDone`, before the source's
  -- end, shows the outer's begin.
  outer-end-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
                  → ∀ {y s′ q} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ q → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q
  outer-end-begun Js {h} E F {y} {s′} {q} ry sq hz rq mq nx κ =
    let yq : y ⊑ q
        yq = ⊑-trans {y} (⊑-snoc⁺ y) sq
        ry′ : rootOf y ≡ rootOf p
        ry′ = trans (sym (rootOf-ext y (proj₁ yq))) (trans (cong rootOf (sym (proj₂ yq))) rq)
    in Foot.to F (join-over y (off-σ₁ʰ ry (Foot.u-hot F)) hz sq) ry′ lv-end (proj₁ ry)
         (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym (proj₂ yq)) (exI-ext (proj₁ yq) e)))
         λ (yb , tb , yby , ybh , kp) →
       let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y)))
           σyb = tb , λ {c″} ce → ≼-trans {yb} {y} {c″} (≺→≼ {yb} {y} yby) (proj₂ ry ce)
       in shown-end Js E F {yb} σyb (sym (nameOf-rl yq)) ybh hz mq (λ mb → mark-kept Js E F σyb mb ry yby kp (join-over y (off-σ₁ʰ ry (Foot.u-hot F)) hz sq) yq mq) κ

  -- THE CLOSER'S READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the closer ends under the outer's end.
  own-close-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
                → ∀ {c′ w′} → σ₂ c′ end → ∀ zs → (Foot.Z F) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Began h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-close-end Js E F {c′} σc zs hz rq mq nx =
    let (y , ry , yc) = CD.end-under (proj₁ σc)
    in outer-end-begun Js E F ry (⊑-trans {y ⊕ [ sub CD.s₁ ]} yc (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl))) hz rq mq nx

  -- A LANE ENDING THE LANES, ITS `laneDone` UNDER A JOIN OF A BINDER'S
  -- END in the flatMap's own instant, LEAVES THE SOURCE'S END FOLLOWING A
  -- BRANCH'S BEGIN BEFORE THE END: the `laneDone` follows one, kept up to
  -- it (`lane-begun`), and no cut before the end holds the `laneDone`
  -- (`done-kept`).
  own-lane-done : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Runs op Q → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
                → RV.Lane op Q a′ (w₀ ⊕ [ last ]) end → σ₃ (w₀ ⊕ [ last ]) end → Nl.¬ RV.CutAt op Q (w₀ ⊕ [ last ])
                → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
                → (Foot.Z F) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q
  own-lane-done {Q} {w₀ = w₀} {kd} {n} xo rn ld le σc nc Js {h} E F hz {q} qw rq mq nx κ =
    lane-before-end mq nu σd yk λ (z , e″ , mz , zq , pr) →
      let md = shown-at mz (pr refl)
          dq : d ≺ q
          dq = subst (_≺ q) (proj₁ (pr refl)) zq
      in lane-begun Js E F hd (trans rd rq) σd md l-end (λ e → nx (exI-root rd e)) λ (qb , br , mqb , qbd , qbh , kqd) →
         κ ( qb , br , subst (λ k → M qb (out (just (inj₁ (br , instEmit (mark begin) k))))) nd mqb
           , ≺-trans {qb} {d} {q} qbd dq , qbh
           , keep-trans md dq nd kqd (done-kept xo ld le σc σd md Js F hz qw mq nx) )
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
  own-lanes-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
                → ∀ {c′ w′} → σ₃ c′ end → ∀ zs → (Foot.Z F) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Began h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-lanes-end Js {h} E F {c′} {w′} σc zs hz rq mq nx with join-end op fL RO (σ-join σc)
  ... | inj₁ oe = λ κ →
        [ (λ (us , eq) → Foot.off F us (subst (Foot.Z F ⊑_) eq hz))
        , (λ nn → nn λ (z , n , mz , _) →
            let (z₁ , _ , σz₁ , _) = close-sent mz
                (y , ry , _) = CD.done-under (proj₁ σz₁) (n , refl)
            in outer-end-begun Js E F ry (subst (_⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)) (proj₂ (ro-under ry oe)) (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl)))
                 hz rq mq nx κ) ]′
        (done-before-end mq)
  ... | inj₂ (_ , _ , xo , rn , l , nc) with lane-end-at xo l
  ...   | w₀ , kd , n , ld , refl =
          own-lane-done xo rn ld l σc nc Js E F
            (sub-up (Foot.u F) w₀ (join-over (w₀ ⊕ [ last ]) (off-σ₃ʰ σc (Foot.u-hot F)) hz (zs , refl)) sub≢last)
            (⊑-trans {w₀ ⊕ [ last ]} (⊑-snoc⁺ (w₀ ⊕ [ last ])) (zs , refl)) rq mq nx

  -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A BINDER'S END in the
  -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE END: it
  -- ends past the lanes' or the closer's end, never under its own
  -- subscription.
  own-src-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (F : Foot Js h)
              → ∀ {q} → (Foot.Z F) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
              → Nl.¬ Nl.¬ Began h q
  own-src-end Js E F hz rq mq nx with m-rows mq tt
  ... | under {zs}                        = ⊥-elim (Foot.off F zs hz)
  ... | done {zs = zs} (b-lane σc)  = own-lanes-end Js E F σc zs hz rq mq nx
  ... | done {zs = zs} (b-close σc) = own-close-end Js E F σc zs hz rq mq nx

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
  scan-own : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
           → ∀ {y e} → rootOf y ≡ rootOf p → Leaves e
           → ∀ rx₁ {q e₀ rx₂} → Met M (rx₁ ++ (q , e₀) ∷ rx₂) → M q e₀ → h ⊑ q → q ⊑ y
           → (y , e) ∈ outRows op init (rx₁ ++ (q , e₀) ∷ rx₂)
           → Began h q → Nl.¬ Nl.¬ Begins eh p scanned y e h
  scan-own Js {h} E {y} {e} ry lv rx₁ {q} {e₀} {rx₂} mx mq hq qy yi (qb , br , mqb , qbq , qbh , kq) κ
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

      rqb : rootOf qb ≡ rootOf q
      rqb = root-inst {qb} {q} (name-eq {qb} {q} (sym (named mqb)))

      eh′ : Early h
      eh′ = ann-early (End.K E) (End.ends E)

      hy : h ⊑ y
      hy = ⊑-trans {h} hq qy

      ey : Early y
      ey = subst Early (sym (proj₂ hy)) (early-inst (proj₁ hy) eh′)

      pick : (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ [])
           → ⊥
      pick (inj₂ eo) =
        κ (( v
          , subst (λ z → scanned v (out (instEmit (mark begin) z))) (sym (nameOf-rl qy)) (scan-begin r₁ mx′ eo)
          , ≺-≼-≺ {v} {q} {y} (past-sub {qb} {v} {q} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {q} qbq) qb-apart) (⊑-≼ qy)
          , before-past eh {p} {h} {qb} (ix 1 ∷ ix 0 ∷ []) (λ qh → past-sub {qb} {v} {h} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {h} qh) (off-M mqb (End.K E) (End.ends E))) qbh
          , λ rs₁ rs₂ mt zc bi → comb-run m op src env′ P g₃ ok₃ mt λ (rx′ , mx″ , ext , eq) →
              kept-run (kept-at mq kq qy) lv ey ry (trans iqy (sym rqb)) mx″ rs₁ rs₂ ext eq zc bi))
        where
          v = qb ⊕ (ix 1 ∷ ix 0 ∷ [])
      pick (inj₁ (_ , sp)) =
        own-spent r₁ mx′ sp (trans rqb (trans (sym iqy) ry)) (λ vp → ≺-trans {qb} {y} {opos (rootOf p)} (≺-≼-≺ {qb} {q} {y} qbq (⊑-≼ qy)) (yO ey ry vp))

  -- What a source row under a join owes the scan: a branch's begin before
  -- the end, for a branch's row and for the source's end.
  BegunOut : ∀ {Y} → Y ∈ Γ → Pos → Pos → Set
  BegunOut Js h z = ∀ {q b x′} → z ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (b , x′)))) → Opens x′
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q

  BegunEnd : ∀ {Y} → Y ∈ Γ → Pos → Pos → Set
  BegunEnd Js h z = ∀ {q} → z ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Began h q

  -- What the scan leaves on, it left on under a source row, under a join
  -- `u ⊕ [ sub e₁ ]` at or past the end.
  own-at : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {u e₁} → h ⊑ u → BegunOut Js h (u ⊕ [ sub e₁ ]) → BegunEnd Js h (u ⊕ [ sub e₁ ])
         → ∀ {y e} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
         → ∀ {rx} → Met M rx → (y , e) ∈ outRows op init rx → Laid op init rx y e
         → Nl.¬ Nl.¬ Begins eh p scanned y e h
  own-at Js {h} E {u} {e₁} hu mb _ hy ry lv nx mx yi (laid rx₁ {q} {x₁} rx₂ {j} refl vi) =
    let (b , x′ , ex₁ , ox) = sent-opens (react-sent op (past op init rx₁) x₁ vi) (shuts-lv lv)
        mq₀ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
        mq  = subst (λ z → M q (out z)) ex₁ mq₀
        hz  = sub-up u q (sub-up u (q ⊕ [ ix 1 ]) (subst ((u ⊕ [ sub e₁ ]) ⊑_) (sym (⊕-assoc q [ ix 1 ] [ ix j ])) hy) (λ ())) (λ ())
        rq  = trans (sym (rootOf-ext q (ix 1 ∷ ix j ∷ []))) ry
    in λ κ → mb hz rq mq ox (λ e → nx (exI-ext (ix 1 ∷ ix j ∷ []) e)) λ bg →
       scan-own Js E ry lv rx₁ mx mq₀ (⊑-trans {h} hu (⊑-trans {u} (⊑-snoc⁺ u) hz)) (ix 1 ∷ ix j ∷ [] , refl) yi bg κ
  own-at Js {h} E {u} hu _ se hy ry lv nx mx yi (ended rx₁ {q} rx₂ refl) κ =
    let mq = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl))) in
    se hy ry mq nx λ bg → scan-own Js E ry lv rx₁ mx mq (⊑-trans {h} hu (⊑-trans {u} (⊑-snoc⁺ u) hy)) (⊑-refl q) yi bg κ

  -- WHAT THE SCAN OWNS UNDER A JOIN at or past a binder's end, given what
  -- its source rows there owe it.
  own-under : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {u e₁} → h ⊑ u → BegunOut Js h (u ⊕ [ sub e₁ ]) → BegunEnd Js h (u ⊕ [ sub e₁ ])
            → ∀ {y e} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → scanned y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
            → Nl.¬ Nl.¬ Begins eh p scanned y e h
  own-under Js E hu mb se {y} {e} hy ry lv x nx κ =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) x (vis-lv lv) λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        let yi = subst ((y , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))) in
        own-at Js E hu mb se hy ry lv nx mx yi (laid-in op init rx yi) κ

  own-comb : Own eh scanned p
  own-comb Js {h} E {e₁} w lt hy ry lv x nx κ =
    own-under Js E (⊑-refl h)
      (m-begun Js E (foot Js E w lt)) (own-src-end Js E (foot Js E w lt))
      hy ry lv x nx κ
