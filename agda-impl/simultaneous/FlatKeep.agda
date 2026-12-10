{-# OPTIONS --guardedness #-}

-- THE SCAN KEEPS A BRANCH'S BEGIN COUNTING up to a row of the flatMap's
-- own instant: the outer's, at a cut ahead of its end; past it, by how the
-- source ends.
module simultaneous.FlatKeep where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-∃++; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁻)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; hot; enter; DenEnv; out; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl; ≺-trans; ≺-ext)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; nameOf; nm; cnt)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; outerDone; laneStart)
open import simultaneous.FlatLanes using (BProj)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.HeldRead using (ann-end)
open import simultaneous.HeldBase using (Bound)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatSim using (tot)
open import simultaneous.FlatKept using (module KeptComb)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot; bproj-in)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneHelp using (nonnil; open-begin; timer-later; bproj-++)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub-up)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; BEx; lv-end; ann-hot-end; module Binds)
open import simultaneous.OwnKit using (drop-sub)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; react; combined; opening)

module OwnKeep (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at; ro-row; ro-at; done-ends; LaneMark; DoneMark; act; OpenMark) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end; odx)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Idle; OuterRan; module OuterRan; outer-ran; end-idle-by; od-one; ⊑-name)
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-floor-at)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-of; room-tot-at; room-opened; ro-inj)
  open Lanes {B} op LOwn (LaneMark laneStart) DoneMark act LaneEmit using (oc-total)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts; lane-own-done; sub-past; module CH)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (bh-lh; lane-ok; lane-reads; kept-past; begun-at; outer-cut)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St; Kept; kept-run; own-spent; yO)

  T₀ : EmissionSet (IE A)
  T₀ = enter (ev m trig env₀) (c ⊕ [ ix 1 ])

  -- A run of a stream keeps a begin up to a row: its count never falls to
  -- nothing between them.
  KeepIn : ∀ {X} → EmissionSet (IE X) → Pos → Pos → Ev (IE X) → Set
  KeepIn t yb y e = ∀ rs₁ rs₂ → Met t ((rs₁ ++ rs₂) ++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0
                  → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥

  -- WHAT A BEGIN ROW OF THE SOURCE OWES A SOURCE ROW PAST IT: past any cut
  -- holding the begin's row, ahead of the row's, the scan, at the instant
  -- and unspent, counts something.
  KeptAt : Pos → Pos → Set
  KeptAt qb q = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (qb , e) ∈ rx₀) → ∀ {e₀} → (q , e₀) ∈ rest
              → Flat.at (St rx₀) ≡ nameOf q → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥

  -- What a begin owes a source row it owes every row under it: no other
  -- source row lies on the way.
  kept-at : ∀ {qb q e₀} → M q e₀ → KeptAt qb q → ∀ {y} → q ⊑ y → Kept qb y
  kept-at {q = q} mq kq qy rx₀ mx bi {q′} {e′} qi qy′ at sp t0 with ⊑-cmp q q′ qy qy′
  ... | inj₁ ([] , eq)      = kq rx₀ mx bi (subst (λ z → (z , e′) ∈ _) (trans eq (⊕-identityʳ q)) qi) (trans at (nameOf-rl qy)) sp t0
  ... | inj₁ (_ ∷ _ , refl) = InvAt.flat I-M mq (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ qi)))
  ... | inj₂ ([] , eq)      = kq rx₀ mx bi (subst (λ z → (z , e′) ∈ _) (sym (trans eq (⊕-identityʳ q′))) qi) (trans at (nameOf-rl qy)) sp t0
  ... | inj₂ (_ ∷ _ , refl) = InvAt.flat I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ qi))) mq

  -- What a source row of the scan owes: a branch's begin of its name
  -- before it, and before the binder's end, which the scan's counters keep
  -- up to it.
  Begun : Pos → Pos → Set
  Begun h q = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) × qb ≺ q × qb ≺ h × KeptAt qb q

  -- The lane down a queued lane's chain whose `laneDone` lies under `j`.
  record Based {Q a′ k e} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ k e) (j : Pos) : Set where
    field
      {q₀ w₀ n₀} : Pos
      {a₀}       : A
      {kd₀}      : ℕ
      x₀      : RO q₀ (out a₀)
      ld₀     : RV.Lane op q₀ a₀ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd₀)) n₀))
      runs₀   : RV.Runs op q₀
      uncut₀  : ∀ {k′} → Nl.¬ RV.CutAt op q₀ k′
      under₀  : j ⊑ w₀
      before₀ : (w₀ ⊕ [ ix 0 ]) ≺ sub-at xo l
      how₀    : sub-at x₀ ld₀ ≡ q₀ ⊕ [ ix 1 ] ⊎ Nl.¬ j ⊑ sub-at x₀ ld₀

  -- A QUEUED LANE, SUBSCRIBED UNDER A POINT NO LANE ENDS ON OR ABOVE,
  -- FOLLOWS A LANE'S `laneDone` UNDER THAT POINT, the lane seated at its
  -- value or subscribed off the point (`LaneChain.Chains.queued-foot`).
  queue-base : ∀ {Q a′ k e} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ k e) → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
             → ∀ {j} → j ⊑ sub-at xo l → (∀ {q a c} → RO q (out a) → RV.Lane op q a c end → Nl.¬ c ⊑ j) → Based xo l j
  queue-base xo l ns {j} hj ne = record
    { x₀ = Ft.x₀ ; ld₀ = ld ; runs₀ = CH.runs-of op bq Ft.l₀ ; uncut₀ = CH.uncut-of op bq ; under₀ = jw
    ; before₀ = ≺-≼-≺ {w₀ ⊕ [ ix 0 ]} {Ft.c₀} {sub-at xo l} wc
                  (≼-trans {Ft.c₀} {Ft.c₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ (⊑-snoc⁺ Ft.c₀)) Ft.before₀)
    ; how₀ = [ (λ se → inj₁ (trans (sym so) se)) , (λ nj → inj₂ (λ js → nj (subst (j ⊑_) (sym so) js))) ]′ Ft.how₀ }
    where
      bq = proj₂ (CH.bounded op xo l ns)
      module Ft = CH.Foot (CH.queued-foot op xo l ns hj ne)
      E = lane-end-at Ft.x₀ Ft.l₀
      w₀ : Pos
      w₀ = proj₁ E
      ld = proj₁ (proj₂ (proj₂ (proj₂ E)))
      ce : Ft.c₀ ≡ w₀ ⊕ [ last ]
      ce = proj₂ (proj₂ (proj₂ (proj₂ E)))
      jw : j ⊑ w₀
      jw = [ (λ le → le) , (λ eq → ⊥-elim (ne Ft.x₀ Ft.l₀ (subst (_⊑ j) (sym (trans ce (sym eq))) (⊑-refl j)))) ]′
             (⊑-snoc w₀ (subst (j ⊑_) ce Ft.under₀))
      wc : (w₀ ⊕ [ ix 0 ]) ≺ Ft.c₀
      wc = let (c , lc , _ , yc) = done-ends Ft.x₀ ld in subst ((w₀ ⊕ [ ix 0 ]) ≺_) (CH.end-one op Ft.x₀ lc Ft.l₀) yc
      so : CH.subOf op Ft.x₀ Ft.l₀ ≡ sub-at Ft.x₀ ld
      so = CH.sub-one op Ft.x₀ Ft.l₀ ld

  ann-early : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Early h
  ann-early Js aH =
    let (w , (zs , eq) , sw) = ann-end (EnvHeld.bound eh Js) aH
    in subst Early (sym eq) (early-inst zs (Held.ends (Bound.held (EnvHeld.bound eh Js)) sw))

  -- THE SCAN'S COUNTERS HOLD A ROUTE FROM ITS BEGIN TO A ROW OF IT, given
  -- the route's own stream keeps the begin up to the row's source row, in
  -- the flatMap's own instant.  One per way a row reaches its begin.
  postulate
    -- With the source's end under the outer's, under a join of a binder's
    -- end in the flatMap's own instant, no lane runs or is queued at the
    -- closer's `outerDone`: a lane's `laneDone` past the mark lies between
    -- two rows under the outer's end.
    idle-at-mark : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                 → ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → (h ⊕ [ sub e₁ ]) ⊑ Q
                 → ∀ {y s′} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ Q → rootOf Q ≡ rootOf p → Idle r₁ ≡ true

    -- The outer's begin, kept to an outer value under a join of a binder's
    -- end, up to the source's end, ended by the lanes' end past the
    -- `laneDone` of the lane seated at the value.
    seat-lane-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                   → ∀ {yb r v} → σ₁ yb (out (instEmit (mark begin) (nameOf r))) → σ₁ r (out v) → yb ≺ r → KeepIn T₀ yb r (out v)
                   → (h ⊕ [ sub e₁ ]) ⊑ r
                   → ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) (ld : RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n)))
                   → sub-at xo ld ≡ ro-at r ⊕ [ ix 1 ] → ∀ {c w zs} → σ₃ c end → (w₀ ⊕ [ ix 0 ]) ≺ ((c ⊕ [ sub w ]) ⊕ zs)
                   → (h ⊕ [ sub e₁ ]) ⊑ ((c ⊕ [ sub w ]) ⊕ zs) → rootOf ((c ⊕ [ sub w ]) ⊕ zs) ≡ rootOf p → M ((c ⊕ [ sub w ]) ⊕ zs) end
                   → KeptAt (yb ⊕ [ sub OS.J ]) ((c ⊕ [ sub w ]) ⊕ zs)

    -- The outer's begin, kept to an outer value, up to a row of a lane
    -- queued down a chain from the lane seated at the value.
    queue-seat-kept : ∀ {yb r v} → σ₁ yb (out (instEmit (mark begin) (nameOf r))) → σ₁ r (out v) → yb ≺ r → KeepIn T₀ yb r (out v)
                    → ∀ {Q a′ y x j} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (bs : Based xo l j)
                    → sub-at (Based.x₀ bs) (Based.ld₀ bs) ≡ ro-at r ⊕ [ ix 1 ]
                    → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (yb ⊕ [ sub OS.J ]) (y ⊕ [ sub LS.J ])

    -- A lane's begin, kept to its `laneDone`, up to the source's end past
    -- it.
    lane-end-kept : ∀ {Q a′ wb w₀ kd n E} (xo : RO Q (out a′)) → RV.Runs op Q
                  → RV.Lane op Q a′ wb (out (instEmit (mark begin) (nameOf (w₀ ⊕ [ ix 0 ]))))
                  → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n)) → wb ≺ (w₀ ⊕ [ ix 0 ])
                  → KeepIn (RV.Lane op Q a′) wb (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
                  → Nl.¬ RV.CutAt op Q E → σ₃ E end → (w₀ ⊕ [ ix 0 ]) ≺ E → ∀ {q} → (w₀ ⊕ [ ix 0 ]) ≺ q → rootOf q ≡ rootOf p → M q end
                  → KeptAt (wb ⊕ [ sub LS.J ]) q

    -- A lane's begin, kept to its `laneDone`, up to a row of a lane queued
    -- down a chain from it.  The drop's hand-off (`queued-hand`) needs its
    -- row outside the exempt bursts only to keep the chain's base outside
    -- the environment's `cs`; this consumer holds only the binder's
    -- exemptions (`BEx`), so the hand-off needs that base fact separately.
    queue-kept : ∀ {Q a′ y x j} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (bs : Based xo l j)
               → ∀ {wb} → RV.Lane op (Based.q₀ bs) (Based.a₀ bs) wb (out (instEmit (mark begin) (nameOf (Based.w₀ bs ⊕ [ ix 0 ]))))
               → wb ≺ (Based.w₀ bs ⊕ [ ix 0 ])
               → KeepIn (RV.Lane op (Based.q₀ bs) (Based.a₀ bs)) wb (Based.w₀ bs ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone (Based.kd₀ bs))) (Based.n₀ bs)))
               → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (wb ⊕ [ sub LS.J ]) (y ⊕ [ sub LS.J ])

  -- An outer begin the source met lies in the outer rows it projects.
  outer-in : ∀ {rx rs w n} → BProj outerB (opening {A} {B}) OS.J rx rs
           → (w ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx → (w , out (instEmit (mark begin) n)) ∈ rs
  outer-in {w = w} pr i with bproj-in pr i
  ... | y , x , kq , vq , j with ⊕-injˡ w y kq | open-begin {A} {B} (sym vq)
  ...   | refl | refl = j

  -- The outer's row at a value's open carries the value's opening.
  outer-x : ∀ {y₀ x₀ x′} → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′)))) → x′ ≡ opening {A} {B} x₀
  outer-x {y₀} σy₀ mq = let (c′ , _ , _ , σc , ox , qc) = outer-sent mq in open-at σy₀ ox (⊕-injˡ y₀ c′ qc) σc
    where
      open-at : ∀ {y₀ x₀ c x x′} → σ₁ y₀ (out x₀) → opening {A} {B} x ≡ x′ → y₀ ≡ c → σ₁ c (out x) → x′ ≡ opening {A} {B} x₀
      open-at σy₀ refl refl σc = cong (opening {A} {B}) (sym (out-inj (InvAt.func I₁ (proj₁ σy₀) (proj₁ σc))))

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to the value's row: at a cut holding the begin's row, ahead
  -- of the value's, the outer's count holds the instant (`begun-at`), and
  -- the scan's outer counter with it (`outer-held-at`).
  outer-kept : ∀ {yb y₀ x₀} → σ₁ y₀ (out x₀) → KeepIn T₀ yb y₀ (out x₀)
             → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y₀)))))
             → ∀ {x′} → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′)))) → KeptAt (yb ⊕ [ sub OS.J ]) (y₀ ⊕ [ sub OS.J ])
  outer-kept {yb} {y₀} {x₀} σy₀ kp mb mq rx₀ mx (e , ybi) {e₀} qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl =
    let (rs₀ , pr₀ , rs₁ , rσ) = outer-cut rx₀ r₁ mx′ σy₀
        bi = outer-in pr₀ (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)
        (k , cov) = begun-at rσ bi refl λ z b → kp rs₀ rs₁ (σ₁-run (subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ)) z b
        (_ , _ , o) = outer-held-at rx₀ ⊤ mx Z (λ i → met-before (rx₀ ++ r₁) mxZ (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) nod rs₀ pr₀
                        (trans cov (cong (_, suc k) (sym (nameOf-rl (⊑-snoc⁺ y₀)))))
    in 0≢suc (trans (sym t0) (cong (λ n′ → n′ + Flat.lanes (St rx₀) + Flat.held (St rx₀) + Flat.parked (St rx₀)) o))
    where
      Z = y₀ ⊕ [ sub OS.J ]

      e0 : e₀ ≡ out (just (inj₁ (outerB , opening x₀)))
      e0 = trans (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq) (cong (λ v → out (just (inj₁ (outerB , v)))) (outer-x σy₀ mq))

      eb : e ≡ out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y₀))))
      eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb

      mx′ : Met M (rx₀ ++ r₁ ++ (Z , out (just (inj₁ (outerB , opening x₀)))) ∷ r₂)
      mx′ = subst (λ v → Met M (rx₀ ++ r₁ ++ (Z , v) ∷ r₂)) e0 mx

      mxZ : Met M ((rx₀ ++ r₁) ++ (Z , out (just (inj₁ (outerB , opening x₀)))) ∷ r₂)
      mxZ = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx′

      nod : ∀ {k′ n′} → M k′ (out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) → k′ ≺ Z → instantOf k′ ≡ instantOf Z → ⊥
      nod {k′} mk kZ _ = ≺-irrefl {Z} (≺-trans {Z} {k′} {Z} (outer-before-done (proj₁ (run-row∈ mxZ (∈-++⁺ʳ (rx₀ ++ r₁) (here refl)))) mk) kZ)

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

  -- An outer row lies under the seat of its value's lane.
  seat-⊑ : ∀ r → r ⊑ (ro-at r ⊕ [ ix 1 ])
  seat-⊑ r = sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [] , ⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) [ ix 1 ]

  -- A lane seated at an outer value is subscribed in the value's instant.
  seat-root : ∀ {r a₀ y e} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y e) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
            → rootOf (sub-at xo l) ≡ rootOf r
  seat-root {r} xo l se = let (zs , eq) = subst (r ⊑_) (sym se) (seat-⊑ r) in trans (cong rootOf eq) (rootOf-ext r zs)

  -- The outer's count at a cut ahead of a value the outer keeps its begin
  -- to holds the begin's instant (`begun-at`).  The two equations are
  -- matched in small helpers, so neither abstracts `seat-kept`'s context.
  seat-begun : ∀ {yb r a₀ n₀ rx₀ a′ n′} → σ₁ r (out (instEmit (value a₀) n₀)) → KeepIn T₀ yb r (out (instEmit (value a₀) n₀))
             → (yb ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r))))) ∈ rx₀
             → out (instEmit (value a₀) n₀) ≡ out (instEmit (value a′) n′)
             → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r , out (instEmit (value a′) n′)) ])
             → Met σ₁ (rs₁ ++ [ (r , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf r , suc k)
  seat-begun {yb} {r} {a₀} {n₀} σr kp ybi refl rs₁ pr rσ =
    begun-at {rs₁ = []} rσ bi refl λ z b →
      kp rs₁ [] (subst (λ z′ → Met T₀ (z′ ++ [ (r , out (instEmit (value a₀) n₀)) ])) (sym (++-identityʳ rs₁)) (σ₁-run rσ)) z b
    where
      bi = [ (λ i → i) , (λ { (here ()) ; (there ()) }) ]′ (∈-++⁻ rs₁ (outer-in pr ybi))

  seat-cv : ∀ {yb r a₀ n₀ rx₀ N} → σ₁ r (out (instEmit (value a₀) n₀)) → KeepIn T₀ yb r (out (instEmit (value a₀) n₀))
          → (yb ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r))))) ∈ rx₀ → nameOf r ≡ N
          → ∀ {r′ a′ n′} → σ₁ r′ (out (instEmit (value a′) n′)) → ro-at r ≡ ro-at r′
          → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ])
          → Met σ₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (N , suc k)
  seat-cv {r = r} {rx₀ = rx₀} σr kp ybi refl {r′} σr′ eq = same (ro-inj r r′ eq) σr′
    where
      same : ∀ {r″ a′ n′} → r ≡ r″ → σ₁ r″ (out (instEmit (value a′) n′))
           → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r″ , out (instEmit (value a′) n′)) ])
           → Met σ₁ (rs₁ ++ [ (r″ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf r , suc k)
      same refl σr″ = seat-begun σr kp ybi (InvAt.func I₁ (proj₁ σr) (proj₁ σr″))

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to a row the lane seated at the value reads in its
  -- subscribe burst: at a cut ahead of the value's open, the outer keeps it
  -- (`outer-kept`); past it, the outer's route of the value holds the
  -- burst (`room-tot-at`), its count ahead of the value kept
  -- (`begun-at`).  A timer fires past the burst's instant.
  seat-kept : ∀ {yb r a₀ n₀} → σ₁ r (out (instEmit (value a₀) n₀)) → KeepIn T₀ yb r (out (instEmit (value a₀) n₀))
            → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
            → ∀ {y x} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
            → rootOf y ≡ rootOf (sub-at xo l) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
            → (∀ {hh e′} → BH hh → W⁼ BH (sub-at xo l) e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ y → ⊥) → KeptAt (yb ⊕ [ sub OS.J ]) (y ⊕ [ sub LS.J ])
  seat-kept {yb} {r} {a₀} {n₀} σr kp mb {y} {x} xo l se ys mq nhot rx₀ mx (e , ybi) {e₀} qi at sp t0 with from (lane-reads xo l) | ∈-∃++ qi
  ... | f-timer w iy | _ = timer-later w (trans (sym ys) (cong (_∙ []) iy))
  ... | f-hot bh w′ lt hy iy | _ = ⊥-elim (nhot bh w′ lt hy)
  ... | f-root px _ | r₁ , r₂ , refl = room-opened (rx₀ ++ r₁) mt′ xo l se sy λ oa → split (++⁻ rx₀ oa)
    where
      Z = y ⊕ [ sub LS.J ]
      sy = ⊑-inside px , ys

      mt : Met M ((rx₀ ++ r₁) ++ (Z , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      mt′ : Met M ((rx₀ ++ r₁) ++ (Z , out (just (inj₁ (laneB , x)))) ∷ r₂)
      mt′ = subst (λ v → Met M ((rx₀ ++ r₁) ++ (Z , v) ∷ r₂)) (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq) mt

      eb : e ≡ out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r))))
      eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb

      Zr : rootOf Z ≡ rootOf (r ⊕ [ sub OS.J ])
      Zr = trans (rootOf-ext y [ sub LS.J ]) (trans ys (trans (seat-root xo l se) (sym (rootOf-ext r [ sub OS.J ]))))

      cv : ∀ {r′ a′ n′} → σ₁ r′ (out (instEmit (value a′) n′)) → ro-at r ≡ ro-at r′
         → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ])
         → Met σ₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf Z , suc k)
      cv = seat-cv σr kp (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi) (cong nm (sym (trans Zr (rootOf-ext r [ sub OS.J ]))))

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

      split : Any (OpenMark (ro-at r)) rx₀ ⊎ Any (OpenMark (ro-at r)) r₁ → ⊥
      split (inj₁ oa₀) =
        0≢suc (trans (sym t0) (proj₂ (room-tot-at rx₀ ⊤ mx xo l se sy (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) cv oa₀)))
      split (inj₂ oa₁) with find oa₁
      ... | _ , xi , (_ , r′ , _ , _ , eq , refl) with ro-inj r r′ eq
      ...   | refl = outer-kept σr kp mb (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ˡ xi)))) rx₀ mx (e , ybi) (∈-++⁺ˡ xi) (trans at (cong nm Zr)) sp t0

  -- A LANE'S BEGIN, KEPT BY ITS LANE UP TO A ROW OF IT, KEEPS THE SCAN
  -- COUNTING up to the row: at a cut holding the begin's row, ahead of the
  -- row's, the lane held its route (`kept-past`), which the lanes counter
  -- keeps.
  lane-kept : ∀ {Q a y₀ x yb} (xo : RO Q (out a)) → RV.Lane op Q a y₀ (out x)
            → RV.Lane op Q a yb (out (instEmit (mark begin) (nameOf y₀))) → KeepIn (RV.Lane op Q a) yb y₀ (out x)
            → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf y₀)))))
            → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (yb ⊕ [ sub LS.J ]) (y₀ ⊕ [ sub LS.J ])
  lane-kept {Q} {a} {y₀} {x} {yb} xo l lb kp mb mq rx₀ mx (e , ybi) {e₀} qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl = oc-total Q rx₀ λ (c₀ , oc₀) →
    let Z = y₀ ⊕ [ sub LS.J ]
        nq = nameOf-rl (⊑-snoc⁺ y₀)
        e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq
        eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb
        mt = subst (λ v → Met M ((rx₀ ++ r₁) ++ (Z , v) ∷ r₂)) e0 (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx)
        (lv , cn , nz) = kept-past rx₀ r₁ mt nq xo l ybi (a , yb , xo , cong (yb ⊕ [ sub LS.J ] ,_) eb , lb) kp oc₀
        (z , w , eq) = nonnil r₁ (Z , e₀) r₂
    in lanes-floor-at rx₀ {proj₁ z} {proj₂ z} {w} ⊤ (subst (λ r → Met M (rx₀ ++ r)) eq mx) Z
         (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) lv oc₀ (trans cn (sym nq)) nz (λ _ _ → tt) (λ _ → sp) (lanes-of {St rx₀} t0)

  hot-M : ∀ {h} → Hots env h → Hots env′ h
  hot-M hv = inj₂ (inj₂ (inj₂ (inj₂ hv)))

  -- A source row of the scan lies under no binder's row.
  off-M : ∀ {q e₀} → M q e₀ → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Nl.¬ q ⊑ h
  off-M mq Js aH le = proj₂ ok₃ (hot-M (ann-hot-end eh Js aH)) (InvAt.world I-M mq) (⊑-inside le)

  -- The scan's own subscription lies under no join of a reader of the
  -- flatMap's world: the join would lead the flatMap, or lie under a
  -- binder's end.
  off-P : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
        → ∀ zs → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ (P ⊕ zs)
  off-P Js {h} aH {e₁} w lt zs hz with ⊑-cmp (h ⊕ [ sub e₁ ]) P hz (zs , refl)
  ... | inj₁ hP = off-world (proj₁ ok) w lt (sub-up h p (sub-up h c (sub-up h p₀ (sub-up h p₀₀ hP sub≢ix) sub≢ix) sub≢ix) sub≢ix)
  ... | inj₂ Ph with ⊑-snoc h Ph
  ...   | inj₂ eq  = sub≢ix (sym (⊕-injʳ p₀₀ h eq))
  ...   | inj₁ Ph′ = proj₂ ok (ann-hot-end eh Js aH) (step here⁼ plain-ix)
                       (⊑-inside (⊑-trans {c} (⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))) Ph′))

  -- The outer's end lies under no binder's end.
  off-end : ∀ {w} → σ₁ w end → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-end xw J aE wE = proj₂ (ok-step c ok₀′) (inj₂ (ann-hot-end eh J aE)) (InvAt.world I₁ (proj₁ xw)) (⊑-inside wE)

  -- The lanes' end lies under no binder's end.
  off-σ₃-end : ∀ {w} → σ₃ w end → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-σ₃-end xw J aE wE = proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ (ann-hot-end eh J aE)))) (InvAt.world I₃ (proj₁ xw)) (⊑-inside wE)

  -- A join over a row read one `sub` below `y`, at no binder's end, lies
  -- over `y`.
  join-over : ∀ {h e₁} y {s′ q} → Nl.¬ y ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ q → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ y
  join-over {h} {e₁} y {s′} nh hz yq with ⊑-cmp (h ⊕ [ sub e₁ ]) (y ⊕ [ sub s′ ]) hz yq
  ... | inj₁ a = drop-sub y nh a
  ... | inj₂ b with ⊑-snoc h b
  ...   | inj₁ r  = ⊥-elim (nh (⊑-trans {y} (⊑-snoc⁺ y) r))
  ...   | inj₂ eq = drop-sub y nh (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym eq) (⊑-refl (h ⊕ [ sub e₁ ])))

  p⊑ : p ⊑ (p₀₀ ⊕ [ ix 1 ])
  p⊑ = ⊑-trans {p} (⊑-snoc⁺ p) (⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀)))

  p≺σ₁ : ∀ {r e} → σ₁ r e → p ≺ r
  p≺σ₁ {r} σr = ≼-≺-≺ {p} {c ⊕ [ ix 1 ]} {r} (⊑-≼ (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ c))) (σ₁-after σr)

  -- A join over the seat of an outer value's lane lies over the outer's
  -- row.
  seat-join : ∀ {r x} → σ₁ r (out x) → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁}
            → (h ⊕ [ sub e₁ ]) ⊑ (ro-at r ⊕ [ ix 1 ]) → (h ⊕ [ sub e₁ ]) ⊑ r
  seat-join {r} σr Js aH hs = join-over r (off-σ₁ σr Js aH) hs
    ( ix 1 ∷ ix 0 ∷ ix 1 ∷ []
    , trans (⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) [ ix 1 ]) (sym (⊕-assoc r [ sub (p₀₀ ⊕ [ ix 1 ]) ] (ix 1 ∷ ix 0 ∷ ix 1 ∷ []))))

  -- An outer row before the outer's end lies in the outer's run to it.
  in-ran : ∀ {rs y k x} → Met σ₁ (rs ++ [ (y , end) ]) → σ₁ k (out x) → k ≺ y → (k , out x) ∈ rs
  in-ran {rs} rn σk ky with run-catch rs rn σk tt tt ky
  ... | u , v , e‴ , refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rn (∈-++⁺ˡ (∈-++⁺ʳ u (here refl)))))) (proj₁ σk)
  ...   | refl = ∈-++⁺ʳ u (here refl)

  -- AN OUTER BEGIN THE OUTER KEEPS TO ITS END IS COUNTED BY THE OUTER'S
  -- RUN TO THE END (`begun-at`).
  ran-cov : ∀ {yb y rs} → σ₁ yb (out (instEmit (mark begin) (nameOf y))) → yb ≺ y → KeepIn T₀ yb y end
          → Met σ₁ (rs ++ [ (y , end) ]) → Σ ℕ λ k → cnt rs ≡ (nameOf y , suc k)
  ran-cov {yb} {y} {rs} σyb yby kp rn =
    begun-at {rs₀ = rs} {rs₁ = []} rn (in-ran rn σyb yby) refl
      λ z b → kp rs [] (σ₁-run (subst (λ r → Met σ₁ (r ++ [ (y , end) ])) (sym (++-identityʳ rs)) rn)) z b

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER TO ITS END, KEEPS THE SCAN
  -- COUNTING up to the source's end under the outer's, under a join of a
  -- binder's end: ahead of the closer's `outerDone`, the outer counts it
  -- (`outer-held-at`); past the mark no lane runs or is queued, and the
  -- outer's route stays counted (`end-idle-by`).
  outer-end-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                 → ∀ {yb y s′ q} → σ₁ yb (out (instEmit (mark begin) (nameOf y)))
                 → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y)))))
                 → σ₁ y end → yb ≺ y → KeepIn T₀ yb y end
                 → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end → KeptAt (yb ⊕ [ sub OS.J ]) q
  outer-end-kept Js {h} aH {e₁} w lt {yb} {y} {s′} {q} σyb mb ry yby kp sq hq rq mq rx₀ mx (e , ybi) {e₀} qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl =
    [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hq))
    , (λ nn → nn λ (z , n , mz , zq) → at-mark mz zq) ]′ (done-before-end mq)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (q , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      e0 : e₀ ≡ end
      e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq

      yq : y ⊑ q
      yq = ⊑-trans {y} (⊑-snoc⁺ y) sq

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

      -- Past the mark, the outer's route stays counted.
      past-mark : ∀ a₀ w′ {z n e″} → rx₀ ≡ a₀ ++ (z , e″) ∷ w′ → e″ ≡ out (odx n) → M z (out (odx n)) → z ≺ q → ⊥
      past-mark a₀ w′ {z} {n} eq refl mz zq =
        0≢suc (trans (sym (subst (λ r → tot (St r) ≡ 0) eq t0)) (proj₂ (proj₂ et)))
        where
          x = out (odx n)
          X = (q , end) ∷ r₂
          mt′ : Met M ((a₀ ++ (z , x) ∷ (w′ ++ r₁)) ++ X)
          mt′ = subst (Met M)
                  (trans (++-assoc a₀ ((z , x) ∷ w′) (r₁ ++ X))
                    (trans (cong (λ v → a₀ ++ (z , x) ∷ v) (sym (++-assoc w′ r₁ X))) (sym (++-assoc a₀ ((z , x) ∷ (w′ ++ r₁)) X))))
                  (subst (λ v → Met M ((a₀ ++ (z , x) ∷ w′) ++ r₁ ++ (q , v) ∷ r₂)) e0
                    (subst (λ r → Met M (r ++ r₁ ++ (q , e₀) ∷ r₂)) eq mx))
          et = end-idle-by a₀ mt′ mz zq cvr (idle-at-mark Js aH w lt a₀ mt′ hq ry sq rq) (y , ry , yq) w′ refl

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

  -- A BEGIN KEPT TO A ROW HANDS OFF TO A BEGIN AHEAD OF THE ROW, kept
  -- past it in the row's instant: a cut ahead of the row meets the first,
  -- one past it holds the second.
  keep-join : ∀ {qb qb′ r x x′ q} → M r (out x) → M qb′ (out x′) → qb′ ≺ r → r ≺ q → nameOf r ≡ nameOf q
            → KeptAt qb r → KeptAt qb′ q → KeptAt qb q
  keep-join {qb′ = qb′} {r} {q = q} mr mb′ br rq nr k₁ k₂ rx₀ mx bi {e₀} qi at sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl with run-catch (rx₀ ++ r₁) (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) mr tt tt rq
  ...   | a , b , e″ , eq with ∈-++⁻ rx₀ (subst ((r , e″) ∈_) (sym eq) (∈-++⁺ʳ a (here refl)))
  ...     | inj₂ i = k₁ rx₀ mx bi (∈-++⁺ˡ i) (trans at (sym nr)) sp t0
  ...     | inj₁ i with ∈-∃++ i
  ...       | u , v , refl with run-catch u (subst (Met M) (++-assoc u ((r , e″) ∷ v) _) mx) mb′ tt tt br
  ...         | u₁ , u₂ , e‴ , refl = k₂ _ mx (e‴ , ∈-++⁺ˡ (∈-++⁺ʳ u₁ (here refl))) qi at sp t0

  -- An outer row is shown before the closer's mark.
  shown : ∀ {k x z n} → σ₁ k (out x) → M z (out (odx n)) → Nl.¬ Nl.¬ M (k ⊕ [ sub OS.J ]) (out (OS.g x))
  shown {k} σk mz κ =
    let (z₁ , w₂ , σz₁ , zeq) = close-sent mz
        bz = subst ((k ⊕ [ sub OS.J ]) ≼_) (sym zeq) (≺→≼ {k ⊕ [ sub OS.J ]} {z₁ ⊕ [ sub w₂ ]} (CD.before-done σk (proj₁ σz₁) (_ , refl) OS.J w₂))
    in outer-shown σk (mq′ mz) bz λ (_ , _ , mo , _ , _ , pn) → κ (shown-at (toM mo) (pn refl))

  -- THE OUTER'S BEGIN, KEPT TO A VALUE UNDER A JOIN OF A BINDER'S END,
  -- KEEPS THE SCAN COUNTING up to the source's end under the outer's: the
  -- outer's begin kept to its end, ahead of the value, takes over
  -- (`keep-join`).
  close-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → ∀ {yb r v} → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
             → σ₁ r (out v) → KeepIn T₀ yb r (out v) → (h ⊕ [ sub e₁ ]) ⊑ r
             → ∀ {y s′ q} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → KeptAt (yb ⊕ [ sub OS.J ]) q
  close-kept Js {h} aH {e₁} w lt {yb} {r} {v} mb σr kp hr {y} {s′} {q} ry sq hq rq mq nx rx₀ mx bi qi at sp t0 =
    TO Js aH w lt (join-over y (off-end ry Js aH) hq sq) ry′ lv-end (proj₁ ry)
      (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym (proj₂ yq)) (exI-ext (proj₁ yq) e)))
      λ (yb′ , tb′ , yby′ , ybh′ , kp′) →
        [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hq))
        , (λ nn → nn λ (z , n , mz , zq) →
            at-mark (tb′ , λ {c″} ce → ≼-trans {yb′} {y} {c″} (≺→≼ {yb′} {y} yby′) (proj₂ ry ce)) yby′ ybh′ kp′ mz zq) ]′
        (done-before-end mq)
    where
      Z = h ⊕ [ sub e₁ ]
      yq : y ⊑ q
      yq = ⊑-trans {y} (⊑-snoc⁺ y) sq
      ry′ : rootOf y ≡ rootOf p
      ry′ = trans (sym (rootOf-ext y (proj₁ yq))) (trans (cong rootOf (sym (proj₂ yq))) rq)
      Zr : Z ⊑ (r ⊕ [ sub OS.J ])
      Zr = ⊑-trans {Z} hr (⊑-snoc⁺ r)

      at-mark : ∀ {yb′} → σ₁ yb′ (out (instEmit (mark begin) (nameOf y))) → yb′ ≺ y → yb′ ≺ h → KeepIn T₀ yb′ y end
              → ∀ {z n} → M z (out (odx n)) → z ≺ q → ⊥
      at-mark {yb′} σyb′ yby′ ybh′ kp′ {z} mz zq =
        shown σyb′ mz λ mb′ → shown σr mz λ mr →
          keep-join mr mb′ ybr′ (≼-≺-≺ {r ⊕ [ sub OS.J ]} {z} {q} (≺→≼ {r ⊕ [ sub OS.J ]} {z} (outer-before-done mr mz)) zq)
            (trans (⊑-name Zr) (sym (⊑-name hq)))
            (outer-kept σr kp mb mr) (outer-end-kept Js aH w lt σyb′ mb′ ry yby′ kp′ sq hq rq mq) rx₀ mx bi qi at sp t0
        where
          ybr′ : (yb′ ⊕ [ sub OS.J ]) ≺ (r ⊕ [ sub OS.J ])
          ybr′ = ≺-≼-≺ {yb′ ⊕ [ sub OS.J ]} {h} {r ⊕ [ sub OS.J ]} (past-sub (⊑-snoc⁺ yb′) (≺→≼ {yb′} {h} ybh′) (off-σ₁ σyb′ Js aH))
                   (≺→≼ {h} {r ⊕ [ sub OS.J ]} (≺-≼-≺ {h} {Z} {r ⊕ [ sub OS.J ]} (≺-ext h []) (⊑-≼ Zr)))

  -- THE OUTER'S BEGIN, KEPT TO A VALUE UNDER A JOIN OF A BINDER'S END,
  -- KEEPS THE SCAN COUNTING up to the source's end past the `laneDone` of
  -- the lane seated at the value: by how the source ends.
  seat-end-kept : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → ∀ {yb r v} → σ₁ yb (out (instEmit (mark begin) (nameOf r)))
                → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
                → σ₁ r (out v) → yb ≺ r → KeepIn T₀ yb r (out v) → (h ⊕ [ sub e₁ ]) ⊑ r
                → ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) (ld : RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n)))
                → sub-at xo ld ≡ ro-at r ⊕ [ ix 1 ] → ∀ {q} → (w₀ ⊕ [ ix 0 ]) ≺ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → KeptAt (yb ⊕ [ sub OS.J ]) q
  seat-end-kept Js aH w lt σyb mb σr ybr kp hr xo ld se wq hq rq mq nx with m-rows mq tt
  ... | under {zs} = λ _ _ _ _ _ _ _ → off-P Js aH w lt zs hq
  ... | done {zs = zs} (b-lane σE) = seat-lane-kept Js aH w lt σyb σr ybr kp hr xo ld se σE wq hq rq mq
  ... | done {zs = zs} (b-close {c = c′} σc) =
    let (y , ry , yc) = CD.end-under (proj₁ σc)
    in close-kept Js aH w lt mb σr kp hr ry (⊑-trans {y ⊕ [ sub CD.s₁ ]} yc (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl))) hq rq mq nx

