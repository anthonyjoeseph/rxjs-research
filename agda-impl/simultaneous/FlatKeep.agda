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
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Properties using (++-assoc)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; DenEnv; out; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺-trans; ≺-ext)
open import denotation.Laws.Worlds using (inside-⊑)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; laneB)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; ExI; Ex; exI-root; Sync)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; laneStart)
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
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TakeKit using (ix<last)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; BEx; module Binds; KeptTo; Below; LateCover)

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
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at; ro-row; ro-at; done-ends; done-one; Row; LaneMark; DoneMark; act; OpenMark) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end; odx; y-mark; Last; done-x)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Idle; OuterRan; module OuterRan; outer-ran; end-idle-by; od-one; ⊑-name; ⊑-inst; last-state)
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-floor-at)
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lanes-of; room-tot-at; room-opened; ro-inj; hand-before)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Hand; queued-hand; queued-hand-base; module Hand) renaming (module Base to QB)
  open Lanes {B} op LOwn (LaneMark laneStart) DoneMark act LaneEmit using (oc-total)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts; lane-own-done; sub-past; module CH)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (bh-lh; lane-ok; lane-reads; kept-past; begun-at; outer-cut)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St; Kept; kept-run; own-spent; yO)

  T₀ : EmissionSet (IE A)
  T₀ = enter (ev m trig env₀) (c ⊕ [ ix 1 ])

  -- A projection's rows lie a step above rows of the run, so before what
  -- those lie before.
  bproj-below : ∀ {X} {b} {g : IE X → IE B} {J rx rs H} → BProj b g J rx rs → Below H rx → Below H rs
  bproj-below BProj.[] bl ()
  bproj-below (BProj.keep {y} pr) bl (here refl) = ≺-trans {y} (≺-ext y []) (bl (here refl))
  bproj-below (BProj.keep pr) bl (there i) = bproj-below pr (λ j → bl (there j)) i
  bproj-below (BProj.drop _ pr) bl i = bproj-below pr (λ j → bl (there j)) i

  -- WHAT A BEGIN ROW OF THE SOURCE OWES A SOURCE ROW PAST IT UP TO AN END
  -- `h`: past any cut before `h` holding the begin's row, ahead of the
  -- row's, the scan, at the instant and unspent, counts something.
  KeptAt : Pos → Pos → Pos → Set
  KeptAt qb q h = ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (Σ _ λ e → (qb , e) ∈ rx₀) → Below h rx₀ → ∀ {e₀} → (q , e₀) ∈ rest
              → Flat.at (St rx₀) ≡ nameOf q → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥

  -- What a begin owes a source row it owes every row under it: no other
  -- source row lies on the way.
  -- Two source rows, one over the other, are one row.
  one-row : ∀ {q q′ e₀ e′} → M q e₀ → M q′ e′ → q ⊑ q′ ⊎ q′ ⊑ q → q ≡ q′
  one-row {q} mq mq′ (inj₁ ([] , eq))      = sym (trans eq (⊕-identityʳ q))
  one-row     mq mq′ (inj₁ (_ ∷ _ , refl)) = ⊥-elim (InvAt.flat I-M mq mq′)
  one-row {q′ = q′} mq mq′ (inj₂ ([] , eq)) = trans eq (⊕-identityʳ q′)
  one-row     mq mq′ (inj₂ (_ ∷ _ , refl)) = ⊥-elim (InvAt.flat I-M mq′ mq)

  kept-at : ∀ {qb q e₀ h} → M q e₀ → KeptAt qb q h → ∀ {y} → q ⊑ y → Kept qb y h
  kept-at {q = q} mq kq qy rx₀ mx bi bl {q′} {e′} qi qy′ at sp t0 =
    kq rx₀ mx bi bl (subst (λ z → (z , e′) ∈ _) (sym (one-row mq (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ qi))) (⊑-cmp q q′ qy qy′))) qi)
      (trans at (nameOf-rl qy)) sp t0

  -- A branch's begin of a source row's name before it, and before the
  -- binder's end, which the scan's counters keep up to it.
  Began : Pos → Pos → Set
  Began h q = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) × qb ≺ q × qb ≺ h × KeptAt qb q h

  -- What a source row of the scan owes: such a begin, or an older binder
  -- holding its instant through the end.
  Begun : Pos → Pos → Set
  Begun h q = Began h q ⊎ LateCover eh h (nameOf q)

  ann-early : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Early h
  ann-early Js aH =
    let (w , (zs , eq) , sw) = ann-end (EnvHeld.bound eh Js) aH
    in subst Early (sym eq) (early-inst zs (Held.ends (Bound.held (EnvHeld.bound eh Js)) sw))

  -- THE SCAN'S COUNTERS HOLD A ROUTE FROM ITS BEGIN TO A ROW OF IT, given
  -- the route's own stream keeps the begin up to the row's source row, in
  -- the flatMap's own instant.  One per way a row reaches its begin.
  -- NO LISTED SUBSCRIPTION LIES OVER A ROW UNDER A JOIN OF A BINDER'S
  -- END outside the binder's exemptions: one at or under the join would
  -- follow the flatMap's subscription, which it precedes, and one over the
  -- end is clear of it (`EnvHeld.clear`).
  own-cs-free : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → Real (h ⊕ [ sub e₁ ]) → ∀ {y} → (h ⊕ [ sub e₁ ]) ⊑ y → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
  own-cs-free Js {h} aH {e₁} w lt rz {y} (zs , refl) nx ex =
    let (c , ci , iy , rc) = find ex
    in [ (λ cz → [ (λ ch → nx (exI-root (sym ryh) (EnvHeld.clear eh ci Js aH (⊑-inside ch , trans (sym ryh) rc))))
                 , (λ cZ → past-join ci (subst (Z ⊑_) (sym cZ) (⊑-refl Z))) ]′ (⊑-snoc h cz))
       , past-join ci ]′ (⊑-cmp c Z (inside-⊑ _ _ iy) (zs , refl))
    where
      Z = h ⊕ [ sub e₁ ]

      ryh : rootOf (Z ⊕ zs) ≡ rootOf h
      ryh = trans (rootOf-ext Z zs) (rootOf-ext h [ sub e₁ ])

      past-join : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
      past-join {c} ci zc =
        ≺-irrefl {c} (≺-≼-≺ {c} {Z} {c} (≺-trans {c} {h} {Z} (≺-trans {c} {e₁} {h} (≺-≼-≺ {c} {p} {e₁} (proj₁ (proj₂ fr) ci) (world-after⁼ w (real-last h rz))) lt)
                                                (≺-ext h [])) (⊑-≼ {Z} {c} zc))

  -- A join over the seat of an outer value's lane lies over the outer's
  -- row.
  seat-join : ∀ {r x} → σ₁ r (out x) → ∀ {u} → Hots env u → ∀ {e₁}
            → (u ⊕ [ sub e₁ ]) ⊑ (ro-at r ⊕ [ ix 1 ]) → (u ⊕ [ sub e₁ ]) ⊑ r
  seat-join {r} σr hu hs = join-over r (off-σ₁ʰ σr hu) hs
    ( ix 1 ∷ ix 0 ∷ ix 1 ∷ []
    , trans (⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) [ ix 1 ]) (sym (⊕-assoc r [ sub (p₀₀ ⊕ [ ix 1 ]) ] (ix 1 ∷ ix 0 ∷ ix 1 ∷ []))))

  -- A BEGIN KEPT TO A ROW, AND THE ROW'S BEGIN-LESS KEEP PAST IT TO A
  -- LATER ROW OF ITS INSTANT, KEEP THE BEGIN TO THE LATER ROW: a cut ahead
  -- of the middle row meets the first keep, one past it the second.
  keep-trans : ∀ {qb r x q h} → M r (out x) → r ≺ q → nameOf r ≡ nameOf q → KeptAt qb r h → KeptAt r q h → KeptAt qb q h
  keep-trans {r = r} {q = q} mr rq nr k₁ k₂ rx₀ mx bi bl {e₀} qi at sp t0 = split (∈-∃++ qi) mx qi
    where
      split : ∀ {rest} → (Σ _ λ r₁ → Σ _ λ r₂ → rest ≡ r₁ ++ [ (q , e₀) ] ++ r₂) → Met M (rx₀ ++ rest) → (q , e₀) ∈ rest → ⊥
      split (r₁ , r₂ , refl) mx qi = caught (run-catch (rx₀ ++ r₁) (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) mr tt tt rq)
        where
          pick : ∀ e″ → (r , e″) ∈ rx₀ ⊎ (r , e″) ∈ r₁ → ⊥
          pick e″ (inj₂ i) = k₁ rx₀ mx bi bl (∈-++⁺ˡ i) (trans at (sym nr)) sp t0
          pick e″ (inj₁ i) = k₂ rx₀ mx (e″ , i) bl qi at sp t0

          caught : (Σ _ λ a → Σ _ λ b → Σ _ λ e″ → rx₀ ++ r₁ ≡ a ++ (r , e″) ∷ b) → ⊥
          caught (a , b , e″ , eq) = pick e″ (∈-++⁻ rx₀ (subst ((r , e″) ∈_) (sym eq) (∈-++⁺ʳ a (here refl))))

  -- THE BASE OF A QUEUED LANE'S CHAIN (`LaneChain.Chains.base`), and the
  -- `laneDone` it reads before its end.
  module Queue {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]) where
    opaque
      B₀ : CH.Base op (sub-at xo l)
      B₀ = CH.base op xo l ns

      B₀-is : B₀ ≡ CH.base op xo l ns
      B₀-is = refl

    q₀ c₀ : Pos
    q₀ = CH.Base.q₀ B₀
    c₀ = CH.Base.c₀ B₀

    a₀ : A
    a₀ = CH.Base.a₀ B₀

    x₀ : RO q₀ (out a₀)
    x₀ = CH.Base.x₀ B₀

    l₀ : RV.Lane op q₀ a₀ c₀ end
    l₀ = CH.Base.l₀ B₀

    -- Opaque: a position computed from it would otherwise run the chain.
    opaque
      E : Σ Pos λ w → Σ ℕ λ kd → Σ Pos λ n → RV.Lane op q₀ a₀ (w ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n)) × c₀ ≡ w ⊕ [ last ]
      E = lane-end-at x₀ l₀

    w₀ n₀ : Pos
    w₀ = proj₁ E
    n₀ = proj₁ (proj₂ (proj₂ E))

    kd₀ : ℕ
    kd₀ = proj₁ (proj₂ E)

    ld₀ : RV.Lane op q₀ a₀ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd₀)) n₀))
    ld₀ = proj₁ (proj₂ (proj₂ (proj₂ E)))

    ce : c₀ ≡ w₀ ⊕ [ last ]
    ce = proj₂ (proj₂ (proj₂ (proj₂ E)))

    runs₀ : RV.Runs op q₀
    runs₀ = CH.runs-of op (proj₂ (CH.bounded op xo l ns)) ld₀

    uncut₀ : ∀ {k′} → Nl.¬ RV.CutAt op q₀ k′
    uncut₀ = CH.uncut-of op (proj₂ (CH.bounded op xo l ns))

    -- The base's `laneDone` precedes its end, which the chain lies under.
    before₀ : (w₀ ⊕ [ ix 0 ]) ≺ sub-at xo l
    before₀ = ≺-≼-≺ {w₀ ⊕ [ ix 0 ]} {c₀} {sub-at xo l} (subst ((w₀ ⊕ [ ix 0 ]) ≺_) (sym ce) (ix<last w₀))
                (⊑-≼ (CH.chain-⊑ (CH.Base.chain B₀)))

    -- THE QUEUED LANE KEEPS THE BASE'S BEGIN, KEPT TO ITS `laneDone`, UP
    -- TO ITS ROW: a cut holding the hand-off at the base's `laneDone`
    -- (`queued-hand`) leaves its routes held (`hand-before`); one ahead of
    -- it is the base's keep (`lane-kept`).
    queue-kept : ∀ {wb h} → RV.Lane op q₀ a₀ wb (out (instEmit (mark begin) (nameOf (w₀ ⊕ [ ix 0 ]))))
               → KeptTo (RV.Lane op q₀ a₀) wb (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd₀)) n₀)) h
               → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf (w₀ ⊕ [ ix 0 ]))))))
               → M ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark (laneDone kd₀)) n₀))))
               → Sync (sub-at xo l) y → Nl.¬ Ex cs (y ⊕ [ sub LS.J ])
               → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (wb ⊕ [ sub LS.J ]) (y ⊕ [ sub LS.J ]) h
    done-at : ∀ {B′ : CH.Base op (sub-at xo l)} → B′ ≡ B₀ → ∀ {y′ kd n}
            → RV.Lane op (CH.Base.q₀ B′) (CH.Base.a₀ B′) y′ (out (instEmit (mark (laneDone kd)) n)) → y′ ≡ w₀ ⊕ [ ix 0 ]
    done-at refl ld = done-one x₀ ld ld₀

    -- The body of `queue-kept`, with the lane's row located.
    queue-at : ∀ {wb h} → RV.Lane op q₀ a₀ wb (out (instEmit (mark begin) (nameOf (w₀ ⊕ [ ix 0 ]))))
             → KeptTo (RV.Lane op q₀ a₀) wb (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd₀)) n₀)) h
             → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf (w₀ ⊕ [ ix 0 ]))))))
             → M ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark (laneDone kd₀)) n₀))))
             → Sync (sub-at xo l) y → Nl.¬ Ex cs (y ⊕ [ sub LS.J ])
             → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → ∀ rx₀ r₁ r₂ {e₀} → Met M (rx₀ ++ r₁ ++ (y ⊕ [ sub LS.J ] , e₀) ∷ r₂) → (Σ _ λ e → (wb ⊕ [ sub LS.J ] , e) ∈ rx₀) → Below h rx₀
             → Flat.at (St rx₀) ≡ nameOf (y ⊕ [ sub LS.J ]) → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥
    queue-at lb kp mb md sy nx mq rx₀ r₁ r₂ {e₀} mx bi bl at sp t0 = handed (queued-hand (rx₀ ++ r₁) mt xo l ns sy nx) (trans (queued-hand-base (rx₀ ++ r₁) mt xo l ns sy nx) (sym B₀-is))
      where
        mt : Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
        mt = subst (λ ev → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , ev) ∷ r₂))
               (InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq)
               (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx)

        -- The hand-off passed as a variable: its fields do not unfold.
        handed : (H : Hand (rx₀ ++ r₁) (sub-at xo l) (y ⊕ [ sub LS.J ])) → QB.base (Hand.base H) ≡ B₀ → ⊥
        handed H eb =
          [ ahead , hand-before rx₀ r₁ mt H sp t0 ]′ (++-split′ rx₀ r₁ (Hand.r₁ H) (Hand.d H , out (Hand.xd H)) (Hand.r₂ H) (Hand.split H))
          where
            module Hd = Hand H

            dq : Hd.d ≡ (w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ]
            dq = trans (QB.at₀ Hd.base) (cong (_⊕ [ sub LS.J ]) (done-at eb (QB.ld₀ Hd.base)))

            ahead : (Σ (List Row) λ m → Hd.r₁ ≡ rx₀ ++ m × r₁ ≡ m ++ (Hd.d , out Hd.xd) ∷ Hd.r₂) → ⊥
            ahead (m , _ , e₂) =
              lane-kept x₀ ld₀ lb kp mb md rx₀ mx bi bl
                (∈-++⁺ˡ (subst (λ r → ((w₀ ⊕ [ ix 0 ]) ⊕ [ sub LS.J ] , out Hd.xd) ∈ r) (sym e₂)
                   (∈-++⁺ʳ m (subst (λ k → (k , out Hd.xd) ∈ ((Hd.d , out Hd.xd) ∷ Hd.r₂)) dq (here refl)))))
                (trans at (cong (λ i → nm (i ∙ [])) (trans (sym Hd.d-inst) (cong instantOf dq)))) sp t0

    queue-kept lb kp mb md sy nx mq rx₀ mx bi bl qi at sp t0 with ∈-∃++ qi
    ... | r₁ , r₂ , refl = queue-at lb kp mb md sy nx mq rx₀ r₁ r₂ mx bi bl at sp t0
