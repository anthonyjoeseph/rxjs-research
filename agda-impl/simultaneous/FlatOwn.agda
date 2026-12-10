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
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-∃++; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁻)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _∸_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; empty; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; instant; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; hot; enter; Proper; DenEnv; out; end; _≺_; _≼_)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB; isZero)
open import simultaneous.Relations using (Met)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; exI-root; nameOf; nm; cnt)
open import simultaneous.AnnHolds using (unflat)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.TakeKit using (ix<last)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; over; stop; outerDone; outerOpen; outerClose; laneStart; burstEnd;
  subscribed; completed)
open import simultaneous.ScanAbove using (begun-cases; stopped-cases; quiet-keeps; Keeps; cut-keeps; unpark-keeps)
open import simultaneous.FlatLanes using (bump-sp; BProj)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.HeldRead using (ann-end)
open import simultaneous.Routed using (Valued; opos)
open import simultaneous.HeldBase using (Bound)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldComb using (ev; init; past; outRows; Laid; laid; ended; laid-in; lay)
open import simultaneous.FlatSim using (react-sent; tot)
open import simultaneous.EndDrop using (sent-opens)
open import simultaneous.FlatKept using (module KeptComb)
open import simultaneous.FlatBegun using (module CombBegun; eh-there)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done; open-mark; open-value)
open import simultaneous.CombSent using (Closing; closing-mark; closing-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.RealView using (join-end)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst; empty-row)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot; bproj-in)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneHelp using (nonnil; open-begin; timer-later)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub≢last; sub-up; reader-moves)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnD; BEx; Leaves; lv-out; lv-end; ann-hot-end; root-inst;
  fresh-adm; sandwich; binder; module Binds)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; react; combined; Out; onMark; anew; share; Input; opening)

-- A row below a step lies below what the step hangs on, unless it hangs
-- on the step's own row.
drop-sub : ∀ {h e₁} y₀ {l} → Nl.¬ y₀ ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ l ]) → (h ⊕ [ sub e₁ ]) ⊑ y₀
drop-sub {h} y₀ nh hz with ⊑-snoc y₀ hz
... | inj₁ h0 = h0
... | inj₂ eq = ⊥-elim (nh (subst (y₀ ⊑_) (⊕-injˡ y₀ h (sym eq)) (⊑-refl y₀)))

-- Rows sharing a root share an instant.
inst-root : ∀ {a b} → rootOf a ≡ rootOf b → instant a ≡ instant b
inst-root {_ ∙ _} {_ ∙ _} refl = refl

-- A row between two rows of one instant is of that instant.
root-mid : ∀ {a b c} → a ≺ b → b ≺ c → rootOf c ≡ rootOf a → rootOf b ≡ rootOf a
root-mid {a} {b} {c} ab bc ca = root-inst {b} {a} (sandwich {a} {b} {c} ab bc (inst-root {c} {a} ca))

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

vis-lv : ∀ {B} {e : _} → Leaves {B} e → Visible e
vis-lv (lv-out _) = tt
vis-lv lv-end     = tt

shuts-of : ∀ {B} {x : IE B} → Opens x → Shuts x
shuts-of o-value = s-value
shuts-of o-done  = s-done

-- A closing row opens nothing.
closing-opens : ∀ {B} {x : IE B} → Closing x → Opens x → ⊥
closing-opens cl o-value = closing-value cl
closing-opens cl o-done  = closing-mark cl (λ ()) (λ ())

-- THE TRIGGER OWNS WHAT ITS SOURCE OWNS: its visible rows are its second
-- lane's, the source, subscribed at `s₁`, and a reader of the flatMap's
-- world joined above a source row is a reader of the source's world: the
-- join lies under no hot row, the empty's end being the trigger's own.
module TrigOwn (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
               (g : GoodEnv env) (ok : Ok (Hots env) p) (ep : Early p) (eh : EnvHeld ρ env cs) (fr : Fresh eh p) where
  open Trig m ρ s env cs p g ok ep (fresh-adm eh) fr
  open Spots p

  module Ct = Cat G P cb Bk sb≺cb q₁≺cb e₁≺cb (λ y → world-after (InvAt.world I₁ y) (InvAt.real I₁ y)) (λ y → proj₂ (InvAt.pinned I₁ y))

  rw : ∀ {y e} → Leaves e → Ct.C y e → Ct.In y e
  rw (lv-out _) x = Ct.row x
  rw lv-end     x = Ct.end-row x

  rs₁ : rootOf s₁ ≡ rootOf p
  rs₁ = trans (cong rootOf eq-s₁) (rootOf-ext p (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []))

  own : OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → Own eh Ct.C p
  own od Js {h} aH {e₁} w lt {y} {e} hy ry lv x nx κ =
    od s₁ ok₁ fr₁ ep₁ Js aH w₁ lt hy (trans ry (sym rs₁)) lv y₁ nx λ (yb , xb , yby , ybh , kp) →
      κ (yb , Ct.lift xb , yby , ybh , λ r₁ r₂ mt → kp r₁ r₂ (Ct.back mt))
    where
      y₁ = rw lv x
      hv : Hots env h
      hv = ann-hot-end eh Js aH
      wj : W (Hots env) p (h ⊕ [ sub e₁ ])
      wj = join (inj₁ hv) w lt
      rp = proj₁ ok

      off : ∀ {v} → W (Hots env) p v → Nl.¬ (h ≡ v)
      off v refl = proj₂ ok hv v (⊑-inside (⊑-refl h))

      w₁₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁₁) plain-last

      -- The join lies under nothing below the empty's end.
      under-e : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ ((p ⊕ [ ix 1 ]) ⊕ [ last ]))
      under-e he = off-world rp w lt (sub-up h p (sub-up h (p ⊕ [ ix 1 ]) he sub≢last) sub≢ix)

      nh : ∀ {h′} → Hots env′ h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh (inj₁ (_ , x₀)) le = under-e (subst ((h ⊕ [ sub e₁ ]) ⊑_) (empty-row m env (p ⊕ [ ix 1 ]) (proj₁ x₀)) le)
      nh (inj₂ hv′)      le = proj₂ ok hv′ wj (⊑-inside le)

      nr : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ s₁)
      nr hs with ⊑-snoc cb hs
      ... | inj₂ eq = sub≢ix (⊕-injʳ h cb eq)
      ... | inj₁ hc with ⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc
      ...   | inj₂ eq = off wₑ (⊕-injˡ h ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)
      ...   | inj₁ he = under-e he

      w₁ : W⁼ (Hots env′) s₁ e₁
      w₁ with reader-moves (inW (InvAt.world I₁ y₁)) hy nh
      ... | inj₁ hs = ⊥-elim (nr hs)
      ... | inj₂ v  = v

own-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
            → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
            → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
              OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
            → Own eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                            ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                     p
own-trigger nothing  ρ s env cs p g ok ep eh fr od = TrigOwn.own nothing ρ s env cs p g ok ep eh fr od
own-trigger (just n) ρ s env cs p g ok ep eh fr od = TrigOwn.own (just n) ρ s env cs p g ok ep eh fr od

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
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at; ro-row; ro-at; done-ends; LaneMark; DoneMark; act; OpenMark) renaming (Own to LOwn)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at; LaneEmit)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under; lane-before-end)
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
      jw with ⊑-snoc w₀ (subst (j ⊑_) ce Ft.under₀)
      ... | inj₁ le = le
      ... | inj₂ eq = ⊥-elim (ne Ft.x₀ Ft.l₀ (subst (_⊑ j) (sym (trans ce (sym eq))) (⊑-refl j)))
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
    -- The outer's begin, up to the source's end past the outer's end.
    outer-end-kept : ∀ {yb y s′ q} → σ₁ yb (out (instEmit (mark begin) (nameOf y))) → σ₁ y end → yb ≺ y → KeepIn T₀ yb y end
                   → (y ⊕ [ sub s′ ]) ⊑ q → rootOf q ≡ rootOf p → M q end → KeptAt (yb ⊕ [ sub OS.J ]) q

    -- The outer's begin, kept to an outer value, up to a row of the lane
    -- seated at the value, read in its subscribe burst off a binder's row.
    seat-hot-kept : ∀ {yb r a₀ n₀} → σ₁ r (out (instEmit (value a₀) n₀)) → KeepIn T₀ yb r (out (instEmit (value a₀) n₀))
                  → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
                  → ∀ {y x} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
                  → rootOf y ≡ rootOf (sub-at xo l) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
                  → ∀ {hh e′} → BH hh → W⁼ BH (sub-at xo l) e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ y → instant y ≡ instant hh
                  → KeptAt (yb ⊕ [ sub OS.J ]) (y ⊕ [ sub LS.J ])

    -- The outer's begin, kept to an outer value, up to the source's end
    -- past the `laneDone` of the lane seated at the value.
    seat-end-kept : ∀ {yb r v q} → σ₁ yb (out (instEmit (mark begin) (nameOf r))) → σ₁ r (out v) → yb ≺ r → KeepIn T₀ yb r (out v)
                  → ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) (ld : RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n)))
                  → sub-at xo ld ≡ ro-at r ⊕ [ ix 1 ] → (w₀ ⊕ [ ix 0 ]) ≺ q → rootOf q ≡ rootOf p → M q end → KeptAt (yb ⊕ [ sub OS.J ]) q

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
    -- down a chain from it.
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

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to the value's row: at a cut holding the begin's row, ahead
  -- of the value's, the outer's count holds the instant (`begun-at`), and
  -- the scan's outer counter with it (`outer-held-at`).
  outer-kept : ∀ {yb y₀ x₀} → σ₁ y₀ (out x₀) → KeepIn T₀ yb y₀ (out x₀)
             → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y₀)))))
             → ∀ {x′} → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′)))) → KeptAt (yb ⊕ [ sub OS.J ]) (y₀ ⊕ [ sub OS.J ])
  outer-kept {yb} {y₀} {x₀} σy₀ kp mb mq rx₀ mx (e , ybi) {e₀} qi _ sp t0 with outer-sent mq
  ... | c′ , w , x , σc , refl , qc with ⊕-injˡ y₀ c′ qc
  ...   | refl with InvAt.func I₁ (proj₁ σy₀) (proj₁ σc)
  ...     | refl with ∈-∃++ qi
  ...       | r₁ , r₂ , refl =
    let (rs₀ , pr₀ , rs₁ , rσ) = outer-cut rx₀ r₁ mx′ σy₀
        bi = outer-in pr₀ (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)
        (k , cov) = begun-at rσ bi refl λ z b → kp rs₀ rs₁ (σ₁-run (subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ)) z b
        (_ , _ , o) = outer-held-at rx₀ ⊤ mx Z (λ i → met-before (rx₀ ++ r₁) mxZ (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) nod rs₀ pr₀
                        (trans cov (cong (_, suc k) (sym (nameOf-rl (⊑-snoc⁺ y₀)))))
    in 0≢suc (trans (sym t0) (cong (λ n′ → n′ + Flat.lanes (St rx₀) + Flat.held (St rx₀) + Flat.parked (St rx₀)) o))
    where
      Z = y₀ ⊕ [ sub OS.J ]

      e0 : e₀ ≡ out (just (inj₁ (outerB , opening x₀)))
      e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq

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

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to a row the lane seated at the value reads in its
  -- subscribe burst: at a cut ahead of the value's open, the outer keeps it
  -- (`outer-kept`); past it, the outer's route of the value holds the
  -- burst (`room-tot-at`), its count ahead of the value kept
  -- (`begun-at`).  A timer fires past the burst's instant.
  seat-kept : ∀ {yb r a₀ n₀} → σ₁ r (out (instEmit (value a₀) n₀)) → KeepIn T₀ yb r (out (instEmit (value a₀) n₀))
            → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
            → ∀ {y x} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
            → rootOf y ≡ rootOf (sub-at xo l) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (yb ⊕ [ sub OS.J ]) (y ⊕ [ sub LS.J ])
  seat-kept {yb} {r} {a₀} {n₀} σr kp mb {y} {x} xo l se ys mq rx₀ mx (e , ybi) {e₀} qi at sp t0 with from (lane-reads xo l) | ∈-∃++ qi
  ... | f-timer w iy | _ = timer-later w (trans (sym ys) (cong (_∙ []) iy))
  ... | f-hot bh w′ lt hy iy | _ = seat-hot-kept σr kp mb xo l se ys mq bh w′ lt hy iy rx₀ mx (e , ybi) qi at sp t0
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
      cv {r′} σr′ eq rs₁ pr rσ with ro-inj r r′ eq
      ... | refl with InvAt.func I₁ (proj₁ σr) (proj₁ σr′)
      ...   | refl =
        let bi = [ (λ i → i) , (λ { (here ()) ; (there ()) }) ]′
                   (∈-++⁻ rs₁ (outer-in pr (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)))
            (k , cov) = begun-at {rs₁ = []} rσ bi refl λ z b →
                          kp rs₁ [] (subst (λ z′ → Met T₀ (z′ ++ [ (r , out (instEmit (value a₀) n₀)) ])) (sym (++-identityʳ rs₁)) (σ₁-run rσ)) z b
        in k , trans cov (cong (_, suc k) (cong nm (sym (trans Zr (rootOf-ext r [ sub OS.J ])))))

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

  -- AN OUTER BEGIN BEFORE A BINDER'S END, OF THE INSTANT OF THE SCAN'S
  -- SOURCE'S END, IS SHOWN BEFORE THAT END: the closer's `outerDone`,
  -- before the end, follows every outer row's showing.
  shown-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
            → ∀ {yb nb q} → σ₁ yb (out (instEmit (mark begin) nb)) → nb ≡ nameOf q → yb ≺ h → (h ⊕ [ sub e₁ ]) ⊑ q → M q end
            → KeptAt (yb ⊕ [ sub OS.J ]) q → Nl.¬ Nl.¬ Begun h q
  shown-end Js {h} aH {e₁} w lt {yb} {q = q} σyb nq ybh hz mq kq κ =
    [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hz))
    , (λ nn → nn λ (z , n , mz , zq) →
        let (z₁ , w₂ , σz₁ , zeq) = close-sent mz
            bz : (yb ⊕ [ sub OS.J ]) ≼ z
            bz = subst ((yb ⊕ [ sub OS.J ]) ≼_) (sym zeq)
                   (≺→≼ {yb ⊕ [ sub OS.J ]} {z₁ ⊕ [ sub w₂ ]} (CD.before-done σyb (proj₁ σz₁) (n , refl) OS.J w₂))
        in outer-shown σyb (mq′ mz) bz λ (_ , _ , mo , _ , _ , pn) →
        κ ( yb ⊕ [ sub OS.J ] , outerB
          , subst (λ x → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) x))))) nq (shown-at (toM mo) (pn refl))
          , ≼-≺-≺ {yb ⊕ [ sub OS.J ]} {z} {q} bz zq , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH) , kq)) ]′
    (done-before-end mq)

  -- THE SCAN'S SOURCE, ENDING UNDER A READING OF THE OUTER'S END UNDER A
  -- JOIN OF A BINDER'S END in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: the join lies over the outer's end,
  -- which the trigger owns; the closer's `outerDone`, before the source's
  -- end, shows the outer's begin.
  outer-end-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                  → ∀ {y s′ q} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  outer-end-begun Js {h} aH {e₁} w lt {y} {s′} {q} ry sq hz rq mq nx κ =
    let yq : y ⊑ q
        yq = ⊑-trans {y} (⊑-snoc⁺ y) sq
        ry′ : rootOf y ≡ rootOf p
        ry′ = trans (sym (rootOf-ext y (proj₁ yq))) (trans (cong rootOf (sym (proj₂ yq))) rq)
    in TO Js aH w lt (join-over y (off-end ry Js aH) hz sq) ry′ lv-end (proj₁ ry)
         (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym (proj₂ yq)) (exI-ext (proj₁ yq) e)))
         λ (yb , tb , yby , ybh , kp) →
       let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y)))
           σyb = tb , λ {c″} ce → ≼-trans {yb} {y} {c″} (≺→≼ {yb} {y} yby) (proj₂ ry ce)
       in shown-end Js aH w lt {yb} σyb (sym (nameOf-rl yq)) ybh hz mq (outer-end-kept σyb ry yby kp sq rq mq) κ

  -- THE CLOSER'S READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the closer ends under the outer's end.
  own-close-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → ∀ {c′ w′} → σ₂ c′ end → ∀ zs → (h ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-close-end Js aH w lt {c′} σc zs hz rq mq nx =
    let (y , ry , yc) = CD.end-under (proj₁ σc)
    in outer-end-begun Js aH w lt ry (⊑-trans {y ⊕ [ sub CD.s₁ ]} yc (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl))) hz rq mq nx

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

  -- A LANE'S BEGIN BEFORE A LANES' END AND A BINDER'S END IS SHOWN BEFORE
  -- THE SOURCE'S END UNDER A JOIN OF THAT END: the source ends past the
  -- lanes' reader's end (`lane-before-end`), never at the scan's own
  -- subscription's end.
  lane-begin-end : ∀ {Q a′ wb n E} (xo : RO Q (out a′)) → RV.Runs op Q → RV.Lane op Q a′ wb (out (instEmit (mark begin) n))
                 → Nl.¬ RV.CutAt op Q E → σ₃ E end → wb ≺ E
                 → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h → wb ≺ h
                 → ∀ {q} → (h ⊕ [ sub e₁ ]) ⊑ q → n ≡ nameOf q → M q end → KeptAt (wb ⊕ [ sub LS.J ]) q → Nl.¬ Nl.¬ Begun h q
  lane-begin-end {wb = wb} {E = E} xo rn lb nc σc wE Js {h} aH {e₁} w lt wbh {q} hq nq mq kq κ =
    lane-before-end mq nu σb yk λ (z , e″ , mz , zq , pr) →
      κ ( wb ⊕ [ sub LS.J ] , laneB
        , subst (λ k → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) k))))) nq (shown-at mz (pr refl))
        , subst (_≺ q) (proj₁ (pr refl)) zq , past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {h} wbh) (off-lane xo lb Js aH) , kq )
    where
      σb : σ₃ wb (out (instEmit (mark begin) _))
      σb = σ₃-before xo rn lb nc wE σc (λ ())

      nu : ∀ zs → q ≡ (P ⊕ zs) ⊕ [ last ] → ⊥
      nu zs eq = off-P Js aH w lt (zs ++ [ last ]) (subst ((h ⊕ [ sub e₁ ]) ⊑_) (trans eq (⊕-assoc P zs [ last ])) hq)

      yk : ∀ {k} → σ₃ k end → (wb ⊕ [ sub LS.J ]) ≺ k
      yk σk = subst ((wb ⊕ [ sub LS.J ]) ≺_) (end-uniq I₃ (proj₁ σc) (proj₁ σk))
                (past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {E} wE) (unflat I₃ (proj₁ σb) (proj₁ σc) wE))

  -- How a lane whose `laneDone` lies under a join of a binder's end
  -- reaches its begin: seated at its value under the join, or subscribed
  -- in the join's reader's world.
  Seat : ∀ {Q a′ k e} → RO Q (out a′) → RV.Lane op Q a′ k e → Pos → Pos → Set
  Seat {Q} xo l h e₁ = (sub-at xo l ≡ Q ⊕ [ ix 1 ] × (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l) ⊎ W⁼ BH (sub-at xo l) e₁

  -- A LANE'S `laneDone` UNDER A JOIN OF A BINDER'S END, before a lanes'
  -- end, LEAVES THE SOURCE'S END FOLLOWING A BRANCH'S BEGIN BEFORE THE
  -- END: seated, the join lies over its outer value, whose begin is shown
  -- before the end; else its `laneDone` owns its begin.
  done-end : ∀ {Q a′ w₀ kd n E} (xo : RO Q (out a′)) → RV.Runs op Q
           → (ld : RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))) → Nl.¬ RV.CutAt op Q E → σ₃ E end
           → (w₀ ⊕ [ ix 0 ]) ≺ E
           → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
           → (h ⊕ [ sub e₁ ]) ⊑ w₀ → Seat xo ld h e₁ → ∀ {q} → (w₀ ⊕ [ ix 0 ]) ≺ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p
           → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  done-end {Q} {w₀ = w₀} {E = E} xo rn ld nc σc wE Js {h} aH {e₁} w lt hz st {q} wq hq rq mq nx = go st
    where
      sq : sub-at xo ld ≺ q
      sq = ≺-trans {sub-at xo ld} {w₀ ⊕ [ ix 0 ]} {q} (sub-past xo ld) wq
      ps : p ≺ sub-at xo ld
      ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo ld} (⊑-≼ p⊑) (sub-late xo ld)
      ry₀ : rootOf (w₀ ⊕ [ ix 0 ]) ≡ rootOf p
      ry₀ = root-mid {p} {w₀ ⊕ [ ix 0 ]} {q} (≺-trans {p} {sub-at xo ld} {w₀ ⊕ [ ix 0 ]} ps (sub-past xo ld)) wq rq
      hz₀ : (h ⊕ [ sub e₁ ]) ⊑ (w₀ ⊕ [ ix 0 ])
      hz₀ = ⊑-trans {h ⊕ [ sub e₁ ]} hz (⊑-snoc⁺ w₀)

      go : Seat xo ld h e₁ → Nl.¬ Nl.¬ Begun h q
      go (inj₁ (se , hs)) with ro-row xo
      ... | r , _ , σr , eQ = λ κ →
        let se′ : sub-at xo ld ≡ ro-at r ⊕ [ ix 1 ]
            se′ = trans se (cong (_⊕ [ ix 1 ]) eQ)
            hr : (h ⊕ [ sub e₁ ]) ⊑ r
            hr = seat-join σr Js aH (subst ((h ⊕ [ sub e₁ ]) ⊑_) se′ hs)
            rq′ : rootOf r ≡ rootOf q
            rq′ = trans (root-mid {p} {r} {q} (p≺σ₁ σr) (≼-≺-≺ {r} {sub-at xo ld} {q} (⊑-≼ (subst (r ⊑_) (sym se′) (seat-⊑ r))) sq) rq) (sym rq)
        in TO Js aH w lt hr (trans rq′ rq) (lv-out s-value) (proj₁ σr) (λ e → nx (exI-root rq′ e)) λ (yb , tb , ybr , ybh , kp) →
           let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf r)))
               σyb = tb , λ {c′} ce → ≼-trans {yb} {r} {c′} (≺→≼ {yb} {r} ybr) (proj₂ σr ce)
           in shown-end Js aH w lt σyb (cong nm rq′) ybh hq mq (seat-end-kept σyb σr ybr kp xo ld se′ wq rq mq) κ
      go (inj₂ w′) κ =
        lane-own-done xo ld Js aH w′ lt hz₀ (trans ry₀ (sym (root-mid {p} {sub-at xo ld} {w₀ ⊕ [ ix 0 ]} ps (sub-past xo ld) ry₀))) ld
          (λ e → nx (exI-root (trans ry₀ (sym rq)) e))
          λ (wb , lb , wby , wbh , kp) →
            lane-begin-end xo rn lb nc σc (≺-trans {wb} {w₀ ⊕ [ ix 0 ]} {E} wby wE) Js aH w lt wbh hq (cong nm (trans ry₀ (sym rq))) mq
              (lane-end-kept xo rn lb ld wby kp nc σc wE wq rq mq) κ

  -- A LANE ENDING THE LANES, ITS `laneDone` UNDER A JOIN OF A BINDER'S
  -- END in the flatMap's own instant, LEAVES THE SOURCE'S END FOLLOWING A
  -- BRANCH'S BEGIN BEFORE THE END: the lane is seated at an outer value
  -- under the join, or subscribed in the join's reader's world, or queued
  -- down a chain from one that is (`queue-base`).
  own-lane-done : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Runs op Q → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
                → σ₃ (w₀ ⊕ [ last ]) end → Nl.¬ RV.CutAt op Q (w₀ ⊕ [ last ])
                → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → (h ⊕ [ sub e₁ ]) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  own-lane-done {Q} {w₀ = w₀} xo rn ld σc nc Js {h} aH {e₁} w lt hz {q} qw rq mq nx =
    [ seat (sub-at xo ld ≟ᵖ (Q ⊕ [ ix 1 ])) , (λ w′ → at xo rn ld nc (inj₂ w′) hz wE wq) ]′ (reader-moves (inW (lane-reads xo ld)) hz₀ nh)
    where
      hz₀ : (h ⊕ [ sub e₁ ]) ⊑ (w₀ ⊕ [ ix 0 ])
      hz₀ = ⊑-trans {h ⊕ [ sub e₁ ]} hz (⊑-snoc⁺ w₀)
      hq : (h ⊕ [ sub e₁ ]) ⊑ q
      hq = ⊑-trans {h ⊕ [ sub e₁ ]} hz (⊑-trans {w₀} (⊑-snoc⁺ w₀) qw)
      nh : ∀ {h′} → BH h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh b le = proj₂ ok (bh-env b) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le)
      wE : (w₀ ⊕ [ ix 0 ]) ≺ (w₀ ⊕ [ last ])
      wE = ix<last w₀
      wq : (w₀ ⊕ [ ix 0 ]) ≺ q
      wq = ≺-≼-≺ {w₀ ⊕ [ ix 0 ]} {w₀ ⊕ [ last ]} {q} wE (⊑-≼ qw)

      at : ∀ {Q′ a″ w′ kd′ n′} (x : RO Q′ (out a″)) → RV.Runs op Q′
         → (l′ : RV.Lane op Q′ a″ (w′ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd′)) n′))) → Nl.¬ RV.CutAt op Q′ (w₀ ⊕ [ last ])
         → Seat x l′ h e₁ → (h ⊕ [ sub e₁ ]) ⊑ w′ → (w′ ⊕ [ ix 0 ]) ≺ (w₀ ⊕ [ last ]) → (w′ ⊕ [ ix 0 ]) ≺ q → Nl.¬ Nl.¬ Begun h q
      at x r l′ nc′ st hz′ wE′ wq′ = done-end x r l′ nc′ σc wE′ Js aH w lt hz′ st wq′ hq rq mq nx

      seat : Nl.Dec (sub-at xo ld ≡ Q ⊕ [ ix 1 ]) → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo ld → Nl.¬ Nl.¬ Begun h q
      seat (Nl.yes se) hs = at xo rn ld nc (inj₁ (se , hs)) hz wE wq
      seat (Nl.no ns)  hs =
        at B.x₀ B.runs₀ B.ld₀ B.uncut₀
          ([ (λ hs′ → [ (λ se → inj₁ (se , hs′)) , (λ nj → ⊥-elim (nj hs′)) ]′ B.how₀) , inj₂ ]′
            (reader-moves (inW (lane-reads B.x₀ B.ld₀)) (⊑-trans {h ⊕ [ sub e₁ ]} B.under₀ (⊑-snoc⁺ B.w₀)) nh))
          B.under₀ (≺-trans {B.w₀ ⊕ [ ix 0 ]} {w₀ ⊕ [ ix 0 ]} {w₀ ⊕ [ last ]} wb wE) (≺-trans {B.w₀ ⊕ [ ix 0 ]} {w₀ ⊕ [ ix 0 ]} {q} wb wq)
        where
          module B = Based (queue-base xo ld ns hs (off-join Js aH))
          wb : (B.w₀ ⊕ [ ix 0 ]) ≺ (w₀ ⊕ [ ix 0 ])
          wb = ≺-trans {B.w₀ ⊕ [ ix 0 ]} {sub-at xo ld} {w₀ ⊕ [ ix 0 ]} B.before₀ (sub-past xo ld)

  -- THE LANES' READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the lanes end at the outer's reading, under its end,
  -- or at a lane's end, beside its `laneDone`.
  own-lanes-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → ∀ {c′ w′} → σ₃ c′ end → ∀ zs → (h ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-lanes-end Js {h} aH {e₁} w lt {c′} {w′} σc zs hz rq mq nx with join-end op fL RO (σ-join σc)
  ... | inj₁ oe = λ κ →
        [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hz))
        , (λ nn → nn λ (z , n , mz , _) →
            let (z₁ , _ , σz₁ , _) = close-sent mz
                (y , ry , _) = CD.done-under (proj₁ σz₁) (n , refl)
            in outer-end-begun Js aH w lt ry (subst (_⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)) (proj₂ (ro-under ry oe)) (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl)))
                 hz rq mq nx κ) ]′
        (done-before-end mq)
  ... | inj₂ (_ , _ , xo , rn , l , nc) with lane-end-at xo l
  ...   | w₀ , kd , n , ld , refl =
          own-lane-done xo rn ld σc nc Js aH w lt
            (sub-up h w₀ (join-over (w₀ ⊕ [ last ]) (off-σ₃-end σc Js aH) hz (zs , refl)) sub≢last)
            (⊑-trans {w₀ ⊕ [ last ]} (⊑-snoc⁺ (w₀ ⊕ [ last ])) (zs , refl)) rq mq nx

  -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A BINDER'S END in the
  -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE END: it
  -- ends past the lanes' or the closer's end, never under its own
  -- subscription.
  own-src-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → ∀ {q} → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
              → Nl.¬ Nl.¬ Begun h q
  own-src-end Js aH w lt hz rq mq nx with m-rows mq tt
  ... | under {zs}                        = ⊥-elim (off-P Js aH w lt zs hz)
  ... | done {zs = zs} (b-lane σc)  = own-lanes-end Js aH w lt σc zs hz rq mq nx
  ... | done {zs = zs} (b-close σc) = own-close-end Js aH w lt σc zs hz rq mq nx

  -- AN OUTER ROW LEAVING UNDER A JOIN OF A BINDER'S END IS THE OUTER'S
  -- COMPLETION, which the trigger owns; the source shows the outer's
  -- begin.
  outer-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → ∀ {y₀ x₀ x′} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub OS.J ]) → rootOf (y₀ ⊕ [ sub OS.J ]) ≡ rootOf p
              → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
              → Leaves {A} (out x₀) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub OS.J ])
  outer-begun Js {h} aH w lt {y₀} hz rq σy₀ mq lv nx κ =
    TO Js aH w lt (drop-sub y₀ (off-σ₁ σy₀ Js aH) hz) (trans (sym (rootOf-ext y₀ [ sub OS.J ])) rq) lv (proj₁ σy₀)
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , tb , yby₀ , ybh , kp) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y₀)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {y₀} {c′} (≺→≼ {yb} {y₀} yby₀) (proj₂ σy₀ ce)
    in outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH)
      , outer-kept σy₀ kp (shown-at (toM mo) (pn refl)) mq)

  -- A LANE SEATED AT ITS VALUE, SUBSCRIBED UNDER A JOIN OF A BINDER'S
  -- END, ITS ROW LEAVING in the flatMap's own instant, FOLLOWS A BRANCH'S
  -- BEGIN BEFORE THE END: the join lies over the outer value the lane
  -- answers, which the trigger owns; the source shows the outer's begin
  -- before the value, and the value before the lane's row.
  own-seated : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  own-seated {y = y} xo l se Js {h} aH {e₁} w lt hq ry mq nx κ with ro-row xo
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
      , seat-kept σr kp (shown-at (toM mo) (pn refl)) xo l se (trans ry (sym (trans (seat-root xo l se) rr))) mq)

  -- A LANE QUEUED AT ANOTHER LANE'S END, SUBSCRIBED UNDER A JOIN OF A
  -- BINDER'S END, its row leaving in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: down its chain, a lane's `laneDone`
  -- lies under the join (`queue-base`), and that lane owns its begin, or
  -- is seated at an outer value the trigger owns.
  own-queued : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ] → σ₃ y (out x)
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  own-queued {y = y} xo l ns σy Js {h} aH {e₁} w lt hq ry mq nx =
    [ (λ hs → [ (λ se → seated se hs) , (λ nj → ⊥-elim (nj hs)) ]′ B.how₀) , owned ]′ (reader-moves (inW (lane-reads B.x₀ B.ld₀)) hz₀ nh)
    where
      bs : Based xo l (h ⊕ [ sub e₁ ])
      bs = queue-base xo l ns hq (off-join Js aH)
      module B = Based bs

      nh : ∀ {h′} → BH h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh b le = proj₂ ok (bh-env b) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le)
      hz₀ : (h ⊕ [ sub e₁ ]) ⊑ (B.w₀ ⊕ [ ix 0 ])
      hz₀ = ⊑-trans {h ⊕ [ sub e₁ ]} B.under₀ (⊑-snoc⁺ B.w₀)
      wy : (B.w₀ ⊕ [ ix 0 ]) ≺ y
      wy = ≺-trans {B.w₀ ⊕ [ ix 0 ]} {sub-at xo l} {y} B.before₀ (sub-past xo l)
      ps : p ≺ sub-at B.x₀ B.ld₀
      ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ B.ld₀} (⊑-≼ p⊑) (sub-late B.x₀ B.ld₀)
      sw : sub-at B.x₀ B.ld₀ ≺ y
      sw = ≺-trans {sub-at B.x₀ B.ld₀} {B.w₀ ⊕ [ ix 0 ]} {y} (sub-past B.x₀ B.ld₀) wy
      rw : rootOf (B.w₀ ⊕ [ ix 0 ]) ≡ rootOf p
      rw = root-mid {p} {B.w₀ ⊕ [ ix 0 ]} {y} (≺-trans {p} {sub-at B.x₀ B.ld₀} {B.w₀ ⊕ [ ix 0 ]} ps (sub-past B.x₀ B.ld₀)) wy ry
      ryJ : rootOf (y ⊕ [ sub LS.J ]) ≡ rootOf p
      ryJ = trans (rootOf-ext y [ sub LS.J ]) ry

      seated : sub-at B.x₀ B.ld₀ ≡ B.q₀ ⊕ [ ix 1 ] → (h ⊕ [ sub e₁ ]) ⊑ sub-at B.x₀ B.ld₀ → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
      seated se hs with ro-row B.x₀
      ... | r , _ , σr , eQ = λ κ →
        let se′ : sub-at B.x₀ B.ld₀ ≡ ro-at r ⊕ [ ix 1 ]
            se′ = trans se (cong (_⊕ [ ix 1 ]) eQ)
            ry′ : r ≺ y
            ry′ = ≼-≺-≺ {r} {sub-at B.x₀ B.ld₀} {y} (⊑-≼ (subst (r ⊑_) (sym se′) (seat-⊑ r))) sw
            rr : rootOf r ≡ rootOf p
            rr = root-mid {p} {r} {y} (p≺σ₁ σr) ry′ ry
            rq : rootOf r ≡ rootOf (y ⊕ [ sub LS.J ])
            rq = trans rr (sym ryJ)
        in TO Js aH w lt (seat-join σr Js aH (subst ((h ⊕ [ sub e₁ ]) ⊑_) se′ hs)) rr (lv-out s-value) (proj₁ σr) (λ e → nx (exI-root rq e))
             λ (yb , tb , ybr , ybh , kp) →
           let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf r)))
               σyb = tb , λ {c′} ce → ≼-trans {yb} {r} {c′} (≺→≼ {yb} {r} ybr) (proj₂ σr ce)
               bz : (yb ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
               bz = ≺-trans {yb ⊕ [ sub OS.J ]} {r} {y ⊕ [ sub LS.J ]}
                      (past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {r} ybr) (unflat I₁ (proj₁ σyb) (proj₁ σr) ybr))
                      (≺-≼-≺ {r} {y} {y ⊕ [ sub LS.J ]} ry′ (⊑-≼ (⊑-snoc⁺ y)))
           in outer-shown σyb (mq′ mq) (≺→≼ {yb ⊕ [ sub OS.J ]} {y ⊕ [ sub LS.J ]} bz) λ (_ , _ , mo , _ , _ , pn) →
              κ ( yb ⊕ [ sub OS.J ] , outerB
                , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) (shown-at (toM mo) (pn refl))
                , bz , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH) , queue-seat-kept σyb σr ybr kp xo l bs se′ ry mq )

      owned : W⁼ BH (sub-at B.x₀ B.ld₀) e₁ → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
      owned w′ κ =
        lane-own-done B.x₀ B.ld₀ Js aH w′ lt hz₀ (trans rw (sym (root-mid {p} {sub-at B.x₀ B.ld₀} {B.w₀ ⊕ [ ix 0 ]} ps (sub-past B.x₀ B.ld₀) rw))) B.ld₀
          (λ e → nx (exI-root (trans rw (sym ryJ)) e)) λ (wb , lb , wby , wbh , kp) →
        let wy′ : wb ≺ y
            wy′ = ≺-trans {wb} {B.w₀ ⊕ [ ix 0 ]} {y} wby wy
            σwb = σ₃-before B.x₀ B.runs₀ lb B.uncut₀ wy′ σy (λ ())
        in lane-shown σwb (mq′ mq) (mono-l σwb σy (≺→≼ {wb} {y} wy′)) λ (_ , _ , mo , _ , _ , pn) →
           κ ( wb ⊕ [ sub LS.J ] , laneB
             , subst (λ z → M (wb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (cong nm (trans rw (sym ryJ)))
                 (shown-at (toM mo) (pn refl))
             , LS.mono σwb σy wy′ , past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {h} wbh) (off-lane B.x₀ lb Js aH) , queue-kept xo l bs lb wby kp ry mq )

  -- A LANE ROW LEAVING UNDER A JOIN OF A BINDER'S END FOLLOWS ITS LANE'S
  -- BEGIN, which the lane owns and the source shows, or its lane is
  -- subscribed under the join.
  lane-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → ∀ {y₀ x} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
             → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → Shuts x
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
          seat (Nl.yes se) = own-seated xo l se Js aH w lt hq ry₀ mq nx
          seat (Nl.no ns)  = own-queued xo l ns σy₀ Js aH w lt hq ry₀ mq nx
      go xo rn l nc hz₀ ry₀ (inj₂ w′) κ =
        lane-own-shuts xo l Js aH w′ lt hz₀ ry-sub sx l nx₀ λ (yb , lb , yby₀ , ybh , kp) →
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

  -- A SOURCE ROW THE SCAN LEAVES ON, UNDER A JOIN OF A BINDER'S END,
  -- FOLLOWS A BRANCH'S BEGIN OF ITS NAME before the end: its branch took
  -- one.
  m-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
          → ∀ {q b x′} → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p
          → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  m-begun Js aH w lt {b = outerB} hz rq mq o-value nx with OS.split (mq′ mq)
  ... | _ , ex , _ , refl , _ , _ = ⊥-elim (open-value (tg-inj ex))
  m-begun Js aH w lt {b = outerB} hz rq mq o-done nx with OS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with open-mark {A} {B} (tg-inj ex) (λ ())
  ...   | refl = outer-begun Js aH w lt hz rq σy₀ mq (lv-out s-done) nx
  m-begun Js aH w lt {b = laneB} hz rq mq ox nx with LS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with tg-inj ex
  ...   | refl = lane-begun Js aH w lt hz rq σy₀ mq (shuts-of ox) nx
  m-begun Js aH w lt {b = closeB} hz rq mq ox nx with close-sent mq
  ... | _ , _ , σc , _ = ⊥-elim (closing-opens (close-marks σc) ox)

  -- What a reader of a binder's end owes a row the scan leaves on.
  Owned : Pos → Pos → Ev (IE B) → Set
  Owned h y e = Σ Pos λ yb → scanned yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × yb ≺ h × KeepIn scanned yb y e

  -- A BRANCH'S BEGIN BEFORE A SOURCE ROW OVER A LEAVING ROW IS PASSED ON:
  -- the scan sends it, or is spent at its instant; sent, it is kept up to
  -- the row (`kept-run`).
  scan-own : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
           → ∀ {y e} → rootOf y ≡ rootOf p → Leaves e
           → ∀ rx₁ {q e₀ rx₂} → Met M (rx₁ ++ (q , e₀) ∷ rx₂) → M q e₀ → (h ⊕ [ sub e₁ ]) ⊑ q → q ⊑ y
           → (y , e) ∈ outRows op init (rx₁ ++ (q , e₀) ∷ rx₂)
           → Begun h q → Nl.¬ Nl.¬ Owned h y e
  scan-own Js {h} aH {e₁} w lt {y} {e} ry lv rx₁ {q} {e₀} {rx₂} mx mq hq qy yi (qb , br , mqb , qbq , qbh , kq) κ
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

      mt₁ : Met M (r₁ ++ (qb , eb) ∷ [])
      mt₁ = run-prefix (r₁ ++ (qb , eb) ∷ []) (subst (Met M) (sym (++-assoc r₁ [ (qb , eb) ] tl)) mx′)

      noend : ∀ {c′} → (c′ , end) ∈ r₁ → ⊥
      noend = end-free r₁ mx′

      rows : outRows op init (r₁ ++ (qb , eb) ∷ []) ≡ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
      rows = trans (outRows-++ op init r₁ ((qb , eb) ∷ []) noend)
                   (cong (outRows op init r₁ ++_) (++-identityʳ (lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n))))))))

      sh : ∀ {v′ x′} → (v′ , out x′) ∈ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
         → scanned v′ (out x′)
      sh i = proj₁ (run-row∈ (comb-in m op src env′ P g₃ ok₃ mt₁) (subst (_ ∈_) (sym rows) i))

      qb-apart : Nl.¬ qb ⊑ q
      qb-apart ([] , refl)    = ≺-irrefl {qb} (subst (qb ≺_) (⊕-identityʳ qb) qbq)
      qb-apart (_ ∷ _ , refl) = InvAt.flat I-M mqb mq

      iqy : rootOf y ≡ rootOf q
      iqy = trans (cong rootOf (proj₂ qy)) (rootOf-ext q (proj₁ qy))

      rhq : rootOf q ≡ rootOf h
      rhq = trans (cong rootOf (proj₂ hq)) (trans (rootOf-ext (h ⊕ [ sub e₁ ]) (proj₁ hq)) (rootOf-ext h [ sub e₁ ]))

      rqb : rootOf qb ≡ rootOf q
      rqb = root-inst {qb} {q} (name-eq {qb} {q} (sym (named mqb)))

      eh′ : Early h
      eh′ = ann-early Js aH

      rhp : rootOf h ≡ rootOf p
      rhp = trans (sym rhq) (trans (sym iqy) ry)

      hy : (h ⊕ [ sub e₁ ]) ⊑ y
      hy = ⊑-trans {h ⊕ [ sub e₁ ]} hq qy

      ey : Early y
      ey = subst Early (sym (proj₂ hy)) (early-inst (proj₁ hy) (early-inst [ sub e₁ ] eh′))

      pick : (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ [])
           → ⊥
      pick (inj₂ eo) =
        κ ( v
          , subst (λ z → scanned v (out (instEmit (mark begin) z))) (sym (nameOf-rl qy))
              (sh (∈-++⁺ʳ (outRows op init r₁) (subst (λ zs → (v , out (instEmit (mark begin) n)) ∈ lay qb 0 zs) (sym eo) (here refl))))
          , ≺-≼-≺ {v} {q} {y} (past-sub {qb} {v} {q} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {q} qbq) qb-apart) (⊑-≼ qy)
          , past-sub {qb} {v} {h} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {h} qbh) (off-M mqb Js aH)
          , λ rs₁ rs₂ mt zc bi → comb-run m op src env′ P g₃ ok₃ mt λ (rx′ , mx″ , ext , eq) →
              kept-run (kept-at mq kq qy) lv ey ry (trans iqy (sym rqb)) mx″ rs₁ rs₂ ext eq zc bi)
        where
          v = qb ⊕ (ix 1 ∷ ix 0 ∷ [])
      pick (inj₁ (_ , sp)) =
        own-spent r₁ mx′ sp (trans rqb (trans (sym iqy) ry)) (λ vp → ≺-trans {qb} {h} {opos (rootOf p)} qbh (yO eh′ rhp vp))

  -- What the scan leaves on, it left on under a source row.
  own-at : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
         → ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
         → ∀ {rx} → Met M rx → (y , e) ∈ outRows op init rx → Laid op init rx y e
         → Nl.¬ Nl.¬ Owned h y e
  own-at Js {h} aH {e₁} w lt hy ry lv nx mx yi (laid rx₁ {q} {x₁} rx₂ {j} refl vi) =
    let (b , x′ , ex₁ , ox) = sent-opens (react-sent op (past op init rx₁) x₁ vi) (shuts-lv lv)
        mq₀ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
        mq  = subst (λ z → M q (out z)) ex₁ mq₀
        hz  = sub-up h q (sub-up h (q ⊕ [ ix 1 ]) (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym (⊕-assoc q [ ix 1 ] [ ix j ])) hy) (λ ())) (λ ())
        rq  = trans (sym (rootOf-ext q (ix 1 ∷ ix j ∷ []))) ry
    in λ κ → m-begun Js aH w lt hz rq mq ox (λ e → nx (exI-ext (ix 1 ∷ ix j ∷ []) e)) λ bg →
       scan-own Js aH w lt ry lv rx₁ mx mq₀ hz (ix 1 ∷ ix j ∷ [] , refl) yi bg κ
  own-at Js aH w lt hy ry lv nx mx yi (ended rx₁ {q} rx₂ refl) κ =
    let mq = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl))) in
    own-src-end Js aH w lt hy ry mq nx λ bg → scan-own Js aH w lt ry lv rx₁ mx mq hy (⊑-refl q) yi bg κ

  own-comb : Own eh scanned p
  own-comb Js {h} aH {e₁} w lt {y} {e} hy ry lv x nx κ =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) x (vis-lv lv) λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        let yi = subst ((y , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))) in
        own-at Js aH w lt hy ry lv nx mx yi (laid-in op init rx yi) κ
