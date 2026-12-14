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
open import Data.Nat using (ℕ; suc; _+_; _⊓_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Function using (_|>′_)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; hot; enter; DenEnv; out; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; world-after⁼; Real; real-last; real-init; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext)
open import denotation.Laws.Worlds using (inside-⊑)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; cnt; ExI; Ex; exI-root; Sync)
open import simultaneous.Readings using (rootOf; instantOf)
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
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TakeKit using (ix<last)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneHelp using (nonnil; open-begin; timer-later)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub-up)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; BEx; ann-hot-end; module Binds; KeptTo; Below; LateCover)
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

  -- THE LANES' LAST `laneDone` PAST THE CLOSER'S MARK, UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, finds the scan at the
  -- source's end's instant, holding routes: no environment burst holds it
  -- (`own-cs-free`, or its like at a join past the end), so the
  -- unexempt reading applies (`last-state`).
  last-state-own : ∀ {Y} (Js : Y ∈ Γ) {Z}
                 → (Real Z → ∀ {y} → Z ⊑ y → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y)
                 → ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → (L : Last r₂)
                 → Z ⊑ Last.dl L → Z ⊑ Q → rootOf Q ≡ rootOf p → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) Q
                 → Flat.at (St (r₁ ++ (z , out (odx n)) ∷ Last.pre L)) ≡ nameOf Q
                   × Nl.¬ Flat.held (St (r₁ ++ (z , out (odx n)) ∷ Last.pre L)) + Last.kd L ⊓ Flat.lanes (St (r₁ ++ (z , out (odx n)) ∷ Last.pre L)) ≡ 0
  last-state-own Js {Z} free r₁ {Q = Q} mt L hd hq _ nx =
    let st = last-state r₁ mt L (free (real-up hq (InvAt.real I-M (proj₁ (run-row∈ mt (∈-++⁺ʳ _ (here refl)))))) hd (λ e → nx (exI-root dq e)))
                        (trans (⊑-inst hd) (sym (⊑-inst hq)))
    in trans (proj₁ st) (trans (⊑-name hd) (sym (⊑-name hq))) , proj₂ st
    where
      jr : ∀ {x} → Z ⊑ x → rootOf x ≡ rootOf Z
      jr (vs , refl) = rootOf-ext Z vs

      dq : rootOf (Last.dl L) ≡ rootOf Q
      dq = trans (jr hd) (sym (jr hq))

      real-up : ∀ {x} → Z ⊑ x → Real x → Real Z
      real-up (vs , refl) r = real-init Z vs r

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

  -- The body of `outer-kept`, with the value's outer row located.
  outer-at : ∀ {yb y₀ x₀ h} → σ₁ y₀ (out x₀) → KeptTo T₀ yb y₀ (out x₀) h
           → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y₀)))))
           → ∀ {x′} → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
           → ∀ rx₀ r₁ r₂ {e₀} → Met M (rx₀ ++ r₁ ++ (y₀ ⊕ [ sub OS.J ] , e₀) ∷ r₂) → (Σ _ λ e → (yb ⊕ [ sub OS.J ] , e) ∈ rx₀) → Below h rx₀
           → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥
  outer-at {yb} {y₀} {x₀} σy₀ kp mb mq rx₀ r₁ r₂ {e₀} mx (e , ybi) bl sp t0 =
    outer-cut rx₀ r₁ mx′ σy₀ |>′ λ (rs₀ , pr₀ , rs₁ , rσ) →
    begun-at rσ (outer-in pr₀ (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi)) refl
      (λ z b → kp rs₀ rs₁ (σ₁-run (subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ)) (bproj-below pr₀ bl) z b) |>′ λ (k , cov) →
    outer-held-at rx₀ ⊤ mx Z (λ i → met-before (rx₀ ++ r₁) mxZ (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) nod rs₀ pr₀
      (trans cov (cong (_, suc k) (sym (nameOf-rl (⊑-snoc⁺ y₀))))) |>′ λ (_ , _ , o) →
    0≢suc (trans (sym t0) (cong (λ n′ → n′ + Flat.lanes (St rx₀) + Flat.held (St rx₀) + Flat.parked (St rx₀)) o))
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

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to the value's row: at a cut holding the begin's row, ahead
  -- of the value's, the outer's count holds the instant (`begun-at`), and
  -- the scan's outer counter with it (`outer-held-at`).
  outer-kept : ∀ {yb y₀ x₀ h} → σ₁ y₀ (out x₀) → KeptTo T₀ yb y₀ (out x₀) h
             → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf y₀)))))
             → ∀ {x′} → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′)))) → KeptAt (yb ⊕ [ sub OS.J ]) (y₀ ⊕ [ sub OS.J ]) h
  outer-kept {yb} {y₀} {x₀} σy₀ kp mb mq rx₀ mx (e , ybi) bl {e₀} qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl = outer-at σy₀ kp mb mq rx₀ r₁ r₂ mx (e , ybi) bl sp t0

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
  seat-begun : ∀ {yb r a₀ n₀ rx₀ a′ n′ h} → σ₁ r (out (instEmit (value a₀) n₀)) → KeptTo T₀ yb r (out (instEmit (value a₀) n₀)) h
             → (yb ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r))))) ∈ rx₀ → Below h rx₀
             → out (instEmit (value a₀) n₀) ≡ out (instEmit (value a′) n′)
             → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r , out (instEmit (value a′) n′)) ])
             → Met σ₁ (rs₁ ++ [ (r , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf r , suc k)
  seat-begun {yb} {r} {a₀} {n₀} σr kp ybi bl refl rs₁ pr rσ =
    begun-at {rs₁ = []} rσ bi refl λ z b →
      kp rs₁ [] (subst (λ z′ → Met T₀ (z′ ++ [ (r , out (instEmit (value a₀) n₀)) ])) (sym (++-identityʳ rs₁)) (σ₁-run rσ))
        (λ i → bproj-below pr bl (∈-++⁺ˡ i)) z b
    where
      bi = [ (λ i → i) , (λ { (here ()) ; (there ()) }) ]′ (∈-++⁻ rs₁ (outer-in pr ybi))

  seat-cv : ∀ {yb r a₀ n₀ rx₀ N h} → σ₁ r (out (instEmit (value a₀) n₀)) → KeptTo T₀ yb r (out (instEmit (value a₀) n₀)) h
          → (yb ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r))))) ∈ rx₀ → Below h rx₀ → nameOf r ≡ N
          → ∀ {r′ a′ n′} → σ₁ r′ (out (instEmit (value a′) n′)) → ro-at r ≡ ro-at r′
          → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ])
          → Met σ₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (N , suc k)
  seat-cv {r = r} {rx₀ = rx₀} σr kp ybi bl refl {r′} σr′ eq = same (ro-inj r r′ eq) σr′
    where
      same : ∀ {r″ a′ n′} → r ≡ r″ → σ₁ r″ (out (instEmit (value a′) n′))
           → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₀ (rs₁ ++ [ (r″ , out (instEmit (value a′) n′)) ])
           → Met σ₁ (rs₁ ++ [ (r″ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf r , suc k)
      same refl σr″ = seat-begun σr kp ybi bl (InvAt.func I₁ (proj₁ σr) (proj₁ σr″))

  -- The body of `seat-kept`, at a lane read from its subscription's root.
  seat-at : ∀ {yb r a₀ n₀ h} → σ₁ r (out (instEmit (value a₀) n₀)) → KeptTo T₀ yb r (out (instEmit (value a₀) n₀)) h
          → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
          → ∀ {y x} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
          → rootOf y ≡ rootOf (sub-at xo l) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → sub-at xo l ⊑ y
          → ∀ rx₀ r₁ r₂ {e₀} → Met M (rx₀ ++ r₁ ++ (y ⊕ [ sub LS.J ] , e₀) ∷ r₂) → (Σ _ λ e → (yb ⊕ [ sub OS.J ] , e) ∈ rx₀) → Below h rx₀
          → Flat.at (St rx₀) ≡ nameOf (y ⊕ [ sub LS.J ]) → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥
  seat-at {yb} {r} {a₀} {n₀} σr kp mb {y} {x} xo l se ys mq px rx₀ r₁ r₂ {e₀} mx (e , ybi) bl at sp t0 =
    room-opened (rx₀ ++ r₁) mt′ xo l se sy λ oa → split (++⁻ rx₀ oa)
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
      cv = seat-cv σr kp (subst (λ v → (yb ⊕ [ sub OS.J ] , v) ∈ rx₀) eb ybi) bl (cong nm (sym (trans Zr (rootOf-ext r [ sub OS.J ]))))

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

      split : Any (OpenMark (ro-at r)) rx₀ ⊎ Any (OpenMark (ro-at r)) r₁ → ⊥
      split (inj₁ oa₀) =
        0≢suc (trans (sym t0) (proj₂ (room-tot-at rx₀ ⊤ mx xo l se sy (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) (λ _ _ → tt) (λ _ → sp) cv oa₀)))
      split (inj₂ oa₁) with find oa₁
      ... | _ , xi , (_ , r′ , _ , _ , eq , refl) with ro-inj r r′ eq
      ...   | refl = outer-kept σr kp mb (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ˡ xi)))) rx₀ mx (e , ybi) bl (∈-++⁺ˡ xi) (trans at (cong nm Zr)) sp t0

  -- THE OUTER'S BEGIN, KEPT BY THE OUTER UP TO A VALUE, KEEPS THE SCAN
  -- COUNTING up to a row the lane seated at the value reads in its
  -- subscribe burst: at a cut ahead of the value's open, the outer keeps it
  -- (`outer-kept`); past it, the outer's route of the value holds the
  -- burst (`room-tot-at`), its count ahead of the value kept
  -- (`begun-at`).  A timer fires past the burst's instant.
  seat-kept : ∀ {yb r a₀ n₀ h} → σ₁ r (out (instEmit (value a₀) n₀)) → KeptTo T₀ yb r (out (instEmit (value a₀) n₀)) h
            → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf r)))))
            → ∀ {y x} (xo : RO (ro-at r) (out a₀)) (l : RV.Lane op (ro-at r) a₀ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
            → rootOf y ≡ rootOf (sub-at xo l) → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
            → (∀ {hh e′} → BH hh → W⁼ BH (sub-at xo l) e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ y → ⊥) → KeptAt (yb ⊕ [ sub OS.J ]) (y ⊕ [ sub LS.J ]) h
  seat-kept {yb} {r} {a₀} {n₀} σr kp mb {y} {x} xo l se ys mq nhot rx₀ mx (e , ybi) bl {e₀} qi at sp t0 with from (lane-reads xo l) | ∈-∃++ qi
  ... | f-timer w iy | _ = timer-later w (trans (sym ys) (cong (_∙ []) iy))
  ... | f-hot bh w′ lt hy iy | _ = ⊥-elim (nhot bh w′ lt hy)
  ... | f-root px _ | r₁ , r₂ , refl = seat-at σr kp mb xo l se ys mq px rx₀ r₁ r₂ mx (e , ybi) bl at sp t0

  -- The body of `lane-kept`, with the lane's row located.
  lane-keep-at : ∀ {Q a y₀ x yb h} (xo : RO Q (out a)) → RV.Lane op Q a y₀ (out x)
          → RV.Lane op Q a yb (out (instEmit (mark begin) (nameOf y₀))) → KeptTo (RV.Lane op Q a) yb y₀ (out x) h
          → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf y₀)))))
          → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
          → ∀ rx₀ r₁ r₂ {e₀} → Met M (rx₀ ++ r₁ ++ (y₀ ⊕ [ sub LS.J ] , e₀) ∷ r₂) → (Σ _ λ e → (yb ⊕ [ sub LS.J ] , e) ∈ rx₀) → Below h rx₀
          → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0 → ⊥
  lane-keep-at {Q} {a} {y₀} {x} {yb} xo l lb kp mb mq rx₀ r₁ r₂ {e₀} mx (e , ybi) bl sp t0 = oc-total Q rx₀ λ (c₀ , oc₀) →
    let Z = y₀ ⊕ [ sub LS.J ]
        nq = nameOf-rl (⊑-snoc⁺ y₀)
        e0 = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl))))) mq
        eb = InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ ybi))) mb
        mt = subst (λ v → Met M ((rx₀ ++ r₁) ++ (Z , v) ∷ r₂)) e0 (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx)
        (lv , cn , nz) = kept-past rx₀ r₁ mt nq xo l ybi (a , yb , xo , cong (yb ⊕ [ sub LS.J ] ,_) eb , lb) bl kp oc₀
        (z , w , eq) = nonnil r₁ (Z , e₀) r₂
    in lanes-floor-at rx₀ {proj₁ z} {proj₂ z} {w} ⊤ (subst (λ r → Met M (rx₀ ++ r)) eq mx) Z
         (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) lv oc₀ (trans cn (sym nq)) nz (λ _ _ → tt) (λ _ → sp) (lanes-of {St rx₀} t0)

  -- A LANE'S BEGIN, KEPT BY ITS LANE UP TO A ROW OF IT, KEEPS THE SCAN
  -- COUNTING up to the row: at a cut holding the begin's row, ahead of the
  -- row's, the lane held its route (`kept-past`), which the lanes counter
  -- keeps.
  lane-kept : ∀ {Q a y₀ x yb h} (xo : RO Q (out a)) → RV.Lane op Q a y₀ (out x)
            → RV.Lane op Q a yb (out (instEmit (mark begin) (nameOf y₀))) → KeptTo (RV.Lane op Q a) yb y₀ (out x) h
            → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) (nameOf y₀)))))
            → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → KeptAt (yb ⊕ [ sub LS.J ]) (y₀ ⊕ [ sub LS.J ]) h
  lane-kept {Q} {a} {y₀} {x} {yb} xo l lb kp mb mq rx₀ mx (e , ybi) bl {e₀} qi _ sp t0 with ∈-∃++ qi
  ... | r₁ , r₂ , refl = lane-keep-at xo l lb kp mb mq rx₀ r₁ r₂ mx (e , ybi) bl sp t0

  hot-M : ∀ {h} → Hots env h → Hots env′ h
  hot-M hv = inj₂ (inj₂ (inj₂ (inj₂ hv)))

  -- A source row of the scan lies under no binder's row.
  off-M : ∀ {q e₀} → M q e₀ → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Nl.¬ q ⊑ h
  off-M mq Js aH le = proj₂ ok₃ (hot-M (ann-hot-end eh Js aH)) (InvAt.world I-M mq) (⊑-inside le)

  -- The scan's own subscription lies under no join of a reader of the
  -- flatMap's world: the join would lead the flatMap, or lie under a
  -- binder's end.
  off-Pʰ : ∀ {h} → Hots env h → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
         → ∀ zs → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ (P ⊕ zs)
  off-Pʰ {h} hh {e₁} w lt zs hz with ⊑-cmp (h ⊕ [ sub e₁ ]) P hz (zs , refl)
  ... | inj₁ hP = off-world (proj₁ ok) w lt (sub-up h p (sub-up h c (sub-up h p₀ (sub-up h p₀₀ hP sub≢ix) sub≢ix) sub≢ix) sub≢ix)
  ... | inj₂ Ph with ⊑-snoc h Ph
  ...   | inj₂ eq  = sub≢ix (sym (⊕-injʳ p₀₀ h eq))
  ...   | inj₁ Ph′ = proj₂ ok hh (step here⁼ plain-ix)
                       (⊑-inside (⊑-trans {c} (⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))) Ph′))

  -- A row of the outer lies under no hot row.
  off-σ₁ʰ : ∀ {w a} → σ₁ w a → ∀ {u} → Hots env u → Nl.¬ w ⊑ u
  off-σ₁ʰ xw hu wE = proj₂ (ok-step c ok₀′) (inj₂ hu) (InvAt.world I₁ (proj₁ xw)) (⊑-inside wE)

  -- The outer's end lies under no binder's end.
  off-end : ∀ {w} → σ₁ w end → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-end xw J aE = off-σ₁ʰ xw (ann-hot-end eh J aE)

  -- A row of the lanes lies under no hot row.
  off-σ₃ʰ : ∀ {w a} → σ₃ w a → ∀ {u} → Hots env u → Nl.¬ w ⊑ u
  off-σ₃ʰ xw hu wE = proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ hu))) (InvAt.world I₃ (proj₁ xw)) (⊑-inside wE)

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
  seat-join : ∀ {r x} → σ₁ r (out x) → ∀ {u} → Hots env u → ∀ {e₁}
            → (u ⊕ [ sub e₁ ]) ⊑ (ro-at r ⊕ [ ix 1 ]) → (u ⊕ [ sub e₁ ]) ⊑ r
  seat-join {r} σr hu hs = join-over r (off-σ₁ʰ σr hu) hs
    ( ix 1 ∷ ix 0 ∷ ix 1 ∷ []
    , trans (⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) [ ix 1 ]) (sym (⊕-assoc r [ sub (p₀₀ ⊕ [ ix 1 ]) ] (ix 1 ∷ ix 0 ∷ ix 1 ∷ []))))

  -- An outer row before the outer's end lies in the outer's run to it.
  in-ran : ∀ {rs y k x} → Met σ₁ (rs ++ [ (y , end) ]) → σ₁ k (out x) → k ≺ y → (k , out x) ∈ rs
  in-ran {rs} rn σk ky with run-catch rs rn σk tt tt ky
  ... | u , v , e‴ , refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rn (∈-++⁺ˡ (∈-++⁺ʳ u (here refl)))))) (proj₁ σk)
  ...   | refl = ∈-++⁺ʳ u (here refl)

  -- AN OUTER BEGIN THE OUTER KEEPS TO ITS END IS COUNTED BY THE OUTER'S
  -- RUN TO THE END (`begun-at`).
  ran-cov : ∀ {yb y rs h} → σ₁ yb (out (instEmit (mark begin) (nameOf y))) → yb ≺ y → KeptTo T₀ yb y end h
          → Met σ₁ (rs ++ [ (y , end) ]) → Below h rs → Σ ℕ λ k → cnt rs ≡ (nameOf y , suc k)
  ran-cov {yb} {y} {rs} σyb yby kp rn bl =
    begun-at {rs₀ = rs} {rs₁ = []} rn (in-ran rn σyb yby) refl
      λ z b → kp rs [] (σ₁-run (subst (λ r → Met σ₁ (r ++ [ (y , end) ])) (sym (++-identityʳ rs)) rn)) bl z b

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
