{-# OPTIONS --guardedness #-}

-- A LANE ROW OF A DROPPED INSTANT, PAST THE SCAN'S LAST DROP OF ITS LIVE
-- INSTANT (`simultaneous.FlatDrop`), outside the exempt bursts: where its
-- lane began that instant, and why the drop then held the lane's route
-- (`kept-at`), which the lanes counter keeps (`dead-at`).  A queued lane
-- handed a route at an ended lane's end is the same fact for the chain's
-- base `laneDone` (`queued-dead`).
module simultaneous.LaneDead where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Function using (_|>′_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.Read using (Run)
open import denotation.EmissionSet using (DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; ok-step; Lawful; ⊕-injˡ; W; _⊑_; ⊑-inside; InvD; InvAt)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.InvReads using (inv-evʳ; lane-r; lsrc-reads)
open import simultaneous.SObs using (lone; module Elaborate; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; outerOpen; laneStart; laneDone; outerDone; completed; valuesOf)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Routed using (exI-root; Held; Early; Placed; ExI; atI; pastI; ex-exI; exI-ext; cnt; c-end; nameOf; nm; cl-end; name-inst)
open import simultaneous.HeldBase using (Vis)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Counts; Shuts; counts-held; shuts-carried)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Bound; Ann; module Binds; Outside)
open import simultaneous.HeldFirst using (FirstBegun; IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev; init; past; outRows; laid-in; laid; from-++)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.RealView using (lane-at)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.LaneTimer using (lane-lead)
open import denotation.Laws.Rejoined using (lower)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after; run-has) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (LastIn; NoJ)
open import simultaneous.HeldSrc using (module CombSrc; open-mark)
open import simultaneous.HeldLanes using (module CombLanes; bproj-memʰ)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot; bproj-in)
open import simultaneous.CombSent using (src-op)
open import simultaneous.FlatLanes using (BProj)
open import simultaneous.ScanAbove using (bproj-snoc)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.LaneFirst using (begin-holds; module LaneFirst)
open import simultaneous.TimerClimb using (module Climb)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.OpenerHot using (module OpenerHot)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl; nameOf-rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import denotation.Laws.Modulus using (≺-absurd; ≺→≼; ≼-≺-≺; ≺-≼-≺)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open import simultaneous.LaneHelp using (cnt-stable; bproj-++; bproj-det; open-begin; nm-count; nonnil; name-fold; begin-nm;
  run-in-order)
open import simultaneous.HeldFirst using (sandwich; root-inst; exI-at; ann-hot-end)
open import simultaneous.ColdRuns using (values-∈)
open import simultaneous.Shut using (r₀)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)


-- A count naming n, not shut, is open at n.
count-open : ∀ {X : Set} {n : X} (c′ : X × ℕ) → proj₁ c′ ≡ n → (proj₂ c′ ≡ 0 → ⊥) → Σ ℕ λ k → c′ ≡ (n , suc k)
count-open (_ , 0)     _    z = ⊥-elim (z refl)
count-open (_ , suc k) refl _ = k , refl

module LaneDead (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ hiding (lane-named)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-first; lane-done-begun; lane-named; lane-reach)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (opens₁; trig-first; off-σ₁; ex-trig; ex-σ₁)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj; cv-in; none-past-at; hand-on; held-of)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; Dropped; module ReportPast)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-first; climb)
  open Climb eh using (Timed; timed; end-opened)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH; Hand; module Hand; queued-hand; module Base)
  open OpenerHot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ public using (HO; ho-h; ok-o; outer-reads)

  -- A lane's emit is one emit.
  ln-inj : ∀ {v v′ : IE B} → out (Ln v) ≡ out (Ln v′) → v ≡ v′
  ln-inj refl = refl

  emit-same : ∀ {q x v v′} → LaneEmit q x v → LaneEmit q x v′ → v ≡ v′
  emit-same (_ , _ , _ , refl , _) (_ , _ , _ , e , _) = ln-inj (cong proj₂ e)

  -- A lane's emit a prefix met is among the rows it shows, as itself.
  in-rows′ : ∀ {q r c} (oc : OC q r c) {k v} → (k ⊕ [ sub LS.J ] , out (Ln v)) ∈ r → LaneEmit q (k ⊕ [ sub LS.J ] , out (Ln v)) v
           → (k , out v) ∈ lane-rows oc
  in-rows′ oc[] () _
  in-rows′ (oc-in {r} {x = x} {v = v′} oc (a′ , y , xo′ , x≡ , l′)) {k} i le with ∈-++⁻ r i
  ... | inj₁ i′ = ∈-++⁺ˡ (in-rows′ oc i′ le)
  ... | inj₂ (here eq) with ⊕-injˡ k y (cong proj₁ (trans eq x≡)) | ln-inj (cong proj₂ (trans eq x≡))
  ...   | refl | refl = ∈-++⁺ʳ (lane-rows oc) (here refl)
  in-rows′ {q} (oc-out {r} oc nl) {k} {v} i le with ∈-++⁻ r i
  ... | inj₁ i′ = in-rows′ oc i′ le
  ... | inj₂ (here eq) = ⊥-elim (nl (subst (λ x → LaneEmit q x v) eq le))

  -- Each row a lane shows lies a step above a row the prefix met,
  rows-in : ∀ {q r c} (oc : OC q r c) {k e} → (k , e) ∈ lane-rows oc → Σ _ λ e′ → (k ⊕ [ sub LS.J ] , e′) ∈ r
  rows-in oc[] ()
  rows-in (oc-in {r} oc (_ , y , _ , refl , _)) i with ∈-++⁻ (lane-rows oc) i
  ... | inj₁ i′ = let (e′ , j) = rows-in oc i′ in e′ , ∈-++⁺ˡ j
  ... | inj₂ (here refl) = _ , ∈-++⁺ʳ r (here refl)
  rows-in (oc-out {r} oc _) i = let (e′ , j) = rows-in oc i in e′ , ∈-++⁺ˡ j

  rows-subst : ∀ {q xs xs′ c} (eq : xs ≡ xs′) (oc : OC q xs c) → lane-rows (subst (λ z → OC q z c) eq oc) ≡ lane-rows oc
  rows-subst refl oc = refl

  -- A lane's count read on, its rows only added to.
  ext : ∀ {q xs c} (oc : OC q xs c) ys
      → ¬ ¬ Σ Routes λ c′ → Σ (OC q (xs ++ ys) c′) λ oc′ → Σ (List (Pos × Ev (IE B))) λ ws → lane-rows oc′ ≡ lane-rows oc ++ ws
  ext {xs = xs} oc [] κ = κ (_ , subst (λ z → OC _ z _) (sym (++-identityʳ xs)) oc , [] , trans (rows-subst (sym (++-identityʳ xs)) oc) (sym (++-identityʳ _)))
  ext {q} {xs} oc (y ∷ ys) κ = em {P = Σ (IE B) λ v → LaneEmit q y v}
    (λ { (v , le@(_ , k , _)) κ′ → ext (oc-in oc le) ys λ (c′ , oc′ , ws , eq) →
           κ′ (c′ , subst (λ z → OC q z c′) (++-assoc xs [ y ] ys) oc′ , (k , out v) ∷ ws ,
               trans (rows-subst (++-assoc xs [ y ] ys) oc′) (trans eq (++-assoc (lane-rows oc) [ (k , out v) ] ws))) })
    (λ nl κ′ → ext (oc-out oc (λ l → nl (_ , l))) ys λ (c′ , oc′ , ws , eq) →
           κ′ (c′ , subst (λ z → OC q z c′) (++-assoc xs [ y ] ys) oc′ , ws , trans (rows-subst (++-assoc xs [ y ] ys) oc′) eq))
    κ

  -- PAST A LANE'S BEGIN OF AN INSTANT, ITS COUNT NAMES THAT INSTANT: every
  -- begin it meets later is of it.
  module Named (rx₀ : List Row) {W} (mw : Met M (rx₀ ++ W)) (Z : Pos) (bz : ∀ {k e′} → (k , e′) ∈ rx₀ → k ≺ Z) (Q : Pos) where
    open InstAt rx₀ mw Z bz using (In; begin-name; name-begin; in-after)

    begin-in : ∀ {u} → u ∈ rx₀ → LaneEmit Q u (instEmit (mark begin) (nameOf Z)) → In (proj₁ u)
    begin-in i (_ , _ , _ , refl , _) = name-begin i

    private
      x∈ : ∀ r {x} ys → (r ++ [ x ]) ++ ys ≡ rx₀ → x ∈ rx₀
      x∈ r {x} ys eq = subst (x ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ r (here refl)))

      in-x : ∀ r {x} ys → (r ++ [ x ]) ++ ys ≡ rx₀ → ∀ {u} → u ∈ r ++ [ x ] → LaneEmit Q u (instEmit (mark begin) (nameOf Z)) → In (proj₁ x)
      in-x r {x} ys eq i le with ∈-++⁻ r i
      ... | inj₂ (here refl) = begin-in (x∈ r ys eq) le
      ... | inj₁ i′ = in-after r ys (trans (sym eq) (++-assoc r [ x ] ys)) i′ (begin-in (subst (_ ∈_) eq (∈-++⁺ˡ (∈-++⁺ˡ i′))) le)

    name-at : ∀ {xs c} (oc : OC Q xs c) ys → xs ++ ys ≡ rx₀ → (Σ Row λ u → u ∈ xs × LaneEmit Q u (instEmit (mark begin) (nameOf Z)))
            → proj₁ c ≡ nameOf Z
    name-at oc[] _ _ (_ , () , _)
    name-at (oc-out {r} {x = x} oc nl) ys eq (u , i , le) with ∈-++⁻ r i
    ... | inj₁ i′ = name-at oc (x ∷ ys) (trans (sym (++-assoc r [ x ] ys)) eq) (u , i′ , le)
    ... | inj₂ (here refl) = ⊥-elim (nl le)
    name-at (oc-in {r} {c} {v = v} oc le′@(_ , y , _ , refl , _)) ys eq (u , i , le) with nm-count c v
    ... | inj₁ (m , refl , e) = trans e (begin-name (x∈ r ys eq) (in-x r ys eq i le))
    ... | inj₂ (e , nb) with ∈-++⁻ r i
    ...   | inj₁ i′ = trans e (name-at oc (_ ∷ ys) (trans (sym (++-assoc r [ _ ] ys)) eq) (u , i′ , le))
    ...   | inj₂ (here refl) = ⊥-elim (nb (emit-same le′ le))

  -- A LANE'S SUBSCRIPTION AND ITS ROW THERE, in the hots the lanes read.
  LH : Pos → Set
  LH = Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)

  lane-ok : ∀ {Q a y e} (xo : RO Q (out a)) (l : RV.Lane op Q a y e) → Ok LH (sub-at xo l)
  lane-ok xo l = proj₁ (proj₂ (lane-at op (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
    (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
    (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) xo l))

  open Binds eh using (BR; BH; bh-env; bind-inv)

  bh-lh : ∀ {h} → BH h → LH h
  bh-lh b = inj₂ (inj₂ (inj₂ (bh-env b)))


  -- A begin the scan sent is a source row's.
  opaque
    begin-src : ∀ {rx} → Met M rx → ∀ {k n} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx
              → Σ Pos λ q → Σ _ λ b → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
    begin-src {rx} mx i with laid-in op init rx i
    ... | laid rx₁ {q} {x} rx₂ refl vi with react-sent op (past op init rx₁) x vi
    ...   | routed {b = b} _ refl = q , b , ∈-++⁺ʳ rx₁ (here refl)

  -- An instant's root leads each of its positions.
  root-⊑ : ∀ x → rootOf x ⊑ x
  root-⊑ (i ∙ zs) = zs , refl

  -- A POSITION OF A LANE'S WORLD LEADING AN EARLIER LANE ROW leads its
  -- own lane's.
  opaque
    lanes-lead : ∀ {Q Q′ a a′ y y′ b b′ τ} (xo : RO Q (out a)) → RO Q′ (out a′) → (l : RV.Lane op Q a y (out b)) → RV.Lane op Q′ a′ y′ (out b′)
               → W LH (sub-at xo l) τ → τ ⊑ y′ → y′ ≺ y → Q ≡ Q′
    lanes-lead = lane-lead op (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
      (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
      (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂)

  -- Two lane rows the scan met, in order, are in order a label up.
  shift⁻ : ∀ {rx} → Met M rx → ∀ {y y′ x x′} → (y′ ⊕ [ sub LS.J ] , out (Ln x′)) ∈ rx → (y ⊕ [ sub LS.J ] , out (Ln x)) ∈ rx
         → (y′ ⊕ [ sub LS.J ]) ≺ (y ⊕ [ sub LS.J ]) → y′ ≺ y
  shift⁻ mx {y} {y′} i′ i lt with lane-row-lane mx i′ | lane-row-lane mx i
  ... | z′ , e′ , _ , σ′ | z , e , _ , σ with ⊕-injˡ y′ z′ e′ | ⊕-injˡ y z e
  ...   | refl | refl = lower L₃ σ σ′ lt

  -- A LANE'S WORLD JOINS ONLY ITS BINDERS' ROWS: its program reads no
  -- hot but the binders in scope, its own frame and the connects inside
  -- it, never the flatMap's outer or closer.
  opaque
    lane-reads : ∀ {Q a y e} (xo : RO Q (out a)) (l : RV.Lane op Q a y e) → W BH (sub-at xo l) y
    lane-reads {a = a} xo l =
      InvAt.world (inv-evʳ m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) U
                     (λ n → lane-r {n} {U = U} (g a) λ k c → lsrc-reads n (λ i → there (there (there (there (ρ i))))) (f a) U (λ {X} j → bind-inv j) k c)
                     (λ i u → u) (sub-at xo l) (proj₁ ol , λ hh w i → proj₂ ol (bh-lh hh) (w-map bh-lh w) i))
        (proj₁ (proj₂ (proj₂ (lane-at op (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
          (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
          (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) xo l))))
      where
        U : ∀ {X} → X ∈ IE B ∷ IE A ∷ ⊤ ∷ Δ → Set
        U i = InvD BH (lookup (hot σ₂ ∷ hot σ₁ ∷ env₀) i)
        ol : Ok LH (sub-at xo l)
        ol = lane-ok xo l

  -- THE LAST REPORT OF A TRACKER that reported.
  isJ : ∀ i (x : Row) → (Σ Pos λ z → Σ Routes λ r → x ≡ (z , Tr i r)) ⊎ (∀ {z r} → x ≡ (z , Tr i r) → ⊥)
  isJ i (z , out (just (inj₂ (i′ , r)))) with i′ ℕ≟ i
  ... | yes refl = inj₁ (z , r , refl)
  ... | no ne    = inj₂ λ { refl → ne refl }
  isJ i (z , out (just (inj₁ _))) = inj₂ λ ()
  isJ i (z , out nothing)         = inj₂ λ ()
  isJ i (z , skip)                = inj₂ λ ()
  isJ i (z , pin _)               = inj₂ λ ()
  isJ i (z , end)                 = inj₂ λ ()

  opaque
    findJ : ∀ i (rx : List Row) → (Σ Pos λ z → Σ Routes λ r → (z , Tr i r) ∈ rx) ⊎ NoJ i rx
    findJ i []       = inj₂ λ ()
    findJ i (x ∷ rx) with isJ i x | findJ i rx
    ... | inj₁ (z , r , refl) | _               = inj₁ (z , r , here refl)
    ... | inj₂ _              | inj₁ (z , r , m) = inj₁ (z , r , there m)
    ... | inj₂ nx             | inj₂ nj          = inj₂ λ { (here e) → nx (sym e) ; (there m) → nj m }

  opaque
    last-of : ∀ i (rx : List Row) {z r} → (z , Tr i r) ∈ rx → Σ Routes λ r′ → LastIn i r′ rx
    last-of i (x ∷ rx) m with findJ i rx
    ... | inj₁ (_ , _ , m′) = shift (last-of i rx m′)
      where
        shift : Σ Routes (λ r′ → LastIn i r′ rx) → Σ Routes λ r′ → LastIn i r′ (x ∷ rx)
        shift (r′ , xs , ys , y , eq , nj) = r′ , x ∷ xs , ys , y , cong (x ∷_) eq , nj
    ... | inj₂ nj with m
    ...   | here refl = _ , [] , rx , _ , refl , nj
    ...   | there m′  = ⊥-elim (nj m′)

  -- AN INSTANT'S ROOT BINDER AT THE DROP: a binder whose tracker reported,
  -- before the drop, its begin of the instant, and whose shown row
  -- of the instant, at or past that one, a lane's value lies below.
  record Root (rx₀ : List Row) (n Z : Pos) : Set₁ where
    field
      {X}     : Set
      jR      : X ∈ Γ
      yf      : Pos
      af      : AIE X
      f-ann   : Ann (EnvHeld.bound eh jR) yf (out af)
      f-begin : proj₂ af ≡ just (instEmit (mark begin) n)
      f-in    : (yf ⊕ [ sub (Jt jR Tt) ] , Tr (pos jR) (routes-past af)) ∈ rx₀
      yr      : Pos
      ar      : AIE X
      r-ann   : Ann (EnvHeld.bound eh jR) yr (out ar)
      r-vis   : Vis ar
      r-under : Rl Z yr
      f≼r     : yf ≼ yr

    -- The root's first row begins the instant, so holds it past.
    f-hold : holds n (routes-past af) ≡ true
    f-hold = begin-holds af f-begin

  -- A lane's row a dead instant of it never meets again: a value, a
  -- completion, or its end.
  data LRow : IE B → Set where
    l-shuts : ∀ {v} → Shuts v → LRow v
    l-end   : ∀ {kd n} → LRow (instEmit (mark (laneDone kd)) n)

  -- A reader's row the scan opens on: a lane's closing row, an outer's
  -- value or completion, or the closer's mark of the outer's end.
  data Opener : Ev (Maybe (Input B)) → Set where
    o-lane  : ∀ {x} → LRow x → Opener (out (Ln x))
    o-outer : ∀ {n′} → Opener (out (just (inj₁ (outerB , instEmit (mark outerOpen) n′))))
    o-done  : ∀ {n′} → Opener (out (just (inj₁ (outerB , instEmit (mark completed) n′))))
    o-close : ∀ {n′} → Opener (out (just (inj₁ (closeB , instEmit (mark outerDone) n′))))

  -- A LANE NEVER MEETS A CLOSING ROW OF AN INSTANT IT SHUT, past its
  -- subscription's instant, outside the exempt instants.
  lane-row-shut : ∀ {x} → LRow x → ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {y}
                → ¬ rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs y
                → ∀ rs₁ rs₂ → Met (RV.Lane op Q a) ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
                → ∀ {q′} → (q′ , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → rootOf y ≡ rootOf q′ → ⊥
  lane-row-shut (l-shuts sv) xo l ns nx rs₁ rs₂ m z bq iq = Counts.sht (lane-counts-own xo l) rs₁ rs₂ m sv z bq iq [ ns , nx ]′
  lane-row-shut l-end        xo l ns nx rs₁ rs₂ m z bq iq = lane-ld-shut-own xo l rs₁ rs₂ m z bq iq [ ns , nx ]′

  -- A prefix a row follows holds no end.
  ends-not : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ∀ {c} → (c , end) ∈ rx₀ → ⊥
  ends-not rx₀ mx zi = ∈-∃++ zi |>′ λ (r₁ , r₂ , eq₁) → nonnil r₁ _ r₂ |>′ λ (z , w , eq) →
    no-end (rx₀ ++ z ∷ w) {[]} (subst (Met M) (sym (++-identityʳ _)) (subst (Met M) (cong (rx₀ ++_) (trans eq₁ eq)) mx)) rx₀ refl

  -- The outer's exemptions are the source's.
  exI-up : ∀ {y} → ExI ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y → ExI cs′ y
  exI-up (atI e)           = pastI (pastI (pastI (atI (trans e (rootOf-ext c [ ix 1 ])))))
  exI-up (pastI (atI e))   = pastI (pastI (pastI (pastI (atI e))))
  exI-up (pastI (pastI x)) = pastI (pastI (pastI (pastI (pastI x))))

  -- An outer's row an instant it shut never meets again: a value, a
  -- completion, or its end.
  data ORow : Ev (IE A) → Set where
    or-sh  : ∀ {v} → Shuts v → ORow (out v)
    or-end : ORow end

  outer-row-shut : ∀ {e} → ORow e → ∀ r₁ r₂ {y} → Met σ₁ ((r₁ ++ r₂) ++ [ (y , e) ]) → proj₂ (cnt r₁) ≡ 0
                 → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → rootOf y ≡ rootOf q → ¬ ExI cs′ y → ⊥
  outer-row-shut (or-sh sv) r₁ r₂ m z bq iq nx = Counts.sht (counts-held H₁) r₁ r₂ (σ₁-run m) sv z bq iq (λ x → nx (exI-up x))
  outer-row-shut or-end     r₁ r₂ m z bq iq nx =
    Held.shut-end H₁ (σ₁-run m) r₁ (r₂ ++ [ (_ , end) ]) (++-assoc r₁ r₂ _) z bq (∈-++⁺ʳ r₂ (here refl)) cl-end iq (λ x → nx (exI-up x))

  -- An outer begin of an instant at a cut, and a row of it past: the
  -- outer's count at the cut names the instant.
  begin-named : ∀ {rs₀ rs₁ r e} → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , e) ]) → ∀ {x₀ n}
              → (x₀ , out (instEmit (mark begin) n)) ∈ rs₀ → nameOf r ≡ n → proj₁ (cnt rs₀) ≡ n
  begin-named {rs₀} {rs₁} {r} {e} rσ {x₀} {n} xi nq = split (∈-∃++ xi)
    where
      nx₀ : n ≡ nameOf x₀
      nx₀ = Held.named H₁ (proj₁ (proj₁ (run-row∈ rσ (∈-++⁺ˡ xi))))

      ir : instantOf r ≡ instantOf x₀
      ir = name-inst {r} {x₀} (trans nq nx₀)

      rσ′ : Met σ₁ ((rs₀ ++ rs₁) ++ (r , e) ∷ [])
      rσ′ = subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ

      split : (Σ _ λ u → Σ _ λ v′ → rs₀ ≡ u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v′) → proj₁ (cnt rs₀) ≡ n
      split (u , v′ , eq) =
        subst (λ w → proj₁ (cnt w) ≡ n) (sym eq) (subst (λ c′ → proj₁ c′ ≡ n) (sym (from-++ r₀ u ((x₀ , out (instEmit (mark begin) n)) ∷ v′)))
          (name-fold {A} (values v′) _ (begin-nm {A} (cnt u) (instEmit (mark begin) n) refl) bg))
        where
          back : ∀ {k} → k ∈ u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v′ → k ∈ rs₀
          back {k} i = subst (k ∈_) (sym eq) i

          rσu : Met σ₁ (u ++ (x₀ , out (instEmit (mark begin) n)) ∷ (v′ ++ rs₁ ++ [ (r , e) ]))
          rσu = subst (Met σ₁) (trans (cong (_++ rs₁ ++ [ (r , e) ]) eq) (++-assoc u _ (rs₁ ++ _))) rσ

          bg-at : ∀ {m} → (Σ Pos λ f → (f , out (instEmit (mark begin) m)) ∈ v′) → m ≡ n
          bg-at (f , fi) =
            trans (Held.named H₁ (proj₁ (proj₁ (run-row∈ rσ (∈-++⁺ˡ (back (∈-++⁺ʳ u (there fi))))))))
              (trans (cong (λ i′ → nm (i′ ∙ [])) (sandwich {x₀} {f} {r} (run-in-order u rσu (∈-++⁺ˡ fi))
                (run-before (rs₀ ++ rs₁) rσ′ (∈-++⁺ˡ (back (∈-++⁺ʳ u (there fi))))) ir)) (sym nx₀))

          bg : ∀ {m} → instEmit (mark begin) m ∈ values v′ → m ≡ n
          bg i = bg-at (values-∈ v′ i)

  -- AN OUTER BEGIN OF AN INSTANT AT A CUT, AND A ROW OF IT PAST: the
  -- outer's count at the cut names the instant, every begin past the first
  -- lying inside it, and holds a route of it if the begin is kept there.
  begun-at : ∀ {rs₀ rs₁ r e} → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , e) ]) → ∀ {x₀ n}
           → (x₀ , out (instEmit (mark begin) n)) ∈ rs₀ → nameOf r ≡ n
           → (proj₂ (cnt rs₀) ≡ 0 → (x₀ , out (instEmit (mark begin) (proj₁ (cnt rs₀)))) ∈ rs₀ → ⊥)
           → Σ ℕ λ k → cnt rs₀ ≡ (n , suc k)
  begun-at {rs₀} rσ {x₀} {n} xi nq kept = count-open (cnt rs₀) nm₀ λ z → kept z (subst (λ n′ → (x₀ , out (instEmit (mark begin) n′)) ∈ rs₀) (sym nm₀) xi)
    where
      nm₀ : proj₁ (cnt rs₀) ≡ n
      nm₀ = begin-named rσ xi nq

  -- …kept there by the outer, outside the exempt instants: a dead route
  -- keeps the value from opening.
  begun : ∀ {rs₀ rs₁ r e} → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , e) ]) → ORow e → ∀ {x₀ n}
        → (x₀ , out (instEmit (mark begin) n)) ∈ rs₀ → nameOf r ≡ n → ¬ ExI cs′ r
        → Σ ℕ λ k → cnt rs₀ ≡ (n , suc k)
  begun {rs₀} {rs₁} {r} rσ ov {x₀} xi nq nx =
    begun-at rσ xi nq λ z bi → outer-row-shut ov rs₀ rs₁ (subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ) z bi
      (cong (_∙ []) (name-inst {r} {x₀} (trans nq (Held.named H₁ (proj₁ (proj₁ (run-row∈ rσ (∈-++⁺ˡ xi)))))))) nx

  -- A LANE ROW PAST THE DROP, OF THE DROPPED INSTANT, WHOSE LANE BEGAN
  -- THE INSTANT BEFORE THE DROP AND NEVER SHUTS THAT BEGIN BEFORE THE ROW,
  -- HELD ITS ROUTE AT THE DROP: its count there names the instant, and
  -- one it had stopped would shut it.
  kept-past : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x))
            → ∀ {u} → u ∈ rx₀ → (leb : LaneEmit Q u (instEmit (mark begin) n))
            → (∀ rs₁ rs₂ → Met (RV.Lane op Q a′) ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
                → (proj₁ (proj₂ leb) , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
            → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  kept-past rx₀ r₁ {y} {x} {r₂} mt {n} nq {Q} {a′} xo l {u} ui leb@(_ , yb , _ , refl , _) shut {c₀} oc₀ = live₀ , trans nm₀ nq , nz
    where
      Z = y ⊕ [ sub LS.J ]

      mw : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln x)) ∷ r₂))
      mw = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      open Named rx₀ mw Z bz Q using (name-at)

      leZ : LaneEmit Q u (instEmit (mark begin) (nameOf Z))
      leZ = subst (λ m → LaneEmit Q u (instEmit (mark begin) m)) (sym nq) leb

      nm₀ : proj₁ c₀ ≡ nameOf Z
      nm₀ = name-at oc₀ [] (++-identityʳ rx₀) (u , ui , leZ)

      ley : LaneEmit Q (Z , out (Ln x)) x
      ley = a′ , y , xo , refl , l

      live₀ : AC.Live [] rx₀ Q
      live₀ = live-at (∈-∃++ ui)
        where
          live-at : (Σ _ λ xs → Σ _ λ ys → rx₀ ≡ xs ++ u ∷ ys) → AC.Live [] rx₀ Q
          live-at (xs , ys , eq) = from (emit-live rx₀ mw xs u ys eq leb)
            where
              from : AC.Live [] xs Q → AC.Live [] rx₀ Q
              from (own , si , _ , _) =
                own , subst (λ z → AC.StartIn [] z Q) (sym eq) (++⁺ˡ si) , (λ dn → done-final (rx₀ ++ r₁) mt ley (++⁺ˡ dn)) ,
                λ (a₁ , b₁ , e , sa , cb) → cut-final (rx₀ ++ r₁) mt ley (a₁ , b₁ ++ r₁ , trans (cong (_++ r₁) e) (++-assoc a₁ b₁ r₁) , sa , ++⁺ˡ cb)

      nz : ¬ proj₂ c₀ ≡ 0
      nz z = ext oc₀ r₁ λ (c₁ , oc₁ , ws , eq) →
        shut (lane-rows oc₀) ws (subst (Met (RV.Lane op Q a′)) (cong (_++ [ (y , out x) ]) eq) (own-snoc (rx₀ ++ r₁) mt xo oc₁ ley))
          (trans (cong proj₂ (cnt-lane oc₀)) z)
          (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ lane-rows oc₀) (sym (trans (cong proj₁ (cnt-lane oc₀)) (trans nm₀ nq)))
            (in-rows′ oc₀ ui leb))

  -- SO DID ONE NEVER SHUTTING ANY ROUTE OF THE ROW'S INSTANT BEFORE THE
  -- ROW: the begin is of the row's instant (`Named.begin-in`).
  kept-at : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n
          → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x))
          → ∀ {u} → u ∈ rx₀ → LaneEmit Q u (instEmit (mark begin) n)
          → (∀ rs₁ rs₂ → Met (RV.Lane op Q a′) ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
              → ∀ {q′} → (q′ , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → rootOf y ≡ rootOf q′ → ⊥)
          → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  kept-at rx₀ r₁ {y} {x} {r₂} mt {n} nq {Q} {a′} xo l {u} ui leb@(_ , yb , _ , refl , _) shut {c₀} =
    kept-past rx₀ r₁ mt nq xo l ui leb (λ rs₁ rs₂ m z bi → shut rs₁ rs₂ m z bi iq) {c₀}
    where
      Z = y ⊕ [ sub LS.J ]

      mw : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln x)) ∷ r₂))
      mw = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      open Named rx₀ mw Z bz Q using (begin-in)

      leZ : LaneEmit Q u (instEmit (mark begin) (nameOf Z))
      leZ = subst (λ m → LaneEmit Q u (instEmit (mark begin) m)) (sym nq) leb

      iq : rootOf y ≡ rootOf yb
      iq = cong (_∙ []) (trans (sym (instant-⊕ y [ sub LS.J ])) (trans (sym (begin-in ui leZ)) (instant-⊕ yb [ sub LS.J ])))

  -- A DROPPED INSTANT'S LANE ROW PAST THE DROP whose lane held its route
  -- at the drop: the lanes counter keeps what a live lane holds, which the
  -- drop left empty.
  dead-at : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → ∀ {n} → Dry (St rx₀) n → nameOf (y ⊕ [ sub LS.J ]) ≡ n
          → ∀ {Q} → (∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0) → ⊥
  dead-at rx₀ r₁ {y} {x} {r₂} mt d nq {Q} kept = oc-total Q rx₀ λ (c₀ , oc₀) →
    let (lv , cn , nz) = kept oc₀
        (z , w , eq) = nonnil r₁ (y ⊕ [ sub LS.J ] , out (Ln x)) r₂
        (_ , sp , t0 , _) = d
        mx₀ = subst (Met M) (trans (++-assoc rx₀ r₁ _) (cong (rx₀ ++_) eq)) mt
    in lanes-floor-at rx₀ {proj₁ z} {proj₂ z} {w} ⊤ mx₀ (y ⊕ [ sub LS.J ])
         (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) lv oc₀ (trans cn (sym nq)) nz (λ _ _ → tt) (λ _ → sp)
         (lanes-of {St rx₀} t0)

  -- A binder row nothing reads: a mark, or a silent row.
  data Quiet {X : Set} : Ev (AIE X) → Set where
    q-mark : ∀ {r mk n} → Quiet (out (r , just (instEmit (mark mk) n)))
    q-skip : Quiet skip
    q-pin  : ∀ {r} → Quiet (pin r)

  -- A LANE'S VALUE OR COMPLETION PAST ITS BURST, outside the exempt
  -- instants, FOLLOWS A BEGIN OF ITS NAME in the lane: the run met up to
  -- it holds a route of its name (`lane-covered`), which a begin there
  -- opened.
  shuts-begun : ∀ {Q a′ y v} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out v)) → Shuts v → ¬ rootOf y ≡ rootOf (sub-at xo l)
              → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
              → ¬ ¬ Σ Pos λ w → RV.Lane op Q a′ w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
  shuts-begun {y = y} xo l sv ns nx κ = lane-reach xo l tt λ (rs , run) →
    let (_ , eq) = lane-covered xo run rs [] refl l (shuts-carried sv) (λ (_ , r) → ns r)
                     (λ e′ → nx (exI-at {y = y ⊕ [ sub LS.J ]} {y} (instant-⊕ y [ sub LS.J ]) (pastI (pastI (pastI (pastI (pastI (ex-exI e′))))))))
    in [ (λ (w , i) → let i′ = subst (λ n → (w , out (instEmit (mark begin) n)) ∈ rs) (cong proj₁ eq) i
                     in κ (w , proj₁ (run-row∈ run (∈-++⁺ˡ i′)) , run-before rs run i′))
       , (λ { (_ , _ , ()) }) ]′ (cnt-begin r₀ rs (cong proj₂ eq))

  -- NO LANE ROW LIES OVER A BINDER'S END: the end is a hot row of the
  -- lane's world, which holds none.
  lane-off : ∀ {Q a′ w x} (xo : RO Q (out a′)) → RV.Lane op Q a′ w (out x) → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → ¬ w ⊑ yE
  lane-off xo l J aE wE = proj₂ (lane-ok xo l) (inj₂ (inj₂ (inj₂ (ann-hot-end eh J aE)))) (w-map bh-lh (lane-reads xo l)) (⊑-inside wE)


  -- An exempt instant of the scan's is one of the merge's.
  ex-cs′ : ∀ {y} → ExI (P ∷ cs) y → ExI cs′ y
  ex-cs′ (atI r)   = atI r
  ex-cs′ (pastI x) = pastI (pastI (pastI (pastI (pastI x))))

  -- A LANE SUBSCRIBED BEFORE A BINDER TIMER'S INSTANT THAT SENDS A ROW
  -- OF IT UNDER THE BINDER'S END BEGAN IT BEFORE THAT END: its row follows
  -- a begin of its name, whose lane keeps its program's first begin
  -- (`CombFirst.lane-first`), before the end and not over it.
  lane-begun : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → LRow x → ¬ rootOf y ≡ rootOf (sub-at xo l)
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
             → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
             → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
             → ¬ ¬ Σ Pos λ w → RV.Lane op Q a′ w (out (instEmit (mark begin) (nameOf (y ⊕ [ sub LS.J ])))) × w ≺ y × (w ⊕ [ sub LS.J ]) ≺ yE
  lane-begun {Q} {a′} {y} xo l lr ns nx J wt {yE} aE (zs , eq) iE κ =
    row-begun l lr ns λ (w , lw , wy) →
      let iyw : instant y ≡ instant w
          iyw = name-eq {y} {w} (lane-named xo lw)
          iyE : instant y ≡ instant yE
          iyE = trans (sym (instant-⊕ y [ sub LS.J ])) (trans (cong instant eq) (instant-⊕ yE zs))
          nxw : ¬ ExI (sub-at xo l ∷ cs) w
          nxw = λ { (atI r) → ns (trans (root-inst {y} {w} iyw) r)
                  ; (pastI e′) → nx (exI-at {y = y ⊕ [ sub LS.J ]} {w} (trans (instant-⊕ y [ sub LS.J ]) iyw) (pastI (pastI (pastI (pastI (pastI e′)))))) }
      in end-opened J wt (λ x → ex-cs′ (pastI x)) nx aE (trans (cong instant eq) (instant-⊕ yE zs)) iE λ oE →
         lane-first xo l lw nxw J wt oE (trans (sym iyw) iyE) iE λ (w′ , lw′ , w′w , w′E , _) →
           κ ( w′
             , subst (λ n → RV.Lane op Q a′ w′ (out (instEmit (mark begin) n))) (sym (nameOf-rl {y ⊕ [ sub LS.J ]} {y} ([ sub LS.J ] , refl))) lw′
             , ≼-≺-≺ {w′} {w} {y} w′w wy
             , past-sub {w′} {w′ ⊕ [ sub LS.J ]} {yE} ([ sub LS.J ] , refl) (≺→≼ {w′} {yE} w′E) (lane-off xo lw′ J aE))
    where
      row-begun : ∀ {x} (l₀ : RV.Lane op Q a′ y (out x)) → LRow x → ¬ rootOf y ≡ rootOf (sub-at xo l₀)
                → ¬ ¬ Σ Pos λ w → RV.Lane op Q a′ w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
      row-begun l₀ (l-shuts sv) ns₀ = shuts-begun xo l₀ sv ns₀ nx
      row-begun l₀ l-end ns₀ =
        lane-done-begun xo l₀ (λ (_ , r) → ns₀ r)
          (λ e′ → nx (exI-at {y = y ⊕ [ sub LS.J ]} {y} (instant-⊕ y [ sub LS.J ]) (pastI (pastI (pastI (pastI (pastI (ex-exI e′))))))))

  -- AN OUTER SENDING A CLOSING ROW OF A BINDER TIMER'S INSTANT, outside
  -- the exempt instants, BEGAN IT BEFORE THE BINDER'S END: the trigger's
  -- row follows a begin of its instant (`CombBegun.opens₁`), which follows
  -- the trigger's first begin, before the end (`CombBegun.trig-first`);
  -- the outer shows it, so the source met it.
  outer-begun-inst : ∀ rx₁ {r v rx₂} → Met M (rx₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ rx₂)
                   → Shuts v → σ₁ r (out v) → ¬ ExI cs′ (r ⊕ [ sub OS.J ])
                   → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                   → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant r ≡ instant yE → instant yE ≡ cascade t e l′
                   → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (r ⊕ [ sub OS.J ])))))) ∈ rx₁ × w ≺ yE
  outer-begun-inst rx₁ {r} {v} mx sv σr nx J wt {yE} aE irE iE κ =
    end-opened J wt (λ x → ex-cs′ (pastI x)) nx aE (trans (instant-⊕ r [ sub OS.J ]) irE) iE λ oE →
    opens₁ (proj₁ σr) (shuts-carried sv) (λ e′ → nx (ex-cs′ (exI-ext [ sub OS.J ] (ex-trig e′)))) λ (w₁ , tw₁ , w₁r , iw₁) →
      trig-first (σw₁ tw₁ w₁r) (λ e′ → nx (ex-cs′ (exI-at {y = r ⊕ [ sub OS.J ]} {w₁} (trans (instant-⊕ r [ sub OS.J ]) (sym iw₁)) (ex-σ₁ e′))))
        J wt oE (trans iw₁ irE) iE λ (w , σw , ww₁ , wE , _) →
        let wr = OS.mono σw σr (≼-≺-≺ {w} {w₁} {r} ww₁ w₁r) in
        outer-shown σw (mq′ mr) (≺→≼ {w ⊕ [ sub OS.J ]} {r ⊕ [ sub OS.J ]} wr) λ (_ , _ , mo , _ , _ , pn) →
          κ ( w ⊕ [ sub OS.J ]
            , subst (λ n → (w ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₁)
                (sym (nameOf-rl {r ⊕ [ sub OS.J ]} {r} ([ sub OS.J ] , refl)))
                (in-prefix rx₁ mx (run-has (InvAt.func I-M) mx (shown-at (toM mo) (pn refl)) tt tt (≺→≼ {w ⊕ [ sub OS.J ]} {r ⊕ [ sub OS.J ]} wr) (∈-++⁺ʳ rx₁ (here refl))) wr)
            , past-sub {w} {w ⊕ [ sub OS.J ]} {yE} ([ sub OS.J ] , refl) (≺→≼ {w} {yE} wE) (off-σ₁ σw J aE))
    where
      mr : M (r ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , opening {A} {B} v))))
      mr = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
      σw₁ : ∀ {w₁} → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) w₁ (out (instEmit (mark begin) (nameOf r))) → w₁ ≺ r
          → σ₁ w₁ (out (instEmit (mark begin) (nameOf r)))
      σw₁ {w₁} tw₁ w₁r = tw₁ , λ {c₁} ce → ≺→≼ {w₁} {c₁} (≺-≼-≺ {w₁} {r} {c₁} w₁r (proj₂ σr ce))

  -- …under the binder's end, in its instant.
  outer-begun-end : ∀ rx₁ {r v rx₂} → Met M (rx₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ rx₂)
                  → Shuts v → σ₁ r (out v) → ¬ ExI cs′ (r ⊕ [ sub OS.J ])
                  → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                  → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (r ⊕ [ sub OS.J ]) yE → instant yE ≡ cascade t e l′
                  → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (r ⊕ [ sub OS.J ])))))) ∈ rx₁ × w ≺ yE
  outer-begun-end rx₁ {r} mx sv σr nx J wt {yE} aE (zs , eq) =
    outer-begun-inst rx₁ mx sv σr nx J wt aE (trans (sym (instant-⊕ r [ sub OS.J ])) (trans (cong instant eq) (instant-⊕ yE zs)))

  -- A CLOSER'S `outerDone` OF A BINDER TIMER'S INSTANT, outside the exempt
  -- instants, HAS AN OUTER BEGIN OF ITS NAME BEFORE IT, BEFORE THE BINDER'S
  -- END: the outer's end under the mark (`CatDone.done-under`) follows a
  -- begin of its instant, and the outer's rows lie before the mark
  -- (`CatDone.before-done`).
  close-begun-inst : ∀ rx₁ {c₂ w′ n′ rx₂} → Met M (rx₁ ++ (c₂ ⊕ [ sub w′ ] , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∷ rx₂)
                   → σ₂ c₂ (out (instEmit (mark outerDone) n′)) → ¬ ExI cs′ (c₂ ⊕ [ sub w′ ])
                   → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                   → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant c₂ ≡ instant yE → instant yE ≡ cascade t e l′
                   → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (c₂ ⊕ [ sub w′ ])))))) ∈ rx₁ × w ≺ yE
  close-begun-inst rx₁ {c₂} {w′} {n′} mx σc nx J wt {yE} aE icE iE κ =
    let (y , σy , (zs , cy)) = CD.done-under (proj₁ σc) (_ , refl)
        icy = trans (cong instant cy) (instant-⊕ y zs)
        nyZ = trans (sym (nameOf-rl {c₂} {y} (zs , cy))) (sym (nameOf-rl {c₂ ⊕ [ sub w′ ]} {c₂} ([ sub w′ ] , refl)))
    in
    end-opened J wt (λ x → ex-cs′ (pastI x)) nx aE (trans (instant-⊕ c₂ [ sub w′ ]) icE) iE λ oE →
    opens₁ (proj₁ σy) c-end (λ e′ → nx (ex-cs′ (exI-at {y = c₂ ⊕ [ sub w′ ]} {y} (trans (instant-⊕ c₂ [ sub w′ ]) icy) (ex-trig e′)))) λ (w₁ , tw₁ , w₁y , iw₁) →
      trig-first (tw₁ , λ {c₁} ce → ≺→≼ {w₁} {c₁} (≺-≼-≺ {w₁} {y} {c₁} w₁y (proj₂ σy ce)))
        (λ e′ → nx (ex-cs′ (exI-at {y = c₂ ⊕ [ sub w′ ]} {w₁} (trans (instant-⊕ c₂ [ sub w′ ]) (trans icy (sym iw₁))) (ex-σ₁ e′))))
        J wt oE (trans iw₁ (trans (sym icy) icE)) iE λ (w , σw , _ , wE , _) →
        let wZ = CD.before-done σw (proj₁ σc) (_ , refl) OS.J w′ in
        outer-shown σw (mq′ mz) (≺→≼ {w ⊕ [ sub OS.J ]} {c₂ ⊕ [ sub w′ ]} wZ) λ (_ , _ , mo , _ , _ , pn) →
          κ ( w ⊕ [ sub OS.J ]
            , subst (λ n → (w ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₁) nyZ
                (in-prefix rx₁ mx (run-has (InvAt.func I-M) mx (shown-at (toM mo) (pn refl)) tt tt (≺→≼ {w ⊕ [ sub OS.J ]} {c₂ ⊕ [ sub w′ ]} wZ) (∈-++⁺ʳ rx₁ (here refl))) wZ)
            , past-sub {w} {w ⊕ [ sub OS.J ]} {yE} ([ sub OS.J ] , refl) (≺→≼ {w} {yE} wE) (off-σ₁ σw J aE))
    where
      mz : M (c₂ ⊕ [ sub w′ ]) (out (just (inj₁ (closeB , instEmit (mark outerDone) n′))))
      mz = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))

  -- An outer begin the source met is one of the outer's own rows.
  begin-proj : ∀ {rx rs n} → BProj outerB (opening {A} {B}) OS.J rx rs → Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx)
             → Σ Pos λ x₀ → (x₀ , out (instEmit (mark begin) n)) ∈ rs
  begin-proj pr (w , wi) with bproj-in pr wi
  ... | y₀ , x₀ , _ , eq , x₀i with open-begin {A} {B} (sym eq)
  ...   | refl = y₀ , x₀i

  -- The outer's run through a value, cut at a prefix.
  cut-run : ∀ rx₀ r₁ {r v} → σ₁ r (out v)
          → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀
          → ∀ {rsA} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ])) rsA → Met σ₁ rsA
          → Σ _ λ rs₁ → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , out v) ])
  cut-run rx₀ r₁ {r} {v} σr {rs₀} pr₀ rσ₀ prA rσA with bproj-++ rx₀ prA
  ...   | rsa , rsb , refl , pa , pb with bproj-snoc r₁ pb
  ...     | rs₁ , y , x , pm , refl , qy , _ with ⊕-injˡ r y qy
  ...       | refl with bproj-det (λ {y} {e} {e′} s s′ → InvAt.func I₁ (proj₁ s) (proj₁ s′)) pa pr₀ refl (λ i → proj₁ (run-row∈ rσA (∈-++⁺ˡ i))) (λ i → proj₁ (run-row∈ rσ₀ i))
  ...         | refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rσA (∈-++⁺ʳ rs₀ (∈-++⁺ʳ rs₁ (here refl)))))) (proj₁ σr)
  ...           | refl = rs₁ , rσA

  -- THE OUTER'S RUN THROUGH A VALUE THE SOURCE MET, CUT AT A PREFIX: the
  -- outer rows the prefix projects, then the outer's up to the value.
  outer-cut : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂) → σ₁ r (out v)
            → Σ _ λ rs₀ → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ × Σ _ λ rs₁ → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , out v) ])
  outer-cut rx₀ r₁ {r₂} {r} {v} mx σr =
    let (rs₀ , pr₀ , rσ₀ , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing rx₀) (src-op tk env′ m) (run-prefix rx₀ mx))
        (_ , prA , rσA , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))) (src-op tk env′ m) (run-prefix (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))
                                (subst (Met M) (trans (cong (rx₀ ++_) (sym (++-assoc r₁ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ] r₂))) (sym (++-assoc rx₀ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]) r₂))) mx)))
    in rs₀ , pr₀ , cut-run rx₀ r₁ σr pr₀ rσ₀ prA rσA

  -- AN OUTER VALUE OPENING PAST A PREFIX, outside the exempt instants,
  -- OF AN INSTANT THE OUTER BEGAN IN THE PREFIX, HAD IT HELD BY THE OUTER
  -- AT THE PREFIX'S END: the outer's count at the value holds it, and rose
  -- there from the prefix's only by a begin of it.
  outer-across : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂)
               → Shuts v → σ₁ r (out v) → ∀ {n} → nameOf r ≡ n → ¬ ExI cs′ r
               → ¬ ¬ Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀)
               → Σ _ λ rs₀ → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ × Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  outer-across rx₀ r₁ {r₂} {r} {v} mx sv σr nq nx ob =
    let (rs₀ , pr₀ , rs₁ , rσ) = outer-cut rx₀ r₁ mx σr
    in rs₀ , pr₀ , cnt-stable (cnt rs₀) (nameOf r) λ κ → ob λ ob →
         κ (subst (λ n′′ → Σ ℕ λ k → cnt rs₀ ≡ (n′′ , suc k)) (sym nq) (begun rσ (or-sh sv) (proj₂ (begin-proj pr₀ ob)) nq nx))

  -- An outer completion the source met is the outer's own.
  opaque
    done-row : ∀ {rx} → Met M rx → ∀ {k n} → (k , out (just (inj₁ (outerB , instEmit (mark completed) n)))) ∈ rx
             → Σ Pos λ c → σ₁ c (out (instEmit (mark completed) n)) × k ≡ c ⊕ [ sub OS.J ]
    done-row {rx} mt i =
      let (rs , pr , run , _) = OS.run′ (subst (λ d → Run (enter d P) nothing rx) (src-op tk env′ m) mt)
          (c′ , x , k≡ , j , hx) = bproj-memʰ pr i
      in c′ , subst (λ x′ → σ₁ c′ (out x′)) (open-mark hx (λ ())) (proj₁ (run-row∈ run j)) , k≡

  -- NO OUTER CLOSING ROW OF A DROPPED INSTANT PAST THE DROP THE OUTER
  -- BEGAN BEFORE IT, outside the exempt instants: the outer's count at the
  -- drop holds its instant, and the scan's outer counter with it.
  outer-kept : ∀ rx₀ r₁′ {r₂′ r v} → Met M (rx₀ ++ r₁′ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂′)
                 → ∀ {n} → Dry (St rx₀) n
                 → Shuts v → σ₁ r (out v) → nameOf (r ⊕ [ sub OS.J ]) ≡ n → ¬ ExI cs′ (r ⊕ [ sub OS.J ])
                 → ¬ ¬ Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀) → ⊥
  outer-kept rx₀ r₁′ {r₂′} {r} mx d sv σr nq nx ob =
    let Jr = rootOf-ext r [ sub OS.J ]
        (rs₀ , pr₀ , kk , cov) = outer-across rx₀ r₁′ mx sv σr (trans (cong nm (sym Jr)) nq) (λ e → nx (exI-root (sym Jr) e)) ob
        (_ , k , o) = outer-held-at rx₀ ⊤ mx q bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) nod rs₀ pr₀
                        (trans cov (cong (_, suc kk) (cong nm (sym Jr))))
    in 0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d)))) (cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o))
    where
      S = St rx₀
      q = r ⊕ [ sub OS.J ]

      mx′ : Met M ((rx₀ ++ r₁′) ++ (q , out (just (inj₁ (outerB , opening {A} {B} _)))) ∷ r₂′)
      mx′ = subst (Met M) (sym (++-assoc rx₀ r₁′ _)) mx

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ q
      bz i = met-before (rx₀ ++ r₁′) mx′ (∈-++⁺ˡ i)

      nod : ∀ {k′ n″} → M k′ (out (just (inj₁ (closeB , instEmit (mark outerDone) n″)))) → k′ ≺ q → instantOf k′ ≡ instantOf q → ⊥
      nod {k′} mk kq _ = ≺-absurd {k′} {q} kq (outer-before-done (proj₁ (run-row∈ mx′ (∈-++⁺ʳ (rx₀ ++ r₁′) (here refl)))) mk)

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()
