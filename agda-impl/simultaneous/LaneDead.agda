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
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.Read using (Run)
open import denotation.EmissionSet using (DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; ok-step; Lawful; ⊕-injˡ; W; _⊑_; InvD; InvAt; _∪ʰ_; inv-widen)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.InvReads using (inv-evʳ; lane-r; lsrc-reads; src-reads; extᵛ)
open import simultaneous.SObs using (lone; module Elaborate; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; outerOpen; laneStart; laneDone; outerDone; completed; valuesOf; Mark)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; ex-exI; exI-ext; cnt; nameOf; nm; nm-inst; cl-end)
open import simultaneous.AnnHolds using (Vis; v-value; v-end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Counts; Shuts; counts-held; shuts-carried)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; module FlatHots; IH; Fresh; Bound; Ann; module Binds; Outside)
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
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl; nameOf-rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import denotation.Laws.Modulus using (≺-absurd; ≺→≼; ≼-≺-≺; ≺-≼-≺)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open import simultaneous.LaneHelp using (cnt-stable; bproj-++; bproj-det; open-begin; exI-root; nm-count; nonnil; name-fold; begin-nm;
  run-in-order)
open import simultaneous.HeldBase using (sandwich; root-inst; exI-at)
open import simultaneous.ColdRuns using (values-∈)
open import simultaneous.Shut using (r₀)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)



module LaneDead (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-first; lane-done-begun; lane-named)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (opens₁; trig-first; off-σ₁; ex-trig; ex-σ₁)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj; cv-in; none-past-at; hand-on; held-of)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; Dropped; module ReportPast)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-first; Timed; timed; climb)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH; Hand; module Hand; queued-hand; module Base)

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
  begin-src : ∀ {rx} → Met M rx → ∀ {k n} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx
            → Σ Pos λ q → Σ _ λ b → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
  begin-src {rx} mx i with laid-in op init rx i
  ... | laid rx₁ {q} {x} rx₂ refl vi with react-sent op (past op init rx₁) x vi
  ...   | routed {b = b} _ refl = q , b , ∈-++⁺ʳ rx₁ (here refl)

  -- An instant's root leads each of its positions.
  root-⊑ : ∀ x → rootOf x ⊑ x
  root-⊑ (i ∙ zs) = zs , refl

  -- One name, one instant.
  name-inst : ∀ {q z} → nameOf q ≡ nameOf z → instantOf q ≡ instantOf z
  name-inst {q} {z} e = trans (sym (nm-inst (instantOf q))) (trans (cong instantOf e) (nm-inst (instantOf z)))

  -- A POSITION OF A LANE'S WORLD LEADING AN EARLIER LANE ROW leads its
  -- own lane's.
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

  -- The hots the outer reads: the binders' rows, and its trigger's.
  HO : Pos → Set
  HO = BH ∪ʰ σ₀

  ho-h : ∀ {h} → HO h → Hots env₀ h
  ho-h (inj₁ x) = inj₁ x
  ho-h (inj₂ b) = inj₂ (bh-env b)

  ok-o : Ok (Hots env₀) (c ⊕ [ ix 1 ])
  ok-o = ok-step c ok₀′

  -- THE OUTER'S WORLD JOINS ONLY ITS BINDERS' ROWS, and its trigger's.
  outer-reads : ∀ {y e} → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) y e → W HO (c ⊕ [ ix 1 ]) y
  outer-reads =
    InvAt.world (inv-evʳ m trig env₀ U (λ n → tt , λ b → src-reads n ρ s U₀ (λ j → inv-widen {t = σ₀} {d = lookup env (ρ (∈-map⁺ AIE j))} (bind-inv j)) b) gᵒ
                   (c ⊕ [ ix 1 ]) (proj₁ ok-o , λ hh w i → proj₂ ok-o (ho-h hh) (w-map ho-h w) i))
    where
      U₀ : ∀ {X} → X ∈ Δ → Set
      U₀ i = InvD HO (lookup env i)
      U : ∀ {X} → X ∈ ⊤ ∷ Δ → Set
      U = extᵛ U₀
      gᵒ : ∀ {X} (i : X ∈ ⊤ ∷ Δ) → U i → InvD HO (lookup env₀ i)
      gᵒ (here refl) _ = lawful-hot {H = BH} L₀
      gᵒ (there i) u   = u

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

  findJ : ∀ i (rx : List Row) → (Σ Pos λ z → Σ Routes λ r → (z , Tr i r) ∈ rx) ⊎ NoJ i rx
  findJ i []       = inj₂ λ ()
  findJ i (x ∷ rx) with isJ i x | findJ i rx
  ... | inj₁ (z , r , refl) | _               = inj₁ (z , r , here refl)
  ... | inj₂ _              | inj₁ (z , r , m) = inj₁ (z , r , there m)
  ... | inj₂ nx             | inj₂ nj          = inj₂ λ { (here e) → nx (sym e) ; (there m) → nj m }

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
  ends-not rx₀ mx zi with ∈-∃++ zi
  ... | r₁ , r₂ , refl with nonnil r₁ _ r₂
  ...   | z , w , eq = no-end (rx₀ ++ z ∷ w) {[]} (subst (Met M) (sym (++-identityʳ _)) (subst (Met M) (cong (rx₀ ++_) eq) mx)) rx₀ refl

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

  -- AN OUTER BEGIN OF AN INSTANT AT THE DROP, AND A VALUE OF IT PAST:
  -- the outer's count at the drop names the instant, every begin past the
  -- first lying inside it, and holds a route of it, a dead one keeping the
  -- value from opening.
  begun : ∀ {rs₀ rs₁ r e} → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , e) ]) → ORow e → ∀ {x₀ n}
        → (x₀ , out (instEmit (mark begin) n)) ∈ rs₀ → nameOf r ≡ n → ¬ ExI cs′ r
        → Σ ℕ λ k → cnt rs₀ ≡ (n , suc k)
  begun {rs₁ = rs₁} {r} {e} rσ ov {x₀} {n} xi nq nx with ∈-∃++ xi
  ... | u , v′ , refl = decide (cnt (u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v′)) nm₀ z₀
    where
      rs₀ : List (Pos × Ev (IE A))
      rs₀ = u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v′

      σx : σ₁ x₀ (out (instEmit (mark begin) n))
      σx = proj₁ (run-row∈ rσ (∈-++⁺ˡ xi))

      nx₀ : n ≡ nameOf x₀
      nx₀ = Held.named H₁ (proj₁ σx)

      ir : instantOf r ≡ instantOf x₀
      ir = name-inst {r} {x₀} (trans nq nx₀)

      rσ′ : Met σ₁ ((rs₀ ++ rs₁) ++ (r , e) ∷ [])
      rσ′ = subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ

      rσu : Met σ₁ (u ++ (x₀ , out (instEmit (mark begin) n)) ∷ (v′ ++ rs₁ ++ [ (r , e) ]))
      rσu = subst (Met σ₁) (++-assoc u _ (rs₁ ++ _)) rσ

      bg : ∀ {m} → instEmit (mark begin) m ∈ values v′ → m ≡ n
      bg {m} i with values-∈ v′ i
      ... | f , fi =
        let xf = run-in-order u rσu (∈-++⁺ˡ fi)
            fr = run-before (rs₀ ++ rs₁) rσ′ (∈-++⁺ˡ (∈-++⁺ʳ u (there fi)))
            fx = sandwich {x₀} {f} {r} xf fr ir
            σf = proj₁ (run-row∈ rσ (∈-++⁺ˡ (∈-++⁺ʳ u (there fi))))
        in trans (Held.named H₁ (proj₁ σf)) (trans (cong (λ i′ → nm (i′ ∙ [])) fx) (sym nx₀))

      nm₀ : proj₁ (cnt rs₀) ≡ n
      nm₀ = subst (λ c′ → proj₁ c′ ≡ n) (sym (from-++ r₀ u ((x₀ , out (instEmit (mark begin) n)) ∷ v′)))
              (name-fold {A} (values v′) _ (begin-nm {A} (cnt u) (instEmit (mark begin) n) refl) bg)

      z₀ : proj₂ (cnt rs₀) ≡ 0 → ⊥
      z₀ z = outer-row-shut ov rs₀ rs₁ rσ′ z
               (subst (λ n′ → (x₀ , out (instEmit (mark begin) n′)) ∈ rs₀) (sym nm₀) xi)
               (cong (_∙ []) ir) nx

      decide : ∀ c′ → proj₁ c′ ≡ n → (proj₂ c′ ≡ 0 → ⊥) → Σ ℕ λ k → c′ ≡ (n , suc k)
      decide (_ , 0)     _    z = ⊥-elim (z refl)
      decide (_ , suc k) refl _ = k , refl

  -- A LANE ROW PAST THE DROP, OF THE DROPPED INSTANT, WHOSE LANE BEGAN
  -- THE INSTANT BEFORE THE DROP AND NEVER SHUTS A ROUTE OF IT BEFORE THE
  -- ROW, HELD ITS ROUTE AT THE DROP: its count there names the instant,
  -- and one it had stopped would shut it.
  kept-at : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n
          → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x))
          → ∀ {u} → u ∈ rx₀ → LaneEmit Q u (instEmit (mark begin) n)
          → (∀ rs₁ rs₂ → Met (RV.Lane op Q a′) ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
              → ∀ {q′} → (q′ , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → rootOf y ≡ rootOf q′ → ⊥)
          → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  kept-at rx₀ r₁ {y} {x} {r₂} mt {n} nq {Q} {a′} xo l {u} ui leb@(_ , yb , _ , refl , _) shut {c₀} oc₀ = live₀ , trans nm₀ nq , nz
    where
      Z = y ⊕ [ sub LS.J ]

      mw : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln x)) ∷ r₂))
      mw = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      open Named rx₀ mw Z bz Q using (name-at; begin-in)

      leZ : LaneEmit Q u (instEmit (mark begin) (nameOf Z))
      leZ = subst (λ m → LaneEmit Q u (instEmit (mark begin) m)) (sym nq) leb

      nm₀ : proj₁ c₀ ≡ nameOf Z
      nm₀ = name-at oc₀ [] (++-identityʳ rx₀) (u , ui , leZ)

      ley : LaneEmit Q (Z , out (Ln x)) x
      ley = a′ , y , xo , refl , l

      live₀ : AC.Live [] rx₀ Q
      live₀ with ∈-∃++ ui
      ... | xs , ys , eq =
        let (own , si , _ , _) = emit-live rx₀ mw xs u ys eq leb
        in own , subst (λ z → AC.StartIn [] z Q) (sym eq) (++⁺ˡ si) , (λ dn → done-final (rx₀ ++ r₁) mt ley (++⁺ˡ dn)) ,
           λ (a₁ , b₁ , e , sa , cb) → cut-final (rx₀ ++ r₁) mt ley (a₁ , b₁ ++ r₁ , trans (cong (_++ r₁) e) (++-assoc a₁ b₁ r₁) , sa , ++⁺ˡ cb)

      nz : ¬ proj₂ c₀ ≡ 0
      nz z = ext oc₀ r₁ λ (c₁ , oc₁ , ws , eq) →
        shut (lane-rows oc₀) ws (subst (Met (RV.Lane op Q a′)) (cong (_++ [ (y , out x) ]) eq) (own-snoc (rx₀ ++ r₁) mt xo oc₁ ley))
          (trans (cong proj₂ (cnt-lane oc₀)) z)
          (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ lane-rows oc₀) (sym (trans (cong proj₁ (cnt-lane oc₀)) (trans nm₀ nq)))
            (in-rows′ oc₀ ui leb))
          (cong (_∙ []) (trans (sym (instant-⊕ y [ sub LS.J ])) (trans (sym (begin-in ui leZ)) (instant-⊕ yb [ sub LS.J ]))))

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

  -- An outer's mark a reader opens on: its value's, or its completion.
  data OuterOpen : Mark → Set where
    oo-open : OuterOpen outerOpen
    oo-done : OuterOpen completed

  -- NO READER'S OPENING ROW LIES UNDER A QUIET ROW OF A TIMER BINDER'S
  -- INSTANT: under a mark or a silent row the outer and the lanes send no
  -- value and no end (each program's `IH.echo`), and each opening row
  -- answers one, lying under it.
  postulate
    -- A lane's closing row answers the lane program's value or end, and
    -- lies below it (`RV.Lane`, `lane-begins`); the lane program echoes.
    lane-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z x} → (Z , out (Ln x)) ∈ rest → LRow x → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
    -- The outer's opening mark answers the trigger's value or end, below
    -- it (`ro-row`, `outer-shown`); the trigger echoes as its source does.
    outer-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z mk n′} → (Z , out (just (inj₁ (outerB , instEmit (mark mk) n′)))) ∈ rest → OuterOpen mk
                → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
    -- The closer's mark answers the outer's end, below it.
    close-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z n′} → (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∈ rest → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥

  opener-quiet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → Quiet e′ → y ⊑ Z → instant y ≡ cascade t e l → ⊥
  opener-quiet rx₀ mx zi (o-lane lr) = lane-quiet rx₀ mx zi lr
  opener-quiet rx₀ mx zi o-outer     = outer-quiet rx₀ mx zi oo-open
  opener-quiet rx₀ mx zi o-done      = outer-quiet rx₀ mx zi oo-done
  opener-quiet rx₀ mx zi o-close     = close-quiet rx₀ mx zi

  -- A TIMER BINDER'S ROW A READER'S OPENING ROW LIES UNDER IS SHOWN THERE,
  -- or one of its instant is: a value, the annotation's end, or the end
  -- itself, the opening row below it.
  -- REFUTED: 5aaa509e without the end itself, by `concat` of the binder and a
  --   cold lane: the lane's value lies under the binder's end, below no
  --   shown row of the binder's, the annotation's rows lying flat.
  opener-shown : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → y ⊑ Z → instant y ≡ cascade t e l
               → (Σ Pos λ yr → Σ (AIE X) λ ar → Ann (EnvHeld.bound eh J) yr (out ar) × Vis ar × Rl Z yr × instant yr ≡ cascade t e l)
                 ⊎ (Σ Pos λ yE → Ann (EnvHeld.bound eh J) yE end × Rl Z yE × instant yE ≡ cascade t e l)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , nothing)} (a , _) yZ iy = inj₁ (y , _ , a , v-end , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , just (instEmit (value v) n))} (a , _) yZ iy = inj₁ (y , _ , a , v-value , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {end} (a , _) yZ iy = inj₂ (y , a , yZ , iy)
  opener-shown rx₀ mx zi oz nx J w {y} {out (r , just (instEmit (mark mk) n))} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w pa q-mark yZ iy)
  opener-shown rx₀ mx zi oz nx J w {y} {skip} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w pa q-skip yZ iy)
  opener-shown rx₀ mx zi oz nx J w {y} {pin q} pa yZ iy = ⊥-elim (opener-quiet rx₀ mx zi oz nx J w pa q-pin yZ iy)

  postulate
    -- A LANE'S VALUE OR COMPLETION PAST ITS BURST, outside the exempt
    -- instants, FOLLOWS A BEGIN OF ITS NAME in the lane: the run met up to
    -- it holds a route of its name, as for a `laneDone`
    -- (`CombFirst.lane-done-begun`).
    shuts-begun : ∀ {Q a′ y v} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out v)) → Shuts v → ¬ rootOf y ≡ rootOf (sub-at xo l)
                → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                → ¬ ¬ Σ Pos λ w → RV.Lane op Q a′ w (out (instEmit (mark begin) (nameOf y))) × w ≺ y

    -- NO LANE ROW LIES OVER A BINDER'S END: a binder's rows lie in its own
    -- world, outside every reader's (`FlatBegun.off-σ₃` for the merged lanes).
    lane-off : ∀ {Q a′ w x} → RV.Lane op Q a′ w (out x) → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → ¬ w ⊑ yE

    -- A LANE'S ROW IN ITS SUBSCRIBE BURST UNDER A BINDER TIMER'S END, PAST
    -- THAT BINDER'S DROP, OF THE DROPPED INSTANT, outside the exempt
    -- instants: the outer value that subscribed it lies under the end too.
    burst-dropped : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
                  → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
                  → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                  → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                  → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
                  → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                  → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → ⊥

    -- A CLOSER'S OPENING ROW UNDER A BINDER TIMER'S END, PAST THAT BINDER'S
    -- DROP, OF THE DROPPED INSTANT, outside the exempt instants: the outer's
    -- end it follows lies under the binder's end, and the outer began the
    -- instant before it.
    close-dropped : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z n′} → (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∈ rest
                  → ¬ ExI cs′ Z
                  → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                  → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l′
                  → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                  → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → ⊥

    -- A READER'S BEGIN OF A BINDER TIMER'S INSTANT COPIES A BINDER ROW
    -- HOLDING THE INSTANT before or past it, whose tracker reports it
    -- first: the trackers subscribe to each binder before any reader.
    begin-copied : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
                 → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                 → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
                 → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                        × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                        × M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq)) × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)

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
      in lane-first xo l lw nxw J wt aE (trans (sym iyw) iyE) iE λ (w′ , lw′ , w′w , w′E , _) →
           κ ( w′
             , subst (λ n → RV.Lane op Q a′ w′ (out (instEmit (mark begin) n))) (sym (nameOf-rl {y ⊕ [ sub LS.J ]} {y} ([ sub LS.J ] , refl))) lw′
             , ≼-≺-≺ {w′} {w} {y} w′w wy
             , past-sub {w′} {w′ ⊕ [ sub LS.J ]} {yE} ([ sub LS.J ] , refl) (≺→≼ {w′} {yE} w′E) (lane-off lw′ J aE))
    where
      row-begun : ∀ {x} (l₀ : RV.Lane op Q a′ y (out x)) → LRow x → ¬ rootOf y ≡ rootOf (sub-at xo l₀)
                → ¬ ¬ Σ Pos λ w → RV.Lane op Q a′ w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
      row-begun l₀ (l-shuts sv) ns₀ = shuts-begun xo l₀ sv ns₀ nx
      row-begun l₀ l-end ns₀ =
        lane-done-begun xo l₀ (λ (_ , r) → ns₀ r)
          (λ e′ → nx (exI-at {y = y ⊕ [ sub LS.J ]} {y} (instant-⊕ y [ sub LS.J ]) (pastI (pastI (pastI (pastI (pastI (ex-exI e′))))))))

  -- An exempt instant of the scan's is one of the merge's.
  ex-cs′ : ∀ {y} → ExI (P ∷ cs) y → ExI cs′ y
  ex-cs′ (atI r)   = atI r
  ex-cs′ (pastI x) = pastI (pastI (pastI (pastI (pastI x))))

  -- AN OUTER SENDING A CLOSING ROW OF A BINDER TIMER'S INSTANT UNDER THE
  -- BINDER'S END, outside the exempt instants, BEGAN IT BEFORE THAT END:
  -- the trigger's row follows a begin of its instant (`CombBegun.opens₁`),
  -- which follows the trigger's first begin, before the end
  -- (`CombBegun.trig-first`); the outer shows it, so the source met it.
  outer-begun-end : ∀ rx₁ {r v rx₂} → Met M (rx₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ rx₂)
                  → Shuts v → σ₁ r (out v) → ¬ ExI cs′ (r ⊕ [ sub OS.J ])
                  → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                  → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (r ⊕ [ sub OS.J ]) yE → instant yE ≡ cascade t e l′
                  → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (r ⊕ [ sub OS.J ])))))) ∈ rx₁ × w ≺ yE
  outer-begun-end rx₁ {r} {v} mx sv σr nx J wt {yE} aE (zs , eq) iE κ =
    opens₁ (proj₁ σr) (shuts-carried sv) (λ e′ → nx (ex-cs′ (exI-ext [ sub OS.J ] (ex-trig e′)))) λ (w₁ , tw₁ , w₁r , iw₁) →
      trig-first (σw₁ tw₁ w₁r) (λ e′ → nx (ex-cs′ (exI-at {y = r ⊕ [ sub OS.J ]} {w₁} (trans (instant-⊕ r [ sub OS.J ]) (sym iw₁)) (ex-σ₁ e′))))
        J wt aE (trans iw₁ irE) iE λ (w , σw , ww₁ , wE , _) →
        let wr = OS.mono σw σr (≼-≺-≺ {w} {w₁} {r} ww₁ w₁r) in
        outer-shown σw (mq′ mr) (≺→≼ {w ⊕ [ sub OS.J ]} {r ⊕ [ sub OS.J ]} wr) λ (_ , _ , mo , _ , _ , pn) →
          κ ( w ⊕ [ sub OS.J ]
            , subst (λ n → (w ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark begin) n))))) ∈ rx₁)
                (sym (nameOf-rl {r ⊕ [ sub OS.J ]} {r} ([ sub OS.J ] , refl)))
                (in-prefix rx₁ mx (run-has (InvAt.func I-M) mx (shown-at (toM mo) (pn refl)) tt tt (≺→≼ {w ⊕ [ sub OS.J ]} {r ⊕ [ sub OS.J ]} wr) (∈-++⁺ʳ rx₁ (here refl))) wr)
            , past-sub {w} {w ⊕ [ sub OS.J ]} {yE} ([ sub OS.J ] , refl) (≺→≼ {w} {yE} wE) (off-σ₁ σw J aE))
    where
      mr : M (r ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , opening {A} {B} v))))
      mr = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
      irE : instant r ≡ instant yE
      irE = trans (sym (instant-⊕ r [ sub OS.J ])) (trans (cong instant eq) (instant-⊕ yE zs))
      σw₁ : ∀ {w₁} → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) w₁ (out (instEmit (mark begin) (nameOf r))) → w₁ ≺ r
          → σ₁ w₁ (out (instEmit (mark begin) (nameOf r)))
      σw₁ {w₁} tw₁ w₁r = tw₁ , λ {c₁} ce → ≺→≼ {w₁} {c₁} (≺-≼-≺ {w₁} {r} {c₁} w₁r (proj₂ σr ce))

  -- An outer begin the source met is one of the outer's own rows.
  begin-proj : ∀ {rx rs n} → BProj outerB (opening {A} {B}) OS.J rx rs → Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx)
             → Σ Pos λ x₀ → (x₀ , out (instEmit (mark begin) n)) ∈ rs
  begin-proj pr (w , wi) with bproj-in pr wi
  ... | y₀ , x₀ , _ , eq , x₀i with open-begin {A} {B} (sym eq)
  ...   | refl = y₀ , x₀i

  -- The outer's run through the value, cut at the drop.
  across : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂)
         → Shuts v → σ₁ r (out v) → ∀ {n} → nameOf r ≡ n → ¬ ExI cs′ r
         → ¬ ¬ Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀)
         → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀
         → ∀ {rsA} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ])) rsA → Met σ₁ rsA
         → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  across rx₀ r₁ {r₂} {r} {v} mx sv σr nq nx ob {rs₀} pr₀ rσ₀ prA rσA with bproj-++ rx₀ prA
  ...   | rsa , rsb , refl , pa , pb with bproj-snoc r₁ pb
  ...     | rs₁ , y , x , pm , refl , qy , _ with ⊕-injˡ r y qy
  ...       | refl with bproj-det (λ {y} {e} {e′} s s′ → InvAt.func I₁ (proj₁ s) (proj₁ s′)) pa pr₀ refl (λ i → proj₁ (run-row∈ rσA (∈-++⁺ˡ i))) (λ i → proj₁ (run-row∈ rσ₀ i))
  ...         | refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rσA (∈-++⁺ʳ rs₀ (∈-++⁺ʳ rs₁ (here refl)))))) (proj₁ σr)
  ...           | refl = cnt-stable (cnt rs₀) (nameOf r) λ κ → ob λ ob →
                    κ (subst (λ n′′ → Σ ℕ λ k → cnt rs₀ ≡ (n′′ , suc k)) (sym nq) (begun rσA (or-sh sv) (proj₂ (begin-proj pr₀ ob)) nq nx))

  -- AN OUTER VALUE OPENING PAST A PREFIX, outside the exempt instants,
  -- OF AN INSTANT THE OUTER BEGAN IN THE PREFIX, HAD IT HELD BY THE OUTER
  -- AT THE PREFIX'S END: the outer's count at the value holds it, and rose
  -- there from the prefix's only by a begin of it.
  outer-across : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂)
               → Shuts v → σ₁ r (out v) → ∀ {n} → nameOf r ≡ n → ¬ ExI cs′ r
               → ¬ ¬ Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀)
               → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀ → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  outer-across rx₀ r₁ {r₂} {r} {v} mx sv σr nq nx ob {rs₀} pr₀ rσ₀ =
    let (_ , prA , rσA , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))) (src-op tk env′ m) (run-prefix (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))
                                (subst (Met M) (trans (cong (rx₀ ++_) (sym (++-assoc r₁ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ] r₂))) (sym (++-assoc rx₀ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]) r₂))) mx)))
    in across rx₀ r₁ mx sv σr nq nx ob pr₀ rσ₀ prA rσA

  -- An outer completion the source met is the outer's own.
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
    let (rs₀ , pr₀ , rσ₀ , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing rx₀) (src-op tk env′ m) (run-prefix rx₀ mx))
        Jr = rootOf-ext r [ sub OS.J ]
        (kk , cov) = outer-across rx₀ r₁′ mx sv σr (trans (cong nm (sym Jr)) nq) (λ e → nx (exI-root (sym Jr) e)) ob pr₀ rσ₀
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
