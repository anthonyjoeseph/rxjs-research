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
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; ok-step; Lawful; ⊕-injˡ; W; Disj; _⊑_; ⊑-inside; InvD; InvAt; _∪ʰ_;
  inv-widen; ⊑-trans; ⊑-refl; ⊑-snoc⁺; inside-⊑)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.InvReads using (inv-evʳ; lane-r; lsrc-reads; src-reads; extᵛ)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; outerOpen; laneStart; laneDone; outerDone; completed; valuesOf)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; ex-exI; cnt; nameOf; nm; nm-inst; Sync)
open import simultaneous.AnnHolds using (Vis; between; unflat; holds-suc; module Holds)
open import simultaneous.ColdRuns using (beg-open)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Counts; Shuts)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh; Bound; Ann; module Binds; Binders; Outside)
open import simultaneous.HeldComb using (ev; init; past; outRows; laid-in; laid)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.RealView using (lane-at)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot; w-map)
open import simultaneous.LaneTimer using (lane-lead)
open import denotation.Laws.Rejoined using (lower)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after; run-has) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (LastIn; NoJ; last-holds; holds-at)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.FlatHeld using (past-app)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import Data.Bool.Properties using (¬-not)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≺-ext; ≺→≼; ≼-refl)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (suc-injective)
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

open import simultaneous.LaneHelp using (exI-root; nm-count; nonnil; timer-later)

module LaneDead (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
               (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
               (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
               (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
               (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
               (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                         (FlatHots.p₀₀ m ρ op f s env p))
               (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
               (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj; cv-in; none-past-at; hand-on; held-of)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; module ReportPast; Report; Dropped; tr-shown)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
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

  -- A position lies under its instant's root.
  under-root : ∀ x {i} → instantOf x ≡ i → (i ∙ []) ⊑ x
  under-root (i ∙ zs) refl = zs , refl

  -- One name, one instant.
  name-inst : ∀ {q z} → nameOf q ≡ nameOf z → instantOf q ≡ instantOf z
  name-inst {q} {z} e = trans (sym (nm-inst (instantOf q))) (trans (cong instantOf e) (nm-inst (instantOf z)))

  -- A binder bound outside another lies later in scope.
  in-binders : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {h} → Binders Γ′ R h → Σ Set λ Y → Σ (Y ∈ Γ′) λ k → R k h
  in-binders (_ ∷ Γ′) R (inj₁ r) = _ , here refl , r
  in-binders (_ ∷ Γ′) R (inj₂ b) with in-binders Γ′ (λ i → R (there i)) b
  ... | Y , k , r = Y , there k , r

  outside-at : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (i : X ∈ Γ′) {h} → Outside Γ′ R i h
             → Σ Set λ Y → Σ (Y ∈ Γ′) λ k → pos i ℕ.< pos k × R k h
  outside-at (_ ∷ Γ′) R (here _) o with in-binders Γ′ (λ j → R (there j)) o
  ... | Y , k , r = Y , there k , ℕ.s≤s ℕ.z≤n , r
  outside-at (_ ∷ Γ′) R (there i) o with outside-at Γ′ (λ j → R (there j)) i o
  ... | Y , k , lt , r = Y , there k , ℕ.s≤s lt , r

  pos-< : ∀ {Γ′ : List Set} {X} (i : X ∈ Γ′) → pos i ℕ.< L.length Γ′
  pos-< (here _)  = ℕ.s≤s ℕ.z≤n
  pos-< (there i) = ℕ.s≤s (pos-< i)

  step-le : ∀ f {a b L} → L ℕ.≤ suc f ℕ.+ a → a ℕ.< b → L ℕ.≤ f ℕ.+ b
  step-le f {a} {b} le lt = ℕP.≤-trans le (subst (ℕ._≤ f ℕ.+ b) (ℕP.+-suc f a) (ℕP.+-monoʳ-≤ f lt))

  -- AN INSTANT'S TIMER, in the own world of a binder with a row of it
  -- that the position lies under.
  data Timed (y : Pos) : Set₁ where
    timed : ∀ {Y} (J : Y ∈ Γ) {y₀} → BR J y₀ → y₀ ⊑ y → instant y₀ ≡ instant y
          → ∀ {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → instant y ≡ cascade t e l → Timed y

  -- A BINDER'S ROW OUTSIDE THE EXEMPT INSTANTS HAS ITS INSTANT FROM A TIMER
  -- of some binder's own world: a row of its world comes from its timer, or
  -- a row of a binder bound outside it, later in scope; never from its
  -- subscription, whose instant is exempt.
  climb-go : ∀ fuel {X} (j : X ∈ Γ) → L.length Γ ℕ.≤ fuel ℕ.+ pos j → ∀ {y} → BR j y → ¬ ExI cs′ y → Timed y
  climb-go zero    j le a nx = ⊥-elim (ℕP.≤⇒≯ le (pos-< j))
  climb-go (suc f) j le {y} a nx with from (EnvHeld.worlds eh j (proj₁ (proj₂ a)))
  ... | f-root _ r = ⊥-elim (nx (sub-exI (λ i → there (there (there (there (there i))))) (∈-exI (Bound.under (EnvHeld.bound eh j) (here refl))
                       (cong (_∙ []) (trans r (instant-⊕ (Bound.at (EnvHeld.bound eh j)) [ ix 1 ]))))))
  ... | f-timer w r = timed j a (⊑-refl y) refl w r
  ... | f-hot {h} hh _ _ hy r with outside-at Γ BR j hh
  ...   | _ , k , lt , ph with climb-go f k (step-le f le lt) ph (λ x → nx (exI-root (cong (_∙ []) (sym r)) x))
  ...     | timed J r₀ u₀ i₀ w r′ = timed J r₀ (⊑-trans u₀ (⊑-trans (⊑-snoc⁺ h) hy)) (trans i₀ (sym r)) w (trans r r′)

  climb : ∀ {X} (j : X ∈ Γ) {y} → BR j y → ¬ ExI cs′ y → Timed y
  climb j = climb-go (L.length Γ) j (ℕP.m≤m+n (L.length Γ) (pos j))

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

  -- A begin of an instant holds it past.
  begin-holds : ∀ {X n} (af : AIE X) → proj₂ af ≡ just (instEmit (mark begin) n) → holds n (routes-past af) ≡ true
  begin-holds {X} {n} (r , just _) refl = subst (λ c → holds n c ≡ true) (sym (proj₂ (beg-open {X} r n))) (holds-suc n (proj₁ (beg-open {X} r n)))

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

  data SameIx {Ls : List Set} {X : Set} (j : X ∈ Ls) : ∀ {Y} → Y ∈ Ls → Set where
    same : SameIx j j

  pos-inj : ∀ {Ls X Y} (j : X ∈ Ls) (k : Y ∈ Ls) → pos j ≡ pos k → SameIx j k
  pos-inj (here refl) (here refl) _ = same
  pos-inj (here _)    (there _)   ()
  pos-inj (there _)   (here _)    ()
  pos-inj (there j)   (there k)   e with pos-inj j k (suc-injective e)
  ... | same = same

  -- A prefix a row follows holds no end.
  ends-not : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ∀ {c} → (c , end) ∈ rx₀ → ⊥
  ends-not rx₀ mx zi with ∈-∃++ zi
  ... | r₁ , r₂ , refl with nonnil r₁ _ r₂
  ...   | z , w , eq = no-end (rx₀ ++ z ∷ w) {[]} (subst (Met M) (sym (++-identityʳ _)) (subst (Met M) (cong (rx₀ ++_) eq) mx)) rx₀ refl

  -- A BINDER'S TRACKER SHOWS ITS ROW before a later row of the scan, the
  -- row past where the tracker reads: a report of it holds its routes,
  -- and a drop lies past every row of its binder.
  begin-shown : ∀ {X} (J : X ∈ Γ) {yf af} → Ann (EnvHeld.bound eh J) yf (out af) → Jt J Tt ≺ yf
              → ∀ {y″ a″} → M y″ (out a″) → (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″
              → ¬ ¬ M (yf ⊕ [ sub (Jt J Tt) ]) (Tr (pos J) (routes-past af))
  begin-shown {X} J {yf} {af} fa jy my yy κ =
    tr-shown J (yf , af , fa , jy) pf (λ ()) jy (proj₁ (row-clear my)) (proj₂ (row-clear my)) yy
      λ (e′ , mz , v₁ , v₂) → shown (subst (M Z) (proj₂ (v₂ (v₁ tt))) mz)
    where
      Z : Pos
      Z = yf ⊕ [ sub (Jt J Tt) ]

      pf : Proper (Ann (EnvHeld.bound eh J)) yf (out af)
      pf = ann-proper (EnvHeld.bound eh J) fa tt

      R₀ : Report Z (pos J) (routes-past af)
      R₀ = record { j = J ; idx = refl ; ya = yf ; a = af ; ann = fa ; held = refl ; J = Jt J Tt ; sits = refl ; spot = refl ; jy = jy }

      ann-inj : ∀ {x y : AIE X} → _≡_ {A = Ev (AIE X)} (out x) (out y) → x ≡ y
      ann-inj refl = refl

      rgo : ∀ {Y} (j : Y ∈ Γ) {ya a r′ Jp} → SameIx J j → Ann (EnvHeld.bound eh j) ya (out a) → r′ ≡ routes-past a
          → Z ≡ ya ⊕ [ sub Jp ] → r′ ≡ routes-past af
      rgo _ {ya} {a} same aa held sits =
        trans held (cong routes-past (ann-inj (InvAt.func (IAn J) (subst (λ y → Ann (EnvHeld.bound eh J) y (out a)) (sym (⊕-injˡ yf ya sits)) aa) fa)))

      rep : ∀ {r′} → Report Z (pos J) r′ → r′ ≡ routes-past af
      rep record { j = j ; idx = idx ; ann = aa ; held = held ; sits = sits } = rgo j (pos-inj J j (sym idx)) aa held sits

      dgo : ∀ {Y} (j : Y ∈ Γ) → SameIx J j
          → ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
             → ∀ {y′ a} → Proper (Ann (EnvHeld.bound eh j)) y′ (out a) → ∀ zs → (y′ ⊕ zs) ≺ Z) → ⊥
      dgo _ same cond = ≺-irrefl {Z} (cond (ReportPast.past R₀) pf [ sub (Jt J Tt) ])

      shown : ∀ {r′} → M Z (Tr (pos J) r′) → ⊥
      shown {r′} mz with track-row mz
      ... | inj₁ R                    = κ (subst (λ r → M Z (Tr (pos J) r)) (rep R) mz)
      ... | inj₂ (_ , _ , j , idx , cond) = dgo j (pos-inj J j (sym idx)) cond

  postulate
    -- A TIMER BINDER'S ROW A READER'S OPENING ROW LIES UNDER IS SHOWN THERE,
    -- or one of its instant is: a value or the end, the opening row below it.
    opener-shown : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
                 → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                 → ∀ {y e′} → Proper (Ann (EnvHeld.bound eh J)) y e′ → y ⊑ Z → instant y ≡ cascade t e l
                 → Σ Pos λ yr → Σ (AIE X) λ ar → Ann (EnvHeld.bound eh J) yr (out ar) × Vis ar × Rl Z yr × instant yr ≡ cascade t e l

    -- A TIMER OF A BINDER'S OWN WORLD OPENS ITS INSTANT IN THAT BINDER WITH
    -- A BEGIN, before any other row of the instant there.
    timer-begun : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {y e′} → Ann (EnvHeld.bound eh J) y e′ → instant y ≡ cascade t e l
                → Σ Pos λ yf → Σ (AIE X) λ af → Ann (EnvHeld.bound eh J) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) (nameOf yf))
                  × instant yf ≡ cascade t e l × (∀ {y′ e″} → Ann (EnvHeld.bound eh J) y′ e″ → instant y′ ≡ cascade t e l → yf ≼ y′)

    -- A READER'S BEGIN OF A BINDER TIMER'S INSTANT COPIES A BINDER ROW
    -- HOLDING THE INSTANT before or past it, whose tracker reports it
    -- first: the trackers subscribe to each binder before any reader.
    begin-copied : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
                 → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                 → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
                 → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                        × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                        × M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq)) × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)

    -- NO BINDER STOPS HOLDING A TIMER BINDER'S INSTANT UNDER ITS FIRST
    -- BEGIN: a later report not holding it, of a binder that held it, lies
    -- past where the timer binder's tracker shows that begin, the begin
    -- past where that tracker reads.
    -- RECOVERY: git show b017792f restores `timed-one`, the timer binder of
    --   an instant unique, for the binder that stops holding it.
    begin-before : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
                → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
                → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
                → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
                → instant hq ≡ cascade t e l → M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq))
                → ∀ {y″ r″} → M y″ (Tr (pos Js) r″) → holds n r″ ≡ false → (hq ⊕ [ sub (Jt Js Tt) ]) ≼ y″
                → Jt J Tt ≺ yf × (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″

  -- The timer binder's first begin is shown before a later report not
  -- holding its instant, of a binder that held it at a row its tracker
  -- reported.
  -- REFUTED: 86fab489 without the report of the holding row, by an instant
  --   wholly before the flatMap subscribes: no tracker shows the timer
  --   binder's begin, and a later report of the other binder holds a later
  --   instant.
  begin-first : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {n yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
              → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
              → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
              → ∀ {Y} (Js : Y ∈ Γ) {hq aq} → Ann (EnvHeld.bound eh Js) hq (out aq) → (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true
              → instant hq ≡ cascade t e l → M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq))
              → ∀ {y″ r″} → M y″ (Tr (pos Js) r″) → holds n r″ ≡ false → (hq ⊕ [ sub (Jt Js Tt) ]) ≼ y″
              → ¬ ¬ (M (yf ⊕ [ sub (Jt J Tt) ]) (Tr (pos J) (routes-past af)) × (yf ⊕ [ sub (Jt J Tt) ]) ≺ y″)
  begin-first J w fa fb fi ex first Js aqa hh hi hm my nh hy κ =
    let (jy , yy) = begin-before J w fa fb fi ex first Js aqa hh hi hm my nh hy in
    begin-shown J fa jy my yy λ fm → κ (fm , yy)

  -- THE TIMER BINDER'S FIRST BEGIN IS REPORTED BEFORE THE SCAN DROPS ITS
  -- INSTANT: the scan began it from a reader's copy of a binder row
  -- holding it, that binder's tracker reporting the row first; the drop
  -- needs that binder's later report not holding it, and no binder stops
  -- holding the instant under the timer binder's begin.
  -- DEAD ROUTE: the root's begin reported before any reader copies it,
  --   the trackers subscribing first.  A binder whose source reads the
  --   root, subscribed before the flatMap, copies the root's begin ahead
  --   of the flatMap's tracker, so the scan can begin the instant from
  --   that copy first.
  root-in : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → (∀ {c} → (c , end) ∈ rx₀ → ⊥) → ∀ {n} → Dry (St rx₀) n
          → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
          → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {yf af} → Ann (EnvHeld.bound eh J) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n) → instant yf ≡ cascade t e l
          → nameOf yf ≡ n → ¬ ExI cs′ yf → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
          → ¬ ¬ ((yf ⊕ [ sub (Jt J Tt) ] , Tr (pos J) (routes-past af)) ∈ rx₀)
  root-in rx₀ mx ne {n} d bk J {t} {e} {l} w {yf} fa fb fi fn nf first κ =
    let (q , _ , qi) = begin-src mx₀ bk in
    begin-copied mx₀ qi J w (trans (cong (λ i → nm (i ∙ [])) (sym fi)) fn) ex λ (_ , Js , hq , aq , aqa , hh , hi , hm , hq≺) →
      let i∈ = run-has (InvAt.func I-M) mx₀ hm tt tt (≺→≼ {_} {q} hq≺) qi
          (r′ , xs , ys , y′ , eq , nj) = last-of (pos Js) rx₀ i∈
          y∈ = subst ((y′ , Tr (pos Js) r′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))
          nh = ¬-not (λ h → true≢false (trans (sym (last-holds op rx₀ ne h (xs , ys , y′ , eq , nj))) dr))
      in begin-first J w fa fb fi ex first Js aqa hh hi hm (proj₁ (run-row∈ mx₀ y∈)) nh (past-of xs ys eq nj i∈) λ (fm , f≺) →
           κ (run-has (InvAt.func I-M) mx₀ fm tt tt (≺→≼ {_} {y′} f≺) y∈)
    where
      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ mx

      ex : ∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y
      ex iy x = nf (exI-root (cong (_∙ []) (trans iy (sym fi))) x)

      dr : anyHolds n (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

      -- A tracker row is at or before its index's last.
      past-of : ∀ xs ys {y′ i r′} → rx₀ ≡ xs ++ (y′ , Tr i r′) ∷ ys → NoJ i ys → ∀ {k r} → (k , Tr i r) ∈ rx₀ → k ≼ y′
      past-of xs ys {y′} eq nj {k} ki with ∈-++⁻ xs (subst ((k , _) ∈_) eq ki)
      ... | inj₁ xi         = ≺→≼ {k} {y′} (run-before xs (subst (Met M) eq mx₀) xi)
      ... | inj₂ (here e′)  = subst (_≼ y′) (sym (cong proj₁ e′)) (≼-refl {y′})
      ... | inj₂ (there iy) = ⊥-elim (nj iy)

  -- A BINDER'S ROW UNDER A ROW THE SCAN OPENS ON (`Opener`: a lane's
  -- closing row, the outer's value or completion, the closer's mark of
  -- the outer's end) PAST THE DROP, PAST A POINT THE SCAN HAD BEGUN ITS
  -- INSTANT BEFORE, HAS A ROOT THERE: the binder whose own timer opened
  -- the instant (`climb`), its first begin reported before the drop, and
  -- a shown row of it the reader's row lies below.
  -- REFUTED: db092792 `origin-held` exempt for the bursts alone, by a
  --   flatMap subscribed inside a binder's row: its trackers subscribe
  --   past that row, a second binder in scope ends in the instant
  --   releasing the route the lane joined from it, the scan stops it with
  --   no tracker holding it, and the first binder sends a later row of
  --   the instant a new lane reads.
  -- REFUTED: 2acbccd4 without the drop, by a binder copying the root's begin
  --   before the flatMap's tracker sees it: the scan begins the instant
  --   from that copy, the prefix ends short of the root's report, and a
  --   later reader joins the root's row, under no row of the copier's.
  root-reported : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
                → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ Z → instantOf Z ≡ instantOf h
                → ¬ ExI cs′ Z → nameOf Z ≡ n → ¬ ¬ Root rx₀ n Z

  root-reported rx₀ mx d bk zi oz {h} hh hz iz nx nq κ =
    let (_ , J₀ , r₀) = in-binders Γ BR hh in go (climb J₀ r₀ (λ x → nx (exI-root (cong (_∙ []) (sym iz)) x)))
    where
      go : Timed h → ⊥
      go (timed J (_ , pT) u iT w rc) =
        let (yf , af , fa , fb , fi , first) = timer-begun J w (proj₁ pT) (trans iT rc)
            (yr , ar , ra , rv , ru , ri) = opener-shown rx₀ mx zi oz nx J w pT (⊑-trans u (⊑-trans (⊑-snoc⁺ h) hz)) (trans iT rc)
            fZ = trans fi (trans (sym rc) (sym iz))
            fb′ = trans fb (cong (λ x → just (instEmit (mark begin) x)) (trans (cong (λ i → nm (i ∙ [])) fZ) nq))
        in root-in rx₀ mx (ends-not rx₀ mx zi) d bk J w fa fb′ fi (trans (cong (λ i → nm (i ∙ [])) fZ) nq) (λ x → nx (exI-root (cong (_∙ []) fZ) x)) first λ fin →
             κ (record { jR = J ; yf = yf ; af = af ; f-ann = fa ; f-begin = fb′ ; f-in = fin
                       ; yr = yr ; ar = ar ; r-ann = ra ; r-vis = rv ; r-under = ru ; f≼r = first ra ri })

  -- A BINDER HOLDING AN INSTANT PAST AN ANNOTATED ROW HOLDS IT PAST EACH
  -- LATER ONE UP TO A SHOWN ROW a value of the instant lies under, outside
  -- the flatMap's exempt instants, which take in the binder's own.
  count-between : ∀ {X} (j : X ∈ Γ) {yf af ya a yr ar Z n}
                → Ann (EnvHeld.bound eh j) yf (out af) → holds n (routes-past af) ≡ true
                → Ann (EnvHeld.bound eh j) ya (out a) → yf ≺ ya → ya ≼ yr
                → Ann (EnvHeld.bound eh j) yr (out ar) → Vis ar → Rl Z yr → nameOf Z ≡ n → ¬ ExI cs′ Z
                → holds n (routes-past a) ≡ true
  count-between j af hf aa fa ay ar vr rz nz nx =
    Holds.ann-holds b af hf aa fa ay ar vr rz nz (λ x → nx (sub-exI (λ i → there (there (there (there (there i))))) (to-cs x)))
    where
      b = EnvHeld.bound eh j
      at = Bound.at b
      to-cs : ∀ {Z} → ExI (Holds.cs₀ b) Z → ExI cs Z
      to-cs (atI r)   = ∈-exI (Bound.under b (here refl)) (trans r (trans (rootOf-ext (at ⊕ [ ix 1 ]) [ ix 1 ]) (rootOf-ext at [ ix 1 ])))
      to-cs (pastI e) = sub-exI (λ i → Bound.under b (there i)) e

  -- A ROOT'S DROP LIES PAST THE INSTANT'S DROP: past each of its
  -- binder's rows and what lies under them, the shown row the lane's value
  -- lies under among them, once its first report places the drops'
  -- reading before the binder's end.
  drop-late : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n Z} (R : Root rx₀ n Z) → ∀ {y′} → y′ ≺ Z
            → ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh (Root.jR R))) k end → (Jt (Root.jR R) Td ⊕ zs) ≺ k)
               → ∀ {y a} → Proper (Ann (EnvHeld.bound eh (Root.jR R))) y (out a) → ∀ zs → (y ⊕ zs) ≺ y′)
            → ⊥
  drop-late rx₀ mx {n} {Z} R {y′} y′Z u with track-row (proj₁ (run-row∈ (run-prefix rx₀ mx) (Root.f-in R)))
  ... | inj₂ (z , _) = proj₂ (holds-at {n} {routes-past (Root.af R)} (Root.f-hold R)) z
  ... | inj₁ Rp@(record { j = j″ ; idx = idx }) with pos-inj j″ (Root.jR R) idx
  ...   | same = ≺-irrefl {Z} (≺-trans {Z} {y′} {Z} Zy y′Z)
    where
      Zy : Z ≺ y′
      Zy = subst (_≺ y′) (sym (proj₂ (Root.r-under R)))
             (u (ReportPast.past Rp) (ann-proper (EnvHeld.bound eh (Root.jR R)) (Root.r-ann R) tt) (proj₁ (Root.r-under R)))

  -- A ROOT'S LATER REPORTS BEFORE THE DROP STILL HOLD THE INSTANT: each is
  -- of an annotated row at or past the root's first, and at or before its
  -- shown row, which no row of the binder lies below.
  later-holds : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n Z} (R : Root rx₀ n Z) → (∀ {k e} → (k , e) ∈ rx₀ → k ≺ Z)
              → nameOf Z ≡ n → ¬ ExI cs′ Z
              → ∀ {y′ r′} → (y′ , Tr (pos (Root.jR R)) r′) ∈ rx₀ → (Root.yf R ⊕ [ sub (Jt (Root.jR R) Tt) ]) ≺ y′ → holds n r′ ≡ true
  later-holds rx₀ mx {n} {Z} R bz nq nx {y′} {r′} y∈ fy with track-row (proj₁ (run-row∈ (run-prefix rx₀ mx) y∈))
  ... | inj₂ (_ , X′ , j′ , ix′ , u) with pos-inj j′ (Root.jR R) ix′
  ...   | same = ⊥-elim (drop-late rx₀ mx R (bz y∈) u)
  later-holds rx₀ mx {n} {Z} R bz nq nx {y′} {r′} y∈ fy | inj₁ record { j = j″ ; idx = idx ; ya = ya ; a = a ; ann = ann ; held = held ; sits = refl ; spot = refl } with pos-inj j″ (Root.jR R) idx
  ...   | same = subst (λ r → holds n r ≡ true) (sym held)
                   (count-between (Root.jR R) (Root.f-ann R) (Root.f-hold R) ann fa ay (Root.r-ann R) (Root.r-vis R) (Root.r-under R) nq nx)
    where
      jR = Root.jR R
      yf = Root.yf R
      yr = Root.yr R
      Jj = Jt jR Tt
      I  = IAn jR

      yZ : (ya ⊕ [ sub Jj ]) ≺ Z
      yZ = bz y∈

      -- The reported row is the root's first or past it.
      fa : yf ≺ ya
      fa with ≼-or-≻ ya yf
      ... | inj₂ lt = lt
      ... | inj₁ le with ≼-split {ya} {yf} le
      ...   | inj₂ e    = ⊥-elim (≺-irrefl {yf ⊕ [ sub Jj ]} (subst (λ w → (yf ⊕ [ sub Jj ]) ≺ (w ⊕ [ sub Jj ])) e fy))
      ...   | inj₁ lt   = ⊥-elim (unflat I ann (Root.f-ann R) lt
                            (between [ sub Jj ] lt (≺-trans {yf} {yf ⊕ [ sub Jj ]} {ya ⊕ [ sub Jj ]} (≺-ext yf []) fy)))

      -- …and at or before the shown row, which the lane's value lies below.
      ay : ya ≼ yr
      ay with ≼-or-≻ ya yr
      ... | inj₁ le = le
      ... | inj₂ lt = let (zs , e) = Root.r-under R in ⊥-elim (unflat I (Root.r-ann R) ann lt
                         (between zs lt (≺-trans {ya} {ya ⊕ [ sub Jj ]} {yr ⊕ zs} (≺-ext ya []) (subst ((ya ⊕ [ sub Jj ]) ≺_) e yZ))))

  -- A ROOT'S TRACKER HOLDS THE INSTANT AT THE DROP: its last report there
  -- is its first holding one, or a later one.
  root-last : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n Z} (R : Root rx₀ n Z) → (∀ {k e} → (k , e) ∈ rx₀ → k ≺ Z)
            → nameOf Z ≡ n → ¬ ExI cs′ Z
            → Σ Routes λ r → holds n r ≡ true × LastIn (pos (Root.jR R)) r rx₀
  root-last rx₀ {rest} mx {n} R bz nq nx with last-of (pos (Root.jR R)) rx₀ (Root.f-in R)
  ... | r′ , li@(xs , ys , y′ , eq , nj) = r′ , hd (≼-or-≻ y′ yF) , li
    where
      yF = Root.yf R ⊕ [ sub (Jt (Root.jR R) Tt) ]
      i  = pos (Root.jR R)

      m₀ : Met M (xs ++ (y′ , Tr i r′) ∷ (ys ++ rest))
      m₀ = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

      y∈ : (y′ , Tr i r′) ∈ rx₀
      y∈ = subst ((y′ , Tr i r′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

      hd : y′ ≼ yF ⊎ yF ≺ y′ → holds n r′ ≡ true
      hd (inj₂ fy) = later-holds rx₀ mx R bz nq nx y∈ fy
      hd (inj₁ yf′) with ≼-split {y′} {yF} yf′ | ∈-++⁻ xs (subst ((yF , Tr i (routes-past (Root.af R))) ∈_) eq (Root.f-in R))
      ... | inj₂ refl | _ with InvAt.func I-M (proj₁ (run-row∈ (run-prefix rx₀ mx) y∈)) (proj₁ (run-row∈ (run-prefix rx₀ mx) (Root.f-in R)))
      ...   | refl = Root.f-hold R
      hd (inj₁ yf′) | inj₁ lt | inj₁ xi = ⊥-elim (≺-irrefl {yF} (≺-trans {yF} {y′} {yF} (run-before xs m₀ xi) lt))
      hd (inj₁ yf′) | inj₁ lt | inj₂ (here e) = ⊥-elim (≺-irrefl {yF} (subst (_≺ yF) (sym (cong proj₁ e)) lt))
      hd (inj₁ yf′) | inj₁ lt | inj₂ (there iy) = ⊥-elim (nj iy)

  -- A BINDER'S ROW A READER JOINS PAST THE DROP LEAVES A TRACKER HOLDING
  -- THE INSTANT THERE, which the drop rules out.
  origin-held : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ Z → instantOf Z ≡ instantOf h
              → ¬ ExI cs′ Z → nameOf Z ≡ n → ⊥
  origin-held rx₀ {rest} mx d bk {Z} {e₀} zi oz hh hz iz nx nq with ∈-∃++ zi
  ... | r₁ , r₂ , refl =
    root-reported rx₀ mx d bk zi oz hh hz iz nx nq λ R →
      let (r , hn , li) = root-last rx₀ mx R (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) nq nx
      in true≢false (trans (sym (last-holds op rx₀ ne hn li)) dr)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (Z , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      ne : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne = ends-not rx₀ mx zi

      dr : anyHolds _ (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

  -- A TIMER OF THE LANE'S WORLD: the scan's begin of the instant is a
  -- source row of the instant, which no outer or closer row is, the lanes'
  -- world holding none of their rows, and so the lane's.
  lane-timer : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → ∀ {n}
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x))
             → ∀ {τ} → W LH (sub-at xo l) τ → rootOf y ≡ τ → nameOf (y ⊕ [ sub LS.J ]) ≡ n
             → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)
  lane-timer rx₀ r₁ {y} mt {n} bk {Q} xo l {τ} wτ rt nq with begin-src (run-prefix rx₀ (run-prefix (rx₀ ++ r₁) mt)) bk
  ... | q , b , qi = go b qi (proj₁ (run-row∈ mx₀ qi))
    where
      Z : Pos
      Z = y ⊕ [ sub LS.J ]

      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ (run-prefix (rx₀ ++ r₁) mt)

      dj : Disj LH (sub-at xo l)
      dj = proj₂ (lane-ok xo l)

      -- A source begin of the instant lies under the lane's timer.
      at-τ : ∀ {q′ b′ n′} → M q′ (out (just (inj₁ (b′ , instEmit (mark begin) n′)))) → n′ ≡ nameOf Z → ∀ {c} zs → q′ ≡ c ⊕ zs → τ ⊑ c
      at-τ {q′} mq e {c} zs refl =
        subst (_⊑ c) (trans (cong (_∙ []) (trans (sym (instant-⊕ c zs)) (trans (name-inst {c ⊕ zs} {Z} (trans (sym (named mq)) e)) (instant-⊕ y [ sub LS.J ])))) rt)
          (root-⊑ c)

      go : ∀ b′ {q′} → (q′ , out (just (inj₁ (b′ , instEmit (mark begin) n)))) ∈ rx₀ → M q′ (out (just (inj₁ (b′ , instEmit (mark begin) n))))
         → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)
      go outerB qi′ mq with outer-sent mq
      ... | c , w , _ , σc , _ , eq = ⊥-elim (dj (inj₂ (inj₁ (_ , σc))) wτ (⊑-inside (at-τ mq (sym nq) [ sub w ] eq)))
      go closeB qi′ mq with close-sent mq
      ... | c , w , σc , eq = ⊥-elim (dj (inj₁ (_ , σc)) wτ (⊑-inside (at-τ mq (sym nq) [ sub w ] eq)))
      go laneB {q′} qi′ mq with ∈-∃++ qi′
      ... | xs , ys , eq with row-emit xs (subst (Met M) eq mx₀)
      ...   | Q′ , a″ , y′ , xo′ , refl , l′ with lanes-lead xo xo′ l l′ wτ (at-τ mq (sym nq) [ sub LS.J ] refl)
                 (shift⁻ mt (∈-++⁺ˡ (∈-++⁺ˡ qi′)) (∈-++⁺ʳ (rx₀ ++ r₁) (here refl)) (met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ qi′)))
      ...     | refl = _ , qi′ , a″ , y′ , xo′ , refl , l′

  -- WHERE A LANE READ PAST ITS BURST, PAST THE DROP, BEGAN ITS INSTANT:
  -- before the drop.  The instant comes to the lane's world from its
  -- subscription, which would make the value its burst's, a timer of the
  -- world, or a hot row.
  lane-began : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ rootOf y ≡ rootOf (sub-at xo l)
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
             → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)
  lane-began rx₀ r₁ {y} mt lr d bk xo l ns nx nq with from (lane-reads xo l)
  ... | f-root _ iy         = ⊥-elim (ns (cong (_∙ []) iy))
  ... | f-timer w iy        = lane-timer rx₀ r₁ mt bk xo l (w-map bh-lh w) (cong (_∙ []) iy) nq
  ... | f-hot hh _ _ hy iy  = ⊥-elim (origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh
                                (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy) nx nq)

  -- A QUEUED LANE NEVER SUBSCRIBES IN AN INSTANT THE OUTER'S OWN TIMER
  -- OPENS WHERE THE OUTER HAS A ROW: its chain's base lane ends in that
  -- instant outside its subscription, so from a timer of its own world,
  -- which holds no outer row, or a binder's row, which the outer's timer
  -- shares no instant with.
  queued-off : ∀ {Q a k e′} (xo : RO Q (out a)) (l : RV.Lane op Q a k e′) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
             → ∀ {t e l′} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l′) → instantOf (sub-at xo l) ≡ cascade t e l′
             → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l′ → ⊥
  queued-off xo l nq {t} {e} {l′} w is {r} σr ir = go (CH.base op xo l nq)
    where
      go : CH.Base op (sub-at xo l) → ⊥
      go B with from (lane-reads (CH.Base.x₀ B) (CH.Base.l₀ B))
      ... | f-root px iy = CH.Base.out₀ B (⊑-inside px , cong (_∙ []) iy)
      ... | f-timer wτ iy =
        proj₂ (lane-ok (CH.Base.x₀ B) (CH.Base.l₀ B)) (inj₂ (inj₁ (_ , σr))) (w-map bh-lh wτ)
          (⊑-inside (under-root r (trans ir (trans (sym (trans (sym (CH.chain-inst (CH.Base.chain B))) is)) iy))))
      ... | f-hot {h} hh _ _ _ iy =
        proj₂ ok-o (inj₂ (bh-env hh)) (w-map ho-h w) (⊑-inside (under-root h (trans (sym iy) (trans (sym (CH.chain-inst (CH.Base.chain B))) is))))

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

  -- NO QUEUED LANE'S VALUE IN ITS BURST'S INSTANT, OF A DROPPED INSTANT,
  -- PAST THE DROP, outside the exempt instants: an ended lane handed it a
  -- route held from the chain's base `laneDone` on.  Read before the drop,
  -- the hand-off leaves the drop holding it; read past it, the base lane
  -- ended in the dropped instant outside its subscription, which a timer
  -- of its world began before the drop (`kept-at`), or a binder's row
  -- (`origin-held`), or its subscription's own instant, which it left.
  queued-dead : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
              → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → Sync (sub-at xo l) y → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  queued-dead rx₀ r₁ {y} {x} {r₂} mt lr {n} d bk xo l nq sy nx nqn =
    [ past-drop , before-drop ]′ (++-split′ rx₀ r₁ Hd.r₁ (Hd.d , out Hd.xd) Hd.r₂ Hd.split)
    where
      Z = y ⊕ [ sub LS.J ]

      Wr : List Row
      Wr = (Z , out (Ln x)) ∷ r₂

      H : Hand (rx₀ ++ r₁) (sub-at xo l) Z
      H = queued-hand (rx₀ ++ r₁) mt xo l nq sy (λ e → nx (ex-exI e))
      module Hd = Hand H

      sp₀ : Flat.spent (St rx₀) ≡ false
      sp₀ = proj₁ (proj₂ d)

      t≢f : true ≡ false → ⊥
      t≢f ()

      -- The hand-off read before the drop: the drop holds its route.
      before-drop : (Σ (List Row) λ m′ → rx₀ ≡ Hd.r₁ ++ (Hd.d , out Hd.xd) ∷ m′ × Hd.r₂ ≡ m′ ++ r₁) → ⊥
      before-drop (m′ , e₁ , e₂) =
        hand-on (rx₀ ++ r₁) mt H m′ e₂ (Hd.held ⊤ (λ _ _ → tt) res) (λ _ → subst (λ S → Flat.spent (proj₁ S) ≡ false) pastA sp₀)
          (subst (λ S → Flat.held (proj₁ S) ≡ 0) pastA (held-of {St rx₀} (proj₁ (proj₂ (proj₂ d)))))
        where
          pastA : past op init rx₀ ≡ past op (react op (past op init Hd.r₁) Hd.xd) m′
          pastA = trans (cong (past op init) e₁) (past-app op init Hd.r₁ (no-end (rx₀ ++ r₁) mt Hd.r₁ Hd.split))

          named′ : NamedRows (nameOf Z) ((Hd.d , out Hd.xd) ∷ m′)
          named′ b {q} {x} c eq = Hd.named₂ b (c ++ r₁)
            (trans (cong ((Hd.d , out Hd.xd) ∷_) e₂) (trans (cong (_++ r₁) eq) (++-assoc b ((q , out x) ∷ c) r₁)))

          res : Live? Hd.r₁ ⊤
          res _ = ¬-not λ e → t≢f (trans (sym (subst (λ S → Flat.spent (proj₁ S) ≡ true) (sym pastA)
                    (spent-on op (nameOf Z) (past op init Hd.r₁) ((Hd.d , out Hd.xd) ∷ m′) named′ Hd.at₁ e))) sp₀)

      -- The hand-off read past the drop: where the base lane's instant began.
      past-drop : (Σ (List Row) λ m′ → Hd.r₁ ≡ rx₀ ++ m′ × r₁ ≡ m′ ++ (Hd.d , out Hd.xd) ∷ Hd.r₂) → ⊥
      past-drop (m′ , e₁ , _) = go (from (lane-reads x₀ (CH.Base.l₀ Bs)))
        where
          B₀ = Hd.base
          Bs = Base.base B₀
          x₀ = CH.Base.x₀ Bs
          ld₀ = Base.ld₀ B₀
          y₀ = Base.y₀ B₀

          dZ : instantOf (y₀ ⊕ [ sub LS.J ]) ≡ instantOf Z
          dZ = trans (cong instantOf (sym (Base.at₀ B₀))) Hd.d-inst

          nqd : nameOf (y₀ ⊕ [ sub LS.J ]) ≡ n
          nqd = trans (cong (λ i → nm (i ∙ [])) dZ) nqn

          yZ : rootOf y₀ ≡ rootOf Z
          yZ = cong (_∙ []) (trans (sym (instant-⊕ y₀ [ sub LS.J ])) dZ)

          so₁ : sub-at x₀ (CH.Base.l₀ Bs) ≡ sub-at x₀ ld₀
          so₁ = CH.sub-one op x₀ (CH.Base.l₀ Bs) ld₀

          mtB : Met M ((rx₀ ++ m′) ++ (y₀ ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone (Base.kd B₀))) (Base.n₀ B₀)))) ∷ (Hd.r₂ ++ Wr))
          mtB = subst (λ u → Met M ((rx₀ ++ m′) ++ u ∷ (Hd.r₂ ++ Wr))) (cong₂ _,_ (Base.at₀ B₀) (cong out (Base.xd₀ B₀)))
                  (subst (Met M) (trans (cong (_++ Wr) Hd.split) (trans (++-assoc Hd.r₁ _ Wr) (cong (_++ ((Hd.d , out Hd.xd) ∷ (Hd.r₂ ++ Wr))) e₁))) mt)

          go : From BH (sub-at x₀ (CH.Base.l₀ Bs)) (CH.Base.c₀ Bs) → ⊥
          go (f-root px iy) = CH.Base.out₀ Bs (⊑-inside px , cong (_∙ []) iy)
          go (f-hot hh _ _ hy iy) =
            origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh
              (⊑-trans hy (⊑-trans (CH.chain-⊑ (CH.Base.chain Bs)) (⊑-trans (inside-⊑ _ _ (proj₁ sy)) (⊑-snoc⁺ y))))
              (trans (instant-⊕ y [ sub LS.J ]) (trans (cong instantOf (proj₂ sy)) (trans (CH.chain-inst (CH.Base.chain Bs)) iy)))
              nx nqn
          go (f-timer {t} {e} {l′} w iy) =
            dead-at rx₀ m′ mtB d nqd (kept-at rx₀ m′ mtB nqd x₀ ld₀ (proj₁ (proj₂ L)) (proj₂ (proj₂ L)) shut)
            where
              rt : rootOf y₀ ≡ fired t e ▸ l′
              rt = cong (_∙ []) (trans (Base.inst₀ B₀) iy)

              L = lane-timer rx₀ m′ mtB bk x₀ ld₀ (subst (λ p′ → W LH p′ (fired t e ▸ l′)) so₁ (w-map bh-lh w)) rt nqd

              ns : ¬ rootOf y₀ ≡ rootOf (sub-at x₀ ld₀)
              ns r = timer-later w (trans (cong rootOf so₁) (trans (sym r) rt))

              shut : ∀ rs₁ rs₂ → Met (RV.Lane op (CH.Base.q₀ Bs) (CH.Base.a₀ Bs)) ((rs₁ ++ rs₂) ++ [ (y₀ , out (instEmit (mark (laneDone (Base.kd B₀))) (Base.n₀ B₀))) ])
                   → proj₂ (cnt rs₁) ≡ 0 → ∀ {q′} → (q′ , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → rootOf y₀ ≡ rootOf q′ → ⊥
              shut rs₁ rs₂ m z bq iq = lane-ld-shut-own x₀ ld₀ rs₁ rs₂ m z bq iq
                [ ns , (λ ex → nx (pastI (pastI (pastI (pastI (pastI (exI-root yZ ex))))))) ]′
