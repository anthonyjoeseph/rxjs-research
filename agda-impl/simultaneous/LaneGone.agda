{-# OPTIONS --guardedness #-}

module simultaneous.LaneGone where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Induction.WellFounded using (Acc; acc)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁻)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T; true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; last; _⊕_; _∙_; cascade; frame; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (DenEnv; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (⊕-identityʳ; ⊕-injʳ; Hots; GoodEnv; Ok; Lawful; W; Disj; _⊑_; ⊑-inside; InvAt; ⊑-trans; ⊑-snoc⁺;
  inside-⊑; ⊑-cmp; ⊑-≼; ⊑-snoc)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; outerOpen; value; laneStart; laneDone; outerDone; completed)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; exI-ext; ex-exI; cnt; nameOf; nm; nm-inst; Sync)
open import simultaneous.AnnHolds using (Vis; v-end; v-value; between; unflat; module Holds)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; module FlatHots; IH; Fresh; Bound; Ann; Outside; w-sub; module Binds)
open import simultaneous.HeldComb using (ev; init; past; outRows)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot; w-map)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after; run-has) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (LastIn; NoJ; last-holds; holds-at)
open import simultaneous.HeldBack using (ann-proper; src-ann-end; ann-last)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.LaneFirst using (same; pos-inj; in-binders; begin-holds; module LaneFirst)
open import simultaneous.HeldBase using (under-root)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl; Src; ann-end; module AnnConn)
open import simultaneous.TimerFirst using (module TimerFirst)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.FlatHeld using (past-app)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import Data.Bool.Properties using (¬-not)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≼-antisym; ≺-ext; ≺→≼; ≼-refl; ≼-≺-≺)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open import simultaneous.LaneHelp using (exI-root; timer-later; bproj-++)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.ColdRuns using (run-has-ex)
open import simultaneous.Shut using (r₀)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.FlatBegun using (module CombBegun; at-sent)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

module LaneGone (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj; cv-in; none-past-at; hand-on; held-of)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (OuterRan; outer-ran; od-one; ⊑-name; ⊑-inst)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; Dropped; module ReportPast)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-first; begin-shown; Timed; timed; climb; timed-one)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH; Hand; module Hand; queued-hand; module Base)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (HO; LH; LRow; l-end; Opener; begun; begin-proj; or-end; outer-begun-inst; Root; opener-quiet; q-mark; q-skip; q-pin; begin-src; bh-lh; dead-at; done-row; ends-not; ho-h; kept-at; lane-begun; lane-ok; lane-reads; lane-row-shut; lanes-lead; last-of; name-inst; o-close; o-done; o-lane; o-outer; ok-o; opener-shown; outer-begun-end; outer-kept; root-⊑; shift⁻)

  -- A row of the run before a row of the prefix lies in the prefix.
  pre-of : ∀ rx₀ r₁ {W} → Met M ((rx₀ ++ r₁) ++ W) → ∀ {yD eD} → (yD , eD) ∈ rx₀ → ∀ {u} → u ∈ rx₀ ++ r₁ → proj₁ u ≺ yD → u ∈ rx₀
  pre-of rx₀ r₁ {W} mt {yD} yi {u} ui uy with ∈-++⁻ rx₀ ui
  ... | inj₁ i = i
  ... | inj₂ i with ∈-∃++ i
  ...   | a , b , refl = ⊥-elim (≺-irrefl {yD} (≺-trans {yD} {proj₁ u} {yD} (met-before (rx₀ ++ a) mt′ (∈-++⁺ˡ yi)) uy))
    where
      mt′ : Met M ((rx₀ ++ a) ++ u ∷ (b ++ W))
      mt′ = subst (Met M) (trans (++-assoc rx₀ (a ++ u ∷ b) W) (trans (cong (rx₀ ++_) (++-assoc a (u ∷ b) W)) (sym (++-assoc rx₀ a (u ∷ b ++ W))))) mt

  -- A DRY SCAN AT THE NAME OF A CASCADE INSTANT SENT A BEGIN OF IT: it
  -- starts at the root, and only a begin it sends moves it.
  dry-begun : ∀ rx₀ {n} → Dry (St rx₀) n → ∀ {Z} → nameOf Z ≡ n → ∀ {t e l} → instant Z ≡ cascade t e l
            → Σ Pos λ w → (w , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
  dry-begun rx₀ {n} d {Z} nq iZ with at-sent op init rx₀
  ... | inj₂ (w , i) = w , subst (λ a → (w , out (instEmit (mark begin) a)) ∈ outRows op init rx₀) (proj₁ d) i
  ... | inj₁ e = ⊥-elim (frame≢ (trans (cong instant (trans (sym e) (trans (proj₁ d) (sym nq)))) (trans (nm-inst (instant Z)) iZ)))
    where
      frame≢ : ∀ {t′ e′ l′} → frame ≡ cascade t′ e′ l′ → ⊥
      frame≢ ()

  -- A lane's row its rows before a met row show is one the prefix met.
  rows-out : ∀ {q xs c} (oc : OC q xs c) {k e′} → (k , e′) ∈ lane-rows oc
           → Σ Row λ u → u ∈ xs × Σ (IE B) λ v → LaneEmit q u v × u ≡ (k ⊕ [ sub LS.J ] , out (Ln v)) × e′ ≡ out v
  rows-out oc[] ()
  rows-out (oc-in {r} oc (a , y′ , xo , x≡ , l)) i with ∈-++⁻ (lane-rows oc) i
  ... | inj₁ i′ = let (u , ui , v , le′ , uq , eq) = rows-out oc i′ in u , ∈-++⁺ˡ ui , v , le′ , uq , eq
  ... | inj₂ (here refl) = _ , ∈-++⁺ʳ r (here refl) , _ , (a , y′ , xo , x≡ , l) , x≡ , refl
  rows-out (oc-out {r} oc _) i = let (u , ui , v , le′ , uq , eq) = rows-out oc i in u , ∈-++⁺ˡ ui , v , le′ , uq , eq

  -- A LANE SUBSCRIBED BEFORE A BINDER TIMER'S INSTANT THAT SENDS A ROW OF
  -- IT UNDER THE BINDER'S END HAD ITS BEGIN OF IT MET BEFORE THAT END: the
  -- lane's rows the prefix met run the lane, which meets every row before
  -- its last.
  lane-begun-end : ∀ rx₁ {y x rx₂} → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ rx₂) → LRow x
                 → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ rootOf y ≡ rootOf (sub-at xo l)
                 → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                 → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                 → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
                 → ¬ ¬ Σ Row λ u → u ∈ rx₁ × proj₁ u ≺ yE × LaneEmit Q u (instEmit (mark begin) (nameOf (y ⊕ [ sub LS.J ])))
  lane-begun-end rx₁ {y} {x} mt lr {Q} {a′} xo l ns nx J w {yE} aE rE iE κ =
    lane-begun xo l lr ns nx J w aE rE iE λ (wb , lb , wy , wE) → oc-total Q rx₁ λ (c , oc) →
    let run = own-snoc rx₁ mt xo oc (a′ , y , xo , refl , l)
        (e′ , i) = run-has-ex run lb tt tt (≺→≼ {wb} {y} wy) (∈-++⁺ʳ (lane-rows oc) (here refl))
    in [ (λ i′ → let (u , ui , v , le , uq , eq) = rows-out oc i′
                     vq = out-inj (trans (lane-func xo lb (proj₁ (run-row∈ run i))) eq)
                 in κ (u , ui , subst (_≺ yE) (sym (cong proj₁ uq)) wE , subst (LaneEmit Q u) (sym vq) le))
       , (λ { (here eq) → ≺-irrefl {y} (subst (_≺ y) (cong proj₁ eq) wy) }) ]′ (∈-++⁻ (lane-rows oc) i)

  -- A LANE READ PAST ITS BURST UNDER A BINDER TIMER'S END, PAST THAT
  -- BINDER'S DROP: it began the instant before the end, so before the
  -- drop, and held its route there, which the drop rules out.
  lane-gone : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ rootOf y ≡ rootOf (sub-at xo l)
            → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
            → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
            → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
            → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
            → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → ⊥
  lane-gone rx₀ r₁ {y} mt lr {Q} xo l ns nx J w {yE} aE rE iE {yD} yi ey {n} nq d =
    lane-begun-end (rx₀ ++ r₁) mt lr xo l ns nx J w aE rE iE λ (u , ui , uy , leb) →
      dead-at rx₀ r₁ mt d nq (kept-at rx₀ r₁ mt nq xo l (pre-of rx₀ r₁ mt yi ui (≺-trans {proj₁ u} {yE} {yD} uy ey))
         (subst (λ m′ → LaneEmit Q u (instEmit (mark begin) m′)) nq leb)
         λ rs₁ rs₂ m′ z bq iq → lane-row-shut lr xo l ns (λ ex → nx (pastI (pastI (pastI (pastI (pastI (exI-ext [ sub LS.J ] ex))))))) rs₁ rs₂ m′ z bq iq)

  -- AN OUTER'S CLOSING ROW UNDER A BINDER TIMER'S END, PAST THAT BINDER'S
  -- DROP: the outer began the instant before the end, so before the drop.
  outer-gone : ∀ rx₀ r₁′ {r₂′ r v} → Met M (rx₀ ++ r₁′ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂′)
             → Shuts v → σ₁ r (out v) → ¬ ExI cs′ (r ⊕ [ sub OS.J ])
             → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
             → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (r ⊕ [ sub OS.J ]) yE → instant yE ≡ cascade t e l′
             → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
             → ∀ {n} → nameOf (r ⊕ [ sub OS.J ]) ≡ n → Dry (St rx₀) n → ⊥
  outer-gone rx₀ r₁′ {r₂′} {r} {v} mx sv σr nx J w {yE} aE rE iE {yD} yi ey {n} nq d =
    outer-begun-end (rx₀ ++ r₁′) mx′ sv σr nx J w aE rE iE λ (w₀ , wi , wy) →
    outer-kept rx₀ r₁′ mx d sv σr nq nx λ κ →
         κ (w₀ , subst (λ m′ → (w₀ , out (just (inj₁ (outerB , instEmit (mark begin) m′)))) ∈ rx₀) nq
                   (pre-of rx₀ r₁′ mx′ yi wi (≺-trans {w₀} {yE} {yD} wy ey)))
    where
      mx′ : Met M ((rx₀ ++ r₁′) ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂′)
      mx′ = subst (Met M) (sym (++-assoc rx₀ r₁′ _)) mx

  -- Under the end the reader's row lies below.
  rl-of : ∀ {yE h e₁ Z} → yE ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ Z → Rl Z yE
  rl-of {yE} {h} {e₁} {Z} yh hz = ⊑-trans {yE} {h} {Z} yh (⊑-trans {h} {h ⊕ [ sub e₁ ]} {Z} (⊑-snoc⁺ h) hz)

  -- NO OPENING ROW PAST THE DROP BEFORE Z, OF THE DROPPED INSTANT, UNDER A
  -- BINDER TIMER'S END PAST THAT BINDER'S DROP, outside the exempt
  -- instants: `end-dropped`'s statement at every earlier opener, the
  -- induction the opener family runs on its place in the run (`earlier`).
  Earlier : List Row → List Row → Pos → Pos → Set₁
  Earlier rx₀ rest n Z = ∀ {Z′ e′} → (Z′ , e′) ∈ rest → Z′ ≺ Z → Opener e′ → ¬ ExI cs′ Z′
    → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
    → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z′ yE → instant yE ≡ cascade t e l
    → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD → nameOf Z′ ≡ n → ⊥

  postulate
    -- A BINDER'S SHOWN ROW UNDER A BINDER TIMER'S END, OF ITS INSTANT, A
    -- ROW THE SCAN MEETS PAST THE DROP LIES UNDER, FOLLOWS A BEGIN OF THE
    -- INSTANT IN THAT BINDER WHOSE REPORT THE DROP FOLLOWS: the binder
    -- began the instant before showing a row of it, its first begin lies
    -- before the end (`EnvHeld.first`), and its tracker reports the begin
    -- in place (`begin-shown`), so before the drop.
    react-begun : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
                → ∀ {Y} (Js : Y ∈ Γ) {h ar} → Ann (EnvHeld.bound eh Js) h (out ar) → Vis ar → yE ⊑ h → h ⊑ Z
                → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                → ∀ {n} → nameOf Z ≡ n
                → ¬ ¬ Σ Pos λ yf → Σ (AIE Y) λ af → Ann (EnvHeld.bound eh Js) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) n)
                       × yf ≼ h × (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀

    -- A ROW OPENING AN INSTANT OF A BINDER TIMER LIES UNDER THAT TIMER'S
    -- END OR BEFORE IT, outside the exempt instants: the row climbs to a
    -- row of the instant's one timer binder (`climb`, `timed-one`), whose
    -- rows are flat and of which none follows the end.
    opener-split : ∀ {rx} → Met M rx → ∀ {Z′ e′} → (Z′ , e′) ∈ rx → Opener e′ → ¬ ExI cs′ Z′
                 → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                 → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l → instant Z′ ≡ cascade t e l
                 → Rl Z′ yE ⊎ Z′ ≺ yE

    -- A LANE SUBSCRIBED AT AN OUTER VALUE MEETS THE VALUE'S OPEN BEFORE ANY
    -- ROW OF ITS OWN: the open lies at the value, the lane's rows past its
    -- subscription under it.
    late-open-met : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
                  → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
                  → ¬ ¬ Any (OpenMark Q) (rx₀ ++ r₁)

    -- A BINDER READ AT ITS END UNDER A BINDER TIMER'S END, PAST THAT TIMER
    -- BINDER'S DROP, outside the exempt instants, BEGAN THE INSTANT BEFORE
    -- THE DROP AND ITS TRACKER REPORTED THE BEGIN THERE: its source's end
    -- holds the instant (`Held.covered`), so the binder began it, its first
    -- begin lies before the timer's end (`EnvHeld.first`), and its tracker
    -- reports the begin in place, as `react-begun` does for a visible row.
    js-first : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
             → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
             → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ Z
             → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD → ∀ {n} → nameOf Z ≡ n
             → ¬ ¬ Σ Pos λ yf → Σ (AIE Y) λ af → Ann (EnvHeld.bound eh Js) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) n)
                    × (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀

    -- A BINDER HOLDS AN INSTANT FROM ITS BEGIN THROUGH ITS OWN END WHEN A
    -- ROW OUTSIDE THE EXEMPT INSTANTS READS THAT END: every annotated row
    -- past the begin carries routes holding it.  `count-between` with the
    -- source's end as the shown row.
    js-holds : ∀ {Y} (Js : Y ∈ Γ) {yf af ya a h e₁ Z n}
             → Ann (EnvHeld.bound eh Js) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n)
             → Ann (EnvHeld.bound eh Js) ya (out a) → yf ≺ ya
             → Ann (EnvHeld.bound eh Js) h end → (h ⊕ [ sub e₁ ]) ⊑ Z → nameOf Z ≡ n → ¬ ExI cs′ Z
             → holds n (routes-past a) ≡ true

    -- A ROW READING A BINDER'S END, PAST THE PREFIX, outside the exempt
    -- instants, LEAVES THE PREFIX HOLDING THE INSTANT WHEN THE BINDER'S
    -- TRACKER DROPPED WITHIN IT: the reader joined the end's routes, which
    -- hold the instant (`js-holds`), before the drop, and a connect holds
    -- what it joined until its last row, which the read row precedes.
    end-joined : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
               → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ Z
               → ∀ {n} → nameOf Z ≡ n → ∀ {yd rd} → (yd , Tr (pos Js) rd) ∈ rx₀ → Dropped yd (pos Js) → Dry (St rx₀) n → ⊥

  -- A ROW OF THE RUN PAST THE PREFIX FOLLOWS EVERY ROW OF IT.
  after-pre : ∀ rx₀ r₁ {R} → Met M ((rx₀ ++ r₁) ++ R) → ∀ {u} → u ∈ r₁ → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yD ≺ proj₁ u
  after-pre rx₀ r₁ {R} mt {u} ui yi with ∈-∃++ ui
  ... | a , b , refl = met-before (rx₀ ++ a)
          (subst (Met M) (trans (++-assoc rx₀ (a ++ u ∷ b) R) (trans (cong (rx₀ ++_) (++-assoc a (u ∷ b) R)) (sym (++-assoc rx₀ a (u ∷ b ++ R))))) mt)
          (∈-++⁺ˡ yi)

  -- A ROW READING A BINDER'S END UNDER A BINDER TIMER'S END, PAST THAT
  -- TIMER BINDER'S DROP, outside the exempt instants: the prefix does not
  -- drop the instant.  The reading binder's tracker reported its begin
  -- before the drop (`js-first`); its last report there is that begin, a
  -- later row it holds the instant through (`js-holds`), or its drop,
  -- past which the reader of its end still holds it (`end-joined`).
  end-dry : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
          → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
          → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ Z
          → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
          → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → ⊥
  end-dry rx₀ {rest} mx zi nx J w aE iE Js aH yh hz yi ey {n} nq d =
    js-first rx₀ mx zi nx J w aE iE Js aH yh hz yi ey nq λ (_ , _ , fa , fb , fin) → go fa fb fin
    where
      i : ℕ
      i = pos Js

      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ mx

      ne : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne = ends-not rx₀ mx zi

      dr : anyHolds n (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

      go : ∀ {yf af} → Ann (EnvHeld.bound eh Js) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n)
         → (yf ⊕ [ sub (Jt Js Tt) ] , Tr i (routes-past af)) ∈ rx₀ → ⊥
      go {yf} {af} fa fb fin with last-of i rx₀ fin
      ... | r′ , li@(xs , ys , y′ , eq , nj) = true≢false (trans (sym (last-holds op rx₀ ne (hd (≼-or-≻ y′ yF)) li)) dr)
        where
          yF : Pos
          yF = yf ⊕ [ sub (Jt Js Tt) ]

          m₀ : Met M (xs ++ (y′ , Tr i r′) ∷ (ys ++ rest))
          m₀ = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

          y∈ : (y′ , Tr i r′) ∈ rx₀
          y∈ = subst ((y′ , Tr i r′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

          -- A reported row past the first begin's report is past the begin.
          fa′ : ∀ {ya a} → Ann (EnvHeld.bound eh Js) ya (out a) → yF ≺ (ya ⊕ [ sub (Jt Js Tt) ]) → yf ≺ ya
          fa′ {ya} ann fy with ≼-or-≻ ya yf
          ... | inj₂ lt = lt
          ... | inj₁ le with ≼-split {ya} {yf} le
          ...   | inj₂ e  = ⊥-elim (≺-irrefl {yF} (subst (λ v → yF ≺ (v ⊕ [ sub (Jt Js Tt) ])) e fy))
          ...   | inj₁ lt = ⊥-elim (unflat (IAn Js) ann fa lt
                              (between [ sub (Jt Js Tt) ] lt (≺-trans {yf} {yF} {ya ⊕ [ sub (Jt Js Tt) ]} (≺-ext yf []) fy)))

          later : ∀ {y″ r″} → (y″ , Tr i r″) ∈ rx₀ → yF ≺ y″ → holds n r″ ≡ true
          later {y″} {r″} y∈′ fy with track-row (proj₁ (run-row∈ mx₀ y∈′))
          ... | inj₂ (_ , dp) = ⊥-elim (end-joined rx₀ mx zi nx Js aH hz nq y∈′ dp d)
          ... | inj₁ record { j = j″ ; idx = idx ; ya = ya ; a = a ; ann = ann ; held = held ; sits = refl ; spot = refl } with pos-inj j″ Js idx
          ...   | same = subst (λ r → holds n r ≡ true) (sym held) (js-holds Js fa fb ann (fa′ ann fy) aH hz nq nx)

          hd : y′ ≼ yF ⊎ yF ≺ y′ → holds n r′ ≡ true
          hd (inj₂ fy) = later y∈ fy
          hd (inj₁ yf′) with ≼-split {y′} {yF} yf′ | ∈-++⁻ xs (subst ((yF , Tr i (routes-past af)) ∈_) eq fin)
          ... | inj₂ refl | _ with InvAt.func I-M (proj₁ (run-row∈ mx₀ y∈)) (proj₁ (run-row∈ mx₀ fin))
          ...   | refl = begin-holds af fb
          hd (inj₁ yf′) | inj₁ lt | inj₁ xi = ⊥-elim (≺-irrefl {yF} (≺-trans {yF} {y′} {yF} (run-before xs m₀ xi) lt))
          hd (inj₁ yf′) | inj₁ lt | inj₂ (here e) = ⊥-elim (≺-irrefl {yF} (subst (_≺ yF) (sym (cong proj₁ e)) lt))
          hd (inj₁ yf′) | inj₁ lt | inj₂ (there iy) = ⊥-elim (nj iy)

  -- AN OPENING ROW PAST A BINDER TIMER'S DROP, OF ITS INSTANT, outside the
  -- exempt instants, LIES UNDER THE TIMER'S END: one before the end would
  -- precede the drop (`opener-split`).
  opener-under : ∀ rx₀ r₁ {R} → Met M ((rx₀ ++ r₁) ++ R) → ∀ {Z′ e′} → (Z′ , e′) ∈ r₁ → Opener e′ → ¬ ExI cs′ Z′
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
               → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD → instant Z′ ≡ cascade t e l → Rl Z′ yE
  opener-under rx₀ r₁ mt {Z′} zi oz nx J w {yE} aE iE {yD} yi ey iz =
    [ (λ r → r) , (λ lt → ⊥-elim (≺-irrefl {yD} (≺-trans {yD} {Z′} {yD} (after-pre rx₀ r₁ mt zi yi) (≺-trans {Z′} {yE} {yD} lt ey)))) ]′
      (opener-split mt (∈-++⁺ˡ (∈-++⁺ʳ rx₀ zi)) oz nx J w aE iE iz)

  -- A LANE SUBSCRIBED AT AN OUTER VALUE, SENDING A ROW OF ITS SUBSCRIBE
  -- BURST'S INSTANT PAST A PREFIX THAT MET THE VALUE'S OPEN, outside the
  -- exempt instants: the prefix does not drop that instant.  The lane
  -- reads the instant off its subscription, where the outer's route of the
  -- value holds it (`room-tot`); off a timer of its world, which fires past
  -- the subscription's instant; or off a hot binder's row, which the
  -- caller refutes.
  --
  -- DEAD ROUTE: the counters alone.  Off its subscription the lane's row
  --   does not lie under the value, so the outer may complete past the
  --   value before the lane begins the instant, and `left` cuts its route:
  --   only a connect still holding the instant keeps the prefix from
  --   dropping it.
  late-tot : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
           → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
           → rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → Any (OpenMark Q) rx₀
           → (∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ (y ⊕ [ sub LS.J ]) → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
           → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → ⊥
  late-tot rx₀ r₁ {y} {x} {r₂} mt xo l sq ry nx oa₀ hr nq d with from (lane-reads xo l)
  ... | f-timer w′ iy      = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
  ... | f-hot hh _ _ hy iy = hr hh (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy)
  ... | f-root px _        =
    0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d))))
      (proj₂ (room-tot rx₀ ⊤ mx xo l sq (⊑-inside px , ry) bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) (λ e′ → nx (ex-exI e′)) oa₀)))
    where
      mx : Met M (rx₀ ++ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂))
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ (y ⊕ [ sub LS.J ])
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      0≢suc : ∀ {k} → 0 ≡ suc k → ⊥
      0≢suc ()

  -- A HAND-OFF THE PREFIX MET LEAVES THE PREFIX HOLDING ITS ROUTE, so
  -- not dropping the instant.
  hand-before : ∀ rx₀ r₁ {Z e r₂} → Met M ((rx₀ ++ r₁) ++ (Z , e) ∷ r₂) → ∀ {sb} (H : Hand (rx₀ ++ r₁) sb Z) → ∀ {n} → Dry (St rx₀) n
              → (Σ (List Row) λ m′ → rx₀ ≡ Hand.r₁ H ++ (Hand.d H , out (Hand.xd H)) ∷ m′ × Hand.r₂ H ≡ m′ ++ r₁) → ⊥
  hand-before rx₀ r₁ {Z} mt H d (m′ , e₁ , e₂) =
    hand-on (rx₀ ++ r₁) mt H m′ e₂ (Hd.held ⊤ (λ _ _ → tt) res) (λ _ → subst (λ S → Flat.spent (proj₁ S) ≡ false) pastA sp₀)
      (subst (λ S → Flat.held (proj₁ S) ≡ 0) pastA (held-of {St rx₀} (proj₁ (proj₂ (proj₂ d)))))
    where
      module Hd = Hand H

      sp₀ : Flat.spent (St rx₀) ≡ false
      sp₀ = proj₁ (proj₂ d)

      t≢f : true ≡ false → ⊥
      t≢f ()

      pastA : past op init rx₀ ≡ past op (react op (past op init Hd.r₁) Hd.xd) m′
      pastA = trans (cong (past op init) e₁) (past-app op init Hd.r₁ (no-end (rx₀ ++ r₁) mt Hd.r₁ Hd.split))

      named′ : NamedRows (nameOf Z) ((Hd.d , out Hd.xd) ∷ m′)
      named′ b {q} {x} c eq = Hd.named₂ b (c ++ r₁)
        (trans (cong ((Hd.d , out Hd.xd) ∷_) e₂) (trans (cong (_++ r₁) eq) (++-assoc b ((q , out x) ∷ c) r₁)))

      res : Live? Hd.r₁ ⊤
      res _ = ¬-not λ e → t≢f (trans (sym (subst (λ S → Flat.spent (proj₁ S) ≡ true) (sym pastA)
                (spent-on op (nameOf Z) (past op init Hd.r₁) ((Hd.d , out Hd.xd) ∷ m′) named′ Hd.at₁ e))) sp₀)

  -- A QUEUED LANE SENDING A ROW OF ITS SUBSCRIBE BURST'S INSTANT PAST A
  -- PREFIX DROPPING THAT INSTANT, outside the exempt instants, FOLLOWS AN
  -- OPENING ROW OF THE INSTANT PAST THE PREFIX.  In its burst the lane ended
  -- that handed it its route did so in the instant (`queued-hand`): past
  -- the prefix that `laneDone` is the opening row, within it the prefix
  -- holds the route (`hand-before`).  Past its burst the lane reads the
  -- instant off a hot row, which the caller takes.
  late-queued : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
              → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
              → (∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ (y ⊕ [ sub LS.J ]) → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
              → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n
              → ¬ ¬ Σ Row λ u → u ∈ r₁ × Opener (proj₂ u) × rootOf (proj₁ u) ≡ rootOf (y ⊕ [ sub LS.J ])
  late-queued rx₀ r₁ {y} mt lr xo l nsq ry nx hq nq d κ = by (T? (inside (sub-at xo l) y))
    where
      in-burst : T (inside (sub-at xo l) y) → ⊥
      in-burst ins = [ past-drop , hand-before rx₀ r₁ mt H d ]′ (++-split′ rx₀ r₁ (Hand.r₁ H) (Hand.d H , out (Hand.xd H)) (Hand.r₂ H) (Hand.split H))
        where
          H : Hand (rx₀ ++ r₁) (sub-at xo l) (y ⊕ [ sub LS.J ])
          H = queued-hand (rx₀ ++ r₁) mt xo l nsq (ins , ry) (λ e → nx (ex-exI e))

          past-drop : (Σ (List Row) λ m′ → Hand.r₁ H ≡ rx₀ ++ m′ × r₁ ≡ m′ ++ (Hand.d H , out (Hand.xd H)) ∷ Hand.r₂ H) → ⊥
          past-drop (m′ , _ , e₂) =
            κ ((Hand.d H , out (Hand.xd H)) , subst ((Hand.d H , out (Hand.xd H)) ∈_) (sym e₂) (∈-++⁺ʳ m′ (here refl))
              , subst (λ v → Opener (out v)) (sym (Base.xd₀ (Hand.base H))) (o-lane l-end) , cong (_∙ []) (Hand.d-inst H))

      past-burst : ¬ T (inside (sub-at xo l) y) → From BH (sub-at xo l) y → ⊥
      past-burst nins (f-root px _)        = nins (⊑-inside px)
      past-burst _    (f-timer w′ iy)      = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
      past-burst _    (f-hot hh _ _ hy iy) = hq hh (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy)

      by : Dec (T (inside (sub-at xo l) y)) → ⊥
      by (yes ins)  = in-burst ins
      by (no nins)  = past-burst nins (from (lane-reads xo l))

  -- A LANE'S ROW IN ITS SUBSCRIBE BURST'S INSTANT PAST A PREFIX DROPPING
  -- THAT INSTANT, outside the exempt instants, FOLLOWS AN OPENING ROW OF
  -- THE INSTANT PAST THE PREFIX: a lane subscribed at an outer value
  -- follows the value's open (`late-open-met`), which the prefix met
  -- only if it held the instant (`late-tot`); a queued lane is
  -- `late-queued`'s.  Hot reads are the caller's.
  late-reopened : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
                → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
                → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                → (∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ (y ⊕ [ sub LS.J ]) → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
                → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n
                → ¬ ¬ Σ Row λ u → u ∈ r₁ × Opener (proj₂ u) × rootOf (proj₁ u) ≡ rootOf (y ⊕ [ sub LS.J ])
  late-reopened rx₀ r₁ mt lr {Q} xo l ry nx hr nq d κ with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | no nsq = late-queued rx₀ r₁ mt lr xo l nsq ry nx hr nq d κ
  late-reopened rx₀ r₁ {y} mt lr {Q} xo l ry nx hr nq d κ | yes sq = late-open-met rx₀ r₁ mt xo l sq λ oa → split (++⁻ rx₀ oa)
    where
      rr : ∀ r → Q ≡ ro-at r → rootOf (r ⊕ [ sub OS.J ]) ≡ rootOf (y ⊕ [ sub LS.J ])
      rr r qr = trans (rootOf-ext r [ sub OS.J ])
        (sym (trans (rootOf-ext y [ sub LS.J ]) (trans ry (trans (cong rootOf (trans sq (cong (_⊕ [ ix 1 ]) qr)))
          (trans (rootOf-ext (ro-at r) [ ix 1 ]) (rootOf-ext r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ [])))))))

      split : Any (OpenMark Q) rx₀ ⊎ Any (OpenMark Q) r₁ → ⊥
      split (inj₁ oa₀) = late-tot rx₀ r₁ mt xo l sq ry nx oa₀ hr nq d
      split (inj₂ oa₁) with find oa₁
      ... | _ , ui , (_ , r , _ , _ , qr , refl) = κ (_ , ui , o-outer , rr r qr)

  -- A LANE'S ROW IN ITS SUBSCRIBE BURST'S INSTANT READING A BINDER'S END
  -- UNDER A BINDER TIMER'S END, PAST THAT TIMER BINDER'S DROP, outside
  -- the exempt instants: the lane reads the instant off its subscription
  -- (`burst-sync-dropped`), off a timer of its world, which fires past
  -- the subscription's instant, or off a hot row inside the instant: a
  -- shown or quiet one is `hot-by`'s, and past an end the opening row of
  -- the instant past the drop the lane follows (`late-reopened`) lies
  -- under the timer's end too (`opener-under`), and is `Earlier`'s.  A
  -- hot read `late-reopened` meets is `hot-by`'s again, its end `end-dry`'s.
  end-burst : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
            → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
            → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
            → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l′
            → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
            → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
            → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) n (y ⊕ [ sub LS.J ]) → ⊥

  -- AN OPENING ROW READING A BINDER'S END DIRECTLY, UNDER A BINDER TIMER'S
  -- END, PAST THAT TIMER BINDER'S DROP, OF ITS INSTANT, outside the
  -- exempt instants: as `end-dropped`, a lane read in its burst aside
  -- (`end-burst`).
  end-read : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
           → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
           → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
           → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ Z
           → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
           → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → Earlier rx₀ rest n Z → ⊥

  -- AN OPENING ROW OVER A HOT BINDER'S ROW REACTING TO A BINDER TIMER'S
  -- END IN ITS INSTANT, PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT,
  -- outside the exempt instants: a shown row's binder began the instant
  -- before the drop and holds it there (`root-dry`), no opening row lies
  -- under a quiet one (`opener-quiet`), and an end is `end-read`'s.
  hot-end : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀
          → ∀ {h e₁} → BH h → (h ⊕ [ sub e₁ ]) ⊑ Z → ¬ ExI cs′ Z
          → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → yE ⊑ h → instant yE ≡ cascade t e l
          → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
          → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → Earlier rx₀ rest n Z → ⊥

  -- AN OPENING ROW OVER A HOT BINDER'S ROW REACTING TO A BINDER TIMER'S
  -- END IN ITS INSTANT, PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT,
  -- outside the exempt instants, IS OVER AN END: a shown row's binder
  -- began the instant before the drop and holds it there (`root-dry`),
  -- and no opening row lies under a quiet one (`opener-quiet`).
  hot-by : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀
         → ∀ {h e₁} → BH h → (h ⊕ [ sub e₁ ]) ⊑ Z → ¬ ExI cs′ Z
         → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
         → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → yE ⊑ h → instant yE ≡ cascade t e l
         → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
         → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → (∀ {Y} (Js : Y ∈ Γ) → Ann (EnvHeld.bound eh Js) h end → ⊥) → ⊥

  -- AN OPENING ROW OVER A HOT BINDER'S ROW OF ITS INSTANT, UNDER A
  -- BINDER TIMER'S END, PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT,
  -- outside the exempt instants: the hot row climbs to a row of the
  -- instant's one timer binder, which both it and the end lie under; a
  -- binder's rows are flat and none follows its end, so that row is the end.
  hot-dropped : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀
              → ∀ {h e₁} → BH h → (h ⊕ [ sub e₁ ]) ⊑ Z → instantOf Z ≡ instantOf h → ¬ ExI cs′ Z
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l
              → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
              → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → Earlier rx₀ rest n Z → ⊥

  -- A HOT ROW OF AN INSTANT UNDER A BINDER TIMER'S END, A ROW UNDER IT LIES
  -- UNDER, LIES UNDER THAT END: it climbs to a row of the instant's one
  -- timer binder, which both it and the end lie under; a binder's rows
  -- are flat and none follows its end, so that row is the end.
  hot-under : ∀ {Z h e₁} → BH h → (h ⊕ [ sub e₁ ]) ⊑ Z → instantOf Z ≡ instantOf h → ¬ ExI cs′ Z
            → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
            → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l → yE ⊑ h
  hot-under {Z} {h} {e₁} hh hz iz nx J {t} {e} {l} w {yE} aE rE iE =
    let (_ , J₀ , r₀′) = in-binders Γ BR hh in go (climb J₀ r₀′ (λ x → nx (exI-root (cong (_∙ []) (sym iz)) x)))
    where
      go : Timed h → yE ⊑ h
      go (timed J′ {y₀} (ef , p₀) u iT w′ rc) with timed-one J J′ (end , ann-proper (EnvHeld.bound eh J) aE tt) iE w (ef , p₀) (trans iT rc) w′
                                                     (trans (sym iE) (trans (sym (instant-⊕ yE (proj₁ rE))) (trans (cong instant (sym (proj₂ rE))) (trans iz rc))))
      ... | same = subst (_⊑ h) eq u
        where
          y₀Z : y₀ ⊑ Z
          y₀Z = ⊑-trans {y₀} {h} {Z} u (⊑-trans {h} {h ⊕ [ sub e₁ ]} {Z} (⊑-snoc⁺ h) hz)

          eq : y₀ ≡ yE
          eq with ⊑-cmp y₀ yE y₀Z rE
          ... | inj₂ Ey = ≼-antisym {y₀} {yE} (proj₂ p₀ aE) (⊑-≼ Ey)
          ... | inj₁ yE′ with ≼-split {y₀} {yE} (proj₂ p₀ aE)
          ...   | inj₁ lt = ⊥-elim (unflat (IAn J) (proj₁ p₀) aE lt yE′)
          ...   | inj₂ e′ = e′

  hot-dropped rx₀ mx zi oz hh hz iz nx J w aE rE iE yi ey nq d ihE =
    hot-end rx₀ mx zi oz hh hz nx J w aE (hot-under hh hz iz nx J w aE rE iE) iE yi ey nq d ihE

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

  -- NO QUEUED LANE'S VALUE IN ITS BURST'S INSTANT, OF A DROPPED INSTANT,
  -- PAST THE DROP, outside the exempt instants: an ended lane handed it a
  -- route held from the chain's base `laneDone` on.  Read before the drop,
  -- the hand-off leaves the drop holding it; read past it, the base lane
  -- ended in the dropped instant outside its subscription, which a timer
  -- of its world began before the drop (`kept-at`), or a binder's row
  -- (`hot`), or its subscription's own instant, which it left.
  queued-core : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
              → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → Sync (sub-at xo l) y → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
              → (∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ (y ⊕ [ sub LS.J ]) → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h
                 → ∀ {Z₀ x₀} → (Z₀ , out (Ln x₀)) ∈ r₁ → LRow x₀ → (h ⊕ [ sub e ]) ⊑ Z₀ → ⊥) → ⊥
  queued-core rx₀ r₁ {y} {x} {r₂} mt lr {n} d bk xo l nq sy nx nqn onHot =
    [ past-drop , hand-before rx₀ r₁ mt H d ]′ (++-split′ rx₀ r₁ Hd.r₁ (Hd.d , out Hd.xd) Hd.r₂ Hd.split)
    where
      Z = y ⊕ [ sub LS.J ]

      Wr : List Row
      Wr = (Z , out (Ln x)) ∷ r₂

      H : Hand (rx₀ ++ r₁) (sub-at xo l) Z
      H = queued-hand (rx₀ ++ r₁) mt xo l nq sy (λ e → nx (ex-exI e))
      module Hd = Hand H

      -- The hand-off read past the drop: where the base lane's instant began.
      past-drop : (Σ (List Row) λ m′ → Hd.r₁ ≡ rx₀ ++ m′ × r₁ ≡ m′ ++ (Hd.d , out Hd.xd) ∷ Hd.r₂) → ⊥
      past-drop (m′ , e₁ , e₂) = go (from (lane-reads x₀ (CH.Base.l₀ Bs)))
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
          go (f-hot {h} {e} hh _ _ hy iy) =
            onHot hh (⊑-trans hy (⊑-trans (CH.chain-⊑ (CH.Base.chain Bs)) (⊑-trans (inside-⊑ _ _ (proj₁ sy)) (⊑-snoc⁺ y))))
              (trans (instant-⊕ y [ sub LS.J ]) (trans (cong instantOf (proj₂ sy)) (trans (CH.chain-inst (CH.Base.chain Bs)) iy)))
              d∈ l-end (⊑-trans {h ⊕ [ sub e ]} {w₀} {y₀ ⊕ [ sub LS.J ]} hw (⊑-trans {w₀} {y₀} {y₀ ⊕ [ sub LS.J ]} (subst (w₀ ⊑_) (sym yw) (⊑-snoc⁺ w₀)) (⊑-snoc⁺ y₀)))
            where
              -- The base's `laneDone` is its end's sibling, so under the row its end reads.
              W₀ = lane-done-at x₀ ld₀
              w₀ = proj₁ W₀
              yw = proj₁ (proj₂ W₀)

              cw : CH.Base.c₀ Bs ≡ w₀ ⊕ [ last ]
              cw = CH.end-one op x₀ (CH.Base.l₀ Bs) (proj₂ (proj₂ W₀))

              sub≢last : sub e ≡ last → ⊥
              sub≢last ()

              hw : (h ⊕ [ sub e ]) ⊑ w₀
              hw = [ (λ u → u) , (λ q → ⊥-elim (sub≢last (⊕-injʳ h w₀ q))) ]′ (⊑-snoc w₀ (subst ((h ⊕ [ sub e ]) ⊑_) cw hy))

              d∈ : (y₀ ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone (Base.kd B₀))) (Base.n₀ B₀)))) ∈ r₁
              d∈ = subst (λ u → u ∈ r₁) (cong₂ _,_ (Base.at₀ B₀) (cong out (Base.xd₀ B₀)))
                     (subst ((Hd.d , out Hd.xd) ∈_) (sym e₂) (∈-++⁺ʳ m′ (here refl)))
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
  -- A QUEUED LANE'S VALUE IN ITS SUBSCRIBE BURST UNDER A BINDER TIMER'S
  -- END, PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT, outside the
  -- exempt instants: `queued-core`, the scan having begun the instant
  -- (`dry-begun`), and a binder's row the base lane ended under being
  -- `hot-dropped`'s.
  queued-dropped : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
                 → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
                 → Sync (sub-at xo l) y → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                 → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                 → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
                 → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                 → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) n (y ⊕ [ sub LS.J ]) → ⊥
  queued-dropped rx₀ r₁ {y} mt lr xo l nq sy nx J {t} {e} {l′} w {yE} aE rE iE yi ey nq′ d ihE =
    queued-core rx₀ r₁ mt lr d (proj₂ (dry-begun rx₀ d {y ⊕ [ sub LS.J ]} nq′ iZ)) xo l nq sy nx nq′ λ {h} {e₀} hh hz iz {Z₀} zi₀ lr₀ hz₀ →
      let i₀ : instantOf Z₀ ≡ instantOf (y ⊕ [ sub LS.J ])
          i₀ = trans (cong instantOf (proj₂ hz₀)) (trans (instant-⊕ (h ⊕ [ sub e₀ ]) (proj₁ hz₀)) (trans (instant-⊕ h [ sub e₀ ]) (sym iz)))
      in ihE (∈-++⁺ˡ zi₀) (met-before (rx₀ ++ r₁) mt (∈-++⁺ʳ rx₀ zi₀)) (o-lane lr₀)
           (λ x → nx (exI-root (cong (_∙ []) i₀) x)) J w aE
           (⊑-trans {yE} {h} {Z₀} (hot-under hh hz iz nx J w aE rE iE) (⊑-trans {h} {h ⊕ [ sub e₀ ]} {Z₀} (⊑-snoc⁺ h) hz₀)) iE yi ey
           (trans (cong (λ i → nm (i ∙ [])) i₀) nq′)
    where
      iZ : instant (y ⊕ [ sub LS.J ]) ≡ cascade t e l′
      iZ = trans (cong instant (proj₂ rE)) (trans (instant-⊕ yE (proj₁ rE)) iE)

  -- A LANE'S VALUE IN ITS SUBSCRIBE BURST, SUBSCRIBED AT ITS VALUE, UNDER
  -- A BINDER TIMER'S END, PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT,
  -- outside the exempt instants: the value lies under the end too, the
  -- binder's rows lying off the outer's world; its `outerOpen` was met
  -- before the drop, which then holds the lane's route, or past it.
  burst-sync-dropped : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
                     → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Sync (sub-at xo l) y
                     → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                     → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                     → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
                     → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                     → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) n (y ⊕ [ sub LS.J ]) → ⊥
  burst-sync-dropped rx₀ r₁ mt lr {Q} xo l sy nx J w aE rE iE yi ey nq d ihE with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | no nq′ = queued-dropped rx₀ r₁ mt lr xo l nq′ sy nx J w aE rE iE yi ey nq d ihE
  burst-sync-dropped rx₀ r₁ {y} {x} {r₂} mt lr xo l sy nx J w {yE} aE rE iE {yD} yi ey {n} nq d _ | yes sq with ro-row xo
  ...   | r , _ , σr , refl = room-opened (rx₀ ++ r₁) mt xo l sq sy λ oa → split (++⁻ rx₀ oa)
    where
      Z = y ⊕ [ sub LS.J ]

      mx : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln x)) ∷ r₂))
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      0≢suc : ∀ {k} → 0 ≡ suc k → ⊥
      0≢suc ()

      rZ : r ⊑ Z
      rZ = ⊑-trans {r} {ro-at r} {Z} (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ [] , refl) (ix 1 ∷ proj₁ (room-at xo l sq sy) , proj₂ (room-at xo l sq sy))

      Zr : rootOf Z ≡ rootOf r
      Zr = trans (cong rootOf (proj₂ rZ)) (rootOf-ext r (proj₁ rZ))

      Jr : rootOf (r ⊕ [ sub OS.J ]) ≡ rootOf r
      Jr = rootOf-ext r [ sub OS.J ]

      opened : ∀ {a₁ n₁} xs ys → σ₁ r (out (instEmit (value a₁) n₁))
             → r₁ ≡ xs ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n₁)))) ∷ ys → yE ⊑ r → ⊥
      opened {a₁} {n₁} xs ys σr₁ eq yr =
        outer-gone rx₀ xs {ys ++ (Z , out (Ln x)) ∷ r₂} {r} {instEmit (value a₁) n₁}
          (subst (Met M) (trans (cong (λ u → rx₀ ++ (u ++ (Z , out (Ln x)) ∷ r₂)) eq) (cong (rx₀ ++_) (++-assoc xs _ _))) mx)
          s-value σr₁ (λ e′ → nx (exI-root (trans Jr (sym Zr)) e′)) J w aE (⊑-trans {yE} {r} yr (⊑-snoc⁺ r)) iE yi ey
          (trans (cong nm (trans Jr (sym Zr))) nq) d

      split : Any (OpenMark (ro-at r)) rx₀ ⊎ Any (OpenMark (ro-at r)) r₁ → ⊥
      split (inj₁ oa₀) = 0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d))))
                           (proj₂ (room-tot rx₀ ⊤ mx xo l sq sy bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) (λ e′ → nx (ex-exI e′)) oa₀)))
      split (inj₂ oa₁) with find oa₁
      ... | _ , xi , (_ , r′ , _ , σr′ , eq , refl) with ro-inj r r′ eq
      ...   | refl with ∈-∃++ xi
      ...     | xs , ys , e₁ = [ off-σ₁ σr J aE , opened xs ys σr′ e₁ ]′ (⊑-cmp r yE rZ rE)

  -- A LANE'S VALUE IN ITS SUBSCRIBE BURST UNDER A BINDER TIMER'S END,
  -- PAST THAT BINDER'S DROP, OF THE DROPPED INSTANT, outside the exempt
  -- instants: the lane reads the instant off its subscription, a hot
  -- binder's row, or a timer of its world, which fires past the
  -- subscription's instant.
  burst-dropped : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x
                → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
                → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl (y ⊕ [ sub LS.J ]) yE → instant yE ≡ cascade t e l′
                → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) n (y ⊕ [ sub LS.J ]) → ⊥
  burst-dropped rx₀ r₁ {y} mt lr xo l ry nx J w aE rE iE yi ey nq d ihE with from (lane-reads xo l)
  ... | f-root px _          = burst-sync-dropped rx₀ r₁ mt lr xo l (⊑-inside px , ry) nx J w aE rE iE yi ey nq d ihE
  ... | f-timer w′ iy        = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
  ... | f-hot hh _ _ hy iy   = hot-dropped rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh
                                 (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy) nx J w aE rE iE yi ey nq d ihE

  end-burst rx₀ r₁ mt lr xo l ry nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d ihE with from (lane-reads xo l)
  ... | f-root px _         = burst-sync-dropped rx₀ r₁ mt lr xo l (⊑-inside px , ry) nx J w aE (rl-of {yE} {h} {e₁} yh hz) iE yi ey nq d ihE
  ... | f-timer w′ iy       = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
  end-burst rx₀ r₁ {y} mt lr xo l ry nx J {t} {e} {l′} w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d ihE | f-hot {h₂} {e₂} hh _ _ hy iy =
    hot-by rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh hz′ nx J w aE
      (hot-under hh hz′ (trans (instant-⊕ y [ sub LS.J ]) iy) nx J w aE rE iE) iE yi ey nq d λ _ _ →
    late-reopened rx₀ r₁ mt lr xo l ry nx hr nq d λ ((Z′ , e′) , zi′ , oz′ , rz) →
      let nx′ = λ ex → nx (exI-root rz ex)
      in ihE (∈-++⁺ˡ zi′) (met-before (rx₀ ++ r₁) mt (∈-++⁺ʳ rx₀ zi′)) oz′ nx′ J w aE
           (opener-under rx₀ r₁ mt zi′ oz′ nx′ J w aE iE yi ey (trans (cong instant rz) iZ)) iE yi ey (trans (cong nm rz) nq)
    where
      hz′ : (h₂ ⊕ [ sub e₂ ]) ⊑ (y ⊕ [ sub LS.J ])
      hz′ = ⊑-trans {h₂ ⊕ [ sub e₂ ]} {y} {y ⊕ [ sub LS.J ]} hy (⊑-snoc⁺ y)

      rE : Rl (y ⊕ [ sub LS.J ]) yE
      rE = rl-of {yE} {h} {e₁} yh hz

      iZ : instant (y ⊕ [ sub LS.J ]) ≡ cascade t e l′
      iZ = trans (cong instant (proj₂ rE)) (trans (instant-⊕ yE (proj₁ rE)) iE)

      hr : ∀ {h′ e′} → BH h′ → (h′ ⊕ [ sub e′ ]) ⊑ (y ⊕ [ sub LS.J ]) → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h′ → ⊥
      hr {h′} {e′} hh′ hz″ iz′ =
        hot-by rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh′ hz″ nx J w aE yh′ iE yi ey nq d
          λ Js′ aH′ → end-dry rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) (∈-++⁺ʳ r₁ (here refl)) nx J w aE iE Js′ aH′ yh′ hz″ yi ey nq d
        where
          yh′ : yE ⊑ h′
          yh′ = hot-under hh′ hz″ iz′ nx J w aE rE iE

  postulate
    -- THE CLOSER'S `outerDone` SHARES ITS INSTANT WITH AN OUTER COMPLETION:
    -- the outer ends in its completion's instant, the trigger's last lane
    -- (`trig`) sending the mark and ending, and the closer sends its mark
    -- in the outer end's instant (`CloseDone`).
    -- REFUTED: 6c7726fd a completion under the mark: the outer's end lies
    --   under it, and no outer row lies over or under the outer's end.
    close-follows : ∀ {c n} → σ₂ c (out (instEmit (mark outerDone) n))
                  → ¬ ¬ Σ Pos λ k → Σ Pos λ n₀ → σ₁ k (out (instEmit (mark completed) n₀)) × instant k ≡ instant c

  -- A CLOSER'S `outerDone` PAST THE DROP, OF AN INSTANT THE OUTER BEGAN
  -- BEFORE IT, outside the exempt instants, NEVER COMES: the outer's end
  -- lies under the mark (`outer-ran`), so its count at the drop holds the
  -- instant (`begun`), and the scan's outer counter with it.
  close-held : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z n′} → (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∈ rest
             → ¬ ExI cs′ Z → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n
             → ¬ ¬ Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀) → ⊥
  close-held rx₀ mx zi nx nq d ob with ∈-∃++ zi
  close-held rx₀ mx {Z} {n′} zi nx {n} nq d ob | w′ , r₂ , refl =
    ob λ bw →
      let (rsa , rsb , rs≡ , pa , _) = bproj-++ rx₀ pr
          (_ , x₀i) = begin-proj pa bw
          ranA = subst (Met σ₁) (trans (cong (_++ (y , end) ∷ []) rs≡) (++-assoc rsa rsb _)) ran
          (kk , cov) = begun ranA or-end x₀i (trans (sym (⊑-name yz)) nq) (λ x → nx (exI-root (cong (_∙ []) (sym (⊑-inst yz))) x))
          (_ , _ , o) = outer-held-at rx₀ ⊤ mx Z bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) nod rsa pa (trans cov (cong (_, suc kk) (sym nq)))
      in 0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d)))) (cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o))
    where
      S = St rx₀

      zrow : Row
      zrow = (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′))))

      mt : Met M ((rx₀ ++ w′) ++ zrow ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ w′ _)) mx

      mz = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ zi))

      OR = outer-ran (rx₀ ++ w′) mt mz
      open OuterRan OR using (y; yz; pr; ran)

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ w′) mt (∈-++⁺ˡ i)

      nod : ∀ {k′ n″} → M k′ (out (just (inj₁ (closeB , instEmit (mark outerDone) n″)))) → k′ ≺ Z → instantOf k′ ≡ instantOf Z → ⊥
      nod {k′} mk′ kz _ = ≺-irrefl {Z} (subst (_≺ Z) (od-one mk′ mz) kz)

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

  -- A CLOSER'S OPENING ROW UNDER A BINDER TIMER'S END, PAST THAT BINDER'S
  -- DROP, OF THE DROPPED INSTANT, outside the exempt instants: the outer's
  -- completion of the mark's instant (`close-follows`) follows a begin of
  -- it before the binder's end (`outer-begun-inst`), so before the drop.
  close-dropped : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z n′} → (Z , out (just (inj₁ (closeB , instEmit (mark outerDone) n′)))) ∈ rest
                → ¬ ExI cs′ Z
                → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
                → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l′
                → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → Earlier rx₀ rest n Z → ⊥
  close-dropped rx₀ mx zi nx J w aE rE iE yi ey nq d _ with ∈-∃++ zi
  ... | r₁ , r₂ , refl with close-sent (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ zi)))
  close-dropped rx₀ {_} mx {_} {n′} zi nx J w {yE} aE rE iE {yD} yi ey {n} nq d _ | r₁ , r₂ , refl | c₂ , w′ , σc , refl =
    close-follows σc λ (k , _ , σk , ik) → close-held rx₀ mx zi nx nq d λ κ → met k σk ik κ
    where
      Z₀ : Pos
      Z₀ = c₂ ⊕ [ sub w′ ]

      zrow : Row
      zrow = (Z₀ , out (just (inj₁ (closeB , instEmit (mark outerDone) n′))))

      mt : Met M ((rx₀ ++ r₁) ++ zrow ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      met : ∀ k {n₀} → σ₁ k (out (instEmit (mark completed) n₀)) → instant k ≡ instant c₂
          → ¬ Σ Pos (λ w₀ → (w₀ , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀) → ⊥
      met k {n₀} σk ik κ = Upto.shows-o (upto-row (rx₀ ++ r₁) mt) σk kJ λ mo →
          let (a , b , eq) = ∈-∃++ (Upto.catch (upto-row (rx₀ ++ r₁) mt) mo tt kJ)
          in outer-begun-inst a (subst (Met M) (trans (cong (_++ zrow ∷ r₂) eq) (++-assoc a (krow ∷ b) (zrow ∷ r₂))) mt)
               s-done σk nxk J w aE ikE iE λ (w₀ , wi , wy) →
                 κ (w₀ , subst (λ m′ → (w₀ , out (just (inj₁ (outerB , instEmit (mark begin) m′)))) ∈ rx₀) nk
                           (pre-of rx₀ r₁ mt yi (subst ((w₀ , _) ∈_) (sym eq) (∈-++⁺ˡ wi)) (≺-trans {w₀} {yE} {yD} wy ey)))
        where
          kJ : (k ⊕ [ sub OS.J ]) ≺ Z₀
          kJ = CD.before-done σk (proj₁ σc) (_ , refl) OS.J w′

          krow : Row
          krow = (k ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark completed) n₀))))

          iK : instant (k ⊕ [ sub OS.J ]) ≡ instant Z₀
          iK = trans (instant-⊕ k [ sub OS.J ]) (trans ik (sym (instant-⊕ c₂ [ sub w′ ])))

          ikE : instant k ≡ instant yE
          ikE = trans ik (trans (sym (instant-⊕ c₂ [ sub w′ ])) (trans (cong instant (proj₂ rE)) (instant-⊕ yE (proj₁ rE))))

          nxk : ¬ ExI cs′ (k ⊕ [ sub OS.J ])
          nxk x = nx (exI-root (cong (_∙ []) iK) x)

          nk : nameOf (k ⊕ [ sub OS.J ]) ≡ n
          nk = trans (cong (λ i → nm (i ∙ [])) iK) nq

  -- A lane's row under a binder timer's end, past that binder's drop.
  lane-dropped : ∀ rx₀ r₁ {q x r₂} → Met M ((rx₀ ++ r₁) ++ (q , out (Ln x)) ∷ r₂) → LRow x → ¬ ExI cs′ q
               → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
               → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl q yE → instant yE ≡ cascade t e l′
               → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
               → ∀ {n} → nameOf q ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (q , out (Ln x)) ∷ r₂) n q → ⊥
  lane-dropped rx₀ r₁ mt lr nx J w aE rE iE yi ey nq d ihE with row-emit (rx₀ ++ r₁) mt
  ... | Q , a , y , xo , refl , l with rootOf y ≟ᵖ rootOf (sub-at xo l)
  ...   | yes ry = burst-dropped rx₀ r₁ mt lr xo l ry nx J w aE rE iE yi ey nq d ihE
  ...   | no ns  = lane-gone rx₀ r₁ mt lr xo l ns nx J w aE rE iE yi ey nq d

  -- UNDER A BINDER TIMER'S END, PAST THAT BINDER'S DROP, NO READER'S
  -- OPENING ROW OF THE DROPPED INSTANT, outside the exempt instants: the
  -- lane or outer that sends it began the instant before the end, so
  -- before the drop, and held it there.
  -- DEAD ROUTE: through the outer's begin before the drop, as the
  --   source's end does in `EndDrop`.  `LaneDrop.outer-origin` closes its
  --   hot-row case by `origin-held`, which reaches this leaf.
  end-dropped : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l
              → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
              → ∀ {n} → nameOf Z ≡ n → Dry (St rx₀) n → Earlier rx₀ rest n Z → ⊥
  end-dropped rx₀ mx zi (o-lane lr) nx J w aE rE iE yi ey nq d ihE with ∈-∃++ zi
  ... | r₁ , r₂ , refl = lane-dropped rx₀ r₁ (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) lr nx J w aE rE iE yi ey nq d ihE
  end-dropped rx₀ mx zi o-outer nx J w aE rE iE yi ey nq d _ with open-row mx (∈-++⁺ʳ rx₀ zi) | ∈-∃++ zi
  ... | _ , _ , _ , σr , refl , refl , refl | r₁′ , _ , refl = outer-gone rx₀ r₁′ mx s-value σr nx J w aE rE iE yi ey nq d
  end-dropped rx₀ mx zi (o-done {n′}) nx J w aE rE iE yi ey nq d _ with done-row mx (∈-++⁺ʳ rx₀ zi) | ∈-∃++ zi
  ... | _ , σc , refl | r₁′ , _ , refl = outer-gone rx₀ r₁′ {v = instEmit (mark completed) n′} mx s-done σc nx J w aE rE iE yi ey nq d
  end-dropped rx₀ mx zi o-close nx = close-dropped rx₀ mx zi nx

  -- A lane's row reading a binder's end under a binder timer's end, past
  -- that timer binder's drop.
  end-lane : ∀ rx₀ r₁ {q x r₂} → Met M ((rx₀ ++ r₁) ++ (q , out (Ln x)) ∷ r₂) → LRow x → ¬ ExI cs′ q
           → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
           → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l′
           → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ q
           → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
           → ∀ {n} → nameOf q ≡ n → Dry (St rx₀) n → Earlier rx₀ (r₁ ++ (q , out (Ln x)) ∷ r₂) n q → ⊥
  end-lane rx₀ r₁ mt lr nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d ihE with row-emit (rx₀ ++ r₁) mt
  ... | Q , a , y , xo , refl , l with rootOf y ≟ᵖ rootOf (sub-at xo l)
  ...   | yes ry = end-burst rx₀ r₁ mt lr xo l ry nx J w aE iE Js aH yh hz yi ey nq d ihE
  ...   | no ns  = lane-gone rx₀ r₁ mt lr xo l ns nx J w aE (rl-of {yE} {h} {e₁} yh hz) iE yi ey nq d

  end-read rx₀ mx zi (o-lane lr) nx J w aE iE Js aH yh hz yi ey nq d ihE with ∈-∃++ zi
  ... | r₁ , r₂ , refl = end-lane rx₀ r₁ (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) lr nx J w aE iE Js aH yh hz yi ey nq d ihE
  end-read rx₀ mx zi o-outer nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d _ with open-row mx (∈-++⁺ʳ rx₀ zi) | ∈-∃++ zi
  ... | _ , _ , _ , σr , refl , refl , refl | r₁′ , _ , refl = outer-gone rx₀ r₁′ mx s-value σr nx J w aE (rl-of {yE} {h} {e₁} yh hz) iE yi ey nq d
  end-read rx₀ mx zi (o-done {n′}) nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d _ with done-row mx (∈-++⁺ʳ rx₀ zi) | ∈-∃++ zi
  ... | _ , σc , refl | r₁′ , _ , refl =
    outer-gone rx₀ r₁′ {v = instEmit (mark completed) n′} mx s-done σc nx J w aE (rl-of {yE} {h} {e₁} yh hz) iE yi ey nq d
  end-read rx₀ mx zi o-close nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey nq d ihE =
    close-dropped rx₀ mx zi nx J w aE (rl-of {yE} {h} {e₁} yh hz) iE yi ey nq d ihE

  -- A TIMER OF A BINDER'S OWN WORLD OPENS ITS INSTANT IN THAT BINDER WITH
  -- A BEGIN, before any other shown row of the instant there: the first
  -- shown row of the instant opens it.  A silent row may come first.
  -- REFUTED: 5aaa509e before every row, silent ones too, by `coldˢ`'s subscription
  --   of its render's lane: that skip lies before the begin of the
  --   timer's instant it renders.
  timer-begun : ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
              → ∀ {y x} → Ann (EnvHeld.bound eh J) y (out x) → instant y ≡ cascade t e l
              → ¬ ¬ (Σ Pos λ yf → Σ (AIE X) λ af → Ann (EnvHeld.bound eh J) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) (nameOf yf))
                     × instant yf ≡ cascade t e l × (∀ {y′ e″} → Ann (EnvHeld.bound eh J) y′ e″ → Visible e″ → instant y′ ≡ cascade t e l → yf ≼ y′))
  timer-begun {X} J {t} {e} {l} w ex {y} ay iy κ =
    TF.first-begin unexempt ay iy λ (y₁ , a₁ , r₁ , op , i₁ , fst) → opens y₁ a₁ r₁ op i₁ fst
    where
      b = EnvHeld.bound eh J
      module TF = TimerFirst b
      I = cascade t e l

      -- The source's subscription and the outer bursts are exempt for the
      -- scan, whose exempt instants the timer's is not.
      unexempt : TF.Unexempt I
      unexempt {w} iw (here (_ , r)) = ex {w} iw (sub-exI (λ i → there (there (there (there (there i))))) (∈-exI (Bound.under b (here refl))
        (trans r (cong (_∙ []) (trans (instant-⊕ (Bound.at b ⊕ [ ix 1 ]) [ ix 1 ]) (instant-⊕ (Bound.at b) [ ix 1 ]))))))
      unexempt {w} iw (there o) = ex {w} iw (sub-exI (λ i → there (there (there (there (there (Bound.under b (there i))))))) (ex-exI o))

      least : ∀ {y₁} → TF.Earliest I y₁ → ∀ {y′ e″} → Ann b y′ e″ → Visible e″ → instant y′ ≡ I → y₁ ≼ y′
      least fst a v i lt = fst a v lt i

      opens : ∀ y₁ (a₁ : AIE X) → Ann b y₁ (out a₁) → TF.Opens y₁ (proj₂ a₁) → instant y₁ ≡ I → TF.Earliest I y₁ → ⊥
      opens y₁ (r , _) r₁ (TF.o-begin refl) i₁ fst = κ (y₁ , _ , r₁ , refl , i₁ , least fst)
      opens y₁ (r , _) r₁ TF.o-sub          i₁ _   = EnvHeld.plain eh J r₁ w-sub

  postulate
    -- A READER'S BEGIN OF A BINDER TIMER'S INSTANT LIES OVER A BINDER ROW
    -- HOLDING THE INSTANT, past where that binder's tracker reads: a
    -- program begins an instant of another world only by copying a row it
    -- reads, and the trackers subscribe to each binder before any reader.
    begin-read : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
               → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                      × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                      × Jt Js Tt ≺ hq × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)

  -- A READER'S BEGIN OF A BINDER TIMER'S INSTANT COPIES A BINDER ROW
  -- HOLDING THE INSTANT before or past it, whose tracker reports it first.
  begin-copied : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
               → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                      × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                      × M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq)) × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)
  begin-copied mx qi J w nn ex κ =
    begin-read mx qi J w nn ex λ (Y , Js , hq , aq , aqa , hh , hi , jq , hJ) →
      begin-shown Js aqa jq (proj₁ (run-row∈ mx qi)) hJ λ mt → κ (Y , Js , hq , aq , aqa , hh , hi , mt , hJ)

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
          → nameOf yf ≡ n → ¬ ExI cs′ yf → (∀ {y′ e′} → Ann (EnvHeld.bound eh J) y′ e′ → Visible e′ → instant y′ ≡ cascade t e l → yf ≼ y′)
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

  -- UNDER THE TIMER BINDER'S END, A READER'S OPENING ROW FINDS ITS
  -- INSTANT STILL CARRIED: the binder's tracker reported its first begin
  -- of the instant before the drop, and each later report up to its gap
  -- row holds it, so its last report there is its drop.
  end-wet : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
          → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ¬ ExI cs′ Z
          → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → Rl Z yE → instant yE ≡ cascade t e l
          → nameOf Z ≡ n → Earlier rx₀ rest n Z → ⊥
  end-wet rx₀ {rest} mx {n} d bk {Z} zi oz nx {X} J {t} {e} {l} w {yE} aE rE iE nq ihE =
    src-ann-end b sE λ (_ , aN , _) →
      timer-begun J w (λ {y} → ex {y}) aN iN λ (yf , af , fa , fb , fi , first) →
        let fn  = trans (cong (λ i → nm (i ∙ [])) (trans fi (sym iZ))) nq
            fb′ = trans fb (cong (λ x → just (instEmit (mark begin) x)) fn)
        in root-in rx₀ mx ne d bk J w fa fb′ fi fn (ex fi) first (wet aN fa fb′)
    where
      b = EnvHeld.bound eh J
      I = cascade t e l
      IJ = IAn J
      k₀ = proj₁ (ann-end b aE)

      sE : Src b k₀ end
      sE = proj₂ (proj₂ (ann-end b aE))

      yN : Pos
      yN = ((k₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

      iZ : instant Z ≡ I
      iZ = trans (cong instant (proj₂ rE)) (trans (instant-⊕ yE (proj₁ rE)) iE)

      iN : instant yN ≡ I
      iN = trans (instant-⊕ ((k₀ ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) [ ix 0 ])
             (trans (instant-⊕ (k₀ ⊕ [ sub (AnnConn.sb b) ]) [ ix 1 ])
               (trans (instant-⊕ k₀ [ sub (AnnConn.sb b) ])
                 (trans (sym (instant-⊕ k₀ (proj₁ (proj₁ (proj₂ (ann-end b aE))))))
                   (trans (cong instant (sym (proj₂ (proj₁ (proj₂ (ann-end b aE)))))) iE))))

      ex : ∀ {y} → instant y ≡ I → ¬ ExI cs′ y
      ex iy x = nx (exI-root (cong (_∙ []) (trans iy (sym iZ))) x)

      ne : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne = ends-not rx₀ mx zi

      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ mx

      dr : anyHolds n (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

      nN : nameOf yN ≡ n
      nN = trans (cong (λ i → nm (i ∙ [])) (trans iN (sym iZ))) nq

      -- The binder's last report before the drop holds the instant: it is
      -- its first, or a later one up to the gap row, or its drop.
      wet : ∀ {rN} → Ann b yN (out (rN , nothing))
          → ∀ {yf af} → Ann b yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n)
          → (yf ⊕ [ sub (Jt J Tt) ] , Tr (pos J) (routes-past af)) ∈ rx₀ → ⊥
      wet {rN} aN {yf} {af} fa fb fin with last-of (pos J) rx₀ fin
      ... | r′ , li@(xs , ys , y′ , eq , nj) = true≢false (trans (sym (last-holds op rx₀ ne (hd (≼-or-≻ y′ yF)) li)) dr)
        where
          yF = yf ⊕ [ sub (Jt J Tt) ]

          m₀ : Met M (xs ++ (y′ , Tr (pos J) r′) ∷ (ys ++ rest))
          m₀ = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

          y∈ : (y′ , Tr (pos J) r′) ∈ rx₀
          y∈ = subst ((y′ , Tr (pos J) r′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

          hfa : holds n (routes-past af) ≡ true
          hfa = begin-holds af fb

          -- The drops read the binder before its end: its first report.
          early : ∀ zs {k} → Proper (Ann b) k end → (Jt J Td ⊕ zs) ≺ k
          early with track-row (proj₁ (run-row∈ mx₀ fin))
          ... | inj₂ (z , _) = ⊥-elim (proj₂ (holds-at {n} {routes-past af} hfa) z)
          ... | inj₁ Rp@(record { j = j″ ; idx = idx }) with pos-inj j″ J idx
          ...   | same = ReportPast.past Rp

          -- So its drop lies under its end.
          past-end : ∀ {y″} → Dropped y″ (pos J) → yE ≺ y″
          past-end (_ , j′ , pj , _ , loc) with pos-inj j′ J pj
          ... | same with loc early
          ...   | w′ , yE′ , pE , refl =
            ≼-≺-≺ {yE} {yE′} {yE′ ⊕ (sub w′ ∷ ix 1 ∷ ix 0 ∷ [])} (proj₂ (ann-proper b aE tt) (proj₁ pE)) (≺-ext yE′ (ix 1 ∷ ix 0 ∷ []))

          later : ∀ {y″ r″} → (y″ , Tr (pos J) r″) ∈ rx₀ → yF ≺ y″ → holds n r″ ≡ true
          later {y″} {r″} y∈′ fy with track-row (proj₁ (run-row∈ mx₀ y∈′))
          ... | inj₂ (_ , dp) = ⊥-elim (end-dropped rx₀ mx zi oz nx J w aE rE iE y∈′ (past-end dp) nq d ihE)
          ... | inj₁ record { j = j″ ; idx = idx ; ya = ya ; a = a ; ann = ann ; held = held ; sits = refl ; spot = refl } with pos-inj j″ J idx
          ...   | same = subst (λ r → holds n r ≡ true) (sym held)
                           (count-between J fa hfa ann fa′ ay aN v-end ([] , sym (⊕-identityʳ yN)) nN (ex iN))
            where
              fa′ : yf ≺ ya
              fa′ with ≼-or-≻ ya yf
              ... | inj₂ lt = lt
              ... | inj₁ le with ≼-split {ya} {yf} le
              ...   | inj₂ e  = ⊥-elim (≺-irrefl {yF} (subst (λ v → yF ≺ (v ⊕ [ sub (Jt J Tt) ])) e fy))
              ...   | inj₁ lt = ⊥-elim (unflat IJ ann fa lt
                                  (between [ sub (Jt J Tt) ] lt (≺-trans {yf} {yF} {ya ⊕ [ sub (Jt J Tt) ]} (≺-ext yf []) fy)))

              ay : ya ≼ yN
              ay = [ (λ le → le) , (λ lt → ⊥-elim (ann-last b aN ann lt)) ]′ (≼-or-≻ ya yN)

          hd : y′ ≼ yF ⊎ yF ≺ y′ → holds n r′ ≡ true
          hd (inj₂ fy) = later y∈ fy
          hd (inj₁ yf′) with ≼-split {y′} {yF} yf′ | ∈-++⁻ xs (subst ((yF , Tr (pos J) (routes-past af)) ∈_) eq fin)
          ... | inj₂ refl | _ with InvAt.func I-M (proj₁ (run-row∈ mx₀ y∈)) (proj₁ (run-row∈ mx₀ fin))
          ...   | refl = hfa
          hd (inj₁ yf′) | inj₁ lt | inj₁ xi = ⊥-elim (≺-irrefl {yF} (≺-trans {yF} {y′} {yF} (run-before xs m₀ xi) lt))
          hd (inj₁ yf′) | inj₁ lt | inj₂ (here e′) = ⊥-elim (≺-irrefl {yF} (subst (_≺ yF) (sym (cong proj₁ e′)) lt))
          hd (inj₁ yf′) | inj₁ lt | inj₂ (there iy) = ⊥-elim (nj iy)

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
                → ¬ ExI cs′ Z → nameOf Z ≡ n → Earlier rx₀ rest n Z → ¬ ¬ Root rx₀ n Z

  root-reported rx₀ mx d bk {Z = Z} zi oz {h} hh hz iz nx nq ihE κ =
    let (_ , J₀ , r₀) = in-binders Γ BR hh in go (climb J₀ r₀ (λ x → nx (exI-root (cong (_∙ []) (sym iz)) x)))
    where
      go : Timed h → ⊥
      go (timed J (_ , pT) u iT {t′} {e″} {l′} w rc) =
        [ shown , (λ (_ , aE , rE , iE) → end-wet rx₀ mx d bk zi oz nx J w aE rE iE nq ihE) ]′
          (opener-shown rx₀ mx zi oz nx J w pT (⊑-trans u (⊑-trans (⊑-snoc⁺ h) hz)) (trans iT rc))
          where
            shown : (Σ Pos λ yr → Σ _ λ ar → Ann (EnvHeld.bound eh J) yr (out ar) × Vis ar × Rl Z yr × instant yr ≡ cascade t′ e″ l′) → ⊥
            shown (yr , ar , ra , rv , ru , ri) =
              timer-begun J w (λ {y} iy x → nx (exI-root (cong (_∙ []) (trans iy (trans (sym rc) (sym iz)))) x)) ra ri λ (yf , af , fa , fb , fi , first) →
              let fZ = trans fi (trans (sym rc) (sym iz))
                  fb′ = trans fb (cong (λ x → just (instEmit (mark begin) x)) (trans (cong (λ i → nm (i ∙ [])) fZ) nq))
              in root-in rx₀ mx (ends-not rx₀ mx zi) d bk J w fa fb′ fi (trans (cong (λ i → nm (i ∙ [])) fZ) nq) (λ x → nx (exI-root (cong (_∙ []) fZ) x)) first λ fin →
                   κ (record { jR = J ; yf = yf ; af = af ; f-ann = fa ; f-begin = fb′ ; f-in = fin
                             ; yr = yr ; ar = ar ; r-ann = ra ; r-vis = rv ; r-under = ru ; f≼r = first ra tt ri })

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
  ... | inj₂ (_ , X′ , j′ , ix′ , u , _) with pos-inj j′ (Root.jR R) ix′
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

  -- A ROOT PAST THE DROP LEAVES ITS TRACKER HOLDING THE INSTANT THERE,
  -- which the drop rules out.
  root-dry : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {Z e₀} → (Z , e₀) ∈ rest
           → ¬ ExI cs′ Z → nameOf Z ≡ n → Root rx₀ n Z → ⊥
  root-dry rx₀ {rest} mx d {Z} {e₀} zi nx nq R with ∈-∃++ zi
  ... | r₁ , r₂ , refl =
    let (r , hn , li) = root-last rx₀ mx R (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) nq nx
    in true≢false (trans (sym (last-holds op rx₀ (ends-not rx₀ mx zi) hn li)) dr)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (Z , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      dr : anyHolds _ (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

  -- A BINDER'S ROW A READER JOINS PAST THE DROP LEAVES A TRACKER HOLDING
  -- THE INSTANT THERE, which the drop rules out.
  origin-ih : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ Z → instantOf Z ≡ instantOf h
            → ¬ ExI cs′ Z → nameOf Z ≡ n → Earlier rx₀ rest n Z → ⊥
  origin-ih rx₀ mx d bk zi oz hh hz iz nx nq ihE =
    root-reported rx₀ mx d bk zi oz hh hz iz nx nq ihE (root-dry rx₀ mx d zi nx nq)

  -- A prefix of a list is shorter than the list.
  len< : ∀ {T : Set} (xs : List T) {x : T} {ys} → length xs ℕ.< length (xs ++ x ∷ ys)
  len< []       = ℕ.s≤s ℕ.z≤n
  len< (_ ∷ xs) = ℕ.s≤s (len< xs)

  -- A row of the run past the drop before an opener lies before it in the run.
  before-in : ∀ rx₀ r₁ {Z e₀ r₂} → Met M (rx₀ ++ r₁ ++ (Z , e₀) ∷ r₂) → ∀ {u} → u ∈ r₁ ++ (Z , e₀) ∷ r₂ → proj₁ u ≺ Z → u ∈ r₁
  before-in rx₀ r₁ {Z} {e₀} {r₂} mx {u} ui uZ with ∈-++⁻ r₁ ui
  ... | inj₁ i = i
  ... | inj₂ (here refl) = ⊥-elim (≺-irrefl {Z} uZ)
  ... | inj₂ (there i) with ∈-∃++ i
  ...   | a , b , refl = ⊥-elim (≺-irrefl {Z} (≺-trans {Z} {proj₁ u} {Z} (met-before (rx₀ ++ r₁ ++ (Z , e₀) ∷ a) mt′ (∈-++⁺ʳ rx₀ (∈-++⁺ʳ r₁ (here refl)))) uZ))
    where
      mt′ : Met M ((rx₀ ++ r₁ ++ (Z , e₀) ∷ a) ++ u ∷ b)
      mt′ = subst (Met M) (sym (trans (++-assoc rx₀ (r₁ ++ (Z , e₀) ∷ a) (u ∷ b)) (cong (rx₀ ++_) (++-assoc r₁ ((Z , e₀) ∷ a) (u ∷ b))))) mx

  -- EVERY OPENER'S EARLIER OPENERS ARE RULED OUT, by well-founded
  -- recursion on the opener's place in the run.
  earlier : ∀ rx₀ r₁ {Z e₀ r₂} → Met M (rx₀ ++ r₁ ++ (Z , e₀) ∷ r₂) → ∀ {n} → Dry (St rx₀) n → Acc ℕ._<_ (length r₁)
          → Earlier rx₀ (r₁ ++ (Z , e₀) ∷ r₂) n Z
  earlier rx₀ r₁ {Z} {e₀} {r₂} mx {n} d (acc rs) {Z′} {e′} zi′ lt oz′ nx′ J w aE rE iE yi ey nq′ =
    let (a , b , eq) = ∈-∃++ (before-in rx₀ r₁ mx zi′ lt)
        eqr : r₁ ++ (Z , e₀) ∷ r₂ ≡ a ++ (Z′ , e′) ∷ (b ++ (Z , e₀) ∷ r₂)
        eqr = trans (cong (_++ (Z , e₀) ∷ r₂) eq) (++-assoc a ((Z′ , e′) ∷ b) ((Z , e₀) ∷ r₂))
    in end-dropped rx₀ mx zi′ oz′ nx′ J w aE rE iE yi ey nq′ d
         (subst (λ r → Earlier rx₀ r n Z′) (sym eqr)
           (earlier rx₀ a (subst (λ r → Met M (rx₀ ++ r)) eqr mx) d (rs (subst (λ r → length a ℕ.< length r) (sym eq) (len< a)))))

  -- A BINDER'S ROW A READER JOINS PAST THE DROP LEAVES A TRACKER HOLDING
  -- THE INSTANT THERE, which the drop rules out.
  origin-held : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ Z → instantOf Z ≡ instantOf h
              → ¬ ExI cs′ Z → nameOf Z ≡ n → ⊥
  origin-held rx₀ {rest} mx {n} d bk {Z} zi oz hh hz iz nx nq =
    let (r₁ , r₂ , eq) = ∈-∃++ zi
    in origin-ih rx₀ mx d bk zi oz hh hz iz nx nq
         (subst (λ r → Earlier rx₀ r n Z) (sym eq) (earlier rx₀ r₁ (subst (λ r → Met M (rx₀ ++ r)) eq mx) d (<-wellFounded (length r₁))))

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

  -- NO QUEUED LANE'S VALUE IN ITS BURST'S INSTANT, OF A DROPPED INSTANT
  -- THE SCAN BEGAN, PAST THE DROP, outside the exempt instants: a
  -- binder's row the chain's base lane ended under is `origin-held`'s.
  queued-dead : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
              → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → Sync (sub-at xo l) y → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  queued-dead rx₀ r₁ mt lr d bk xo l nq sy nx nqn =
    queued-core rx₀ r₁ mt lr d bk xo l nq sy nx nqn λ hh hz iz _ _ _ →
      origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh hz iz nx nqn

  hot-end rx₀ mx zi oz hh hz nx J w aE yh iE yi ey nq d ihE =
    hot-by rx₀ mx zi oz hh hz nx J w aE yh iE yi ey nq d λ Js aH → end-read rx₀ mx zi oz nx J w aE iE Js aH yh hz yi ey nq d ihE

  hot-by rx₀ mx {Z} zi oz {h} {e₁} hh hz nx J {t} {e} {l} w {yE} aE yh iE yi ey {n} nq d κ = by-kind (in-binders Γ BR hh)
    where
      hZ : h ⊑ Z
      hZ = ⊑-trans {h} {h ⊕ [ sub e₁ ]} {Z} (⊑-snoc⁺ h) hz

      iH : instant h ≡ cascade t e l
      iH = trans (cong instant (proj₂ yh)) (trans (instant-⊕ yE (proj₁ yh)) iE)

      shown : ∀ {Y} (Js : Y ∈ Γ) {ar} → Ann (EnvHeld.bound eh Js) h (out ar) → Vis ar → ⊥
      shown Js ra rv = react-begun rx₀ mx zi nx J w aE iE Js ra rv yh hZ yi ey nq λ (yf , af , fa , fb , fh , fin) →
        root-dry rx₀ mx d zi nx nq
          (record { jR = Js ; yf = yf ; af = af ; f-ann = fa ; f-begin = fb ; f-in = fin
                  ; yr = h ; ar = _ ; r-ann = ra ; r-vis = rv ; r-under = hZ ; f≼r = fh })

      by-kind : Σ Set (λ Y → Σ (Y ∈ Γ) λ Js → BR Js h) → ⊥
      by-kind (_ , Js , out (_ , nothing) , pa)                        = shown Js (proj₁ pa) v-end
      by-kind (_ , Js , out (_ , just (instEmit (value _) _)) , pa)    = shown Js (proj₁ pa) v-value
      by-kind (_ , Js , out (_ , just (instEmit (mark _) _)) , pa)     = opener-quiet rx₀ mx zi oz nx J w Js pa q-mark hZ iH
      by-kind (_ , Js , skip , pa)                                     = opener-quiet rx₀ mx zi oz nx J w Js pa q-skip hZ iH
      by-kind (_ , Js , pin _ , pa)                                    = opener-quiet rx₀ mx zi oz nx J w Js pa q-pin hZ iH
      by-kind (_ , Js , end , pa)                                      = κ Js (proj₁ pa)
