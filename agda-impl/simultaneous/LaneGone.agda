{-# OPTIONS --guardedness #-}

module simultaneous.LaneGone where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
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
open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; _⊕_; _∙_; cascade; frame; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; out; end; enter; hot; _≺_; _≼_)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W; _⊑_; ⊑-inside; InvAt; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.SObs using (lone; module Elaborate; outerB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneStart)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; ExI; pastI; exI-ext; ex-exI; nameOf; nm-inst)
open import simultaneous.AnnHolds using (Vis; between; unflat)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Shuts)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; IH; Fresh; Bound; Ann; Outside; module Binds)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev; init; past; outRows)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after; run-has) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (last-holds)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.LaneFirst using (same; pos-inj; begin-holds; module LaneFirst)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.FlatHeld using (past-app)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import Data.Bool.Properties using (¬-not)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≺-ext; ≺→≼)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)

open import simultaneous.LaneHelp using (timer-later)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.ColdRuns using (run-has-ex)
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
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (HO; LH; LRow; l-end; Opener; begun; begin-proj; or-end; outer-begun-inst; Root; opener-quiet; q-mark; q-skip; q-pin; begin-src; bh-lh; dead-at; done-row; ends-not; ho-h; kept-at; lane-begun; lane-ok; lane-reads; lane-row-shut; lanes-lead; last-of; o-close; o-done; o-lane; o-outer; ok-o; opener-shown; outer-begun-end; outer-kept; root-⊑; shift⁻)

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
