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
open import Function.Base using (case_of_; _|>′_)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Relation.Binary using (tri<; tri≈; tri>)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; _⊕_; _∙_; cascade; frame; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; out; skip; pin; end; enter; hot; Proper; _≺_; _≼_)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (⊕-injˡ; Hots; GoodEnv; Ok; Lawful; W; _⊑_; ⊑-inside; InvAt; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.SObs using (lone; module Elaborate; outerB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneStart; value)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (cnt; exI-root; atI; Held; Early; Placed; ExI; pastI; exI-ext; ex-exI; nameOf; nm-inst)
open import simultaneous.AnnHolds using (between; unflat; flat-past; module Holds)
open import simultaneous.HeldBase using (Vis; v-value; v-end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Shuts)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; IH; Fresh; Bound; Ann; Outside; module Binds; Begins)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev; init; past; outRows)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after; run-has) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (last-holds; holds-at)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.LaneFirst using (same; pos-inj; begin-holds; in-binders; module LaneFirst)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl; nameOf-rl; ann-end; module AnnConn)
open import simultaneous.HeldBack using (src-ann-end; ann-last; ann-proper; src-ann)
open import simultaneous.HeldRead using (ann-row; AnnEv; ann-just; ann-none; Rl-trans)
open import simultaneous.HeldBase using (Src)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Carried; c-value; c-end; name-inst; root-inj) renaming (nm to nmʳ)
open import simultaneous.LaneHelp using (run-in-order)
open import denotation.EmissionSet using (Den; Ev)
open import denotation.Laws.Worlds using (⊑-≼)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺)
open import denotation.Laws.Worlds using (world-after)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-trans; ≼-or-≻; ≼-split; ≺-ext; ≺→≼; ≼-≺-≺)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)

open import simultaneous.LaneHelp using (timer-later)
open import simultaneous.HeldReader using (sub-exI; bex-cs)
open import simultaneous.Horizon using (past-sub)
open import denotation.Laws.Worlds using (W⁼; ok-step; ⊑-refl; ⊑-cmp; ⊕-assoc; ⊕-identityʳ; world-after⁼; Real; real-last; real-init)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.HeldBase using (binder; binders; Outer; outer-in; end-at; ShownBy; LateRow)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.ColdRuns using (run-has-ex)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.FlatBegun using (module CombBegun; at-sent)
open import simultaneous.FlatLanes using (end-last)
open import simultaneous.OpenerHot using (module OpenerHot)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)


-- AN ANNOTATED BEGIN IS OF ITS ROW'S NAME: its source row's
-- (`Held.named`), above it.
ann-named : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {yb r n} → Ann b yb (out (r , just (instEmit (mark begin) n))) → n ≡ nameOf yb
ann-named b ab with ann-row b ab
... | pre , _ , _ , mt , _ , lr , ann-just = trans (Held.named (SrcLaws.HS b) (proj₁ (run-row∈ mt (∈-++⁺ʳ pre (here refl))))) (sym (nameOf-rl lr))

-- A visible annotated row answers a carried source row.
vis-carried : ∀ {X} {r : Routes} {me : Maybe (IE X)} {e : Ev (IE X)} → Vis (r , me) → AnnEv me e → Carried e
vis-carried v-value ann-just = c-value
vis-carried v-end   ann-none = c-end

-- A BINDER'S VISIBLE ROW, OUTSIDE ITS EXEMPT INSTANTS, FOLLOWS AN
-- ANNOTATED BEGIN OF ITS NAME, before the source row it shows: that row
-- is carried, so the count before it holds its name (`Held.covered`),
-- begun by a row of the run (`cnt-begin`), which the annotation shows
-- (`src-ann`).
vis-begun : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {y r me} → Ann b y (out (r , me)) → Vis (r , me) → ¬ ExI cs y
          → ¬ ¬ Σ Pos λ yb → Σ Routes λ rb → Ann b yb (out (rb , just (instEmit (mark begin) (nameOf y))))
                 × instant yb ≡ instant y × Σ Pos λ w → Σ (Ev (IE X)) λ e → Src b w e × Rl y w × yb ≺ w
vis-begun b {y} {r} {me} ay vy nx κ with ann-row b ay
... | pre , w , e , mt , cr , lr , ae
    with Held.covered (SrcLaws.HS b) mt pre [] refl (vis-carried vy ae)
           (λ ex → nx (Holds.to-cs b (exI-root (sym (trans (cong rootOf (proj₂ lr)) (rootOf-ext w (proj₁ lr)))) (ex-exI ex))))
...   | k , ck with cnt-begin r₀ pre (cong proj₂ ck)
...     | inj₂ (_ , _ , ())
...     | inj₁ (q , qi₀) =
  src-ann b sq λ (rb , aq) →
    κ ( q ⊕ [ sub (AnnConn.sb b) ] , rb , subst (λ n → Ann b (q ⊕ [ sub (AnnConn.sb b) ]) (out (rb , just (instEmit (mark begin) n)))) nq aq
      , trans (instant-⊕ q [ sub (AnnConn.sb b) ]) (trans (name-inst {q} {w} (sym (Held.named (SrcLaws.HS b) sq))) (sym (inst-rl lr)))
      , w , e , sw , lr
      , past-sub {q} {q ⊕ [ sub (AnnConn.sb b) ]} {w} ([ sub (AnnConn.sb b) ] , refl) (≺→≼ {q} {w} qw) (unflat (SrcLaws.IS b) sq sw qw) )
  where
    qi : (q , out (instEmit (mark begin) (nameOf w))) ∈ pre
    qi = subst (λ n → (q , out (instEmit (mark begin) n)) ∈ pre) (cong proj₁ ck) qi₀

    sq : Src b q (out (instEmit (mark begin) (nameOf w)))
    sq = proj₁ (run-row∈ mt (∈-++⁺ˡ qi))

    sw : Src b w e
    sw = proj₁ (run-row∈ mt (∈-++⁺ʳ pre (here refl)))

    nq : nameOf w ≡ nameOf y
    nq = sym (nameOf-rl lr)

    qw : q ≺ w
    qw = let (u , v , eq) = ∈-∃++ qi in
      run-in-order u (subst (Met (Src b)) (trans (cong (_++ [ (w , e) ]) eq) (++-assoc u _ [ (w , e) ])) mt) (∈-++⁺ʳ v (here refl))

    inst-rl : ∀ {y′ w′} → Rl y′ w′ → instant y′ ≡ instant w′
    inst-rl {w′ = w′} (zs , refl) = instant-⊕ w′ zs

-- A binder later in scope is bound outside.
lt-outer : ∀ {Γ′ : List Set} {X Y} (i : X ∈ Γ′) (j : Y ∈ Γ′) → pos i ℕ.< pos j → Outer i j
lt-outer (here _)  (here _)  ()
lt-outer (here _)  (there _) _ = tt
lt-outer (there _) (here _)  ()
lt-outer (there i) (there j) (ℕ.s≤s lt) = lt-outer i j lt

module LaneGone (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneHold m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj; cv-in; none-past-at; hand-on; held-of; hand-before)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (OuterRan; outer-ran; od-one; ⊑-name; ⊑-inst)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; Dropped; module ReportPast)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-first; begin-shown; Timed; timed; climb; timed-one; timer-alone)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH; Hand; module Hand; queued-hand; module Base)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-past; lane-own-shuts; lane-own-done; LaneOwn)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (opener-shown; P⊑Jt)
  open OpenerHot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module Climb)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (HO; LH; LRow; l-end; Opener; begun; begin-proj; or-end; outer-begun-inst; Root; q-mark; q-skip; q-pin; begin-src; bh-lh; dead-at; done-row; ends-not; ho-h; kept-at; lane-begun; lane-ok; lane-reads; lane-row-shut; lanes-lead; last-of; l-shuts; o-close; o-done; o-lane; o-outer; ok-o; outer-begun-end; outer-kept; root-⊑; shift⁻; kept-past)

  -- A ROW OF THE RUN PAST THE PREFIX FOLLOWS EVERY ROW OF IT.
  after-pre : ∀ rx₀ r₁ {R} → Met M ((rx₀ ++ r₁) ++ R) → ∀ {u} → u ∈ r₁ → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yD ≺ proj₁ u
  after-pre rx₀ r₁ {R} mt {u} ui yi = ∈-∃++ ui |>′ λ (a , b , eq) → met-before (rx₀ ++ a)
          (subst (Met M) (trans (cong (λ r → (rx₀ ++ r) ++ R) eq)
                           (trans (++-assoc rx₀ (a ++ u ∷ b) R) (trans (cong (rx₀ ++_) (++-assoc a (u ∷ b) R)) (sym (++-assoc rx₀ a (u ∷ b ++ R)))))) mt)
          (∈-++⁺ˡ yi)

  -- A row of the run before a row of the prefix lies in the prefix.
  pre-of : ∀ rx₀ r₁ {W} → Met M ((rx₀ ++ r₁) ++ W) → ∀ {yD eD} → (yD , eD) ∈ rx₀ → ∀ {u} → u ∈ rx₀ ++ r₁ → proj₁ u ≺ yD → u ∈ rx₀
  pre-of rx₀ r₁ mt {yD} yi {u} ui uy =
    [ (λ i → i) , (λ i → ⊥-elim (≺-irrefl {yD} (≺-trans {yD} {proj₁ u} {yD} (after-pre rx₀ r₁ mt i yi) uy))) ]′ (∈-++⁻ rx₀ ui)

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

  -- A LANE'S ROW BEFORE ONE THE SCAN MET, THE SCAN MET BEFORE IT: the
  -- lane's rows the prefix met run the lane, which meets every row
  -- before its last.
  lane-met : ∀ rx₁ {y x rx₂} → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ rx₂)
           → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ∀ {wb v} → RV.Lane op Q a′ wb (out v) → wb ≺ y
           → ¬ ¬ Σ Row λ u → u ∈ rx₁ × proj₁ u ≡ wb ⊕ [ sub LS.J ] × LaneEmit Q u v
  lane-met rx₁ {y} mt {Q} {a′} xo l {wb} lb wy κ = oc-total Q rx₁ λ (c , oc) →
    let run = own-snoc rx₁ mt xo oc (a′ , y , xo , refl , l)
        (e′ , i) = run-has-ex run lb tt tt (≺→≼ {wb} {y} wy) (∈-++⁺ʳ (lane-rows oc) (here refl))
    in [ (λ i′ → let (u , ui , v , le , uq , eq) = rows-out oc i′
                     vq = out-inj (trans (lane-func xo lb (proj₁ (run-row∈ run i))) eq)
                 in κ (u , ui , cong proj₁ uq , subst (LaneEmit Q u) (sym vq) le))
       , (λ { (here eq) → ≺-irrefl {y} (subst (_≺ y) (cong proj₁ eq) wy) }) ]′ (∈-++⁻ (lane-rows oc) i)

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
    lane-begun xo l lr ns nx J w aE rE iE λ (wb , lb , wy , wE) →
    lane-met rx₁ mt xo l lb wy λ (u , ui , uq , le) → κ (u , ui , subst (_≺ yE) (sym uq) wE , le)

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

  -- A BINDER'S VISIBLE ROW OR END, OUTSIDE THE EXEMPT INSTANTS, FOLLOWS A
  -- BEGIN OF ITS NAME IN ITS INSTANT: a visible row as `vis-begun` says;
  -- an end as the `nothing` row its source's end leaves just before it.
  ann-begun : ∀ {Y} (Js : Y ∈ Γ) {h e₁} → Ann (EnvHeld.bound eh Js) h e₁ → (Σ (AIE Y) λ ar → e₁ ≡ out ar × Vis ar) ⊎ e₁ ≡ end → ¬ ExI cs h
            → ¬ ¬ Σ Pos λ yb → Σ Routes λ rb → Ann (EnvHeld.bound eh Js) yb (out (rb , just (instEmit (mark begin) (nameOf h))))
                   × yb ≼ h × instant yb ≡ instant h
  ann-begun Js {h} aH (inj₁ ((r , me) , refl , v)) nx κ =
    vis-begun (EnvHeld.bound eh Js) aH v nx λ (yb , rb , ab , iyb , w , e , sw , rlw , ybw) →
      κ (yb , rb , ab , ≺→≼ {yb} {h} (≺-≼-≺ {yb} {w} {h} ybw (⊑-≼ rlw)) , iyb)
  ann-begun Js {h} aH (inj₂ refl) nx κ =
    let b = EnvHeld.bound eh Js ; (k , kh , sE) = ann-end b aH in
    src-ann-end b sE λ (rN , aN , _) →
    let yN = ((k ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
        rNh : rootOf yN ≡ rootOf h
        rNh = trans (trans (rootOf-ext ((k ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) [ ix 0 ])
                (trans (rootOf-ext (k ⊕ [ sub (AnnConn.sb b) ]) [ ix 1 ]) (rootOf-ext k [ sub (AnnConn.sb b) ])))
                (sym (trans (cong rootOf (proj₂ kh)) (rootOf-ext k (proj₁ kh))))
        rNk : Rl yN k
        rNk = Rl-trans {yN} {(k ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]} {k} ([ ix 0 ] , refl)
                (Rl-trans {(k ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]} {k ⊕ [ sub (AnnConn.sb b) ]} {k} ([ ix 1 ] , refl) ([ sub (AnnConn.sb b) ] , refl))
    in
    vis-begun b aN v-end (λ e → nx (exI-root rNh e)) λ (yb , rb , ab , iyb , w , e , sw , rlw , ybw) →
      κ ( yb , rb , subst (λ n → Ann b yb (out (rb , just (instEmit (mark begin) n)))) (cong nmʳ rNh) ab
        , ≺→≼ {yb} {h} (≺-≼-≺ {yb} {k} {h} (subst (yb ≺_) (Holds.src-one b sw sE rlw rNk) ybw) (⊑-≼ kh))
        , trans iyb (cong instant rNh) )

  -- A POSITION OF A ROW'S INSTANT, outside the exempt instants, LIES PAST
  -- EVERY TRACKER: the row lies past the scan's subscription, in the
  -- world the scan's rows keep (`world-after`), and not in its instant,
  -- which is exempt; every tracker is of that instant (`P⊑Jt`).
  jt-late : ∀ {Y} (Js : Y ∈ Γ) {yf Z e₀} → M Z e₀ → instant yf ≡ instant Z → ¬ ExI cs′ Z → Jt Js Tt ≺ yf
  jt-late Js {yf} {Z} mZ iyf nx =
    let (zs , eq) = P⊑Jt Js
        iJ : instant (Jt Js Tt) ≡ instant P
        iJ = trans (cong instant eq) (instant-⊕ P zs)
    in instant-≺ (Jt Js Tt) yf
         (subst (_≺ⁱ instant yf) (sym iJ) (subst (instant P ≺ⁱ_) (sym iyf)
           (≺-instant P Z (world-after (InvAt.world I-M mZ) (InvAt.real I-M mZ)) (λ e → nx (atI (cong (_∙ []) (sym e)))))))

  -- NO ROW OF A BINDER BOUND INSIDE ANOTHER LIES OVER THE OTHER'S END:
  -- the row lies in its binder's world, the end is a hot row of that
  -- binder's environment, and no hot row lies over a world row.
  off-end-inner : ∀ {Y X} (Js : Y ∈ Γ) (J : X ∈ Γ) → pos Js ℕ.< pos J → ∀ {yf af} → Ann (EnvHeld.bound eh Js) yf (out af)
                → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → ¬ yf ⊑ yE
  off-end-inner Js J lt fa aE yy =
    proj₂ (ok-step (Bound.at (EnvHeld.bound eh Js)) (Bound.ok (EnvHeld.bound eh Js)))
      (EnvHeld.outside eh Js (outer-in Γ BR Js J (lt-outer Js J lt) (end , ann-proper (EnvHeld.bound eh J) aE tt)))
      (w-map (EnvHeld.outside eh Js) (EnvHeld.worlds eh Js fa)) (⊑-inside yy)

  -- NO BINDER'S ROW BEFORE A BINDER TIMER'S END LIES OVER IT: the timer's
  -- binder's own rows are flat (`unflat`), one bound outside it has no row
  -- of the instant (`timer-alone`), one bound inside it as
  -- `off-end-inner` says.
  off-end : ∀ {Y} (Js : Y ∈ Γ) {yf af} → Ann (EnvHeld.bound eh Js) yf (out af)
          → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
          → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l → yf ≺ yE → ¬ yf ⊑ yE
  off-end Js {yf} {af} fa J w {yE} aE iE fE (zs , eq) with ℕP.<-cmp (pos Js) (pos J)
  ... | tri< lt _ _ = off-end-inner Js J lt fa aE (zs , eq)
  ... | tri> _ _ gt = timer-alone J Js gt w (out af , ann-proper (EnvHeld.bound eh Js) fa tt)
                        (trans (sym (trans (cong instant eq) (instant-⊕ yf zs))) iE)
  ... | tri≈ _ q _ with pos-inj Js J q
  ...   | same = unflat (IAn J) fa aE fE (zs , eq)

  -- A row of the run before a row of a prefix lies in the prefix.
  in-before : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {yD eD} → (yD , eD) ∈ rx₀ → ∀ {u} → u ∈ rx₀ ++ rest → proj₁ u ≺ yD → u ∈ rx₀
  in-before rx₀ {rest} mx yi i uy with ∈-∃++ yi
  ... | a , b , refl = ∈-++⁺ˡ (in-prefix a (subst (Met M) (++-assoc a _ rest) mx) (subst (_ ∈_) (++-assoc a _ rest) i) uy)

  -- Rows of one binder, one under the other, are one row.
  same-row : ∀ {X} (j : X ∈ Γ) {u v e e′} → Ann (EnvHeld.bound eh j) u e → Ann (EnvHeld.bound eh j) v e′ → u ⊑ v → e ≡ e′
  same-row j {u} au av ([] , refl) = InvAt.func (IAn j) au (subst (λ w → Ann (EnvHeld.bound eh j) w _) (⊕-identityʳ u) av)
  same-row j au av (_ ∷ _ , refl) = ⊥-elim (InvAt.flat (IAn j) au av)

  -- Two annotated rows, one past the other, lie apart.
  row-apart : ∀ {X} (j : X ∈ Γ) {u v e e′} → Ann (EnvHeld.bound eh j) u e → Ann (EnvHeld.bound eh j) v e′ → u ≺ v → u ⊑ v → ⊥
  row-apart j {u} au av uv ([] , refl) = ≺-irrefl {u} (subst (u ≺_) (⊕-identityʳ u) uv)
  row-apart j au av uv (_ ∷ _ , refl) = InvAt.flat (IAn j) au av

  -- A report past a binder row's report is of a row past it.
  report-past : ∀ {X} (j : X ∈ Γ) {yf af ya a} → Ann (EnvHeld.bound eh j) yf (out af) → Ann (EnvHeld.bound eh j) ya (out a)
              → (yf ⊕ [ sub (Jt j Tt) ]) ≺ (ya ⊕ [ sub (Jt j Tt) ]) → yf ≺ ya
  report-past j {yf} {af} {ya} fa ann fy with ≼-or-≻ ya yf
  ... | inj₂ lt = lt
  ... | inj₁ le with ≼-split {ya} {yf} le
  ...   | inj₂ e  = ⊥-elim (≺-irrefl {yf ⊕ [ sub (Jt j Tt) ]} (subst (λ v → (yf ⊕ [ sub (Jt j Tt) ]) ≺ (v ⊕ [ sub (Jt j Tt) ])) e fy))
  ...   | inj₁ lt = ⊥-elim (unflat (IAn j) ann fa lt
                      (between [ sub (Jt j Tt) ] lt (≺-trans {yf} {yf ⊕ [ sub (Jt j Tt) ]} {ya ⊕ [ sub (Jt j Tt) ]} (≺-ext yf []) fy)))

  -- A binder's drop, reported past its first report, lies past its end.
  drop-past : ∀ {X} (j : X ∈ Γ) {yd} → Dropped yd (pos j) → (∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
            → Σ Pos λ yE → Ann (EnvHeld.bound eh j) yE end × yE ≺ yd
  drop-past j {yd} (_ , j′ , pj , _ , dE , _) early with pos-inj j′ j pj
  ... | same with dE early
  ...   | _ , yE , pE , eq = yE , proj₁ pE , subst (yE ≺_) (sym eq) (≺-ext yE (ix 1 ∷ ix 0 ∷ []))

  -- A DRY PREFIX HOLDING A BINDER'S BEGIN REPORT has some report there
  -- past it not holding the instant: the last report there is the begin's
  -- or a later one, and the prefix holds what it holds (`last-holds`).
  dry-reported : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ∀ {n} → Dry (St rx₀) n
               → ∀ {X} (j : X ∈ Γ) {yf} {af : AIE X} → proj₂ af ≡ just (instEmit (mark begin) n)
               → (yf ⊕ [ sub (Jt j Tt) ] , Tr (pos j) (routes-past af)) ∈ rx₀
               → (∀ {y″ r″} → (y″ , Tr (pos j) r″) ∈ rx₀ → (yf ⊕ [ sub (Jt j Tt) ]) ≺ y″ → holds n r″ ≡ true) → ⊥
  dry-reported rx₀ {rest} mx zi {n} d j {yf} {af} fb fin later with last-of (pos j) rx₀ fin
  ... | r′ , li@(xs , ys , y′ , eq , nj) = true≢false (trans (sym (last-holds op rx₀ (ends-not rx₀ mx zi) (hd (≼-or-≻ y′ yF)) li)) dr)
    where
      yF : Pos
      yF = yf ⊕ [ sub (Jt j Tt) ]

      i : ℕ
      i = pos j

      dr : anyHolds n (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ mx

      m₀ : Met M (xs ++ (y′ , Tr i r′) ∷ (ys ++ rest))
      m₀ = subst (Met M) (trans (cong (_++ rest) eq) (++-assoc xs _ rest)) mx

      y∈ : (y′ , Tr i r′) ∈ rx₀
      y∈ = subst ((y′ , Tr i r′) ∈_) (sym eq) (∈-++⁺ʳ xs (here refl))

      hd : y′ ≼ yF ⊎ yF ≺ y′ → holds n r′ ≡ true
      hd (inj₂ fy) = later y∈ fy
      hd (inj₁ yf′) with ≼-split {y′} {yF} yf′ | ∈-++⁻ xs (subst ((yF , Tr i (routes-past af)) ∈_) eq fin)
      ... | inj₂ refl | _ with InvAt.func I-M (proj₁ (run-row∈ mx₀ y∈)) (proj₁ (run-row∈ mx₀ fin))
      ...   | refl = begin-holds af fb
      hd (inj₁ yf′) | inj₁ lt | inj₁ xi = ⊥-elim (≺-irrefl {yF} (≺-trans {yF} {y′} {yF} (run-before xs m₀ xi) lt))
      hd (inj₁ yf′) | inj₁ lt | inj₂ (here e) = ⊥-elim (≺-irrefl {yF} (subst (_≺ yF) (sym (cong proj₁ e)) lt))
      hd (inj₁ yf′) | inj₁ lt | inj₂ (there iy) = ⊥-elim (nj iy)

  -- The arm of `late-open-met` at the value's row.
  value-open : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
          → ∀ {r a′ n} (xo : RO (ro-at r) (out a′)) (l : RV.Lane op (ro-at r) a′ y (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
          → σ₁ r (out (instEmit (value a′) n)) → ¬ ¬ Any (OpenMark (ro-at r)) (rx₀ ++ r₁)
  value-open rx₀ r₁ {y} mt {r} xo l sq σr = met-open (rx₀ ++ r₁) mt σr rq
    where
      ry : r ≺ y
      ry = ≺-trans {r} {ro-at r} {y} (≺-ext r (ix 1 ∷ ix 0 ∷ []))
             (≺-trans {ro-at r} {ro-at r ⊕ [ ix 1 ]} {y} (≺-ext (ro-at r) []) (subst (_≺ y) sq (sub-past xo l)))

      my = proj₁ (run-row∈ mt (∈-++⁺ʳ (rx₀ ++ r₁) (here refl)))

      rq : (r ⊕ [ sub OS.J ]) ≺ (y ⊕ [ sub LS.J ])
      rq = case ≼-split {r ⊕ [ sub OS.J ]} {y ⊕ [ sub LS.J ]} (outer-under σr (mq′ my) (≺-trans {r} {y} {y ⊕ [ sub LS.J ]} ry (≺-ext y [])))
             of [ (λ lt → lt) , (λ e → ⊥-elim (≺-irrefl {y} (subst (_≺ y) (⊕-injˡ r y e) ry))) ]′

  -- A LANE SUBSCRIBED AT AN OUTER VALUE MEETS THE VALUE'S OPEN BEFORE ANY
  -- ROW OF ITS OWN: the lane's rows lie past its subscription
  -- (`sub-past`), past the value, so past the value's row (`outer-under`),
  -- whose open the scan met (`met-open`).
  late-open-met : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
                → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
                → ¬ ¬ Any (OpenMark Q) (rx₀ ++ r₁)
  late-open-met rx₀ r₁ mt xo l sq with ro-row xo
  ... | r , _ , σr , refl = value-open rx₀ r₁ mt xo l sq σr

  -- A ROW OPENING AN INSTANT OF A BINDER TIMER LIES UNDER THAT TIMER'S
  -- END OR BEFORE IT, outside the exempt instants: the row lies under a
  -- binder's row (`Climb.m-hot`), which climbs to a row of the instant's one
  -- timer binder (`climb`, `timed-one`); the row shows there a row of the
  -- timer binder (`opener-shown`): its end, or a row before the end, which
  -- the end does not lie under (`unflat`).
  opener-split : ∀ {rx} → Met M rx → ∀ {Z′ e′} → (Z′ , e′) ∈ rx → Opener e′ → ¬ ExI cs′ Z′
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l → instant Z′ ≡ cascade t e l
               → ¬ ¬ (Rl Z′ yE ⊎ Z′ ≺ yE)
  opener-split mt {Z′} zi oz nx J w {yE} aE iE iz κ =
    Climb.m-hot J w aE iE (proj₁ (run-row∈ mt zi)) iz nx λ (h , e₂ , hh , hz) →
      let (_ , J₀ , r₀) = in-binders Γ BR hh
          ihZ = sym (trans (cong instant (proj₂ hz)) (trans (instant-⊕ (h ⊕ [ sub e₂ ]) (proj₁ hz)) (instant-⊕ h [ sub e₂ ])))
      in go h e₂ hz ihZ (climb J₀ r₀ (λ x → nx (exI-root (cong (_∙ []) ihZ) x)))
    where
      oe : ∀ {X} {a : AIE X} → out a ≡ end → ⊥
      oe ()

      shown : ∀ {yr ar} → Ann (EnvHeld.bound eh J) yr (out ar) → Rl Z′ yr → ⊥
      shown {yr} ra ru with ≼-split {yr} {yE} (proj₂ (ann-proper (EnvHeld.bound eh J) ra tt) aE)
      ... | inj₂ refl = oe (InvAt.func (IAn J) ra aE)
      ... | inj₁ lt   = κ (inj₂ (past-sub {yr} {Z′} {yE} ru (≺→≼ {yr} {yE} lt) (unflat (IAn J) ra aE lt)))

      go : ∀ h e₂ → (h ⊕ [ sub e₂ ]) ⊑ Z′ → instant h ≡ instant Z′ → Timed h → ⊥
      go h e₂ hz ihZ (timed J′ (_ , pT) u iT w′ rc)
        with timed-one J′ J (_ , pT) (trans iT rc) w′ (_ , ann-proper (EnvHeld.bound eh J) aE tt) iE w (trans (sym rc) (trans ihZ iz))
      ... | same =
        [ (λ (_ , _ , ra , _ , ru , _) → shown ra ru) , (λ (_ , aE′ , rE′ , _) → κ (inj₁ (subst (Rl Z′) (end-uniq (IAn J) aE′ aE) rE′))) ]′
          (opener-shown [] mt zi oz nx J w′ pT (⊑-trans u (⊑-trans (⊑-snoc⁺ h) hz)) (trans iT rc))

  -- A BINDER HOLDING AN INSTANT PAST AN ANNOTATED ROW HOLDS IT PAST EACH
  -- LATER ONE UP TO A SHOWN ROW OF THE INSTANT, outside the flatMap's
  -- exempt instants, which take in the binder's own.
  count-between : ∀ {X} (j : X ∈ Γ) {yf af ya a yr ar Z n}
                → Ann (EnvHeld.bound eh j) yf (out af) → holds n (routes-past af) ≡ true
                → Ann (EnvHeld.bound eh j) ya (out a) → yf ≺ ya → ya ≼ yr
                → Ann (EnvHeld.bound eh j) yr (out ar) → Vis ar → rootOf Z ≡ rootOf yr → nameOf Z ≡ n → ¬ ExI cs′ Z
                → holds n (routes-past a) ≡ true
  count-between j af hf aa fa ay ar vr rz nz nx =
    Holds.ann-holds b af hf aa fa ay ar vr rz nz (λ x → nx (sub-exI (λ i → there (there (there (there (there i))))) (Holds.to-cs b x)))
    where
      b = EnvHeld.bound eh j

  -- A BINDER HOLDS AN INSTANT FROM ITS BEGIN THROUGH ITS OWN END WHEN A
  -- ROW OUTSIDE THE EXEMPT INSTANTS READS THAT END: `count-between` up to
  -- the `nothing` the end follows, of the end's instant (`src-ann-end`),
  -- past every value (`ann-last`).
  js-holds : ∀ {Y} (Js : Y ∈ Γ) {yf af ya a h e₁ Z n}
           → Ann (EnvHeld.bound eh Js) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n)
           → Ann (EnvHeld.bound eh Js) ya (out a) → yf ≺ ya
           → Ann (EnvHeld.bound eh Js) h end → (h ⊕ [ sub e₁ ]) ⊑ Z → nameOf Z ≡ n → ¬ ExI cs′ Z
           → holds n (routes-past a) ≡ true
  js-holds Js {af = af} {a = a} {h} {e₁} {Z} {n} fa fb aa fya aH hz nq nx with holds n (routes-past a) in ha
  ... | true  = refl
  ... | false =
    let (w , (zs , hw) , sE) = ann-end b aH in
    ⊥-elim (src-ann-end b sE λ (r , aN , _) →
      f≢t (trans (sym ha) (count-between Js fa (begin-holds af fb) aa fya (ann-last b aN aa) aN v-end
        (trans (cong rootOf (proj₂ hz)) (trans (rootOf-ext (h ⊕ [ sub e₁ ]) (proj₁ hz)) (trans (rootOf-ext h [ sub e₁ ])
          (trans (cong rootOf hw) (trans (rootOf-ext w zs)
            (sym (trans (rootOf-ext ((w ⊕ [ sub (AnnConn.sb b) ]) ⊕ [ ix 1 ]) [ ix 0 ])
                   (trans (rootOf-ext (w ⊕ [ sub (AnnConn.sb b) ]) [ ix 1 ]) (rootOf-ext w [ sub (AnnConn.sb b) ])))))))))
        nq nx)))
    where
      b = EnvHeld.bound eh Js
      f≢t : false ≡ true → ⊥
      f≢t ()

  -- A ROW OF THE PREFIX, A ROW OF THE RUN PAST IT, IS A VALUE: nothing
  -- is met past the end (`end-last`).
  pre-out : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest
          → ∀ {yD eD} → (yD , eD) ∈ rx₀ → Σ _ λ a → M yD (out a)
  pre-out rx₀ mx zi {eD = out a} yi = a , proj₁ (run-row∈ mx (∈-++⁺ˡ yi))
  pre-out rx₀ mx zi {eD = skip} yi = ⊥-elim (proj₂ (run-row∈ mx (∈-++⁺ˡ yi)))
  pre-out rx₀ mx zi {eD = pin _} yi = ⊥-elim (proj₂ (run-row∈ mx (∈-++⁺ˡ yi)))
  pre-out rx₀ {rest} mx {Z} {e₀} zi {eD = end} yi = ∈-∃++ yi |>′ λ (a , b , eq) →
    ⊥-elim (none (subst ((Z , e₀) ∈_) (end-last I-M a (subst (Met M) (++-assoc a _ rest) (subst (λ r → Met M (r ++ rest)) eq mx))) (∈-++⁺ʳ b zi)))
    where
      none : ∀ {A : Set} {u : A} → u ∈ [] → ⊥
      none ()

  -- A BINDER'S BEGIN OF A BINDER TIMER'S INSTANT, outside the exempt
  -- instants, UNDER THE TIMER'S END, PAST WHICH A ROW OF THE PREFIX LIES,
  -- HAS ITS INSTANT'S FIRST BEGIN IN THAT BINDER REPORTED IN THE PREFIX:
  -- the first begin lies before the end (`EnvHeld.first`), off it
  -- (`off-end`), so its report too, which the tracker makes in place
  -- (`begin-shown`).
  begin-reported : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
                 → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
                 → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l → instant yE ≡ instant Z
                 → ∀ {Y} (Js : Y ∈ Γ) {yb rb n} → Ann (EnvHeld.bound eh Js) yb (out (rb , just (instEmit (mark begin) n))) → instant yb ≡ instant yE
                 → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
                 → ¬ ¬ Σ Pos λ yf → Σ (AIE Y) λ af → Ann (EnvHeld.bound eh Js) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) n)
                        × yf ≼ yb × (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀
  begin-reported rx₀ {rest} mx {Z} zi nx J w {yE} aE iE iEZ Js {yb} ab ibE {yD} yi ey κ =
    EnvHeld.first eh Js J ab nb w aE ibE iE λ (yf , rf , fa , fyb , fE , ify) →
      let rep≺ = ≺-trans {yf ⊕ [ sub (Jt Js Tt) ]} {yE} {yD}
                   (past-sub {yf} {yf ⊕ [ sub (Jt Js Tt) ]} {yE} ([ sub (Jt Js Tt) ] , refl) (≺→≼ {yf} {yE} fE) (off-end Js fa J w aE iE fE))
                   ey
      in begin-shown Js fa (jt-late Js mZ (trans ify (trans ibE iEZ)) nx) (proj₂ (pre-out rx₀ mx zi yi)) rep≺ λ mrep →
           κ (yf , _ , fa , refl , fyb , in-before rx₀ mx yi (run-has (InvAt.func I-M) mx mrep tt tt (≺→≼ {_} {yD} rep≺) (∈-++⁺ˡ yi)) rep≺)
    where
      mZ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ zi))

      nb : ¬ ExI cs yb
      nb x = nx (exI-root (cong (_∙ []) (trans ibE iEZ)) (sub-exI (λ i → there (there (there (there (there i))))) x))

  -- A BINDER'S SHOWN ROW UNDER A BINDER TIMER'S END, OF ITS INSTANT, A ROW
  -- THE SCAN MEETS PAST THE DROP LIES UNDER, FOLLOWS A BEGIN OF THE
  -- INSTANT IN THAT BINDER WHOSE REPORT THE DROP FOLLOWS: the row follows
  -- a begin of its name (`ann-begun`), reported in place (`begin-reported`).
  react-begun : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
              → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
              → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
              → ∀ {Y} (Js : Y ∈ Γ) {h ar} → Ann (EnvHeld.bound eh Js) h (out ar) → Vis ar → yE ⊑ h → h ⊑ Z
              → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
              → ∀ {n} → nameOf Z ≡ n
              → ¬ ¬ Σ Pos λ yf → Σ (AIE Y) λ af → Ann (EnvHeld.bound eh Js) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) n)
                     × yf ≼ h × (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀
  react-begun rx₀ mx {Z} zi nx J w {yE} aE iE Js {h} ra rv yh hZ yi ey {n} nq κ =
    ann-begun Js ra (inj₁ (_ , refl , rv)) (λ x → nx (exI-root (cong (_∙ []) ihZ) (sub-exI (λ i → there (there (there (there (there i))))) x)))
      λ (yb , rb , ab , ybh , ibh) →
        begin-reported rx₀ mx zi nx J w aE iE (trans (sym ihE) ihZ) Js
          (subst (λ k → Ann (EnvHeld.bound eh Js) yb (out (rb , just (instEmit (mark begin) k)))) (trans (sym (nameOf-rl hZ)) nq) ab)
          (trans ibh ihE) yi ey λ (yf , af , fa , fb , fyb , fin) →
            κ (yf , af , fa , fb , ≼-trans {yf} {yb} {h} fyb ybh , fin)
    where
      ihE : instant h ≡ instant yE
      ihE = trans (cong instant (proj₂ yh)) (instant-⊕ yE (proj₁ yh))

      ihZ : instant h ≡ instant Z
      ihZ = sym (trans (cong instant (proj₂ hZ)) (instant-⊕ h (proj₁ hZ)))

  -- A BINDER READ AT ITS END UNDER A BINDER TIMER'S END, PAST THAT TIMER
  -- BINDER'S DROP, outside the exempt instants, BEGAN THE INSTANT BEFORE
  -- THE DROP AND ITS TRACKER REPORTED THE BEGIN THERE: the end follows a
  -- begin of its name (`ann-begun`), reported in place (`begin-reported`).
  js-first : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Z e₀} → (Z , e₀) ∈ rest → ¬ ExI cs′ Z
           → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
           → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
           → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h → ∀ {e₁} → (h ⊕ [ sub e₁ ]) ⊑ Z
           → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD → ∀ {n} → nameOf Z ≡ n
           → ¬ ¬ Σ Pos λ yf → Σ (AIE Y) λ af → Ann (EnvHeld.bound eh Js) yf (out af) × proj₂ af ≡ just (instEmit (mark begin) n)
                  × (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀
  js-first rx₀ mx {Z} zi nx J w {yE} aE iE Js {h} aH yh {e₁} hz yi ey {n} nq κ =
    ann-begun Js aH (inj₂ refl) (λ x → nx (exI-root (cong (_∙ []) ihZ) (sub-exI (λ i → there (there (there (there (there i))))) x)))
      λ (yb , rb , ab , _ , ibh) →
        begin-reported rx₀ mx zi nx J w aE iE (trans (sym ihE) ihZ) Js
          (subst (λ k → Ann (EnvHeld.bound eh Js) yb (out (rb , just (instEmit (mark begin) k))))
             (trans (sym (nameOf-rl {h ⊕ [ sub e₁ ]} {h} ([ sub e₁ ] , refl))) (trans (sym (nameOf-rl hz)) nq)) ab)
          (trans ibh ihE) yi ey λ (yf , af , fa , fb , _ , fin) → κ (yf , af , fa , fb , fin)
    where
      ihE : instant h ≡ instant yE
      ihE = trans (cong instant (proj₂ yh)) (instant-⊕ yE (proj₁ yh))

      ihZ : instant h ≡ instant Z
      ihZ = sym (trans (cong instant (proj₂ hz)) (trans (instant-⊕ (h ⊕ [ sub e₁ ]) (proj₁ hz)) (instant-⊕ h [ sub e₁ ])))

  -- A LANE ROW READING A BINDER'S END FROM ITS OWN WORLD, PAST A PREFIX
  -- HOLDING THE BINDER'S DROP, outside the exempt instants, LEAVES THE
  -- PREFIX HOLDING THE INSTANT: the lane owns a begin of it
  -- (`CombFirst.lane-own-shuts`), sent before the drop or past it.  Before
  -- it, the scan met it in the prefix (`lane-met`) and never shuts it
  -- before the row, so the lanes counter keeps it (`dead-at`).  Past it,
  -- the begin lies under the end, so it is no begin before the end: it lies
  -- under a shown row of a binder joined late, whose begin, at or before
  -- the lane's subscription, lies before the end and is reported in the
  -- prefix; that binder holds the instant from the begin through the shown
  -- row (`count-between`), and every later report in the prefix lies
  -- before the lane's begin, so at or before the shown row
  -- (`dry-reported`).
  end-joined : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
             → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ BH (sub-at xo l) e₁ → e₁ ≺ h → (h ⊕ [ sub e₁ ]) ⊑ y
             → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ∀ {yd rd} → (yd , Tr (pos Js) rd) ∈ rx₀ → Dropped yd (pos Js)
             → (∀ zs {k} → Proper (Ann (EnvHeld.bound eh Js)) k end → (Jt Js Td ⊕ zs) ≺ k) → Dry (St rx₀) n → ⊥
  end-joined rx₀ r₁ {y} {x} {r₂} mt lr nx {Q} {a′} xo l ry Js {h} aH {e₁} w lt hz {n} nq {yd} yi dp early d = owns lr
    where
      nx′ : ¬ ExI cs y
      nx′ ex = nx (pastI (pastI (pastI (pastI (pastI (exI-ext [ sub LS.J ] ex))))))

      nm : nameOf y ≡ n
      nm = trans (sym (nameOf-rl {y ⊕ [ sub LS.J ]} {y} ([ sub LS.J ] , refl))) nq

      Z : Pos
      Z = y ⊕ [ sub LS.J ]

      rest : List Row
      rest = r₁ ++ (Z , out (Ln x)) ∷ r₂

      mx : Met M (rx₀ ++ rest)
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      zi : (Z , out (Ln x)) ∈ rest
      zi = ∈-++⁺ʳ r₁ (here refl)

      mZ : M Z (out (Ln x))
      mZ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ zi))

      hZ : (h ⊕ [ sub e₁ ]) ⊑ Z
      hZ = ⊑-trans {h ⊕ [ sub e₁ ]} {y} {Z} hz (⊑-snoc⁺ y)

      hy : h ⊑ y
      hy = ⊑-trans {h} {h ⊕ [ sub e₁ ]} {y} (⊑-snoc⁺ h) hz

      hn : nameOf h ≡ n
      hn = trans (sym (nameOf-rl {h ⊕ [ sub e₁ ]} {h} ([ sub e₁ ] , refl))) (trans (sym (nameOf-rl {Z} {h ⊕ [ sub e₁ ]} hZ)) nq)

      -- The lane's subscription lies at or before the end's join.
      se : sub-at xo l ≼ e₁
      se = world-after⁼ w (real-last h (real-init (h ⊕ [ sub e₁ ]) (proj₁ hZ) (subst Real (proj₂ hZ) (InvAt.real I-M mZ))))

      -- The drop waits past the binder's end.
      hd : h ≺ yd
      hd = let (yE , aE , ey) = drop-past Js dp early in subst (_≺ yd) (end-uniq (IAn Js) aE aH) ey

      lq : ∀ {u wb} (le : LaneEmit Q u (instEmit (mark begin) n)) → proj₁ u ≡ wb ⊕ [ sub LS.J ] → wb ≡ proj₁ (proj₂ le)
      lq (_ , _ , _ , refl , _) uq = ⊕-injˡ _ _ (sym uq)

      out≢end : ∀ {Y} {a} → _≡_ {A = Ev (AIE Y)} (out a) end → ⊥
      out≢end ()

      kept : Begins eh (sub-at xo l) (RV.Lane op Q a′) y (out x) h → ⊥
      kept (wb , lb , wy , wh , kp) =
        lane-met (rx₀ ++ r₁) mt xo l (subst (λ k → RV.Lane op Q a′ wb (out (instEmit (mark begin) k))) nm lb) wy λ (u , ui , uq , le) →
          [ (λ ui₀ → dead-at rx₀ r₁ mt d nq (λ {c₀} → kept-past rx₀ r₁ mt nq xo l ui₀ le
               (λ rs₁ rs₂ m′ → subst (λ v → proj₂ (cnt rs₁) ≡ 0 → (v , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
                                 (lq le uq) (kp rs₁ rs₂ m′)) {c₀}))
          , (λ ui₁ → past-pre (subst (yd ≺_) uq (after-pre rx₀ r₁ mt ui₁ yi)) (λ {y″} y∈ → subst (y″ ≺_) uq (after-pre rx₀ r₁ mt ui₁ y∈)))
          ]′ (∈-++⁻ rx₀ ui)
        where
          -- No lane row lies over a binder's end: the lane's world keeps
          -- clear of hot rows.
          off-lane : ∀ {e} → RV.Lane op Q a′ wb e → ¬ wb ⊑ h
          off-lane lb′ wh′ = proj₂ (lane-ok xo lb′) (bh-lh (binder Γ BR Js (end , ann-proper (EnvHeld.bound eh Js) aH tt)))
                               (w-map bh-lh (lane-reads xo lb′)) (⊑-inside wh′)

          uw : Pos
          uw = wb ⊕ [ sub LS.J ]

          past-pre : yd ≺ uw → (∀ {y″ e″} → (y″ , e″) ∈ rx₀ → y″ ≺ uw) → ⊥
          past-pre du pre = [ before-h , late-b ]′ wh
            where
              before-h : wb ≺ h → ⊥
              before-h wbh = ≺-irrefl {yd} (≺-trans {yd} {uw} {yd} du
                               (≺-trans {uw} {h} {yd} (past-sub (⊑-snoc⁺ wb) (≺→≼ {wb} {h} wbh) (off-lane lb)) hd))

              hw : h ⊑ wb
              hw with ≼-or-≻ wb h
              ... | inj₂ hwb = between (proj₁ hy) hwb (subst (wb ≺_) (proj₂ hy) wy)
              ... | inj₁ wbh with ≼-split {wb} {h} wbh
              ...   | inj₁ lt′ = ⊥-elim (before-h lt′)
              ...   | inj₂ e   = ⊥-elim (off-lane lb (subst (wb ⊑_) e (⊑-refl wb)))

              late-x : ∀ {X} (j : X ∈ Γ) {x′} → LateRow eh (sub-at xo l) j x′ → x′ ⊑ wb → ⊥
              late-x {X} j {x′} (a , ax , yb , r , ab , np , va , th) x′w =
                begin-shown j ab jy (proj₂ (pre-out rx₀ mx zi yi)) tyd λ mrep →
                  dry-reported rx₀ mx zi d j fb
                    (in-before rx₀ mx yi (run-has (InvAt.func I-M) mx mrep tt tt (≺→≼ {t} {yd} tyd) (∈-++⁺ˡ yi)) tyd) (later mrep)
                where
                  b : Bound _ _
                  b = EnvHeld.bound eh j

                  t : Pos
                  t = yb ⊕ [ sub (Jt j Tt) ]

                  aB : AIE X
                  aB = r , just (instEmit (mark begin) (nameOf x′))

                  xn : nameOf x′ ≡ n
                  xn = trans (sym (nameOf-rl {wb} {x′} x′w)) (trans (nameOf-rl {wb} {h} hw) hn)

                  fb : just (instEmit (mark begin) (nameOf x′)) ≡ just (instEmit (mark begin) n)
                  fb = cong (λ k → just (instEmit (mark begin) k)) xn

                  jy : Jt j Tt ≺ yb
                  jy = jt-late j mZ (name-inst {yb} {Z} (trans (sym (ann-named b ab)) (trans xn (sym nq)))) nx

                  ybh : yb ≺ h
                  ybh = ≼-≺-≺ {yb} {e₁} {h} (≼-trans {yb} {sub-at xo l} {e₁} np se) lt

                  -- The begin lies off the end: below it, it would be
                  -- comparable with the shown row.
                  off-h : ¬ yb ⊑ h
                  off-h ybh′ = [ (λ yx → row-apart j ab ax va yx) , (λ xy → ≺-irrefl {yb} (≺-≼-≺ {yb} {x′} {yb} va (⊑-≼ xy))) ]′
                                 (⊑-cmp yb x′ {wb} (⊑-trans {yb} {h} {wb} ybh′ hw) x′w)

                  tyd : t ≺ yd
                  tyd = ≺-trans {t} {h} {yd} (past-sub {yb} {t} {h} ([ sub (Jt j Tt) ] , refl) (≺→≼ {yb} {h} ybh) off-h) hd

                  -- Past the shown row lies past the lane's begin.
                  eqw : x′ ⊕ (proj₁ x′w ++ [ sub LS.J ]) ≡ uw
                  eqw = trans (sym (⊕-assoc x′ (proj₁ x′w) [ sub LS.J ])) (cong (_⊕ [ sub LS.J ]) (sym (proj₂ x′w)))

                  past-x : ∀ {v e} → Ann b v e → x′ ≺ v → uw ≺ v
                  past-x av xv = subst (_≺ _) eqw (flat-past (IAn j) ax av xv (proj₁ x′w ++ [ sub LS.J ]))

                  upto : ∀ {ya a″} → Ann b ya (out a″) → (ya ⊕ [ sub (Jt j Tt) ]) ≺ uw → ya ≼ x′
                  upto {ya} ann yu xy = ≺-irrefl {uw} (≺-trans {uw} {ya ⊕ [ sub (Jt j Tt) ]} {uw}
                                          (≺-trans {uw} {ya} {ya ⊕ [ sub (Jt j Tt) ]} (past-x ann xy) (≺-ext ya [])) yu)

                  x-end : ∀ {yE} → Ann b yE end → x′ ≺ yE
                  x-end {yE} aE with ≼-split {x′} {yE} (proj₂ (ann-proper b ax tt) aE)
                  ... | inj₁ lt′ = lt′
                  ... | inj₂ e   = ⊥-elim (out≢end (InvAt.func (IAn j) ax (subst (λ v → Ann b v end) (sym e) aE)))

                  later : M t (Tr (pos j) (routes-past aB))
                        → ∀ {y″ r″} → (y″ , Tr (pos j) r″) ∈ rx₀ → t ≺ y″ → holds n r″ ≡ true
                  later mrep {y″} y∈′ fy with track-row (proj₁ (run-row∈ (run-prefix rx₀ mx) y∈′))
                  ... | inj₂ (_ , dp′) =
                        let (yE , aE , ey) = drop-past j dp′ early-j
                        in ⊥-elim (≺-irrefl {uw} (≺-trans {uw} {yE} {uw} (past-x aE (x-end aE)) (≺-trans {yE} {y″} {uw} ey (pre y∈′))))
                    where
                      early-j : ∀ zs {k} → Proper (Ann b) k end → (Jt j Td ⊕ zs) ≺ k
                      early-j with track-row mrep
                      ... | inj₂ (z , _) = ⊥-elim (proj₂ (holds-at {nameOf x′} {routes-past aB}
                                                             (begin-holds aB refl)) z)
                      ... | inj₁ Rp@(record { j = j″ ; idx = idx }) with pos-inj j″ j idx
                      ...   | same = ReportPast.past Rp
                  ... | inj₁ record { j = j″ ; idx = idx ; ya = ya ; a = a″ ; ann = ann ; held = held ; sits = refl ; spot = refl } with pos-inj j″ j idx
                  ...   | same = subst (λ r′ → holds n r′ ≡ true) (sym held)
                                   (subst (λ k → holds k (routes-past a″) ≡ true) xn
                                      (th ann (≺→≼ {yb} {ya} (report-past j ab ann fy)) (upto ann (pre y∈′))))

              late-b : ShownBy eh (sub-at xo l) wb → ⊥
              late-b (x′ , bx , x′w) = binders {P = λ z → z ⊑ wb → ⊥} Γ (LateRow eh (sub-at xo l)) late-x bx x′w

      owns : LRow x → ⊥
      owns (l-shuts sx) = lane-own-shuts xo l Js (end-at eh Js aH) w lt hz ry sx l (λ e → nx′ (bex-cs (EnvHeld.bound eh Js) e)) kept
      owns l-end        = lane-own-done xo l Js (end-at eh Js aH) w lt hz ry l (λ e → nx′ (bex-cs (EnvHeld.bound eh Js) e)) kept

  -- A ROW READING A BINDER'S END UNDER A BINDER TIMER'S END, PAST THAT
  -- TIMER BINDER'S DROP, outside the exempt instants: the prefix does not
  -- drop the instant.  The reading binder's tracker reported its begin
  -- before the drop (`js-first`); its last report there is that begin, a
  -- later row it holds the instant through (`js-holds`), or its drop,
  -- past which the reader of its end still holds it (`end-joined`).
  end-dry : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
          → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
          → ∀ {X} (J : X ∈ Γ) {t e l′} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l′)
          → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l′
          → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → yE ⊑ h
          → ∀ {e₁} → W⁼ BH (sub-at xo l) e₁ → e₁ ≺ h → (h ⊕ [ sub e₁ ]) ⊑ y
          → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD
          → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → ⊥
  end-dry rx₀ r₁ {y} {x} {r₂} mt lr nx xo l ry J w aE iE Js {h} aH yh {e₁} we lt hy yi ey {n} nq d =
    js-first rx₀ mx zi nx J w aE iE Js aH yh hz yi ey nq λ (_ , _ , fa , fb , fin) → go fa fb fin
    where
      Z : Pos
      Z = y ⊕ [ sub LS.J ]

      hz : (h ⊕ [ sub e₁ ]) ⊑ Z
      hz = ⊑-trans {h ⊕ [ sub e₁ ]} {y} {Z} hy (⊑-snoc⁺ y)

      rest : List Row
      rest = r₁ ++ (Z , out (Ln x)) ∷ r₂

      mx : Met M (rx₀ ++ rest)
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      zi : (Z , out (Ln x)) ∈ rest
      zi = ∈-++⁺ʳ r₁ (here refl)

      mx₀ : Met M rx₀
      mx₀ = run-prefix rx₀ mx

      go : ∀ {yf af} → Ann (EnvHeld.bound eh Js) yf (out af) → proj₂ af ≡ just (instEmit (mark begin) n)
         → (yf ⊕ [ sub (Jt Js Tt) ] , Tr (pos Js) (routes-past af)) ∈ rx₀ → ⊥
      go {yf} {af} fa fb fin = dry-reported rx₀ mx zi d Js fb fin later
        where
          -- The drops read the binder before its end: its first report.
          early : ∀ zs {k} → Proper (Ann (EnvHeld.bound eh Js)) k end → (Jt Js Td ⊕ zs) ≺ k
          early with track-row (proj₁ (run-row∈ mx₀ fin))
          ... | inj₂ (z , _) = ⊥-elim (proj₂ (holds-at {n} {routes-past af} (begin-holds af fb)) z)
          ... | inj₁ Rp@(record { j = j″ ; idx = idx }) with pos-inj j″ Js idx
          ...   | same = ReportPast.past Rp

          later : ∀ {y″ r″} → (y″ , Tr (pos Js) r″) ∈ rx₀ → (yf ⊕ [ sub (Jt Js Tt) ]) ≺ y″ → holds n r″ ≡ true
          later {y″} {r″} y∈′ fy with track-row (proj₁ (run-row∈ mx₀ y∈′))
          ... | inj₂ (_ , dp) = ⊥-elim (end-joined rx₀ r₁ mt lr nx xo l ry Js aH we lt hy nq y∈′ dp early d)
          ... | inj₁ record { j = j″ ; idx = idx ; ya = ya ; a = a ; ann = ann ; held = held ; sits = refl ; spot = refl } with pos-inj j″ Js idx
          ...   | same = subst (λ r → holds n r ≡ true) (sym held) (js-holds Js fa fb ann (report-past Js fa ann fy) aH hz nq nx)

  -- AN OPENING ROW PAST A BINDER TIMER'S DROP, OF ITS INSTANT, outside the
  -- exempt instants, LIES UNDER THE TIMER'S END: one before the end would
  -- precede the drop (`opener-split`).
  opener-under : ∀ rx₀ r₁ {R} → Met M ((rx₀ ++ r₁) ++ R) → ∀ {Z′ e′} → (Z′ , e′) ∈ r₁ → Opener e′ → ¬ ExI cs′ Z′
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ cascade t e l
               → ∀ {yD eD} → (yD , eD) ∈ rx₀ → yE ≺ yD → instant Z′ ≡ cascade t e l → ¬ ¬ Rl Z′ yE
  opener-under rx₀ r₁ mt {Z′} zi oz nx J w {yE} aE iE {yD} yi ey iz κ =
    opener-split mt (∈-++⁺ˡ (∈-++⁺ʳ rx₀ zi)) oz nx J w aE iE iz
      [ κ , (λ lt → ≺-irrefl {yD} (≺-trans {yD} {Z′} {yD} (after-pre rx₀ r₁ mt zi yi) (≺-trans {Z′} {yE} {yD} lt ey))) ]′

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
  late-root : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
            → rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → Any (OpenMark Q) rx₀
            → sub-at xo l ⊑ y → ∀ {n} → Dry (St rx₀) n → ⊥
  late-root rx₀ r₁ {y} {x} {r₂} mt xo l sq ry nx oa₀ px d =
    0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d))))
      (proj₂ (room-tot rx₀ ⊤ mx xo l sq (⊑-inside px , ry) bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) (λ e′ → nx (ex-exI e′)) oa₀)))
    where
      mx : Met M (rx₀ ++ (r₁ ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂))
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ (y ⊕ [ sub LS.J ])
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      0≢suc : ∀ {k} → 0 ≡ suc k → ⊥
      0≢suc ()

  late-tot : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂)
           → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
           → rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → Any (OpenMark Q) rx₀
           → (∀ {h e} → BH h → W⁼ BH (sub-at xo l) e → e ≺ h → (h ⊕ [ sub e ]) ⊑ y → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
           → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n → ⊥
  late-tot rx₀ r₁ {y} mt xo l sq ry nx oa₀ hr nq d with from (lane-reads xo l)
  ... | f-timer w′ iy      = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
  ... | f-hot hh we eh hy iy = hr hh we eh hy (trans (instant-⊕ y [ sub LS.J ]) iy)
  ... | f-root px _        = late-root rx₀ r₁ mt xo l sq ry nx oa₀ px d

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
              → (∀ {h e} → BH h → W⁼ BH (sub-at xo l) e → e ≺ h → (h ⊕ [ sub e ]) ⊑ y → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
              → ∀ {n} → nameOf (y ⊕ [ sub LS.J ]) ≡ n → Dry (St rx₀) n
              → ¬ ¬ Σ Row λ u → u ∈ r₁ × Opener (proj₂ u) × rootOf (proj₁ u) ≡ rootOf (y ⊕ [ sub LS.J ])
  late-queued rx₀ r₁ {y} mt lr xo l nsq ry nx hq nq d κ = by (T? (inside (sub-at xo l) y))
    where
      in-burst : T (inside (sub-at xo l) y) → ⊥
      in-burst ins = [ past-drop , hand-before rx₀ r₁ mt H (proj₁ (proj₂ d)) (proj₁ (proj₂ (proj₂ d))) ]′ (++-split′ rx₀ r₁ (Hand.r₁ H) (Hand.d H , out (Hand.xd H)) (Hand.r₂ H) (Hand.split H))
        where
          H : Hand (rx₀ ++ r₁) (sub-at xo l) (y ⊕ [ sub LS.J ])
          H = queued-hand (rx₀ ++ r₁) mt xo l nsq (ins , ry) (λ e → nx (ex-exI (there (there (there (there (there e)))))))

          past-drop : (Σ (List Row) λ m′ → Hand.r₁ H ≡ rx₀ ++ m′ × r₁ ≡ m′ ++ (Hand.d H , out (Hand.xd H)) ∷ Hand.r₂ H) → ⊥
          past-drop (m′ , _ , e₂) =
            κ ((Hand.d H , out (Hand.xd H)) , subst ((Hand.d H , out (Hand.xd H)) ∈_) (sym e₂) (∈-++⁺ʳ m′ (here refl))
              , subst (λ v → Opener (out v)) (sym (Base.xd₀ (Hand.base H))) (o-lane l-end) , cong (_∙ []) (Hand.d-inst H))

      past-burst : ¬ T (inside (sub-at xo l) y) → From BH (sub-at xo l) y → ⊥
      past-burst nins (f-root px _)        = nins (⊑-inside px)
      past-burst _    (f-timer w′ iy)      = timer-later w′ (trans (sym ry) (cong (_∙ []) iy))
      past-burst _    (f-hot hh we eh hy iy) = hq hh we eh hy (trans (instant-⊕ y [ sub LS.J ]) iy)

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
                → (∀ {h e} → BH h → W⁼ BH (sub-at xo l) e → e ≺ h → (h ⊕ [ sub e ]) ⊑ y → instantOf (y ⊕ [ sub LS.J ]) ≡ instantOf h → ⊥)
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
