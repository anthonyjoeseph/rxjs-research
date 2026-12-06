{-# OPTIONS --guardedness #-}

module simultaneous.LaneRoot where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Induction.WellFounded using (Acc; acc)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Bool using (T; true; false; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (DenEnv; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (⊕-identityʳ; Hots; GoodEnv; Ok; Lawful; W; _⊑_; ⊑-inside; InvAt; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.SObs using (lone; module Elaborate; Flat)
open import simultaneous.InstEmit using (instEmit; mark; begin; value; laneStart)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; ex-exI; nameOf; nm; Sync)
open import simultaneous.AnnHolds using (Vis; v-end; v-value; between; unflat; module Holds)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; FirstBegun; module FlatHots; IH; Fresh; Bound; Ann; Outside; w-sub; module Binds)
open import simultaneous.HeldComb using (ev; init; past; outRows)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot; w-map)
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
open import simultaneous.HeldBase using (under-root; binder)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl; Src; ann-end; module AnnConn)
open import simultaneous.TimerFirst using (module TimerFirst)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import Data.Bool.Properties using (¬-not)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≺-ext; ≺→≼; ≼-refl; ≼-≺-≺)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open import simultaneous.LaneHelp using (exI-root)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.Shut using (r₀)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.LaneGone using (module LaneGone)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

module LaneRoot (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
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
  open BeginRead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-read)
  open LaneGone m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Earlier; end-dropped; end-read; hot-by; hot-end; lane-timer; queued-core; react-begun)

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

  -- A READER'S BEGIN OF A BINDER TIMER'S INSTANT COPIES A BINDER ROW
  -- HOLDING THE INSTANT before or past it, whose tracker reports it first.
  begin-copied : ∀ {rx} → Met M rx → ∀ {q b n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx
               → ∀ {X} (J : X ∈ Γ) {t e l} → W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l)
               → nm (cascade t e l ∙ []) ≡ n → (∀ {y} → instant y ≡ cascade t e l → ¬ ExI cs′ y)
               → ∀ {hJ} → BH hJ → instant hJ ≡ cascade t e l
               → ¬ ¬ (Σ Set λ Y → Σ (Y ∈ Γ) λ Js → Σ Pos λ hq → Σ (AIE Y) λ aq → Ann (EnvHeld.bound eh Js) hq (out aq)
                      × (holds n (proj₁ aq) ∨ holds n (routes-past aq)) ≡ true × instant hq ≡ cascade t e l
                      × M (hq ⊕ [ sub (Jt Js Tt) ]) (Tr (pos Js) (routes-past aq)) × (hq ⊕ [ sub (Jt Js Tt) ]) ≺ q)
  begin-copied mx qi J w nn ex bJ iJ κ =
    begin-read mx qi J w nn ex bJ iJ λ (Y , Js , hq , aq , aqa , hh , hi , jq , hJ) →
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
    begin-copied mx₀ qi J w (trans (cong (λ i → nm (i ∙ [])) (sym fi)) fn) ex (binder Γ BR J (_ , ann-proper (EnvHeld.bound eh J) fa tt)) fi λ (_ , Js , hq , aq , aqa , hh , hi , hm , hq≺) →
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
