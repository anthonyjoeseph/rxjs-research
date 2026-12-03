{-# OPTIONS --guardedness #-}

-- NO LANE'S VALUE OF A DROPPED INSTANT: past the scan's last drop of its
-- live instant (`simultaneous.FlatDrop`), a lane's value of the instant
-- outside the exempt bursts would be read past the lane's burst, where the
-- lane holds a route of the instant (`lane-own`), or inside it.  Past its
-- burst the lane held that route already at the drop (`lane-kept`), and
-- the lanes counter keeps what a live lane holds (`lanes-floor-at`),
-- which the drop left empty.
module simultaneous.LaneDead where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ; ++⁻)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; connected; empty)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; path; tick; frame; cascade; fired; _▸_; last)
open import denotation.Simultaneity using (effect-tick; earlier-tick)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper; at-end)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; ok-step; Lawful; ⊕-injˡ; W; W⁼; step; timer; join; inW; Disj; _⊑_;
  ⊑-inside; InvD; InvAt; _∪ʰ_; inv-widen; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.InvReads using (inv-evʳ; inv-iff; lane-r; lsrc-reads; src-reads; extᵛ)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed; valuesOf)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; exI-ext; ex-exI; cnt; nameOf; nm; nm-inst; Sync)
open import simultaneous.AnnHolds using (Vis; between; unflat; module Holds)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Counts; pre)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh; Bound; Ann)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.HeldComb using (ev; init; past; outRows; laid-in; laid; from-++)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.RealView using (lane-at)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.WorldInst using (from; f-root; f-timer; f-hot; w-map)
open import simultaneous.LaneTimer using (lane-lead)
open import denotation.Laws.Rejoined using (lower)
open import simultaneous.Project using (run-prefix)
open import simultaneous.CombSent using (src-op)
open import simultaneous.FlatLanes using (BProj; module BProj; keep; drop; tagged; brTag)
open import simultaneous.ScanAbove using (bproj-snoc)
open import denotation.Read using (Run)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (LastIn; NoJ; last-holds; holds-at)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot; bproj-in)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.ColdRuns using (values-∈)
open import simultaneous.HeldBurst using (sandwich)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≺-ext; ≺-absurd)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (suc-injective)
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- A row of one of a scope's binders, one binder at a time.
private
  Binders : ∀ (Γ′ : List Set) → (∀ {X} → X ∈ Γ′ → Pos → Set) → Pos → Set
  Binders []       R h = ⊥
  Binders (_ ∷ Γ′) R h = R (here refl) h ⊎ Binders Γ′ (λ i → R (there i)) h

  binders : ∀ {P : Pos → Set} (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) → (∀ {X} (j : X ∈ Γ′) {h} → R j h → P h)
          → ∀ {h} → Binders Γ′ R h → P h
  binders (_ ∷ Γ′) R k (inj₁ r) = k (here refl) r
  binders (_ ∷ Γ′) R k (inj₂ b) = binders Γ′ (λ i → R (there i)) (λ i → k (there i)) b

  binder : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (j : X ∈ Γ′) {h} → R j h → Binders Γ′ R h
  binder (_ ∷ Γ′) R (here refl) r = inj₁ r
  binder (_ ∷ Γ′) R (there j)   r = inj₂ (binder Γ′ (λ i → R (there i)) j r)

-- A WORLD'S POSITIONS LIE NO EARLIER IN TIME THAN THE WORLD, and a timer
-- it creates fires strictly later than its creator.
  tick-≺ : ∀ {x y} → x ≺ y → tick x ℕ.≤ tick y
  tick-≺ {frame ∙ _} _ = ℕ.z≤n
  tick-≺ {cascade t e l ∙ q} {y} xy with tick y ℕ.<? t
  ... | yes lt = ⊥-elim (≺-absurd {cascade t e l ∙ q} {y} xy (subst T (sym (earlier-tick y e l q lt)) tt))
  ... | no ge  = ℕP.≮⇒≥ ge

  mutual
    w-tick : ∀ {H p x} → W H p x → tick p ℕ.≤ tick x
    w-tick {p = p} (step {x} {l} v _)      = subst (tick p ℕ.≤_) (sym (effect-tick x [ l ])) (w-tick⁼ v)
    w-tick (timer t v lt _)                 = ℕP.≤-trans (w-tick⁼ v) (ℕP.<⇒≤ lt)
    w-tick {p = p} (join {h} {e} _ v eh)    = subst (tick p ℕ.≤_) (sym (effect-tick h [ sub e ])) (ℕP.≤-trans (w-tick⁼ v) (tick-≺ {e} {h} eh))

    w-tick⁼ : ∀ {H p x} → W⁼ H p x → tick p ℕ.≤ tick x
    w-tick⁼ W⁼.here = ℕP.≤-refl
    w-tick⁼ (inW w) = w-tick w

  timer-inv : ∀ {H p x} → W H p x → ∀ {t e l} → x ≡ fired t e ▸ l → tick p ℕ.≤ tick e × tick e ℕ.< t
  timer-inv (step {_ ∙ q} {l} _ _)    eq   = ⊥-elim (snoc≢[] q l (cong path eq))
  timer-inv (timer t v lt _)          refl = w-tick⁼ v , lt
  timer-inv (join {_ ∙ q} {e} _ _ _)  eq   = ⊥-elim (snoc≢[] q (sub e) (cong path eq))

  timer-later : ∀ {H p t e l} → W H p (fired t e ▸ l) → rootOf p ≡ fired t e ▸ l → ⊥
  timer-later {p = _ ∙ _} w refl = let (pe , et) = timer-inv w refl in ℕP.<-irrefl refl (ℕP.≤-<-trans pe et)

  exI-root : ∀ {cs y y′} → rootOf y ≡ rootOf y′ → ExI cs y → ExI cs y′
  exI-root e (atI r)   = atI (trans (sym e) r)
  exI-root e (pastI x) = pastI (exI-root e x)

-- A projection of a cut run is the cut of its projection.
  bproj-++ : ∀ {X Y : Set} {b} {h : IE X → IE Y} {J} xs {ys rs} → BProj b h J (xs ++ ys) rs
           → Σ _ λ rs₁ → Σ _ λ rs₂ → rs ≡ rs₁ ++ rs₂ × BProj b h J xs rs₁ × BProj b h J ys rs₂
  bproj-++ []       pr           = [] , _ , refl , BProj.[] , pr
  bproj-++ (_ ∷ xs) (keep pr)    = let (r₁ , r₂ , e , p₁ , p₂) = bproj-++ xs pr in _ ∷ r₁ , r₂ , cong (_ ∷_) e , keep p₁ , p₂
  bproj-++ (_ ∷ xs) (drop nl pr) = let (r₁ , r₂ , e , p₁ , p₂) = bproj-++ xs pr in r₁ , r₂ , e , drop nl p₁ , p₂

-- A projection read off a functional source is a function of the run.
  bproj-det : ∀ {X Y : Set} {b} {h : IE X → IE Y} {J} {t : EmissionSet (IE X)} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′)
            → ∀ {rx rx′ rs rs′} → BProj b h J rx rs → BProj b h J rx′ rs′ → rx ≡ rx′
            → (∀ {y e} → (y , e) ∈ rs → t y e) → (∀ {y e} → (y , e) ∈ rs′ → t y e) → rs ≡ rs′
  bproj-det fu BProj.[] BProj.[] _ _ _ = refl
  bproj-det fu BProj.[] (keep _) () _ _
  bproj-det fu BProj.[] (drop _ _) () _ _
  bproj-det fu (keep _) BProj.[] () _ _
  bproj-det fu (drop _ _) BProj.[] () _ _
  bproj-det fu (keep {y} p) (keep {y′} p′) eq tr tr′ with ∷-injective eq
  ... | hd , tl with ⊕-injˡ y y′ (cong proj₁ hd)
  ...   | refl = cong₂ _∷_ (cong (y ,_) (fu (tr (here refl)) (tr′ (here refl)))) (bproj-det fu p p′ tl (λ i → tr (there i)) (λ i → tr′ (there i)))
  bproj-det {b = b} fu (keep p) (drop t p′) eq _ _ = ⊥-elim (tagged b (trans (cong (λ r → brTag b (proj₂ r)) (proj₁ (∷-injective eq))) t))
  bproj-det {b = b} fu (drop t p) (keep p′) eq _ _ = ⊥-elim (tagged b (trans (cong (λ r → brTag b (proj₂ r)) (sym (proj₁ (∷-injective eq)))) t))
  bproj-det fu (drop _ p) (drop _ p′) eq tr tr′ = bproj-det fu p p′ (proj₂ (∷-injective eq)) tr tr′

-- A list with a row in it is a row and a list.
  nonnil : ∀ {X : Set} (r₁ : List X) x r₂ → Σ X λ z → Σ (List X) λ w → r₁ ++ x ∷ r₂ ≡ z ∷ w
  nonnil []       x r₂ = x , r₂ , refl
  nonnil (z ∷ r₁) x r₂ = z , r₁ ++ x ∷ r₂ , refl

-- A run's rows past one lie past it.
  run-in-order : ∀ {X : Set} {t : EmissionSet X} {c} xs {q e ys k e′} → Run t c (xs ++ (q , e) ∷ ys) → (k , e′) ∈ ys → q ≺ k
  run-in-order []       (_ Run.∷ run) i = run-after run i
  run-in-order (_ ∷ xs) (_ Run.∷ run) i = run-in-order xs run i

-- The outer's begins reach the source as themselves.
  open-begin : ∀ {X Y : Set} {x : IE X} {n} → opening {X} {Y} x ≡ instEmit (mark begin) n → x ≡ instEmit (mark begin) n
  open-begin {x = instEmit (value _) _} ()
  open-begin {x = instEmit (mark _) _} refl = refl

-- A begin names its count.
  begin-nm : ∀ {X : Set} (c : Routes) (v : IE X) {m} → v ≡ instEmit (mark begin) m → proj₁ (count c v) ≡ m
  begin-nm (m′ , k) (instEmit (mark begin) m) refl with m ≟ᵖ m′
  ... | yes e = sym e
  ... | no _  = refl

-- A count's name is the last begin's.
  nm-count : ∀ {X : Set} (c : Routes) (v : IE X) → (Σ Pos λ m → v ≡ instEmit (mark begin) m × proj₁ (count c v) ≡ m)
           ⊎ (proj₁ (count c v) ≡ proj₁ c × ∀ {m} → v ≡ instEmit (mark begin) m → ⊥)
  nm-count (m′ , k) (instEmit (mark begin) m) with m ≟ᵖ m′
  ... | yes e = inj₁ (m , refl , sym e)
  ... | no _  = inj₁ (m , refl , refl)
  nm-count (m′ , k) (instEmit (mark stop) _)          = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark over) _)          = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (value _) _)            = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark outerOpen) _)     = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark outerClose) _)    = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark laneStart) _)     = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark (laneDone _)) _)  = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark burstEnd) _)      = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark outerDone) _)     = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark subscribed) _)    = inj₂ (refl , λ ())
  nm-count (m′ , k) (instEmit (mark completed) _)     = inj₂ (refl , λ ())

-- A count named for an instant keeps the name across begins of it alone.
  name-fold : ∀ {X : Set} {n} (vs : List (IE X)) c → proj₁ c ≡ n → (∀ {m} → instEmit (mark begin) m ∈ vs → m ≡ n)
            → proj₁ (L.foldl count c vs) ≡ n
  name-fold []       c e _  = e
  name-fold (v ∷ vs) c e bg = name-fold vs (count c v) (nf-step c v e (λ { refl → bg (here refl) }) (nm-count c v)) (λ i → bg (there i))
    where
      nf-step : ∀ {X : Set} {n} c (v : IE X) → proj₁ c ≡ n → (∀ {m} → v ≡ instEmit (mark begin) m → m ≡ n)
              → (Σ Pos λ m → v ≡ instEmit (mark begin) m × proj₁ (count c v) ≡ m) ⊎ (proj₁ (count c v) ≡ proj₁ c × ∀ {m} → v ≡ instEmit (mark begin) m → ⊥)
              → proj₁ (count c v) ≡ n
      nf-step c v e b (inj₁ (m , vm , e′)) = trans e′ (b vm)
      nf-step c v e b (inj₂ (e′ , _))      = trans e′ e

-- An empty source's one row ends it where it is subscribed.
  empty-at : ∀ m′ {Δ′} (ρ′ : DenEnv Δ′) q {h e} → enter (ev m′ (empty {A = ⊤}) ρ′) q h e → rootOf h ≡ rootOf q
  empty-at nothing  _ q (at-end , _) = rootOf-ext q [ last ]
  empty-at (just _) _ q (at-end , _) = rootOf-ext q [ last ]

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
  open LaneTot m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-emit; lanes-of; room-opened; room-tot; room-at; ro-inj)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; module ReportPast)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)

  -- A lane's emit is one emit.
  private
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
  private
    LH : Pos → Set
    LH = Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)

    lane-ok : ∀ {Q a y e} (xo : RO Q (out a)) (l : RV.Lane op Q a y e) → Ok LH (sub-at xo l)
    lane-ok xo l = proj₁ (proj₂ (lane-at op (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
      (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
      (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) xo l))

    -- The rows of the binders in scope.
    BR : ∀ {X} → X ∈ Γ → Pos → Set
    BR {X} j h = Σ (Ev (AIE X)) λ e → Proper (Ann (EnvHeld.bound eh j)) h e

    BH : Pos → Set
    BH = Binders Γ BR

    bh-env : ∀ {h} → BH h → Hots env h
    bh-env = binders {P = Hots env} Γ BR λ j r → hots-at env (ρ (∈-map⁺ AIE j)) (Bound.is (EnvHeld.bound eh j)) (proj₂ r)

    bh-lh : ∀ {h} → BH h → LH h
    bh-lh b = inj₂ (inj₂ (inj₂ (bh-env b)))

    -- A BINDER'S HOT KEEPS THE INVARIANT UNDER THE BINDERS' ROWS: it is
    -- lawful, its source read past a subscription the invariant holds at.
    bind-inv : ∀ {X} (j : X ∈ Γ) → InvD BH (lookup env (ρ (∈-map⁺ AIE j)))
    bind-inv j = subst (InvD BH) (sym (Bound.is b))
      (inv-iff {H = BH ∪ʰ Proper (Ann b)} {BH} {hot (Proper (Ann b))} (λ { (inj₁ (_ , x)) → binder Γ BR j (_ , x) ; (inj₂ hh) → hh }) inj₂ (lawful-hot {H = BH} Lb))
      where
        b : Bound (lookup env (ρ (∈-map⁺ AIE j))) cs
        b = EnvHeld.bound eh j
        Lb : Lawful (Proper (Ann b))
        Lb = src-lawful {s = ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b)} {F = λ d → d}
               (inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b)) (λ L → lawful-hot L) (Bound.at b) (Bound.ok b)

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
  private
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
  -- before the drop, a row of the instant holding it, and whose shown row
  -- of the instant, at or past that one, a lane's value lies below.
  record Root (rx₀ : List Row) (n Z : Pos) : Set₁ where
    field
      {X}     : Set
      jR      : X ∈ Γ
      yf      : Pos
      af      : AIE X
      f-ann   : Ann (EnvHeld.bound eh jR) yf (out af)
      f-hold  : holds n (routes-past af) ≡ true
      f-in    : (yf ⊕ [ sub (Jt jR Tt) ] , Tr (pos jR) (routes-past af)) ∈ rx₀
      yr      : Pos
      ar      : AIE X
      r-ann   : Ann (EnvHeld.bound eh jR) yr (out ar)
      r-vis   : Vis ar
      r-under : Rl Z yr
      f≼r     : yf ≼ yr

  -- A reader's row the scan opens on: a lane's value, or an outer's.
  data Opener : Ev (Maybe (Input B)) → Set where
    o-lane  : ∀ {a j} → Opener (out (Ln (instEmit (value a) j)))
    o-outer : ∀ {n′} → Opener (out (just (inj₁ (outerB , instEmit (mark outerOpen) n′))))

  postulate
    -- A BINDER'S ROW A READER JOINS PAST THE DROP, PAST A POINT THE SCAN
    -- HAD BEGUN ITS INSTANT BEFORE, HAS A ROOT THERE: the instant comes to
    -- the binders from one timer, in one binder's world; that binder
    -- reports its first row of the instant before any reader copies it,
    -- the trackers reading first, so before the scan's begin; and the
    -- reader's value lies below one of its shown rows, a value reading
    -- only values and ends.
    -- REFUTED: db092792 `origin-held` exempt for the bursts alone, by a
    --   flatMap subscribed inside a binder's row: its trackers subscribe
    --   past that row, a second binder in scope ends in the instant
    --   releasing the route the lane joined from it, the scan stops it with
    --   no tracker holding it, and the first binder sends a later row of
    --   the instant a new lane reads.
    root-reported : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
                  → ∀ {Z e₀} → (Z , e₀) ∈ rest → Opener e₀ → ∀ {h e} → BH h → (h ⊕ [ sub e ]) ⊑ Z → instantOf Z ≡ instantOf h
                  → ¬ ExI cs′ Z → nameOf Z ≡ n → ¬ ¬ Root rx₀ n Z

  private
    data SameIx {Ls : List Set} {X : Set} (j : X ∈ Ls) : ∀ {Y} → Y ∈ Ls → Set where
      same : SameIx j j

    pos-inj : ∀ {Ls X Y} (j : X ∈ Ls) (k : Y ∈ Ls) → pos j ≡ pos k → SameIx j k
    pos-inj (here refl) (here refl) _ = same
    pos-inj (here _)    (there _)   ()
    pos-inj (there _)   (here _)    ()
    pos-inj (there j)   (there k)   e with pos-inj j k (suc-injective e)
    ... | same = same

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
    root-reported rx₀ mx bk zi oz hh hz iz nx nq λ R →
      let (r , hn , li) = root-last rx₀ mx R (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) nq nx
      in true≢false (trans (sym (last-holds op rx₀ ne hn li)) dr)
    where
      mt : Met M ((rx₀ ++ r₁) ++ (Z , e₀) ∷ r₂)
      mt = subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx

      ne : ∀ {c} → (c , end) ∈ rx₀ → ⊥
      ne with nonnil r₁ (Z , e₀) r₂
      ... | z , w , eq = no-end (rx₀ ++ z ∷ w) {[]} (subst (Met M) (sym (++-identityʳ _)) (subst (Met M) (cong (rx₀ ++_) eq) mx)) rx₀ refl

      dr : anyHolds _ (Flat.live (St rx₀)) ≡ false
      dr = subst (λ m → anyHolds m (Flat.live (St rx₀)) ≡ false) (proj₁ d) (proj₂ (proj₂ (proj₂ d)))

      true≢false : true ≡ false → ⊥
      true≢false ()

  -- A TIMER OF THE LANE'S WORLD: the scan's begin of the instant is a
  -- source row of the instant, which no outer or closer row is, the lanes'
  -- world holding none of their rows, and so the lane's.
  lane-timer : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n}
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j)))
             → ∀ {τ} → W LH (sub-at xo l) τ → rootOf y ≡ τ → nameOf (y ⊕ [ sub LS.J ]) ≡ n
             → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)
  lane-timer rx₀ r₁ {y} {a} {j} mt {n} bk {Q} xo l {τ} wτ rt nq with begin-src (run-prefix rx₀ (run-prefix (rx₀ ++ r₁) mt)) bk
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
  lane-began : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → ¬ rootOf y ≡ rootOf (sub-at xo l)
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
             → Σ Row λ u → u ∈ rx₀ × LaneEmit Q u (instEmit (mark begin) n)
  lane-began rx₀ r₁ {y} mt d bk xo l ns nx nq with from (lane-reads xo l)
  ... | f-root _ iy         = ⊥-elim (ns (cong (_∙ []) iy))
  ... | f-timer w iy        = lane-timer rx₀ r₁ mt bk xo l (w-map bh-lh w) (cong (_∙ []) iy) nq
  ... | f-hot hh _ _ hy iy  = ⊥-elim (origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) o-lane hh
                                (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy) nx nq)

  postulate
    -- A LANE ROW IN ITS SUBSCRIPTION'S INSTANT, ONE THE OUTER'S OWN TIMER
    -- OPENS AND THE OUTER HAS A ROW OF, FOLLOWS AN OUTER BEGIN OF IT,
    -- outside the exempt instants: an outer value of the instant subscribed
    -- the lane, or a lane ending in it that met it the same way.
    lane-sub-leads : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Q a y x} → (y ⊕ [ sub LS.J ] , out (Ln x)) ∈ rx₀
                   → (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → sub-at xo l ⊑ y → instantOf y ≡ instantOf (sub-at xo l)
                   → ∀ {t e l′} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l′) → instantOf y ≡ cascade t e l′
                   → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l′ → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                   → Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y ⊕ [ sub LS.J ])))))) ∈ rx₀

    -- NO QUEUED LANE'S VALUE IN ITS BURST'S INSTANT, OF A DROPPED INSTANT,
    -- PAST THE DROP, outside the exempt instants: the route an ended lane
    -- handed it would be held at the drop.
    queued-dead : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
                → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
                → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
                → Sync (sub-at xo l) y → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥

  -- A LANE'S BEGIN IN AN INSTANT THE OUTER'S OWN TIMER OPENS, WHERE THE
  -- OUTER HAS A ROW, FOLLOWS AN OUTER BEGIN OF IT, outside the exempt
  -- instants.  The instant is shared only beneath the timer: a timer of
  -- the lane's world would lie over the outer's row, a binder's row of it
  -- under the outer's timer, and so the lane met it in its subscription.
  outer-leads : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {q n} → (q , out (Ln (instEmit (mark begin) n))) ∈ rx₀
              → ∀ {t e l} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l) → instantOf q ≡ cascade t e l
              → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l → ¬ ExI cs′ q
              → Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-leads rx₀ mx {q} {n} qi {t} {e} {l} w iq {r} σr ir nx with ∈-∃++ qi
  ... | xs , ys , eq with row-emit xs (subst (Met M) eq (run-prefix rx₀ mx))
  ...   | Q′ , a″ , y′ , xo′ , refl , l′ with from (lane-reads xo′ l′)
  ...     | f-root px iy =
    subst (λ n′ → Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) n′)))) ∈ rx₀)
      (sym (named (proj₁ (run-row∈ (run-prefix rx₀ mx) qi))))
      (lane-sub-leads rx₀ mx qi xo′ l′ px iy w (trans (sym (instant-⊕ y′ [ sub LS.J ])) iq) σr ir nx)
  ...     | f-timer wτ iy =
    ⊥-elim (proj₂ (lane-ok xo′ l′) (inj₂ (inj₁ (_ , σr))) (w-map bh-lh wτ)
             (⊑-inside (under-root r (trans ir (trans (sym (trans (sym (instant-⊕ y′ [ sub LS.J ])) iq)) iy)))))
  ...     | f-hot {h} hh _ _ _ iy =
    ⊥-elim (proj₂ ok-o (inj₂ (bh-env hh)) (w-map ho-h w) (⊑-inside (under-root h (trans (sym iy) (trans (sym (instant-⊕ y′ [ sub LS.J ])) iq)))))

  -- AN INSTANT THE OUTER'S OWN TIMER OPENS, THE SCAN BEGAN BEFORE THE
  -- DROP, THE OUTER BEGAN THERE: the scan's begin is a source row of the
  -- instant, the outer's, never the closer's, or a lane's that follows one.
  outer-own : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {t e l} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l) → nm (cascade t e l ∙ []) ≡ n → ¬ ExI cs′ (cascade t e l ∙ [])
            → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l
            → Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-own rx₀ mx {n} bk {t} {e} {l} w nt nx σr ir with begin-src (run-prefix rx₀ mx) bk
  ... | _ , b , qi = go b qi (proj₁ (run-row∈ (run-prefix rx₀ mx) qi))
    where
      go : ∀ b′ {q′} → (q′ , out (just (inj₁ (b′ , instEmit (mark begin) n)))) ∈ rx₀ → M q′ (out (just (inj₁ (b′ , instEmit (mark begin) n))))
         → Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
      go outerB qi′ _ = _ , qi′
      go closeB qi′ mq with close-sent mq
      ... | _ , _ , σc , _ with close-marks σc
      ...   | ()
      go laneB {q′} qi′ mq = outer-leads rx₀ mx qi′ w it σr ir (λ x → nx (exI-root (cong (_∙ []) it) x))
        where
          it : instantOf q′ ≡ cascade t e l
          it = name-inst {q′} {cascade t e l ∙ []} (trans (sym (named mq)) (sym nt))

  -- WHERE AN OUTER VALUE PAST THE DROP BEGAN ITS INSTANT: before the
  -- drop.  The instant comes to the outer's world from its subscription,
  -- exempt; its trigger's end, exempt; a timer of the world; or a
  -- binder's row, which a tracker would hold at the drop.
  outer-origin : ∀ rx₀ r₁ {r₂ r a n′} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ∷ r₂)
              → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → σ₁ r (out (instEmit (value a) n′)) → nameOf r ≡ n → ¬ ExI cs′ r
              → Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-origin rx₀ r₁ {r₂} {r} mx d bk σr nq nx with from (outer-reads (proj₁ σr))
  ... | f-root _ iy = ⊥-elim (nx (pastI (pastI (pastI (atI (cong (_∙ []) (trans iy (instant-⊕ c [ ix 1 ]))))))))
  ... | f-timer w iy = outer-own rx₀ mx bk w (trans (cong (λ i → nm (i ∙ [])) (sym iy)) nq) (λ x → nx (exI-root (cong (_∙ []) (sym iy)) x)) σr iy
  ... | f-hot (inj₁ (_ , s₀)) _ _ _ iy =
    ⊥-elim (nx (pastI (pastI (pastI (pastI (atI (trans (cong (_∙ []) iy) (trans (empty-at m env (p ⊕ [ ix 1 ]) (proj₁ s₀)) (rootOf-ext p [ ix 1 ])))))))))
  ... | f-hot (inj₂ bh) _ _ hy iy =
    ⊥-elim (origin-held rx₀ mx d bk (∈-++⁺ʳ r₁ (here refl)) o-outer bh (⊑-trans hy (⊑-snoc⁺ r)) (trans (instant-⊕ r [ sub OS.J ]) iy)
              (λ x → nx (exI-root (rootOf-ext r [ sub OS.J ]) x)) (trans (cong nm (rootOf-ext r [ sub OS.J ])) nq))

  -- The outer's exemptions are the source's.
  exI-up : ∀ {y} → ExI ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y → ExI cs′ y
  exI-up (atI e)           = pastI (pastI (pastI (atI (trans e (rootOf-ext c [ ix 1 ])))))
  exI-up (pastI (atI e))   = pastI (pastI (pastI (pastI (atI e))))
  exI-up (pastI (pastI x)) = pastI (pastI (pastI (pastI (pastI x))))

  -- AN OUTER BEGIN OF AN INSTANT AT THE DROP, AND A VALUE OF IT PAST:
  -- the outer's count at the drop names the instant, every begin past the
  -- first lying inside it, and holds a route of it, a dead one keeping the
  -- value from opening.
  begun : ∀ {rs₀ rs₁ r a j} → Met σ₁ (rs₀ ++ rs₁ ++ [ (r , out (instEmit (value a) j)) ]) → ∀ {x₀ n}
        → (x₀ , out (instEmit (mark begin) n)) ∈ rs₀ → nameOf r ≡ n → ¬ ExI cs′ r
        → Σ ℕ λ k → cnt rs₀ ≡ (n , suc k)
  begun {rs₁ = rs₁} {r} {a} {j} rσ {x₀} {n} xi nq nx with ∈-∃++ xi
  ... | u , v , refl = decide (cnt (u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v)) nm₀ z₀
    where
      rs₀ : List (Pos × Ev (IE A))
      rs₀ = u ++ (x₀ , out (instEmit (mark begin) n)) ∷ v

      σx : σ₁ x₀ (out (instEmit (mark begin) n))
      σx = proj₁ (run-row∈ rσ (∈-++⁺ˡ xi))

      nx₀ : n ≡ nameOf x₀
      nx₀ = Held.named H₁ (proj₁ σx)

      ir : instantOf r ≡ instantOf x₀
      ir = name-inst {r} {x₀} (trans nq nx₀)

      rσ′ : Met σ₁ ((rs₀ ++ rs₁) ++ (r , out (instEmit (value a) j)) ∷ [])
      rσ′ = subst (Met σ₁) (sym (++-assoc rs₀ rs₁ _)) rσ

      rσu : Met σ₁ (u ++ (x₀ , out (instEmit (mark begin) n)) ∷ (v ++ rs₁ ++ [ (r , out (instEmit (value a) j)) ]))
      rσu = subst (Met σ₁) (++-assoc u _ (rs₁ ++ _)) rσ

      bg : ∀ {m} → instEmit (mark begin) m ∈ values v → m ≡ n
      bg {m} i with values-∈ v i
      ... | f , fi =
        let xf = run-in-order u rσu (∈-++⁺ˡ fi)
            fr = run-before (rs₀ ++ rs₁) rσ′ (∈-++⁺ˡ (∈-++⁺ʳ u (there fi)))
            fx = sandwich {x₀} {f} {r} xf fr ir
            σf = proj₁ (run-row∈ rσ (∈-++⁺ˡ (∈-++⁺ʳ u (there fi))))
        in trans (Held.named H₁ (proj₁ σf)) (trans (cong (λ i′ → nm (i′ ∙ [])) fx) (sym nx₀))

      nm₀ : proj₁ (cnt rs₀) ≡ n
      nm₀ = subst (λ c′ → proj₁ c′ ≡ n) (sym (from-++ r₀ u ((x₀ , out (instEmit (mark begin) n)) ∷ v)))
              (name-fold {A} (values v) _ (begin-nm {A} (cnt u) (instEmit (mark begin) n) refl) bg)

      z₀ : proj₂ (cnt rs₀) ≡ 0 → ⊥
      z₀ z = Held.shut H₁ (σ₁-run rσ) rs₀ (rs₁ ++ [ (r , out (instEmit (value a) j)) ]) refl z
               (subst (λ n′ → (x₀ , out (instEmit (mark begin) n′)) ∈ rs₀) (sym nm₀) xi)
               (∈-++⁺ʳ rs₁ (here refl)) (cong (_∙ []) ir) (λ x → nx (exI-up x))

      decide : ∀ c′ → proj₁ c′ ≡ n → (proj₂ c′ ≡ 0 → ⊥) → Σ ℕ λ k → c′ ≡ (n , suc k)
      decide (_ , 0)     _    z = ⊥-elim (z refl)
      decide (_ , suc k) refl _ = k , refl

  -- The outer's run through the value, cut at the drop.
  across : ∀ rx₀ r₁ {r₂ r a n′} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ∷ r₂)
         → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
         → σ₁ r (out (instEmit (value a) n′)) → nameOf r ≡ n → ¬ ExI cs′ r
         → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀
         → ∀ {rsA} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ])) rsA → Met σ₁ rsA
         → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  across rx₀ r₁ {r₂} {r} {a} {n′} mx d bk σr nq nx {rs₀} pr₀ rσ₀ prA rσA with bproj-++ rx₀ prA
  ...   | rsa , rsb , refl , pa , pb with bproj-snoc r₁ pb
  ...     | rs₁ , y , x , pm , refl , qy , _ with ⊕-injˡ r y qy
  ...       | refl with bproj-det (λ {y} {e} {e′} s s′ → InvAt.func I₁ (proj₁ s) (proj₁ s′)) pa pr₀ refl (λ i → proj₁ (run-row∈ rσA (∈-++⁺ˡ i))) (λ i → proj₁ (run-row∈ rσ₀ i))
  ...         | refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rσA (∈-++⁺ʳ rs₀ (∈-++⁺ʳ rs₁ (here refl)))))) (proj₁ σr)
  ...           | refl with outer-origin rx₀ r₁ mx d bk σr nq nx
  ...             | w , wi with bproj-in pr₀ wi
  ...               | y₀ , x₀ , _ , eq , x₀i with open-begin {A} {B} (sym eq)
  ...                 | refl = subst (λ n′′ → Σ ℕ λ k → cnt rs₀ ≡ (n′′ , suc k)) (sym nq) (begun rσA x₀i nq nx)

  -- AN OUTER VALUE OF A DROPPED INSTANT OPENING PAST THE DROP, outside
  -- the exempt instants, HAD ITS INSTANT HELD BY THE OUTER AT THE DROP:
  -- the outer's count at the value holds it, and rose there from the
  -- drop's only by a begin of it.
  outer-across : ∀ rx₀ r₁ {r₂ r a n′} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ∷ r₂)
               → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
               → σ₁ r (out (instEmit (value a) n′)) → nameOf r ≡ n → ¬ ExI cs′ r
               → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀ → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  outer-across rx₀ r₁ {r₂} {r} {a} {n′} mx d bk σr nq nx {rs₀} pr₀ rσ₀ =
    let (_ , prA , rσA , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ]))) (src-op tk env′ m) (run-prefix (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ]))
                                (subst (Met M) (trans (cong (rx₀ ++_) (sym (++-assoc r₁ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ] r₂))) (sym (++-assoc rx₀ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , instEmit (mark outerOpen) n′)))) ]) r₂))) mx)))
    in across rx₀ r₁ mx d bk σr nq nx pr₀ rσ₀ prA rσA

  -- NO OUTER VALUE OF A DROPPED INSTANT OPENS PAST THE DROP, outside the
  -- exempt instants: the outer's count at the drop holds its instant, and
  -- the scan's outer counter with it.
  outer-dead : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {q b n′} → (q , out (just (inj₁ (b , instEmit (mark outerOpen) n′)))) ∈ rest → nameOf q ≡ n → ¬ ExI cs′ q → ⊥
  outer-dead rx₀ {rest} mx d bk oi nq nx with open-row mx (∈-++⁺ʳ rx₀ oi) | ∈-∃++ oi
  ... | r , a , _ , σr , refl , refl , refl | r₁′ , r₂′ , refl =
    let (rs₀ , pr₀ , rσ₀ , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing rx₀) (src-op tk env′ m) (run-prefix rx₀ mx))
        Jr = rootOf-ext r [ sub OS.J ]
        (kk , cov) = outer-across rx₀ r₁′ mx d bk σr (trans (cong nm (sym Jr)) nq) (λ e → nx (exI-root (sym Jr) e)) pr₀ rσ₀
        (_ , k , o) = outer-held-at rx₀ ⊤ mx q bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) nod rs₀ pr₀
                        (trans cov (cong (_, suc kk) (cong nm (sym Jr))))
    in 0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d)))) (cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o))
    where
      S = St rx₀
      q = r ⊕ [ sub OS.J ]

      mx′ : Met M ((rx₀ ++ r₁′) ++ (q , out (just (inj₁ (outerB , instEmit (mark outerOpen) _)))) ∷ r₂′)
      mx′ = subst (Met M) (sym (++-assoc rx₀ r₁′ _)) mx

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ q
      bz i = met-before (rx₀ ++ r₁′) mx′ (∈-++⁺ˡ i)

      nod : ∀ {k′ n″} → M k′ (out (just (inj₁ (closeB , instEmit (mark outerDone) n″)))) → k′ ≺ q → instantOf k′ ≡ instantOf q → ⊥
      nod {k′} mk kq _ = ≺-absurd {k′} {q} kq (outer-before-done (proj₁ (run-row∈ mx′ (∈-++⁺ʳ (rx₀ ++ r₁′) (here refl)))) mk)

      0≢suc : ∀ {j} → 0 ≡ suc j → ⊥
      0≢suc ()

  -- NO LANE'S VALUE IN ITS SUBSCRIBE BURST, OF A DROPPED INSTANT, PAST THE
  -- DROP, outside the exempt instants: the outer value that subscribed it
  -- opened before the drop, holding its route there, or past it.
  burst-sync : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → Sync (sub-at xo l) y
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  burst-sync rx₀ r₁ mt d bk {Q} xo l sy nx nq with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | no nq′ = queued-dead rx₀ r₁ mt d bk xo l nq′ sy nx nq
  burst-sync rx₀ r₁ {y} {a} {j} {r₂} mt d bk xo l sy nx nq | yes sq with ro-row xo
  ...   | r , _ , _ , refl = room-opened (rx₀ ++ r₁) mt xo l sq sy λ oa → split (++⁻ rx₀ oa)
    where
      Z = y ⊕ [ sub LS.J ]

      mx : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln (instEmit (value a) j))) ∷ r₂))
      mx = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      0≢suc : ∀ {k} → 0 ≡ suc k → ⊥
      0≢suc ()

      Zr : rootOf Z ≡ rootOf r
      Zr = trans (cong rootOf (proj₂ (room-at xo l sq sy)))
             (trans (rootOf-ext (ro-at r) (ix 1 ∷ proj₁ (room-at xo l sq sy))) (rootOf-ext r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ [])))

      split : Any (OpenMark (ro-at r)) rx₀ ⊎ Any (OpenMark (ro-at r)) r₁ → ⊥
      split (inj₁ oa₀) = 0≢suc (trans (sym (proj₁ (proj₂ (proj₂ d))))
                           (proj₂ (room-tot rx₀ ⊤ mx xo l sq sy bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) (λ e → nx (ex-exI e)) oa₀)))
      split (inj₂ oa₁) with find oa₁
      ... | _ , xi , (_ , r′ , _ , _ , eq , refl) with ro-inj r r′ eq
      ...   | refl =
        let Jr = rootOf-ext r [ sub OS.J ]
        in outer-dead rx₀ mx d bk (∈-++⁺ˡ xi) (trans (cong nm (trans Jr (sym Zr))) nq) (λ e → nx (exI-root (trans Jr (sym Zr)) e))

  -- NO LANE'S VALUE IN ITS BURST'S INSTANT, OF A DROPPED INSTANT, PAST
  -- THE DROP, outside the exempt instants: a row of the instant the lane
  -- reads is its subscribe burst's, a binder's (`origin-held`), or a
  -- timer's, which fires past the subscription's instant.
  burst-dead : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → rootOf y ≡ rootOf (sub-at xo l)
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  burst-dead rx₀ r₁ {y} mt d bk xo l ry nx nq with from (lane-reads xo l)
  ... | f-root px _         = burst-sync rx₀ r₁ mt d bk xo l (⊑-inside px , ry) nx nq
  ... | f-timer w iy        = timer-later w (trans (sym ry) (cong (_∙ []) iy))
  ... | f-hot hh _ _ hy iy  = origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) o-lane hh
                                (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy) nx nq

  -- A LANE'S DEAD INSTANT STAYS DEAD, exempt for its burst's instant: its
  -- program's does.
  lane-shut : ∀ {q a k e} (xo : RO q (out a)) (l : RV.Lane op q a k e) → ∀ {rs} → Met (RV.Lane op q a) rs → ∀ r₁ r₂ → rs ≡ r₁ ++ r₂
            → proj₂ (cnt r₁) ≡ 0 → ∀ {x} → (x , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
            → ∀ {y b j} → (y , out (instEmit (value b) j)) ∈ r₂ → rootOf y ≡ rootOf x → ¬ rootOf y ≡ rootOf (sub-at xo l) → ¬ ExI cs y → ⊥
  lane-shut xo l {rs} m r₁ r₂ eq z bq vy iq ns nx with ∈-∃++ vy
  ... | r₂a , r₂b , refl =
    Counts.sht (lane-counts-own xo l) r₁ r₂a (pre (r₁ ++ r₂a) r₂b (subst (Met _) (trans eq (sym (++-assoc r₁ r₂a _))) m)) z bq iq [ ns , nx ]′

  -- A LANE READ PAST ITS BURST, PAST THE DROP, HELD ITS ROUTE AT THE
  -- DROP: it began the instant before the drop, so its count there names
  -- it, and a count it had stopped would leave the value dead.
  lane-kept : ∀ rx₀ r₁ {y a j r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (value a) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out (instEmit (value a) j))) → ¬ rootOf y ≡ rootOf (sub-at xo l)
            → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
            → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  lane-kept rx₀ r₁ {y} {a} {j} {r₂} mt d bk {Q} {a′} xo l ns nx nq {c₀} oc₀ with lane-began rx₀ r₁ mt d bk xo l ns nx nq
  ... | u , ui , leb@(_ , yb , _ , refl , _) = live₀ , trans nm₀ nq , nz
    where
      Z = y ⊕ [ sub LS.J ]

      mw : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln (instEmit (value a) j))) ∷ r₂))
      mw = subst (Met M) (++-assoc rx₀ r₁ _) mt

      bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ Z
      bz i = met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)

      open Named rx₀ mw Z bz Q using (name-at; begin-in)

      leZ : LaneEmit Q u (instEmit (mark begin) (nameOf Z))
      leZ = subst (λ m → LaneEmit Q u (instEmit (mark begin) m)) (sym nq) leb

      nm₀ : proj₁ c₀ ≡ nameOf Z
      nm₀ = name-at oc₀ [] (++-identityʳ rx₀) (u , ui , leZ)

      ley : LaneEmit Q (Z , out (Ln (instEmit (value a) j))) (instEmit (value a) j)
      ley = a′ , y , xo , refl , l

      live₀ : AC.Live [] rx₀ Q
      live₀ with ∈-∃++ ui
      ... | xs , ys , eq =
        let (own , si , _ , _) = emit-live rx₀ mw xs u ys eq leb
        in own , subst (λ z → AC.StartIn [] z Q) (sym eq) (++⁺ˡ si) , (λ dn → done-final (rx₀ ++ r₁) mt ley (++⁺ˡ dn)) ,
           λ (a₁ , b₁ , e , sa , cb) → cut-final (rx₀ ++ r₁) mt ley (a₁ , b₁ ++ r₁ , trans (cong (_++ r₁) e) (++-assoc a₁ b₁ r₁) , sa , ++⁺ˡ cb)

      rt : rootOf y ≡ rootOf yb
      rt = cong (_∙ []) (trans (sym (instant-⊕ y [ sub LS.J ])) (trans (sym (begin-in ui leZ)) (instant-⊕ yb [ sub LS.J ])))

      nz : ¬ proj₂ c₀ ≡ 0
      nz z = ext oc₀ r₁ λ (c₁ , oc₁ , ws , eq) →
        lane-shut xo l (own-snoc (rx₀ ++ r₁) mt xo oc₁ ley) (lane-rows oc₀) (ws ++ [ (y , out (instEmit (value a) j)) ])
          (trans (cong (_++ [ (y , out (instEmit (value a) j)) ]) eq) (++-assoc (lane-rows oc₀) ws _))
          (trans (cong proj₂ (cnt-lane oc₀)) z)
          (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ lane-rows oc₀) (sym (trans (cong proj₁ (cnt-lane oc₀)) (trans nm₀ nq)))
            (in-rows′ oc₀ ui leb))
          (∈-++⁺ʳ ws (here refl)) rt ns
          (λ ex → nx (pastI (pastI (pastI (pastI (pastI (exI-ext [ sub LS.J ] ex)))))))

  -- A lane's value of the dropped instant past the drop.
  dead-row : ∀ rx₀ r₁ {q b j r₂} → Met M ((rx₀ ++ r₁) ++ (q , out (Ln (instEmit (value b) j))) ∷ r₂) → ∀ {n} → Dry (St rx₀) n
           → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀ → nameOf q ≡ n → ¬ ExI cs′ q → ⊥
  dead-row rx₀ r₁ {r₂ = r₂} mt d bk nq nx with row-emit (rx₀ ++ r₁) mt
  ... | Q , a , y , xo , refl , l with rootOf y ≟ᵖ rootOf (sub-at xo l)
  ...   | yes ry = burst-dead rx₀ r₁ mt d bk xo l ry nx nq
  ...   | no ns  = oc-total Q rx₀ λ (c₀ , oc₀) →
          let (lv , cn , nz) = lane-kept rx₀ r₁ mt d bk xo l ns nx nq oc₀
              (z , w , eq) = nonnil r₁ (y ⊕ [ sub LS.J ] , _) r₂
              (_ , sp , t0 , _) = d
              mx₀ = subst (Met M) (trans (++-assoc rx₀ r₁ _) (cong (rx₀ ++_) eq)) mt
          in lanes-floor-at rx₀ {proj₁ z} {proj₂ z} {w} ⊤ mx₀ (y ⊕ [ sub LS.J ])
               (λ i → met-before (rx₀ ++ r₁) mt (∈-++⁺ˡ i)) lv oc₀ (trans cn (sym nq)) nz (λ _ _ → tt) (λ _ → sp)
               (lanes-of {St rx₀} t0)

  -- DEAD PAST THE LAST DROP: where the scan, at its live instant, has
  -- stopped its last counted route finding no connect in scope holding
  -- the instant, having begun it, no lane's value of the instant follows
  -- outside the exempt bursts.
  dead-drop : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {y a j} → (y , out (just (inj₁ (laneB , instEmit (value a) j)))) ∈ rest → nameOf y ≡ n → ¬ ExI cs′ y → ⊥
  dead-drop rx₀ mx d bk vy ny nx with ∈-∃++ vy
  ... | r₁ , r₂ , refl = dead-row rx₀ r₁ (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) d bk ny nx
