{-# OPTIONS --guardedness #-}

-- NO LANE'S VALUE OF A DROPPED INSTANT PAST THE DROP (`dead-drop`): a
-- lane's value read in its subscribe burst finds the outer value that
-- subscribed it holding its route at the drop or opened past it
-- (`burst-sync`); read past its burst, its lane held the route at the drop
-- (`lane-kept`), which the lanes counter keeps.
module simultaneous.LaneDrop where


import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ; ++⁻)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; connected)
open import denotation.Position using (Pos; Path; root; _≟ᵖ_; ix; sub; _⊕_; _∙_; cascade; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; Ev; out; end; skip; pin; enter; hot; _≺_; _≼_; Proper)
open import denotation.Laws.Count using (em)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; ok-step; Lawful; ⊕-injˡ; W; Disj; _⊑_; ⊑-inside; InvD; InvAt; _∪ʰ_;
  inv-widen; ⊑-trans; ⊑-snoc⁺; inside-⊑)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.InvReads using (inv-evʳ; inv-iff; lane-r; lsrc-reads; src-reads; extᵛ)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB; closeB; Flat)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; outerOpen; laneStart; outerDone; completed; valuesOf)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; Ex; ExI; atI; pastI; exI-ext; ex-exI; cnt; nameOf; nm; nm-inst; Sync; cl-end)
open import simultaneous.AnnHolds using (Vis; between; unflat; module Holds)
open import simultaneous.HeldReader using (sub-exI; ∈-exI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Counts using (Counts; pre; Shuts; s-value; s-done; counts-held)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh; Bound; Ann)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.HeldComb using (ev; init; past; outRows; laid-in; laid; from-++)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.RealView using (lane-at)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot; w-map)
open import simultaneous.LaneTimer using (lane-lead)
open import denotation.Laws.Rejoined using (lower)
open import simultaneous.Project using (run-prefix)
open import simultaneous.CombSent using (src-op)
open import simultaneous.FlatLanes using (BProj; module BProj)
open import simultaneous.ScanAbove using (bproj-snoc)
open import denotation.Read using (Run)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after) renaming (run-row to run-row∈)
open import simultaneous.FlatDrop using (Dry)
open import simultaneous.ScanLive using (LastIn; NoJ; last-holds; holds-at)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.HeldSrc using (module CombSrc; open-mark)
open import simultaneous.HeldLanes using (module CombLanes; bproj-memʰ)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.LaneTot using (module LaneTot; bproj-in; bproj-out)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.HeldJoin using (cnt-begin)
open import denotation.Laws.Worlds using (⊕-assoc)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.TrackShows using (Jt; pos)
open import simultaneous.HeldRead using (Rl)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.ColdRuns using (values-∈)
open import simultaneous.HeldBurst using (sandwich)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.FlatHeld using (past-app)
open import simultaneous.HeldKeep using (spent-on) renaming (Named to NamedRows)
open import Data.Bool.Properties using (¬-not)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-trans; ≼-or-≻; ≼-split; ≺-ext; ≺-absurd)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (suc-injective)
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input; react)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

open import simultaneous.LaneHelp using (cnt-stable; Binders; begin-nm; binder; binders; bproj-++; bproj-det; empty-at; exI-root; name-fold; nm-count; nonnil; open-begin; run-in-order; timer-later)

open import simultaneous.LaneDead using (module LaneDead)

module LaneDrop (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Tt; Tr; track-row; IAn; Td; module ReportPast)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH; Hand; module Hand; queued-hand; module Base)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

  -- A begin the outer's projection holds is the outer's row the source met.
  ob-out : ∀ {xs rs} → BProj outerB (opening {A} {B}) OS.J xs rs → ∀ {q₁ N} → (q₁ , out (instEmit (mark begin) N)) ∈ rs
         → Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) N)))) ∈ xs
  ob-out pr bi with bproj-out pr bi
  ... | _ , refl , i = _ , i

  -- A LANE ROW IN ITS SUBSCRIPTION'S INSTANT, ONE THE OUTER'S OWN TIMER
  -- OPENS AND THE OUTER HAS A ROW OF, FOLLOWS AN OUTER BEGIN OF IT,
  -- outside the exempt instants.  A lane subscribed at its value had the
  -- value's open met first, and the outer's count there holds the
  -- instant, from a begin of it; a queued one subscribes in no such instant.
  lane-sub-leads : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {Q a y x} → (y ⊕ [ sub LS.J ] , out (Ln x)) ∈ rx₀
                 → (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → sub-at xo l ⊑ y → instantOf y ≡ instantOf (sub-at xo l)
                 → ∀ {t e l′} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l′) → instantOf y ≡ cascade t e l′
                 → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l′ → ¬ ExI cs′ (y ⊕ [ sub LS.J ])
                 → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y ⊕ [ sub LS.J ])))))) ∈ rx₀
  lane-sub-leads rx₀ mx {Q} {a} {y} {x} qi xo l px iy w iw σr ir nx with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | no nq′ = ⊥-elim (queued-off xo l nq′ w (trans (sym iy) iw) σr ir)
  ... | yes sq with ∈-∃++ qi | ro-row xo
  ...   | xs , ys , refl | r′ , _ , σr′ , refl = λ κ → room-opened xs mx′ xo l sq sy λ oa → κ (lift (found oa))
    where
      Y : Pos
      Y = y ⊕ [ sub LS.J ]

      q₀ : Pos
      q₀ = p₀₀ ⊕ [ ix 1 ]

      sy : Sync (sub-at xo l) y
      sy = ⊑-inside px , cong (_∙ []) iy

      mx′ : Met M (xs ++ (Y , out (Ln x)) ∷ (ys ++ _))
      mx′ = subst (Met M) (++-assoc xs _ _) mx

      zs′ : Path
      zs′ = ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ (room-at xo l sq sy)

      Yr : Y ≡ r′ ⊕ (sub q₀ ∷ zs′)
      Yr = trans (proj₂ (room-at xo l sq sy)) (⊕-assoc r′ (sub q₀ ∷ ix 1 ∷ ix 0 ∷ []) (ix 1 ∷ proj₁ (room-at xo l sq sy)))

      found : Any (OpenMark (ro-at r′)) xs → Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf Y))))) ∈ xs
      found oa with OS.run′ (subst (λ d′ → Run (enter d′ P) nothing xs) (src-op tk env′ m) (run-prefix xs mx′))
      ... | rs , pr , rσ , _ with cv-in xs {Y = Y} σr′ (none-past-at xs σr′ (sub q₀ ∷ zs′ , Yr) (met-before xs mx′))
                                    (λ e′ → nx (ex-exI (subst (Ex cs′) (sym Yr) (ex-below (sub q₀ ∷ zs′) e′))))
                                    (trans (cong rootOf Yr) (rootOf-ext r′ (sub q₀ ∷ zs′))) oa pr rσ
      ...   | _ , cov with cnt-begin r₀ rs (cong proj₂ cov)
      ...     | inj₁ (q₁ , bi) = ob-out pr (subst (λ N → (q₁ , out (instEmit (mark begin) N)) ∈ rs) (cong proj₁ cov) bi)
      ...     | inj₂ (_ , _ , ())

      lift : (Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf Y))))) ∈ xs)
           → Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) (nameOf Y))))) ∈ (xs ++ (Y , out (Ln x)) ∷ ys)
      lift (w′ , i) = w′ , ∈-++⁺ˡ i

  -- A LANE'S BEGIN IN AN INSTANT THE OUTER'S OWN TIMER OPENS, WHERE THE
  -- OUTER HAS A ROW, FOLLOWS AN OUTER BEGIN OF IT, outside the exempt
  -- instants.  The instant is shared only beneath the timer: a timer of
  -- the lane's world would lie over the outer's row, a binder's row of it
  -- under the outer's timer, and so the lane met it in its subscription.
  outer-leads : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {q n} → (q , out (Ln (instEmit (mark begin) n))) ∈ rx₀
              → ∀ {t e l} → W HO (c ⊕ [ ix 1 ]) (fired t e ▸ l) → instantOf q ≡ cascade t e l
              → ∀ {r ev} → σ₁ r ev → instantOf r ≡ cascade t e l → ¬ ExI cs′ q
              → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-leads rx₀ mx {q} {n} qi {t} {e} {l} w iq {r} σr ir nx with ∈-∃++ qi
  ... | xs , ys , eq with row-emit xs (subst (Met M) eq (run-prefix rx₀ mx))
  ...   | Q′ , a″ , y′ , xo′ , refl , l′ with from (lane-reads xo′ l′)
  ...     | f-root px iy = λ κ →
    lane-sub-leads rx₀ mx qi xo′ l′ px iy w (trans (sym (instant-⊕ y′ [ sub LS.J ])) iq) σr ir nx λ (w′ , i) →
      κ (w′ , subst (λ n′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) n′)))) ∈ rx₀) (sym (named (proj₁ (run-row∈ (run-prefix rx₀ mx) qi)))) i)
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
            → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-own rx₀ mx {n} bk {t} {e} {l} w nt nx σr ir with begin-src (run-prefix rx₀ mx) bk
  ... | _ , b , qi = go b qi (proj₁ (run-row∈ (run-prefix rx₀ mx) qi))
    where
      go : ∀ b′ {q′} → (q′ , out (just (inj₁ (b′ , instEmit (mark begin) n)))) ∈ rx₀ → M q′ (out (just (inj₁ (b′ , instEmit (mark begin) n))))
         → ¬ ¬ Σ Pos λ w′ → (w′ , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
      go outerB qi′ _ = λ κ → κ (_ , qi′)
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
  outer-origin : ∀ rx₀ r₁ {r₂ Z e₀} → Met M (rx₀ ++ r₁ ++ (Z , e₀) ∷ r₂) → Opener e₀
              → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
              → ∀ {r e} → σ₁ r e → r ⊑ Z → nameOf r ≡ n → ¬ ExI cs′ r
              → ¬ ¬ Σ Pos λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx₀
  outer-origin rx₀ r₁ {r₂} {Z} mx oz d bk {r} σr (zs , rZ) nq nx with from (outer-reads (proj₁ σr))
  ... | f-root _ iy = ⊥-elim (nx (pastI (pastI (pastI (atI (cong (_∙ []) (trans iy (instant-⊕ c [ ix 1 ]))))))))
  ... | f-timer w iy = outer-own rx₀ mx bk w (trans (cong (λ i → nm (i ∙ [])) (sym iy)) nq) (λ x → nx (exI-root (cong (_∙ []) (sym iy)) x)) σr iy
  ... | f-hot (inj₁ (_ , s₀)) _ _ _ iy =
    ⊥-elim (nx (pastI (pastI (pastI (pastI (atI (trans (cong (_∙ []) iy) (trans (empty-at m env (p ⊕ [ ix 1 ]) (proj₁ s₀)) (rootOf-ext p [ ix 1 ])))))))))
  ... | f-hot (inj₂ bh) _ _ hy iy =
    ⊥-elim (origin-held rx₀ mx d bk (∈-++⁺ʳ r₁ (here refl)) oz bh (⊑-trans hy (zs , rZ)) (trans (trans (cong instantOf rZ) (instant-⊕ r zs)) iy)
              (λ x → nx (exI-root Zr x)) (trans (cong nm Zr) nq))
    where
      Zr : rootOf Z ≡ rootOf r
      Zr = trans (cong rootOf rZ) (rootOf-ext r zs)

  -- An outer begin the source met is one of the outer's own rows.
  begin-proj : ∀ {rx rs n} → BProj outerB (opening {A} {B}) OS.J rx rs → Σ Pos (λ w → (w , out (just (inj₁ (outerB , instEmit (mark begin) n)))) ∈ rx)
             → Σ Pos λ x₀ → (x₀ , out (instEmit (mark begin) n)) ∈ rs
  begin-proj pr (w , wi) with bproj-in pr wi
  ... | y₀ , x₀ , _ , eq , x₀i with open-begin {A} {B} (sym eq)
  ...   | refl = y₀ , x₀i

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

  -- The scan's view of an outer's closing row.
  opener : ∀ {v : IE A} → Shuts v → Opener (out (just (inj₁ (outerB , opening {A} {B} v))))
  opener s-value = o-outer
  opener s-done  = o-done

  -- The outer's run through the value, cut at the drop.
  across : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂)
         → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
         → Shuts v → σ₁ r (out v) → nameOf r ≡ n → ¬ ExI cs′ r
         → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀
         → ∀ {rsA} → BProj outerB (opening {A} {B}) OS.J (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ])) rsA → Met σ₁ rsA
         → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  across rx₀ r₁ {r₂} {r} {v} mx d bk sv σr nq nx {rs₀} pr₀ rσ₀ prA rσA with bproj-++ rx₀ prA
  ...   | rsa , rsb , refl , pa , pb with bproj-snoc r₁ pb
  ...     | rs₁ , y , x , pm , refl , qy , _ with ⊕-injˡ r y qy
  ...       | refl with bproj-det (λ {y} {e} {e′} s s′ → InvAt.func I₁ (proj₁ s) (proj₁ s′)) pa pr₀ refl (λ i → proj₁ (run-row∈ rσA (∈-++⁺ˡ i))) (λ i → proj₁ (run-row∈ rσ₀ i))
  ...         | refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rσA (∈-++⁺ʳ rs₀ (∈-++⁺ʳ rs₁ (here refl)))))) (proj₁ σr)
  ...           | refl = cnt-stable (cnt rs₀) (nameOf r) λ κ → outer-origin rx₀ r₁ mx (opener sv) d bk σr (⊑-snoc⁺ r) nq nx λ ob →
                    κ (subst (λ n′′ → Σ ℕ λ k → cnt rs₀ ≡ (n′′ , suc k)) (sym nq) (begun rσA (or-sh sv) (proj₂ (begin-proj pr₀ ob)) nq nx))

  -- AN OUTER VALUE OF A DROPPED INSTANT OPENING PAST THE DROP, outside
  -- the exempt instants, HAD ITS INSTANT HELD BY THE OUTER AT THE DROP:
  -- the outer's count at the value holds it, and rose there from the
  -- drop's only by a begin of it.
  outer-across : ∀ rx₀ r₁ {r₂ r v} → Met M (rx₀ ++ r₁ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂)
               → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
               → Shuts v → σ₁ r (out v) → nameOf r ≡ n → ¬ ExI cs′ r
               → ∀ {rs₀} → BProj outerB (opening {A} {B}) OS.J rx₀ rs₀ → Met σ₁ rs₀ → Σ ℕ λ k → cnt rs₀ ≡ (nameOf r , suc k)
  outer-across rx₀ r₁ {r₂} {r} {v} mx d bk sv σr nq nx {rs₀} pr₀ rσ₀ =
    let (_ , prA , rσA , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))) (src-op tk env′ m) (run-prefix (rx₀ ++ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]))
                                (subst (Met M) (trans (cong (rx₀ ++_) (sym (++-assoc r₁ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ] r₂))) (sym (++-assoc rx₀ (r₁ ++ [ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ]) r₂))) mx)))
    in across rx₀ r₁ mx d bk sv σr nq nx pr₀ rσ₀ prA rσA

  -- An outer completion the source met is the outer's own.
  done-row : ∀ {rx} → Met M rx → ∀ {k n} → (k , out (just (inj₁ (outerB , instEmit (mark completed) n)))) ∈ rx
           → Σ Pos λ c → σ₁ c (out (instEmit (mark completed) n)) × k ≡ c ⊕ [ sub OS.J ]
  done-row {rx} mt i =
    let (rs , pr , run , _) = OS.run′ (subst (λ d → Run (enter d P) nothing rx) (src-op tk env′ m) mt)
        (c′ , x , k≡ , j , hx) = bproj-memʰ pr i
    in c′ , subst (λ x′ → σ₁ c′ (out x′)) (open-mark hx (λ ())) (proj₁ (run-row∈ run j)) , k≡

  -- NO OUTER CLOSING ROW OF A DROPPED INSTANT PAST THE DROP, outside the
  -- exempt instants: the outer's count at the drop holds its instant, and
  -- the scan's outer counter with it.
  outer-row-dead : ∀ rx₀ r₁′ {r₂′ r v} → Met M (rx₀ ++ r₁′ ++ (r ⊕ [ sub OS.J ] , out (just (inj₁ (outerB , opening {A} {B} v)))) ∷ r₂′)
                 → ∀ {n} → Dry (St rx₀) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
                 → Shuts v → σ₁ r (out v) → nameOf (r ⊕ [ sub OS.J ]) ≡ n → ¬ ExI cs′ (r ⊕ [ sub OS.J ]) → ⊥
  outer-row-dead rx₀ r₁′ {r₂′} {r} mx d bk sv σr nq nx =
    let (rs₀ , pr₀ , rσ₀ , _) = OS.run′ (subst (λ d′ → Run (enter d′ P) nothing rx₀) (src-op tk env′ m) (run-prefix rx₀ mx))
        Jr = rootOf-ext r [ sub OS.J ]
        (kk , cov) = outer-across rx₀ r₁′ mx d bk sv σr (trans (cong nm (sym Jr)) nq) (λ e → nx (exI-root (sym Jr) e)) pr₀ rσ₀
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

  -- NO OUTER VALUE OF A DROPPED INSTANT OPENS PAST THE DROP.
  outer-dead : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {q b n′} → (q , out (just (inj₁ (b , instEmit (mark outerOpen) n′)))) ∈ rest → nameOf q ≡ n → ¬ ExI cs′ q → ⊥
  outer-dead rx₀ mx d bk oi nq nx with open-row mx (∈-++⁺ʳ rx₀ oi) | ∈-∃++ oi
  ... | _ , _ , _ , σr , refl , refl , refl | r₁′ , _ , refl = outer-row-dead rx₀ r₁′ mx d bk s-value σr nq nx

  -- NO LANE'S VALUE IN ITS SUBSCRIBE BURST, OF A DROPPED INSTANT, PAST THE
  -- DROP, outside the exempt instants: the outer value that subscribed it
  -- opened before the drop, holding its route there, or past it.
  burst-sync : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Sync (sub-at xo l) y
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  burst-sync rx₀ r₁ mt lr d bk {Q} xo l sy nx nq with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | no nq′ = queued-dead rx₀ r₁ mt lr d bk xo l nq′ sy nx nq
  burst-sync rx₀ r₁ {y} {x} {r₂} mt lr d bk xo l sy nx nq | yes sq with ro-row xo
  ...   | r , _ , _ , refl = room-opened (rx₀ ++ r₁) mt xo l sq sy λ oa → split (++⁻ rx₀ oa)
    where
      Z = y ⊕ [ sub LS.J ]

      mx : Met M (rx₀ ++ (r₁ ++ (Z , out (Ln x)) ∷ r₂))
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
  burst-dead : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
             → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
             → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → rootOf y ≡ rootOf (sub-at xo l)
             → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n → ⊥
  burst-dead rx₀ r₁ {y} mt lr d bk xo l ry nx nq with from (lane-reads xo l)
  ... | f-root px _         = burst-sync rx₀ r₁ mt lr d bk xo l (⊑-inside px , ry) nx nq
  ... | f-timer w iy        = timer-later w (trans (sym ry) (cong (_∙ []) iy))
  ... | f-hot hh _ _ hy iy  = origin-held rx₀ (subst (Met M) (++-assoc rx₀ r₁ _) mt) d bk (∈-++⁺ʳ r₁ (here refl)) (o-lane lr) hh
                                (⊑-trans hy (⊑-snoc⁺ y)) (trans (instant-⊕ y [ sub LS.J ]) iy) nx nq

  -- A LANE READ PAST ITS BURST, PAST THE DROP, HELD ITS ROUTE AT THE
  -- DROP: it began the instant before the drop, and its program never
  -- meets a value of an instant it has shut.
  lane-kept : ∀ rx₀ r₁ {y x r₂} → Met M ((rx₀ ++ r₁) ++ (y ⊕ [ sub LS.J ] , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {Q a′} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → ¬ rootOf y ≡ rootOf (sub-at xo l)
            → ¬ ExI cs′ (y ⊕ [ sub LS.J ]) → nameOf (y ⊕ [ sub LS.J ]) ≡ n
            → ∀ {c₀} → OC Q rx₀ c₀ → AC.Live [] rx₀ Q × proj₁ c₀ ≡ n × ¬ proj₂ c₀ ≡ 0
  lane-kept rx₀ r₁ {y} mt lr d bk xo l ns nx nq =
    let (_ , ui , leb) = lane-began rx₀ r₁ mt lr d bk xo l ns nx nq
    in kept-at rx₀ r₁ mt nq xo l ui leb λ rs₁ rs₂ m z bq iq →
         lane-row-shut lr xo l ns (λ ex → nx (pastI (pastI (pastI (pastI (pastI (exI-ext [ sub LS.J ] ex))))))) rs₁ rs₂ m z bq iq

  -- A lane's value of the dropped instant past the drop.
  dead-row : ∀ rx₀ r₁ {q x r₂} → Met M ((rx₀ ++ r₁) ++ (q , out (Ln x)) ∷ r₂) → LRow x → ∀ {n} → Dry (St rx₀) n
           → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀ → nameOf q ≡ n → ¬ ExI cs′ q → ⊥
  dead-row rx₀ r₁ {r₂ = r₂} mt lr d bk nq nx with row-emit (rx₀ ++ r₁) mt
  ... | Q , a , y , xo , refl , l with rootOf y ≟ᵖ rootOf (sub-at xo l)
  ...   | yes ry = burst-dead rx₀ r₁ mt lr d bk xo l ry nx nq
  ...   | no ns  = dead-at rx₀ r₁ mt d nq (lane-kept rx₀ r₁ mt lr d bk xo l ns nx nq)

  -- DEAD PAST THE LAST DROP: where the scan, at its live instant, has
  -- stopped its last counted route finding no connect in scope holding
  -- the instant, having begun it, no lane's value of the instant follows
  -- outside the exempt bursts.
  dead-drop : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (St rx₀) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {y x} → (y , out (just (inj₁ (laneB , x)))) ∈ rest → LRow x → nameOf y ≡ n → ¬ ExI cs′ y → ⊥
  dead-drop rx₀ mx d bk vy lr ny nx with ∈-∃++ vy
  ... | r₁ , r₂ , refl = dead-row rx₀ r₁ (subst (Met M) (sym (++-assoc rx₀ r₁ _)) mx) lr d bk ny nx
