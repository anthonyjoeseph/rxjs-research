{-# OPTIONS --guardedness #-}

-- THE SCAN'S LANE COUNTER AT A WAIT.  A live lane holding a route waits on
-- its own next row, so the lanes are idle where it is (`live-idle`), and a
-- live lane still shows a row before the lanes' end (`live-row`).  The wait
-- need not be a row the source meets: it suffices that every outer value
-- before it had its `outerOpen` met (`Caught`), so a lane cut before the
-- wait is cut in the scan too.
module simultaneous.LaneWait where

open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?) renaming (map to any-map)
open import Data.Unit using (tt)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; nothing)
open import Data.Nat using (ℕ)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Sum as Sum
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Nullary.Decidable using (decidable-stable)

open import Tree using (Obs; FlatOp; switchᶠ; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; out; end; skip; pin; Few; _≼_; _≺_; enter; hot)
open import Data.Empty using (⊥; ⊥-elim)
open import denotation.Laws.Worlds using (⊕-injˡ)
open import denotation.Laws.Modulus using (≺-trans; ≺-≼-≺; ≺-irrefl)
open import denotation.Laws.Count using (em)
open import simultaneous.RealView using (join-in; join-shows)
open import simultaneous.HeldLanes using (bproj-mem)
open import simultaneous.Layers using (run-tail; run-after; run-++; cursor-snoc; pinby-vis) renaming (run-row to run-row∈)
open import simultaneous.HeldLim using (run-below)
import simultaneous.LaneStart as LaneStart
open import simultaneous.InstEmit using (instEmit; mark; value; laneDone; laneStart; valuesOf)
open import denotation.EmissionSet using (Superseded; Work)
open import denotation.Read using (Visible; After; cursor; Run) renaming (_∷_ to _∷ᴿ_; [] to []ᴿ)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful)
open import simultaneous.SObs using (lone; module Elaborate; Flat; laneB)
open import denotation.Laws.Worlds using (ok-step)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Relations using (Met)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots; shows-ev)
open import denotation.Laws.Shows using (few-reach; ∈-stable)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatLanes using (BProj; Tg; brTag; end-last; tagged; bproj-end) renaming (keep to bkeep; drop to bdrop)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldSrc using (module CombSrc; named-at)
open import simultaneous.HeldLanes using (module CombLanes)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; marked; Out; Input; react; opening; laneˢ; each; shareˢ; counted; framed; undone)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes; cut-switch; next-≼)

module LaneWait   (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC)

  -- EVERY OUTER VALUE BEFORE THE WAIT HAD ITS `outerOpen` MET.
  Caught : List Row → Pos → Set
  Caught rx₁ w = ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → (r ⊕ [ sub OS.J ]) ≺ w → ¬ ¬ Any (OpenMark (ro-at r)) rx₁

  -- BEFORE A WAIT PAST THE LANES' CURSOR AND BEFORE THEIR NEXT, THE REAL
  -- FLATMAP'S ROWS ARE THE LANES': an end before one would be a lanes'
  -- row past the cursor before the wait.
  wait-proper : ∀ {rx rs} → BProj laneB (λ x → x) LS.J rx rs → Met σ₃ rs → ∀ {w}
              → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
              → ∀ {k e} → R k e → k ≺ w → σ₃ k e
  wait-proper pr run {w} lw {k} rk kw = rk , λ {c} rc ck → lw (end-σ rc) tt (end-after pr run (end-σ rc)) (≺-trans {c} {k} {w} ck kw)

  -- A JOINER ROW BEFORE SUCH A WAIT, where the lanes' rows before it are
  -- few, is the lanes': so are the real flatMap's, so the joiner, which
  -- shows its hangs, has few before it.
  wait-shown : ∀ {rx rs} → BProj laneB (λ x → x) LS.J rx rs → Met σ₃ rs → ∀ {w} → Few σ₃ w
             → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
             → ∀ {k e} → RV.Join op k e → k ≺ w → ¬ ¬ σ₃ k e
  wait-shown pr run {w} (ks , h) lw {k} jk kw κ =
    join-shows op (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
      (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
      (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂)
      (shows-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂ (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂))
      (λ a s′ oks → shows-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂ s′ oks)
      (ks , λ x f lt → h (wait-proper pr run lw (R-from (x , few-reach f)) lt) lt) λ fJ →
        κ (wait-proper pr run lw (R-from (jk , proj₁ fJ , λ {k′} x lt _ → proj₂ fJ x (≺-trans {k′} {k} {w} lt kw))) kw)

  -- AN UNCUT LANE ROW THE SOURCE NEVER MET LIES NO EARLIER THAN SUCH A
  -- WAIT: it is the lanes', past their cursor.
  uncut-past : ∀ {rx rs} → BProj laneB (λ x → x) LS.J rx rs → Met σ₃ rs → ∀ {w} → Few σ₃ w
             → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
             → ∀ {q a k b} → RO q (out a) → RV.Runs op q → RV.Lane op q a k (out b) → ¬ RV.CutAt op q k
             → ((k ⊕ [ sub LS.J ] , out (Ln b)) ∈ rx → ⊥) → w ≼ k
  uncut-past pr run fw lw xo rn l nc nm kw =
    wait-shown pr run fw lw (join-in op fL RO xo rn l nc tt) kw λ σk → lw σk tt (after-of pr run σk nm) kw

  -- A LIVE LANE'S ROW CUT THERE LIES PAST A WAIT THAT CAUGHT THE OUTER:
  -- the cutter's `outerOpen` lies before it, and, before the wait, was
  -- met, cutting the lane in the scan.
  cut-past : ∀ rx₁ {W} → Met M (rx₁ ++ W) → ∀ {q a} → RO q (out a)
           → AC.Live [] rx₁ q → ∀ {w} → Caught rx₁ w → ∀ {k e′} → RV.Lane op q a k e′ → RV.CutAt op q k → w ≼ k
  cut-past rx₁ mt {q} xo (_ , si , _ , nci) {w} cw {k} l ct kw =
    go (subst (λ o₀ → RV.CutAt o₀ q k → Superseded RO q k) (sym op≡) (λ c → c) ct)
    where
      op≡ = cut-switch op fL RO ct

      go : Superseded RO q k → ⊥
      go (q′ , a′ , xo′ , qq′ , q′k) =
        let (r′ , _ , σr′ , q′≡) = ro-row xo′
            Jk = ≺-trans {r′ ⊕ [ sub OS.J ]} {ro-at r′} {k} (J≺ro r′) (subst (_≺ k) q′≡ q′k)
        in cw σr′ (≺-trans {r′ ⊕ [ sub OS.J ]} {k} {w} Jk kw)
             λ oa → nci (opened-cut op≡ rx₁ mt si xo′ qq′ (subst (λ q₀ → Any (OpenMark q₀) rx₁) (sym q′≡) oa))

  -- A LIVE LANE'S ROW THE SOURCE NEVER MET LIES NO EARLIER THAN SUCH A WAIT,
  unmet-past : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → ∀ {q a} → RO q (out a)
             → AC.Live [] rx₁ q → ∀ {w} → Caught rx₁ w → Few σ₃ w → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
             → ∀ {k b} → RV.Lane op q a k (out b) → ((k ⊕ [ sub LS.J ] , out (Ln b)) ∈ rx₁ → ⊥) → w ≼ k
  unmet-past rx₁ mt pr {q} xo lv@((_ , _ , rn) , _) {w} wz fw lw {k} l nm kw =
    em {P = RV.CutAt op q k} {G = ⊥}
      (λ ct _ → cut-past rx₁ mt xo lv wz l ct kw)
      (λ nc _ → uncut-past pr (met-shown rx₁ mt pr) fw lw xo rn l nc nm kw)
      (λ ())

  -- and so does its end: its `laneDone` lies before it, which, met, would
  -- have done it.
  end-past : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → ∀ {q a} → RO q (out a)
           → AC.Live [] rx₁ q → ∀ {w} → Caught rx₁ w → Few σ₃ w → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
           → ∀ {k} → RV.Lane op q a k end → w ≼ k
  end-past rx₁ mt pr xo lv@(_ , _ , nd , _) {w} wz fw lw {k} l kw =
    let (yd , kd , n , ld , ydk) = lane-end-done xo l
    in unmet-past rx₁ mt pr xo lv wz fw lw ld (λ i → nd (done-in refl xo ld i)) (≺-trans {yd} {k} {w} ydk kw)

  -- A LIVE LANE'S ROWS BEFORE SUCH A WAIT ARE FEW: its visible ones the
  -- source met, and its quiet ones the lanes'.
  lane-few : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → ∀ {q a} → RO q (out a)
           → AC.Live [] rx₁ q → ∀ {w} → Caught rx₁ w → Few σ₃ w
           → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y) → Few (RV.Lane op q a) w
  lane-few rx₁ {rs = rs} mt pr {q} {a} xo lv@((_ , _ , rn) , _) {w} wz fw lw = L.map proj₁ rs ++ proj₁ fw , pick
    where
      quiet : ∀ {k e′} → RV.Lane op q a k e′ → Work e′ → k ≺ w → k ∈ proj₁ fw
      quiet {k} l wk kw = ∈-stable λ ¬i → em {P = RV.CutAt op q k} {G = ⊥}
        (λ ct _ → cut-past rx₁ mt xo lv wz l ct kw)
        (λ nc _ → wait-shown pr (met-shown rx₁ mt pr) fw lw (join-in op fL RO xo rn l nc wk) kw λ σk → ¬i (proj₂ fw σk kw))
        (λ ())

      pick : ∀ {k e′} → RV.Lane op q a k e′ → k ≺ w → k ∈ L.map proj₁ rs ++ proj₁ fw
      pick {e′ = skip}  l kw = ∈-++⁺ʳ (L.map proj₁ rs) (quiet l tt kw)
      pick {e′ = pin _} l kw = ∈-++⁺ʳ (L.map proj₁ rs) (quiet l tt kw)
      pick {k} {end} l kw = ⊥-elim (end-past rx₁ mt pr xo lv wz fw lw l kw)
      pick {k} {out b} l kw = pick-dec (any? (k ≟ᵖ_) (L.map proj₁ rs))
        where
          pick-dec : Dec (k ∈ L.map proj₁ rs) → k ∈ L.map proj₁ rs ++ proj₁ fw
          pick-dec (yes i) = ∈-++⁺ˡ i
          pick-dec (no ni) = ⊥-elim (unmet-past rx₁ mt pr xo lv wz fw lw l
                      (λ i → let (y′ , e′ , j) = bproj-mem pr i in ni (subst (_∈ L.map proj₁ rs) (sym (⊕-injˡ k y′ e′)) (∈-map⁺ proj₁ j))) kw)

  -- A WAIT PAST THE LANES' CURSOR AND BEFORE THEIR NEXT ROW IS PAST A
  -- LIVE LANE'S CURSOR AND BEFORE ITS NEXT: the lane's last row the source
  -- met is the lanes'; a later row of it the source met is among its own,
  -- one it never met lies no earlier than a lanes' row past their cursor,
  -- and its end follows its `laneDone`, which, met, would have done it.
  lane-least : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → ∀ {q a c} → RO q (out a)
             → AC.Live [] rx₁ q → (oc : OC q rx₁ c)
             → ∀ {w} → Caught rx₁ w → Few σ₃ w → After (cursor nothing rs) w → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
             → After (cursor nothing (lane-rows oc)) w × (∀ {y e} → RV.Lane op q a y e → Visible e → After (cursor nothing (lane-rows oc)) y → w ≼ y)
  lane-least rx₁ {W} {rs} mt pr {q} {a} xo lv oc {w} wz fw af lw = first (rows-last oc) , second
    where
      shown : Met σ₃ rs
      shown = met-shown rx₁ mt pr

      first : _ → After (cursor nothing (lane-rows oc)) w
      first (inj₁ eq) = subst (λ c → After c w) (sym eq) tt
      first (inj₂ (y₀ , eq , v₀ , i , _)) =
        let (y′ , e′ , j) = bproj-mem pr i
        in subst (λ c → After c w) (sym eq) (subst (_≺ w) (sym (⊕-injˡ y₀ y′ e′)) (run-below shown af j))

      second : ∀ {y e} → RV.Lane op q a y e → Visible e → After (cursor nothing (lane-rows oc)) y → w ≼ y
      second {y} {end} l _ _ = end-past rx₁ mt pr xo lv wz fw lw l
      second {y} {out b} l _ ay =
        unmet-past rx₁ mt pr xo lv wz fw lw l (λ i → let (_ , j) = in-rows oc i (a , y , xo , refl , l) in ≺-irrefl {y} (run-below (own-run rx₁ mt xo oc) ay j))
      second {e = skip}  _ () _
      second {e = pin _} _ () _

  -- A LIVE LANE IS IDLE WHERE THE LANES ARE: holding a route, it is of the
  -- instant of any position before every lane row still to come.
  live-idle : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → ∀ {q c} → AC.Live [] rx₁ q → OC q rx₁ c
            → ∀ {w} → Caught rx₁ w → Few σ₃ w → After (cursor nothing rs) w → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
            → proj₂ c ≡ 0 ⊎ proj₁ c ≡ nameOf w
  live-idle rx₁ mt pr lv@((a , xo , _) , _) oc {w} wz fw af lw =
    let (af′ , lw′) = lane-least rx₁ mt pr xo lv oc wz fw af lw
    in subst (λ r → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf w) (cnt-lane oc)
         (lane-idle-own xo (own-run rx₁ mt xo oc) (lane-rows-end oc) (lane-few rx₁ mt pr xo lv wz fw lw) af′ lw′)


  -- The uncut value standing for a live lane shows its `laneDone`, a row
  -- the scan never met.
  live-shows : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → Met σ₃ rs
             → ∀ {q} → AC.StartIn [] rx₁ q → ¬ AC.DoneIn [] rx₁ q → ¬ AC.CutIn [] rx₁ q
             → ∀ {y q* a*} → σ₃ y end → RO q* (out a*) → RV.Runs op q* → ¬ RV.CutAt op q* y → (q* ≡ q ⊎ (op ≡ switchᶠ × q ≺ q*))
             → Σ Pos λ k → Σ (IE B) λ x → σ₃ k (out x) × After (cursor nothing rs) k × k ≺ y
  live-shows rx₁ {W} {rs} mt pr run {q} si nd nc {y} {q*} {a*} ry xo* rn* nc* rel = shown (done-before xo* rn* nc* ry)
    where
      shown : Σ Pos (λ yd → Σ ℕ λ kd → Σ Pos λ n → RV.Lane op q* a* yd (out (instEmit (mark (laneDone kd)) n)) × yd ≺ y)
            → Σ Pos λ k → Σ (IE B) λ x → σ₃ k (out x) × After (cursor nothing rs) k × k ≺ y
      shown (yd , kd , n , ld , yd≺y) = yd , instEmit (mark (laneDone kd)) n , σd , after-of pr run σd unmet , yd≺y
        where
          σd : σ₃ yd (out (instEmit (mark (laneDone kd)) n))
          σd = σ₃-before xo* rn* ld nc* yd≺y ry end-pin
          unmet : (yd ⊕ [ sub LS.J ] , out (Tg laneB (instEmit (mark (laneDone kd)) n))) ∈ rx₁ → ⊥
          unmet i = [ (λ eq → nd (done-in eq xo* ld i))
                    , (λ (op≡ , qq*) → cut-met op≡ rx₁ mt si xo* qq* ld i nc) ]′ rel

  -- A LIVE LANE STILL SHOWS A ROW BEFORE THE LANES' END: its `laneDone`,
  -- or, where a later value cuts it, the last value's.
  live-row : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → BProj laneB (λ x → x) LS.J rx₁ rs → Met σ₃ rs → ∀ {q} → AC.Live [] rx₁ q
           → ∀ {y} → σ₃ y end → ¬ ¬ Σ Pos λ k → Σ (IE B) λ x → σ₃ k (out x) × After (cursor nothing rs) k × k ≺ y
  live-row rx₁ mt pr run {q} ((a , xo , rn) , si , nd , nc) {y} ry κ = live-pick xo rn ry λ (q* , a* , xo* , rn* , nc* , rel) →
    κ (live-shows rx₁ mt pr run si nd nc ry xo* rn* nc* rel)

  -- THE LANES END WITH THE SCAN HOLDING NONE OF THEIR ROUTES: where the
  -- lanes' next row past what the source met is their end, no lane is live.
  --
  -- REFUTED: cf901010 lane-end-shut over the lanes' own count, by a lane whose inner completes asynchronously: its completion's begin is carried, never stopped
  lane-end-shut : ∀ rx₁ {W rs y} → Met M (rx₁ ++ W) → (∀ {c} → (c , end) ∈ rx₁ → ⊥) → BProj laneB (λ x → x) LS.J rx₁ rs → Met σ₃ rs → σ₃ y end
                → (∀ {k x} → σ₃ k (out x) → After (cursor nothing rs) k → y ≼ k) → Flat.lanes (St rx₁) ≡ 0
  lane-end-shut rx₁ mt ne pr run ry all = decidable-stable (Flat.lanes (St rx₁) ℕ.≟ 0) λ nz →
    lanes-live rx₁ mt ne nz λ (_ , lv , _) → live-row rx₁ mt pr run lv ry λ (_ , _ , rk , ak , ky) → all rk ak ky

  -- WHILE THE SCAN STILL COUNTS A LANE ROUTE, THE LANES' NEXT ROW IS OF
  -- THE SCAN'S INSTANT: a live lane holds a route of it, and is idle there.
  --
  -- REFUTED: 1e9665c7 lane-idle as the lanes' own `Idle`, by a merge whose first lane completes asynchronously while a second is pending: the completion's begin is carried, so the lanes' count keeps its instant as the second lane begins another
  lane-idle : ∀ rx₁ {W rs} → Met M (rx₁ ++ W) → (∀ {c} → (c , end) ∈ rx₁ → ⊥) → BProj laneB (λ x → x) LS.J rx₁ rs → ¬ Flat.lanes (St rx₁) ≡ 0
            → ∀ {w} → Caught rx₁ w → Few σ₃ w → After (cursor nothing rs) w → (∀ {y e} → σ₃ y e → Visible e → After (cursor nothing rs) y → w ≼ y)
            → Flat.at (St rx₁) ≡ nameOf w
  lane-idle rx₁ mt ne pr nz {w} wz fw af lw = decidable-stable (Flat.at (St rx₁) ≟ᵖ nameOf w) λ ng →
    lanes-live rx₁ mt ne nz λ (_ , lv , c , oc , c-at , k , ck) →
      [ (λ z → ℕP.0≢1+n (trans (sym z) ck)) , (λ nm → ng (trans (sym c-at) nm)) ]′ (live-idle rx₁ mt pr lv oc wz fw af lw)

  lanes-current : ∀ rx₁ {q a rx₂} → Met M (rx₁ ++ (q , out a) ∷ rx₂)
                → Flat.lanes (St rx₁) ≡ 0 ⊎ Flat.at (St rx₁) ≡ nameOf q
  lanes-current rx₁ {q} mt with lane-next rx₁ mt
  ... | rs , pr , run , w , wq , fw , af , outl , endl with Flat.lanes (St rx₁) ℕ.≟ 0
  ...   | yes z = inj₁ z
  ...   | no nz = inj₂ (trans (lane-idle rx₁ mt (end-free rx₁ mt) pr nz (caught (next-≼ LS.J wq)) fw af
                         (LN.idle-least {cursor nothing rs} {w} (λ ry ay all → nz (lane-end-shut rx₁ mt (end-free rx₁ mt) pr run ry all)) outl endl))
                         (named-at LS.J wq))
    where
      -- Before the source's next row, a value: the source met its `outerOpen`.
      caught : ∀ {w} → w ≼ q → Caught rx₁ w
      caught {w} wq {r} σr Jw = met-open rx₁ mt σr (≺-≼-≺ {r ⊕ [ sub OS.J ]} {w} {q} Jw wq)

