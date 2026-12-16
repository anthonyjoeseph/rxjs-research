{-# OPTIONS --guardedness #-}

-- A LANE LIVE PAST THE CLOSER'S `outerDone` ENDS IN A `laneDone` THE SCAN
-- MEETS BEFORE THE SOURCE'S UNEXEMPT END (`live-done`): every value has
-- opened by the mark, so no later one cuts it, and the lanes' end, which
-- the source's end lies past, finds it ended.  Above zero, the scan's
-- count of lanes running holds a live one (`act-live`).  At zero, with
-- none queued, the lanes' end lies under the outer's (`lanes-under`).
module simultaneous.HeldLive where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-∃++)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ; ++⁻)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; PinBy; _⊑_; ⊑-trans; ⊑-≼; ⊑-snoc⁺; ⊑-cmp; nest⁼; plain-ix; ⊕-assoc; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≺-trans; ≺→≼; ≼-or-≻; ≼-split; ≼-refl; entered-few)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Count using (child; ⊑?)
open import Relation.Nullary.Decidable using (decidable-stable)
open import simultaneous.Horizon using (sub-between; past-sub)
open import simultaneous.RealView using (join-end)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone; burstEnd;
  outerDone; subscribed; completed; valuesOf)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed)
open import simultaneous.HeldComb using (ev; init)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.ScanCount using (rowKind; markAct; past-active; start-row)
open import simultaneous.LaneCount using (kStart)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes; join-done)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.FlatHeld using (queue-free; bounded?)
open import adequacy.QueuedAt using (few-nth)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; each)

module LiveEnd (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
    using (RO; module RV; fL; module AC; Own; LaneMark; DoneMark; act; no-end; split-met; in-r₁; start-twice; lane-mark; σ₃-lane;
           open-met; upto-row; ro-before; done-lane; que; queued-started; start-via; start-one; ro-func; ro-end; done-ends; I-RO)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (σ-join; lane-end-done; σ₃-before; opened-cut; queue-live; done-started)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (done-live; cut-never)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Row; odx; Quiet; Last; lane-before-end; off-ex; Unstopped; lanes-end; y-mark; ro-under)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (module TakePoint; module CH)

  -- A `laneStart` THE SCAN MEETS OPENS A RUN LANE it never met start.
  start-new : ∀ r₁ {z e r₂} → Met M (r₁ ++ (z , e) ∷ r₂) → ∀ xs x ys → r₁ ≡ xs ++ x ∷ ys → rowKind markAct op x ≡ kStart
            → ¬ ¬ Σ Pos λ q → Own q × LaneMark laneStart q x × ¬ AC.StartIn [] xs q
  start-new r₁ mt xs x ys eq kx κ with start-row op x kx
  ... | k , b , n , refl with lane-mark (run-prefix r₁ mt) {k = k} {b = b} {mk = laneStart} {n = n} (in-r₁ r₁ xs _ ys eq) (inj₁ refl)
  ...   | y , refl , refl , σs with σ₃-lane σs
  ...     | q , a , xo , rn , l , _ = κ (q , (a , xo , rn) , (a , y , n , xo , refl , l) , unmet)
    where
      unmet : ¬ AC.StartIn [] xs q
      unmet si with find si
      ... | _ , i , (a′ , y′ , n′ , xo′ , refl , l′) = start-twice xo l xo′ l′ (met-before xs (split-met r₁ mt xs _ ys eq) i)

  -- ABOVE ZERO, THE SCAN'S COUNT OF LANES RUNNING HOLDS A LIVE ONE.
  act-live : ∀ r₁ {z e r₂} → Met M (r₁ ++ (z , e) ∷ r₂) → ¬ act r₁ ≡ 0 → ¬ ¬ Σ Pos λ q → AC.Live [] r₁ q
  act-live r₁ mt nz =
    AC.alive r₁ (λ xs y ys eq → past-active op init xs y (no-end r₁ mt xs eq)) refl
      (λ { (_ , _ , _ , _ , _ , refl , _) → refl }) (start-new r₁ mt) (λ _ _ _ _ → done-lane) (done-live r₁ mt) nz

  -- Only a switch cuts.
  cut-op : ∀ o {q} → RV.Cut o q → o ≡ switchᶠ
  cut-op switchᶠ     _ = refl
  cut-op (mergeᶠ _)  ()
  cut-op exhaustᶠ    ()

  -- A cut there is a cut.
  cut-of : ∀ o {q k} → RV.CutAt o q k → RV.Cut o q
  cut-of switchᶠ    (q′ , a′ , x , lt , _) = q′ , a′ , x , lt
  cut-of (mergeᶠ _) ()
  cut-of exhaustᶠ   ()

  -- A LANE LIVE PAST THE CLOSER'S `outerDone` IS NEVER CUT: a later
  -- value's `outerOpen` is met by the mark, and would have cut it in the
  -- scan.
  live-uncut : ∀ rx₀ {W} → Met M (rx₀ ++ W) → ∀ {z n} → (z , out (odx n)) ∈ rx₀ → ∀ {q} → AC.Live [] rx₀ q → ¬ RV.Cut op q
  live-uncut rx₀ {W} mt {z} {n} i {q} (_ , si , _ , nci) ct with ∈-∃++ i
  ... | r₁ , r₂ , refl =
    let op≡ = cut-op op ct
        (q′ , a′ , xo′ , qq′) = subst (λ o → RV.Cut o q) op≡ ct
    in open-met r₁ (upto-row r₁ mt′) mz (≼-refl {z}) xo′ λ oa →
         nci (opened-cut op≡ (r₁ ++ (z , out (odx n)) ∷ r₂) mt si xo′ qq′ (++⁺ˡ oa))
    where
      mt′ : Met M (r₁ ++ (z , out (odx n)) ∷ (r₂ ++ W))
      mt′ = subst (Met M) (++-assoc r₁ ((z , out (odx n)) ∷ r₂) W) mt

      mz : M z (out (odx n))
      mz = proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))

  -- The arm of `owned-done` at the lane's `laneDone`.
  owned-at : ∀ rx {Q rx₂} → Met M (rx ++ (Q , end) ∷ rx₂) → Unstopped Q → ∀ {q a} → RO q (out a) → RV.Runs op q → ¬ RV.Cut op q
           → ¬ Any (DoneMark q) rx → ∀ {c₃} → σ₃ c₃ end → ∀ {cq} → cq ≼ c₃
           → ∀ {y kd n′} → RV.Lane op q a y (out (instEmit (mark (laneDone kd)) n′)) → y ≺ cq → ⊥
  owned-at rx {Q} {rx₂} mt nu {q} {a} xo rn nc κ {c₃} rc {cq} cqc {y} {kd} {n′} ld ycq =
    lane-before-end mQ nu σy yk λ (z′ , e″ , mz′ , zQ , pr) → caught (pr refl) mz′ zQ
    where
      mQ : M Q end
      mQ = proj₁ (run-row∈ mt (∈-++⁺ʳ rx (here refl)))

      yc₃ : y ≺ c₃
      yc₃ = ≺-≼-≺ {y} {cq} {c₃} ycq cqc

      σy : σ₃ y (out (instEmit (mark (laneDone kd)) n′))
      σy = σ₃-before xo rn ld (λ ct → nc (cut-of op ct)) yc₃ rc (λ ())

      yk : ∀ {k} → σ₃ k end → (y ⊕ [ sub LS.J ]) ≺ k
      yk rk with end-uniq I₃ (proj₁ rc) (proj₁ rk)
      ... | refl with child {y} {c₃} (sub LS.J) yc₃
      ...   | inj₂ lt = lt
      ...   | inj₁ ([] , e) = ⊥-elim (≺-irrefl {y} (subst (y ≺_) (trans e (⊕-identityʳ y)) yc₃))
      ...   | inj₁ (_ ∷ _ , refl) = ⊥-elim (InvAt.flat I₃ (proj₁ σy) (proj₁ rc))

      dm : DoneMark q (y ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone kd)) n′)))
      dm = kd , a , y , n′ , xo , refl , ld

      caught : ∀ {z′ e″} → z′ ≡ y ⊕ [ sub LS.J ] × e″ ≡ out (Ln (instEmit (mark (laneDone kd)) n′)) → M z′ e″ → z′ ≺ Q → ⊥
      caught {z′} (refl , refl) mz′ zQ = caught-at (run-catch rx mt mz′ tt tt zQ)
        where
          hit : ∀ {e‴} → ((y ⊕ [ sub LS.J ]) , e‴) ∈ rx → ⊥
          hit j = κ (Any.map (λ { refl → dm }) (subst (λ e → ((y ⊕ [ sub LS.J ]) , e) ∈ rx) (InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ j))) mz′) j))

          caught-at : (Σ (List Row) λ rs₁ → Σ (List Row) λ rs₂ → Σ _ λ e‴ → rx ≡ rs₁ ++ ((y ⊕ [ sub LS.J ]) , e‴) ∷ rs₂) → ⊥
          caught-at (rs₁ , _ , e‴ , eq) = hit (subst (((y ⊕ [ sub LS.J ]) , e‴) ∈_) (sym eq) (∈-++⁺ʳ rs₁ (here refl)))

  -- AN OWNED LANE NEVER CUT ENDS IN A `laneDone` THE SCAN MEETS BEFORE
  -- THE SOURCE'S UNSTOPPED END: the lanes' end finds it ended, and its
  -- `laneDone`, shown before the source's end, is read there.
  owned-done : ∀ rx {Q rx₂} → Met M (rx ++ (Q , end) ∷ rx₂) → Unstopped Q → ∀ {q} → Own q → ¬ RV.Cut op q → ¬ ¬ Any (DoneMark q) rx
  owned-done rx {Q} {rx₂} mt nu {q} (a , xo , rn) nc κ with lanes-end (proj₁ (run-row∈ mt (∈-++⁺ʳ rx (here refl)))) nu
  ... | c₃ , rc with join-done op fL RO (σ-join rc)
  ...   | (c₀ , oe , c₀c) , dn with dn xo rn (≺-≼-≺ {q} {c₀} {c₃} (ro-before xo oe) c₀c) (λ ct → nc (cut-of op ct))
  ...     | cq , lq , cqc with lane-end-done xo lq
  ...       | y , kd , n′ , ld , ycq = owned-at rx mt nu xo rn nc κ rc cqc ld ycq

  -- A LANE LIVE PAST THE CLOSER'S `outerDone` ENDS PAST IT, before the
  -- source's unstopped end.
  live-done : ∀ rx₀ rest {Q rx₂} → Met M ((rx₀ ++ rest) ++ (Q , end) ∷ rx₂) → Unstopped Q → ∀ {z n} → (z , out (odx n)) ∈ rx₀
            → ∀ {q} → AC.Live [] rx₀ q → ¬ ¬ Any (DoneMark q) rest
  live-done rx₀ rest {Q} {rx₂} mt nx i lv@(own , _ , nd , _) κ =
    owned-done (rx₀ ++ rest) mt nx own (live-uncut rx₀ (subst (Met M) (++-assoc rx₀ rest ((Q , end) ∷ rx₂)) mt) i lv)
      λ a → [ nd , κ ]′ (++⁻ rx₀ a)

  -- A met run, cut past any prefix, goes on.
  met-at : ∀ xs ws {Q rx₂} → Met M ((xs ++ ws) ++ (Q , end) ∷ rx₂) → Σ Pos λ h → Σ _ λ e → Σ (List Row) λ t → Met M (xs ++ (h , e) ∷ t)
  met-at xs []             mt = _ , _ , _ , subst (Met M) (++-assoc xs [] _) mt
  met-at xs ((h , e) ∷ ws) mt = _ , _ , _ , subst (Met M) (++-assoc xs ((h , e) ∷ ws) _) mt

  -- Some lane's `laneDone`.
  AnyDone : Row → Set
  AnyDone x = Σ Pos λ q → DoneMark q x

  merge-cut : ∀ {k} → mergeᶠ k ≡ switchᶠ → ⊥
  merge-cut ()

  -- The queued arm of `busy-done`, at a bounded merge.
  busy-queued : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q
              → ¬ que r₁ ≡ 0 → ¬ Any AnyDone r₂ → ∀ {k} → op ≡ mergeᶠ (just k) → ⊥
  busy-queued r₁ {z} {n} {r₂} {Q} {rx₂} mt nx nq κ bd =
    queue-live bd r₁ mtq nq λ (q , a , xo , oi , ns) →
      few-nth RO (entered-few (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) (p₀₀ ⊕ [ ix 1 ]) {q} {out a} (λ {_} {_} → tt) xo) xo
        λ (iv , nv) → owned-done (r₁ ++ (z , out (odx n)) ∷ r₂) mt nx (a , xo , subst (λ o → RV.Runs o q) (sym bd) (iv , a , nv))
          (λ ct → merge-cut (trans (sym bd) (cut-op op ct))) λ d → place ns d
    where
      mtq : Met M (r₁ ++ (z , out (odx n)) ∷ (r₂ ++ (Q , end) ∷ rx₂))
      mtq = subst (Met M) (++-assoc r₁ ((z , out (odx n)) ∷ r₂) ((Q , end) ∷ rx₂)) mt

      place : ∀ {q} → ¬ Any (LaneMark laneStart q) r₁ → Any (DoneMark q) (r₁ ++ (z , out (odx n)) ∷ r₂) → ⊥
      place {q} ns d = [ pl-early , pl-late ]′ (++⁻ r₁ d)
        where
          pl-late : Any (DoneMark q) ((z , out (odx n)) ∷ r₂) → ⊥
          pl-late (here (_ , _ , _ , _ , _ , () , _))
          pl-late (there d₂) = κ (Any.map (q ,_) d₂)

          pl-split : ∀ {x} → DoneMark q x → (Σ (List Row) λ xs → Σ (List Row) λ ys → r₁ ≡ xs ++ [ x ] ++ ys) → ⊥
          pl-split {x} (_ , a′ , y , _ , xo′ , e , l) (xs , ys , eq) =
            ns (subst (Any (LaneMark laneStart q)) (sym eq) (++⁺ˡ (done-started xs (split-met r₁ mtq xs x ys eq) (a′ , y , xo′ , e , l))))

          pl-found : (Σ Row λ x → x ∈ r₁ × DoneMark q x) → ⊥
          pl-found (_ , i , dm) = pl-split dm (∈-∃++ i)

          pl-early : Any (DoneMark q) r₁ → ⊥
          pl-early d₁ = pl-found (find d₁)

  -- WITH A LANE RUNNING OR QUEUED AT THE CLOSER'S `outerDone`, a lane
  -- ends past it before the source's unstopped end: a running one is
  -- live, and a queued one, not started by the mark, ends unmet by it.
  busy-done : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q
            → ¬ act r₁ ≡ 0 ⊎ ¬ que r₁ ≡ 0 → ¬ ¬ Any AnyDone r₂
  busy-done r₁ {z} {n} {r₂} {Q} {rx₂} mt nx (inj₁ nz) κ =
    act-live rz (proj₂ (proj₂ (proj₂ mc))) (λ e → nz (trans (sym (past-active op init r₁ (z , out (odx n)) ne₁)) e)) λ (q , lv) →
      live-done rz r₂ mtz nx (∈-++⁺ʳ r₁ (here refl)) lv λ a → κ (Any.map (q ,_) a)
    where
      rz : List Row
      rz = r₁ ++ [ (z , out (odx n)) ]

      mtz : Met M ((rz ++ r₂) ++ (Q , end) ∷ rx₂)
      mtz = subst (λ w → Met M (w ++ (Q , end) ∷ rx₂)) (sym (++-assoc r₁ [ (z , out (odx n)) ] r₂)) mt

      mc : Σ Pos λ h → Σ _ λ e → Σ (List Row) λ t → Met M (rz ++ (h , e) ∷ t)
      mc = met-at rz r₂ mtz

      ne₁ : ∀ {c} → (c , end) ∈ r₁ → ⊥
      ne₁ = no-end rz (proj₂ (proj₂ (proj₂ mc))) r₁ refl
  busy-done r₁ {z} {n} {r₂} {Q} {rx₂} mt nx (inj₂ nq) κ with bounded? op
  ... | inj₂ nb = nq (queue-free op nb r₁)
  ... | inj₁ (_ , bd) = busy-queued r₁ mt nx nq κ bd

  -- A row the lanes turn at: a lane's start or its end.
  data Turn : Row → Set where
    t-done  : ∀ {k b kd n′} → Turn (k , out (just (inj₁ (b , instEmit (mark (laneDone kd)) n′))))
    t-start : ∀ {k b n′} → Turn (k , out (just (inj₁ (b , instEmit (mark laneStart) n′))))

  Calm : Row → Set
  Calm (_ , out x) = Quiet x
  Calm _           = ⊤

  turn? : ∀ x → Turn x ⊎ Calm x
  turn? (_ , out (just (inj₁ (_ , instEmit (mark (laneDone _)) _)))) = inj₁ t-done
  turn? (_ , out (just (inj₁ (_ , instEmit (mark laneStart) _))))    = inj₁ t-start
  turn? (_ , out (just (inj₁ (_ , instEmit (mark begin) _))))        = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark stop) _))))         = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark over) _))))         = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark outerOpen) _))))    = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark outerClose) _))))   = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark burstEnd) _))))     = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark outerDone) _))))    = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark subscribed) _))))   = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (mark completed) _))))    = inj₂ tt
  turn? (_ , out (just (inj₁ (_ , instEmit (value _) _))))           = inj₂ tt
  turn? (_ , out (just (inj₂ _)))                                    = inj₂ tt
  turn? (_ , out nothing)                                            = inj₂ tt
  turn? (_ , end)                                                    = inj₂ tt
  turn? (_ , skip)                                                   = inj₂ tt
  turn? (_ , pin _)                                                  = inj₂ tt

  turn-calm : ∀ {x} → Turn x → Calm x → ⊥
  turn-calm t-done  ()
  turn-calm t-start ()

  done-turn : ∀ {x} → AnyDone x → Turn x
  done-turn (_ , _ , _ , _ , _ , _ , refl , _) = t-done

  turns? : ∀ r → Any Turn r ⊎ All Calm r
  turns? []      = inj₂ []
  turns? (y ∷ r) with turn? y | turns? r
  ... | _      | inj₁ t  = inj₁ (there t)
  ... | inj₁ t | inj₂ _  = inj₁ (here t)
  ... | inj₂ c | inj₂ cs = inj₂ (c ∷ cs)

  calm-none : ∀ {r} → Any Turn r → All Calm r → ⊥
  calm-none (here t)  (c ∷ _)  = turn-calm t c
  calm-none (there t) (_ ∷ cs) = calm-none t cs

  -- A lane's end is no calm row.
  calm-done : ∀ {w y v n′} → w ≡ (y , out (Ln (instEmit (mark (laneDone v)) n′))) → Calm w → ⊥
  calm-done refl ()

  -- A value is no end.
  out≢end : ∀ {X : Set} {b : X} → out b ≡ end → ⊥
  out≢end ()

  -- The last turn of a run with one.
  last-turn : ∀ r → Any Turn r → Σ (List Row) λ pre → Σ Row λ x → Σ (List Row) λ post → r ≡ pre ++ x ∷ post × Turn x × All Calm post
  last-turn (x ∷ r) a with turns? r
  ... | inj₁ t with last-turn r t
  ...   | pre , y , post , refl , ty , cp = x ∷ pre , y , post , refl , ty , cp
  last-turn (x ∷ r) (here t)  | inj₂ cs = [] , x , r , refl , t , cs
  last-turn (x ∷ r) (there t) | inj₂ cs = ⊥-elim (calm-none t cs)

  -- PAST THE CLOSER'S `outerDone`, THE LANES' LAST TURN IS AN END: a
  -- start would leave a lane live, ending later.
  last-of : ∀ r₁ {z n r₂ Q rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (Q , end) ∷ rx₂) → Unstopped Q
          → Any Turn r₂ → ¬ ¬ Last r₂
  last-of r₁ {z} {n} {r₂} {Q} {rx₂} mt nx a κ with last-turn r₂ a
  ... | pre , _ , post , refl , t-start {k} {b} {nl} , cp =
    act-live rs (proj₂ (proj₂ (proj₂ mc))) (λ e → 0≢1+n (trans (sym e) (past-active op init ra x ne))) λ (q , lv) →
      live-done rs post mts nx (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))) lv λ d →
        let (_ , i , (_ , _ , _ , _ , _ , e , _)) = find d in calm-done e (All.lookup cp i)
    where
      x : Row
      x = k , out (just (inj₁ (b , instEmit (mark laneStart) nl)))

      ra rs : List Row
      ra = r₁ ++ (z , out (odx n)) ∷ pre
      rs = ra ++ [ x ]

      rs≡ : r₁ ++ (z , out (odx n)) ∷ (pre ++ x ∷ post) ≡ rs ++ post
      rs≡ = trans (sym (++-assoc r₁ ((z , out (odx n)) ∷ pre) (x ∷ post))) (sym (++-assoc ra [ x ] post))

      mts : Met M ((rs ++ post) ++ (Q , end) ∷ rx₂)
      mts = subst (λ w → Met M (w ++ (Q , end) ∷ rx₂)) rs≡ mt

      mc : Σ Pos λ h → Σ _ λ e → Σ (List Row) λ t → Met M (rs ++ (h , e) ∷ t)
      mc = met-at rs post mts

      ne : ∀ {c} → (c , end) ∈ ra → ⊥
      ne = no-end rs (proj₂ (proj₂ (proj₂ mc))) ra refl

  ... | pre , _ , post , refl , t-done {k} {b} {kd} {nl} , cp
    with lane-mark (run-prefix (r₁ ++ (z , out (odx n)) ∷ r₂) mt) (∈-++⁺ʳ r₁ (there (∈-++⁺ʳ pre (here refl)))) (inj₂ (kd , refl))
  ...   | y , refl , refl , _ = κ (record { pre = pre ; post = post ; dl = k ; kd = kd ; nl = nl ; split-l = refl ; quiet = λ i → All.lookup cp i })

  -- WITH NO LANE RUNNING OR QUEUED AT THE CLOSER'S `outerDone`, THE LANES'
  -- END LIES UNDER THE OUTER'S: past it, the lane that ended last would
  -- have started by the mark, uncut, so ended there too, and its take
  -- point, under the mark and the end, would lie over the outer's end or
  -- under it.
  lanes-under : ∀ r₁ {z n r₂ c w zs rx₂} → Met M ((r₁ ++ (z , out (odx n)) ∷ r₂) ++ (c ⊕ [ sub w ] ⊕ zs , end) ∷ rx₂)
              → σ₃ c end → act r₁ ≡ 0 → que r₁ ≡ 0 → Σ Pos λ y → σ₁ y end × y ⊑ (c ⊕ [ sub w ] ⊕ zs)
  lanes-under r₁ {z} {n} {r₂} {c} {w} {zs} {rx₂} mt rc a0 q0 =
    y , ry , decidable-stable (⊑? y Q) λ nyQ → [ (λ oe → nyQ (⊑-trans (ro-under ry oe) cQ)) , (λ (_ , _ , xo , rn , l , nc) → lend xo rn l nc nyQ) ]′
                                                 (join-end op fL RO (σ-join rc))
    where
      Q : Pos
      Q = c ⊕ [ sub w ] ⊕ zs

      mt₁ : Met M (r₁ ++ (z , out (odx n)) ∷ (r₂ ++ (Q , end) ∷ rx₂))
      mt₁ = subst (Met M) (++-assoc r₁ ((z , out (odx n)) ∷ r₂) ((Q , end) ∷ rx₂)) mt

      mz : M z (out (odx n))
      mz = proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))

      y : Pos
      y = proj₁ (y-mark mz)

      ry : σ₁ y end
      ry = proj₁ (proj₂ (y-mark mz))

      yz : y ⊑ z
      yz = proj₂ (proj₂ (y-mark mz))

      cQ : c ⊑ Q
      cQ = [ sub w ] L.++ zs , ⊕-assoc c [ sub w ] zs

      zQ : z ≺ Q
      zQ = met-before (r₁ ++ (z , out (odx n)) ∷ r₂) mt (∈-++⁺ʳ r₁ (here refl))

      yQ : y ≼ Q
      yQ = ≺→≼ {y} {Q} (≼-≺-≺ {y} {z} {Q} (⊑-≼ yz) zQ)

      c₀ : Pos
      c₀ = proj₁ (ro-end ry)

      oe₀ : RO c₀ end
      oe₀ = proj₁ (proj₂ (ro-end ry))

      -- PAST THE OUTER'S END, THE LANE THAT ENDED LAST.
      lend : ∀ {q a} → RO q (out a) → RV.Runs op q → RV.Lane op q a c end → ¬ RV.CutAt op q c → ¬ y ⊑ Q → ⊥
      lend {q} {a} xo rn l nc nyQ = started λ si →
        AC.drained r₁ (λ xs x ys eq → past-active op init xs x (no-end r₁ mt₁ xs eq))
          (λ { (_ , _ , _ , _ , refl , _) → refl }) (λ { (_ , _ , _ , _ , _ , refl , _) → refl })
          (λ _ _ _ _ _ _ → start-one) (done-live r₁ mt₁) a0 (a , xo , rn) si (cut-never r₁ mt₁ xo uncut) undone
        where
          -- A take point of the lane lies not over the outer's end.
          past-y : ∀ {y₀ kd n₀} (ld₀ : RV.Lane op q a y₀ (out (instEmit (mark (laneDone kd)) n₀))) (y₀c : y₀ ≺ c) → TakePoint.w₀ xo l ld₀ y₀c ⊑ y → ⊥
          past-y ld₀ y₀c wy = let (_ , _ , xr , wr) = CH.seated op xo l
                            in InvAt.under I-RO xr oe₀ plain-ix (nest⁼ wr (TakePoint.ww xo l ld₀ y₀c)) (⊑-trans wy (ro-under ry oe₀))

          -- The lane's end lies under a take point.
          taken : ∀ {y₀ kd n₀} (ld₀ : RV.Lane op q a y₀ (out (instEmit (mark (laneDone kd)) n₀))) (y₀c : y₀ ≺ c) → TakePoint.w₀ xo l ld₀ y₀c ⊑ c
          taken ld₀ y₀c = [ last ] , proj₂ (proj₂ (TakePoint.sib xo l ld₀ y₀c))

          -- So the lanes' end lies past the outer's.
          end-over : c ≺ y → (Σ Pos λ y₀ → Σ _ λ kd → Σ _ λ n₀ → RV.Lane op q a y₀ (out (instEmit (mark (laneDone kd)) n₀)) × y₀ ≺ c) → ⊥
          end-over cy (_ , _ , _ , ld₀ , y₀c) = past-y ld₀ y₀c (⊑-trans (taken ld₀ y₀c) (sub-between cQ (≺→≼ {c} {y} cy) yQ))

          yc : y ≺ c
          yc = [ (λ le → [ (λ lt → lt) , (λ e → ⊥-elim (nyQ (subst (_⊑ Q) (sym e) cQ))) ]′ (≼-split {y} {c} le))
               , (λ cy → ⊥-elim (end-over cy (lane-end-done xo l))) ]′ (≼-or-≻ y c)

          -- A later value would cut the lane before its end.
          uncut : ¬ RV.Cut op q
          uncut ct = let op≡ = cut-op op ct
                         (q′ , a′ , xo′ , qq′) = subst (λ o → RV.Cut o q) op≡ ct
                     in nc (subst (λ o → RV.CutAt o q c) (sym op≡)
                              (q′ , a′ , xo′ , qq′ , ≺-trans {q′} {c₀} {c} (ro-before xo′ oe₀) (past-sub (ro-under ry oe₀) (≺→≼ {y} {c} yc) λ u → nyQ (⊑-trans u cQ))))

          pin-not : ∀ {c′ b} → PinBy c′ (out b) → ⊥
          pin-not (_ , () , _)

          -- A row of the lane lies before its end.
          row-end : ∀ {k b} → RV.Lane op q a k (out b) → k ≺ c
          row-end {k} {b} lk =
            [ (λ kc → [ (λ lt → lt)
                      , (λ e → ⊥-elim (out≢end (InvAt.func (CH.sub-inv op xo l) (CH.sub-row op xo l (subst (λ t → RV.Lane op q a t (out b)) e lk)) (CH.sub-row op xo l l)))) ]′
                      (≼-split {k} {c} kc))
            , (λ ck → ⊥-elim (pin-not (InvAt.quiet (CH.sub-inv op xo l) (CH.sub-row op xo l l) (CH.sub-row op xo l lk) ck))) ]′ (≼-or-≻ k c)

          -- The lane started by the mark: queued no longer, or shown by the
          -- lanes before their end.
          started : ¬ ¬ AC.StartIn [] r₁ q
          started with bounded? op
          ... | inj₁ (_ , bd) = queued-started bd r₁ (upto-row r₁ mt₁) mz (≼-refl {z}) q0 xo rn
          ... | inj₂ nb = start-via nb r₁ (upto-row r₁ mt₁) mz (≼-refl {z}) xo
                            λ ls _ κ → κ (σ₃-before xo rn ls (λ ct → uncut (cut-of op ct)) (row-end ls) rc (λ ()))

          -- ITS `laneDone`, MET BEFORE THE MARK, puts a take point under
          -- the mark, so over the outer's end or under it.
          undone : AC.DoneIn r₁ r₁ q → ⊥
          undone di = at (find di)
            where
              taken-at : ∀ {y′ kd n′ e} → (y′ ⊕ [ sub LS.J ] , e) ∈ r₁ → RV.Lane op q a y′ (out (instEmit (mark (laneDone kd)) n′)) → ⊥
              taken-at {y′} i ld′ = [ (λ yw → nyQ (⊑-trans yw w′Q)) , past-y ld′ y′c ]′ (⊑-cmp y w′ yz w′z)
                where
                  ce : Σ Pos λ c′ → RV.Lane op q a c′ end × _ × y′ ≺ c′
                  ce = done-ends xo ld′

                  y′c : y′ ≺ c
                  y′c = subst (y′ ≺_) (end-uniq (CH.sub-inv op xo l) (CH.sub-row op xo l (proj₁ (proj₂ ce))) (CH.sub-row op xo l l)) (proj₂ (proj₂ (proj₂ ce)))

                  w′ : Pos
                  w′ = TakePoint.w₀ xo l ld′ y′c

                  w′Q : w′ ⊑ Q
                  w′Q = ⊑-trans (taken ld′ y′c) cQ

                  w′d : w′ ⊑ (y′ ⊕ [ sub LS.J ])
                  w′d = ⊑-trans ([ ix 0 ] , proj₁ (proj₂ (TakePoint.sib xo l ld′ y′c))) (⊑-snoc⁺ y′)

                  w′z : w′ ⊑ z
                  w′z = sub-between w′Q (≺→≼ {w′} {z} (≼-≺-≺ {w′} {y′ ⊕ [ sub LS.J ]} {z} (⊑-≼ w′d) (met-before r₁ mt₁ i))) (≺→≼ {z} {Q} zQ)

              at : (Σ _ λ w → w ∈ r₁ × DoneMark q w) → ⊥
              at (_ , i , (kd , a′ , y′ , n′ , x′ , refl , ld′)) =
                taken-at i (subst (λ a″ → RV.Lane op q a″ y′ (out (instEmit (mark (laneDone kd)) n′))) (sym (ro-func xo x′)) ld′)

