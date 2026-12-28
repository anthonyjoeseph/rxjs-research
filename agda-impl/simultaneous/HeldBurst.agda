{-# OPTIONS --safe --guardedness #-}

-- A LANE SHOWS ITS BURST'S END OR ITS `laneDone` IN ITS START'S INSTANT
-- (`burst-next`).  The lane's take either fails before its burst part's
-- `burstEnd`, and its first failing value is its `laneDone`, past its
-- `laneStart` and below the `burstEnd`; or it fails nowhere before it,
-- and the `burstEnd` is a row of the lane.  Either row is a row of the
-- real flatMap: no end of it comes first, since an uncut running lane
-- shows its `laneDone` before that end, and a switch cuts no row under
-- the lane's subscription (`ro-nest`).
module simultaneous.HeldBurst where

open import simultaneous.FlatCtx using (FlatCtx)
open import Data.Bool using (true; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Properties using (reverse-++; reverse-involutive)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-concat⁺′)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; switchᶠ; connected; of)
open import denotation.Position using (Pos; ix; sub; last; root; _≟ᵖ_; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Den; DenEnv; Ev; hot; enter; out; end; skip; pin; Few; Work; Superseded; _≺_; _≼_; at-out;
  on-out; module Op; module Merge)
open import denotation.Laws.Modulus using (entered-few; ≺-trans; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-or-≻; ≼-split; ≺-irrefl; ≼-refl; ≺-absurd)
open import denotation.Laws.Worlds using (Hots; Ok; InvAt; InvD; ok-step; world-after)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import denotation.Laws.Shows using (Step; k-shows; shows-k; few-via; few-reach; ∈-stable)
open import denotation.Laws.ShowsOps using (sk-of)
import denotation.Laws.ShowsJoin as SJ
open import denotation.Laws.Lift using (few-lift)
open import adequacy.SubOne using (below-or-under)
open import simultaneous.SObs using (lone; module Elaborate; laneB; Part; lanePart; burstPart)
open import simultaneous.InstEmit using (instEmit; mark; laneStart; laneDone; burstEnd; valuesOf)
open import simultaneous.HeldFirst using (sandwich)
open import simultaneous.HeldConnEv using (shows-ev)
open import simultaneous.CutEnv using (inv-ev; ev)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Instants using (_≺ⁱ_; instant-≺; triⁱ; transⁱ)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.DenRows using (merge-out)
open import simultaneous.RealView using (module View; lane-at; lane-fwd; join-in; cutat-up)
open import simultaneous.HeldTake using (module TakeBack)
open import simultaneous.HeldLanes using (module CombLanes; lane-once)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes; cut-switch)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.LaneLayers using (Under; done-of; under-⊕; under-refl; under-trans; under-ext; under-≺; under-last)
import simultaneous.LaneStart as LaneStart
open import simultaneous.LaneStart using (laneAt; mm-eq; sv-eq)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; laneSrc; laneˢ; shareˢ; counted; framed; undone; Input; each)

------------------------------------------------------------------------
-- Positions and instants

-- A position's parent.
up1 : Pos → Pos
up1 (i ∙ ls) = i ∙ L.reverse (L.drop 1 (L.reverse ls))

up1-⊕ : ∀ x l → up1 (x ⊕ [ l ]) ≡ x
up1-⊕ (i ∙ ls) l = cong (i ∙_) (trans (cong (λ zs → L.reverse (L.drop 1 zs)) (reverse-++ ls [ l ])) (reverse-involutive ls))

under-inst : ∀ {x y} → Under x y → instantOf y ≡ instantOf x
under-inst {x} (ys , refl) = inst-⊕ x ys

-- A position before one earlier than `q`'s instant is earlier too.
inst-le : ∀ {k v q} → k ≺ v → instantOf v ≺ⁱ instantOf q → instantOf k ≺ⁱ instantOf q
inst-le {k} {v} {q} kv vq with triⁱ (instantOf k) (instantOf v)
... | inj₁ lt        = transⁱ lt vq
... | inj₂ (inj₁ eq) = subst (_≺ⁱ instantOf q) (sym eq) vq
... | inj₂ (inj₂ gt) = ⊥-elim (≺-absurd {k} {v} kv (instant-≺ v k gt))


------------------------------------------------------------------------
-- The lane's parts' merge, elaborated, is the core's

module _ {Θ B Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B) (ρ : DenEnv Θ) where
  open LaneStart using (module C)

  -- A failing value of the parts' merge lies past everything under its
  -- lane part's frame's first value.
  fail-past : ∀ m s {f b} → enter (C.MM ρ′ o ρ m) s f (out b) → T (not (undone b))
            → ∀ {u} → Under (C.Bp ρ′ o ρ m (laneAt s) ⊕ [ ix 0 ]) u → u ≺ f
  fail-past m s {f} {b} x nk = part (merge-out (C.Sv ρ′ o ρ m) (Op.of (lanePart ∷ burstPart ∷ [])) s x)
    where
      bl : burstPart ≡ lanePart → ⊥
      bl ()

      part : (Σ Pos λ kq → Σ Part λ k → enter (Op.of (lanePart ∷ burstPart ∷ [])) s kq (out k)
               × enter (C.Sv ρ′ o ρ m k) (kq ⊕ [ ix 1 ]) f (out b) × (kq ⊕ [ ix 1 ]) ≺ f)
           → ∀ {u} → Under (C.Bp ρ′ o ρ m (laneAt s) ⊕ [ ix 0 ]) u → u ≺ f
      part (_ , _ , (at-out , _) , svr , _) = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (C.down ρ′ o ρ m lanePart (laneAt s) svr nk)))))
      part (_ , _ , (on-out at-out , _) , svr , _) = ⊥-elim (bl (proj₁ (C.down ρ′ o ρ m burstPart _ svr nk)))
      part (_ , _ , (on-out (on-out ()) , _) , _ , _)

-- A switch's lane runs at its value's second child.
switch-at : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
          → ∀ {q a k e} (x : enter d p q (out a)) (l : View.Lane f (enter d p) op q a k e) → op ≡ switchᶠ
          → proj₁ (lane-at op d f Id If p ok x l) ≡ q ⊕ [ ix 1 ]
switch-at switchᶠ d f Id If p ok x l refl = refl

module CombBurst (Φ : FlatCtx) where
  open FlatCtx Φ using (m; Δ; A; B; ρ; op; f; ok₂; M; P; R; c; env′; env₀; g; p₀₀; real; src; σ₁; σ₂; σ₃)
  open CombSrc Φ
  open CombLanes Φ
  open LaneRoutes Φ using (inner; done-before; end-σ; lane-end-done)

  E₄ : DenEnv (IE B ∷ IE A ∷ ⊤ ∷ Δ)
  E₄ = hot σ₂ ∷ hot σ₁ ∷ env₀

  module LC (a : A) = LaneStart.C (λ i → there (there (there (there (ρ i))))) (f a) E₄ m

  -- A lane's denotation, as the lane-start module spells it.
  lane≡ : ∀ a → fL a ≡ LC.LaneD a
  lane≡ a = LaneStart.lane-eq (λ i → there (there (there (there (ρ i))))) (f a) E₄ m

  Q : Pos
  Q = p₀₀ ⊕ [ ix 1 ]

  okQ : Ok (Hots E₄) Q
  okQ = ok-step p₀₀ ok₂

  ROd : Den A
  ROd = ev m (each valuesOf (connected (there (here refl)))) E₄

  Id : InvD (Hots E₄) ROd
  Id = inv-ev m (each valuesOf (connected (there (here refl)))) E₄ g₂

  If : ∀ a → InvD (Hots E₄) (fL a)
  If a = inv-ev m (laneˢ (g a)) E₄ g₂

  -- NO VALUE OF THE REAL FLATMAP'S OUTER LIES STRICTLY UNDER ANOTHER.
  ro-nest : ∀ {q a l ls a′} → RO q (out a) → RO (q ⊕ (l ∷ ls)) (out a′) → ⊥
  ro-nest = InvAt.flat (Id Q okQ)

  -- Where the scan's source reads a lane's row.
  Lr : IE B → Maybe (Input B)
  Lr x = just (inj₁ (laneB , x))

  -- The next lane row a lane started at `y` shows in its start's instant.
  Next : Pos → Set
  Next y = Σ Pos λ b → Σ Pos λ n′ → (M b (out (Lr (instEmit (mark burstEnd) n′))) ⊎ Σ ℕ λ kd → M b (out (Lr (instEmit (mark (laneDone kd)) n′))))
         × y ≺ b × instantOf b ≡ instantOf y

  -- The source shows each lane value before `q`.
  Shows₃ : Pos → Set
  Shows₃ q = ∀ {k b} → σ₃ k (out b) → (k ⊕ [ sub LS.J ]) ≺ q → ¬ ¬ M (k ⊕ [ sub LS.J ]) (out (Lr b))

  -- No end of the real flatMap comes before a position an uncut running
  -- lane shows no `laneDone` before.
  no-end-before : ∀ {q₀ a₀ v} → RO q₀ (out a₀) → RV.Runs op q₀ → ¬ RV.CutAt op q₀ v
         → (∀ {yd kd n} → RV.Lane op q₀ a₀ yd (out (instEmit (mark (laneDone kd)) n)) → yd ≺ v → ⊥)
         → ∀ {d} → R d end → d ≺ v → ⊥
  no-end-before xo rn nc nd {d} rd dv =
    let (yd , kd , n , ld , ydd) = done-before xo rn (λ ct → nc (cutat-up op fL RO dv ct)) (end-σ rd)
    in nd ld (≺-trans {yd} {d} {_} ydd dv)

  -- A switch cuts no row under its lane's subscription.
  module Run {q₀ a₀ c x} (xo : RO q₀ (out a₀)) (rn : RV.Runs op q₀) (l : RV.Lane op q₀ a₀ c (out x)) where
    LAt = lane-at op ROd fL Id If Q okQ xo l

    sL : Pos
    sL = proj₁ LAt

    oks : Ok (Hots E₄) sL
    oks = proj₁ (proj₂ LAt)

    back : ∀ {k e} → enter (fL a₀) sL k e → sL ≺ k → RV.Lane op q₀ a₀ k e
    back = proj₂ (proj₂ (proj₂ (proj₂ LAt)))

    fwd : ∀ {k e} → RV.Lane op q₀ a₀ k e → enter (fL a₀) sL k e
    fwd = lane-fwd op ROd fL Id If Q okQ xo l

    after : ∀ {k e} → enter (fL a₀) sL k e → sL ≺ k
    after r = world-after (InvAt.world (If a₀ sL oks) r) (InvAt.real (If a₀ sL oks) r)

    toL : ∀ {k e} → enter (LC.LaneD a₀) sL k e → enter (fL a₀) sL k e
    toL {k} {e} = subst (λ d → enter d sL k e) (sym (lane≡ a₀))

    fromL : ∀ {k e} → enter (fL a₀) sL k e → enter (LC.LaneD a₀) sL k e
    fromL {k} {e} = subst (λ d → enter d sL k e) (lane≡ a₀)

    ivMM : InvAt (Hots E₄) sL (enter (LC.MM a₀) sL)
    ivMM = subst (λ d → InvAt (Hots E₄) sL (enter d sL)) (mm-eq (λ i → there (there (there (there (ρ i))))) (f a₀) E₄ m) (inv-ev m (LaneStart.MMo (λ i → there (there (there (there (ρ i))))) (f a₀) E₄) E₄ g₂ sL oks)

    module TB = TakeBack true undone (LC.MM a₀) sL ivMM

    uncut : ∀ {k} → Under sL k → ¬ RV.CutAt op q₀ k
    uncut {k} uk ct =
      let op≡ = cut-switch op fL RO ct
          (q′ , a′ , xo′ , qq′ , q′k) = subst (λ o₀ → RV.CutAt o₀ q₀ k → Superseded RO q₀ k) (sym op≡) (λ z → z) ct
          uk′ = subst (λ z → Under z k) (switch-at op ROd fL Id If Q okQ xo l op≡) uk
      in [ (λ le → ≺-irrefl {q₀} (≺-≼-≺ {q₀} {q′} {q₀} qq′ le))
         , (λ (l′ , ls , e) → ro-nest xo (subst (λ z → RO z (out a′)) e xo′)) ]′
         (below-or-under q′ q₀ last (≺-trans {q′} {k} {q₀ ⊕ [ last ]} q′k (under-last q₀ uk′)))

    -- A `laneDone` of the lane is its take's failing value.
    dn-failed : ∀ {yd kd n v} → RV.Lane op q₀ a₀ yd (out (instEmit (mark (laneDone kd)) n)) → yd ≺ v → TB.Failed v
    dn-failed {yd} {kd} {n} {v} ld ydv = go (fromL (fwd ld)) ydv
      where
        go : ∀ {y} → enter (LC.LaneD a₀) sL y (out (instEmit (mark (laneDone kd)) n)) → y ≺ v → TB.Failed v
        go (TB.pass _ () _ , _) _
        go (TB.fail {q = w} xw nk _ _ , _) yv = w , _ , xw , nk , ≺-trans {w} {w ⊕ [ ix 0 ]} {v} (≺-ext w {ix 0} []) yv

  -- A LANE STARTED AT `y` SHOWS ITS BURST'S END, OR ITS `laneDone`, IN
  -- `y`'s INSTANT, before any later instant's source value.
  module Start {q₀ a₀ c n} (xo : RO q₀ (out a₀)) (rn : RV.Runs op q₀) (l : RV.Lane op q₀ a₀ c (out (instEmit (mark laneStart) n))) where
    open Run xo rn l

    LSR = LaneStart.lane-start-row (λ i → there (there (there (there (ρ i))))) (f a₀) E₄ m sL

    c≡ : c ≡ LC.startAt a₀ sL
    c≡ = start-once xo l (back (proj₁ LSR) (under-ext sL (proj₂ LSR)))

    uc : Under (sL ⊕ [ ix 0 ]) c
    uc = subst (Under (sL ⊕ [ ix 0 ])) (sym c≡) (proj₂ LSR)

    -- The start lies under the lane part's frame's first value.
    uc-fr : Under (LC.Bp a₀ (laneAt sL) ⊕ [ ix 0 ]) c
    uc-fr = subst (Under (LC.Bp a₀ (laneAt sL) ⊕ [ ix 0 ])) (sym c≡)
              (under-⊕ (under-⊕ (under-refl (LC.Bp a₀ (laneAt sL) ⊕ [ ix 0 ])) (ix 1)) (ix 0))

    c-inst : instantOf c ≡ instantOf sL
    c-inst = trans (under-inst uc) (inst-⊕ sL [ ix 0 ])

    Eb : Pos
    Eb = LC.burstAt a₀ sL

    mm-burst = LC.burst-row a₀ (LaneStart.fins (λ i → there (there (there (there (ρ i))))) (f a₀) E₄ (proj₂ g₂) m) sL

    -- It lies below the burst part's subscription.
    u-s : Under (sL ⊕ [ ix 1 ]) Eb
    u-s = under-trans (under-⊕ (under-refl (sL ⊕ [ ix 1 ])) (ix 1)) (proj₂ mm-burst)

    eb-c : instantOf Eb ≡ instantOf c
    eb-c = trans (trans (under-inst u-s) (inst-⊕ sL [ ix 1 ])) (sym c-inst)

    u-Eb : Under sL Eb
    u-Eb = under-trans (under-⊕ (under-refl sL) (ix 1)) u-s

    -- The merge's rows of the lane part's subscription and the burst's
    -- end lie under the lane's subscription.
    start-below : ∀ w → (c ⊕ [ sub w ]) ≺ Eb
    start-below w = ≺-trans {c ⊕ [ sub w ]} {sL ⊕ [ ix 1 ]} {Eb} (under-≺ sL (s≤s z≤n) (under-⊕ uc (sub w))) (under-ext (sL ⊕ [ ix 1 ]) u-s)

    module Shown {q} (sh : Shows₃ q) (cq : instantOf c ≺ⁱ instantOf q) where
      -- Its rows in its start's instant lie before the source value.
      at-c : ∀ v → instantOf v ≡ instantOf c → instantOf v ≺ⁱ instantOf q
      at-c v vc = subst (_≺ⁱ instantOf q) (sym vc) cq

      shown-M : ∀ {k e} → σ₃ k e → instantOf k ≡ instantOf c → ∀ {b} → e ≡ out b → ¬ ¬ M (k ⊕ [ sub LS.J ]) (out (Lr b))
      shown-M {k} σk kc {b} refl = sh σk (instant-≺ (k ⊕ [ sub LS.J ]) q (at-c (k ⊕ [ sub LS.J ]) (trans (inst-⊕ k [ sub LS.J ]) kc)))

      next-at : ∀ {w k b} → σ₃ k (out b) → instantOf k ≡ instantOf c → (c ⊕ [ sub w ]) ≺ k
              → (M (k ⊕ [ sub LS.J ]) (out (Lr b)) → Σ Pos λ n′ → M (k ⊕ [ sub LS.J ]) (out (Lr (instEmit (mark burstEnd) n′))) ⊎ Σ ℕ λ kd → M (k ⊕ [ sub LS.J ]) (out (Lr (instEmit (mark (laneDone kd)) n′))))
              → ¬ ¬ Next (c ⊕ [ sub w ])
      next-at {w} {k} σk kc ck sel κ = shown-M σk kc refl λ mk →
        let (n′ , mb) = sel mk
        in κ (k ⊕ [ sub LS.J ] , n′ , mb , ≺-trans {c ⊕ [ sub w ]} {k} {k ⊕ [ sub LS.J ]} ck (≺-ext k [])
             , trans (inst-⊕ k [ sub LS.J ]) (trans kc (sym (inst-⊕ c [ sub w ]))))

      -- No failure before the burst's end: the merge shows it, the lane
      -- with it.
      burst : ∀ w → ¬ TB.Failed Eb → ¬ ¬ Next (c ⊕ [ sub w ])
      burst w nF =
        let r′ = toL (TB.up (TB.pass (proj₁ mm-burst) tt nF))
        in next-at (lane-σ₃ xo rn (back r′ (after r′)) tt (uncut u-Eb) noend) eb-c (start-below w) (λ mb → _ , inj₁ mb)
        where
          noend : ∀ {d} → R d end → d ≺ Eb → ⊥
          noend = no-end-before xo rn (uncut u-Eb) (λ ld ydEb → nF (dn-failed ld ydEb))

      -- A failure before it: the first is the lane's `laneDone`.
      failed : ∀ w → TB.Failed Eb → ¬ ¬ Next (c ⊕ [ sub w ])
      failed w (f₀ , _ , x₀ , nk₀ , f₀Eb) κ = TB.min-fail x₀ nk₀ λ (fv , b , xf , nkf , nFf , ff₀) →
        let r′ = toL (TB.up (TB.fail xf nkf nFf tt))
            (kd , nd , b≡) = done-of b nkf
            cf : (c ⊕ [ sub w ]) ≺ fv
            cf = fail-past (λ i → there (there (there (there (ρ i))))) (f a₀) E₄ m sL xf nkf (under-⊕ uc-fr (sub w))
            fEb = ≼-≺-≺ {fv} {f₀} {Eb} ff₀ f₀Eb
            f-inst : instantOf fv ≡ instantOf (c ⊕ [ sub w ])
            f-inst = sandwich {c ⊕ [ sub w ]} {fv} {Eb} cf fEb (trans eb-c (sym (inst-⊕ c [ sub w ])))
            fc : instantOf (fv ⊕ [ ix 0 ]) ≡ instantOf c
            fc = trans (inst-⊕ fv [ ix 0 ]) (trans f-inst (inst-⊕ c [ sub w ]))
            uf : Under sL fv
            uf = [ (λ le → ⊥-elim (≺-irrefl {sL} (≺-≼-≺ {sL} {fv} {sL} (≺-trans {sL} {c ⊕ [ sub w ]} {fv} (under-ext sL (under-⊕ uc (sub w))) cf) le)))
                 , (λ (l′ , ls , e) → l′ ∷ ls , e) ]′
                 (below-or-under fv sL last (≺-trans {fv} {Eb} {sL ⊕ [ last ]} fEb (under-last sL u-s)))
            uf₀ = under-⊕ uf (ix 0)
            noend : ∀ {d} → R d end → d ≺ (fv ⊕ [ ix 0 ]) → ⊥
            noend = no-end-before xo rn (uncut uf₀) λ ld ydv →
              ≺-irrefl {fv ⊕ [ ix 0 ]} (subst (_≺ (fv ⊕ [ ix 0 ])) (lane-once m undone (inner a₀) E₄ g₂ sL oks (fwd ld) tt r′ nkf) ydv)
        in next-at (lane-σ₃ xo rn (back r′ (after r′)) tt (uncut uf₀) noend) fc (≺-trans {c ⊕ [ sub w ]} {fv} {fv ⊕ [ ix 0 ]} cf (≺-ext fv {ix 0} []))
               (λ mb → nd , inj₂ (kd , subst (λ b′ → M (fv ⊕ [ ix 0 ] ⊕ [ sub LS.J ]) (out (Lr b′))) b≡ mb)) κ

      shown : ∀ w → ¬ ¬ Next (c ⊕ [ sub w ])
      shown w κ = TB.em λ where
        (inj₁ F)  → failed w F κ
        (inj₂ nF) → burst w nF κ

  burst-next : ∀ {y n q} → M y (out (Lr (instEmit (mark laneStart) n)))
             → Shows₃ q → instantOf y ≺ⁱ instantOf q → ¬ ¬ Next y
  burst-next {y} {n} {q} my sh yq =
    let (c , w , σc , y≡) = lane-sent my
        (q₀ , a₀ , xo , rn , l , _) = σ₃-lane σc
        cq = subst (_≺ⁱ instantOf q) (trans (cong instantOf y≡) (inst-⊕ c [ sub w ])) yq
    in subst (λ y′ → ¬ ¬ Next y′) (sym y≡) (Start.Shown.shown xo rn l sh cq w)
