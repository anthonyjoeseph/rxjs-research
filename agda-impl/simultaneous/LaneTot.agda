{-# OPTIONS --guardedness #-}

-- A ROW THE SCAN'S SOURCE READS FINDS A ROUTE THE SCAN COUNTS: a value or
-- completion of any branch, and a live over, unless exempt.  The outer
-- and the closer are settled in `simultaneous.HeldSrc`; a lane's rows are
-- read here, over the lanes' own counts (`simultaneous.HeldLaneRoutes`).
module simultaneous.LaneTot where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-∃++)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (_|>′_)
import Data.Sum as Sum
open import Data.Bool using (T; true; false)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; Path; root; _≟ᵖ_; ix; sub; _⊕_; inside; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (DenEnv; out; enter; hot; _≼_; _≺_)
open import denotation.Read using (Run) renaming (_∷_ to _∷ᴿ_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ⊑-≼; InvAt; _⊑_; inside-⊑; ⊑-snoc; ⊕-assoc; ⊕-injˡ)
open import denotation.Laws.Modulus using (≺-absurd; ≺-≼-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.Shut using (r₀)
open import simultaneous.SObs using (lone; module Elaborate; Flat; laneB; outerB; closeB)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Routed using (Held; Early; Placed; Ex; Sync; Carried; cnt; c-value; c-stop; c-done; c-over; nameOf; nm; Valued; opos)
open import simultaneous.HeldConnect using (early-inst; rootOf-ext)
open import simultaneous.CombSent using (src-op)
open import simultaneous.Layers using (run-tail; run-after) renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.LaneLocal using (Fit; Fine)
open import simultaneous.LaneEpoch using (module Lanes)
open import simultaneous.FlatLanes using (Tg; BProj; module BProj; keep; drop; tagged)
open import simultaneous.LaneSplit using (Ln)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev; init; past; from-++)
open import simultaneous.FlatSim using (tot)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done)
open import simultaneous.HeldLanes using (module CombLanes; bproj-mem)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.LaneHold using (module LaneHold)
open import simultaneous.FlatHeld using (past-app)
open import simultaneous.HeldKeep using (Keeps; Along; OverIn; held-on; at-on; Named; names-of; spent-on)
open import Data.Bool.Properties using (¬-not)
open import simultaneous.HeldTake using (ex-ext)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; each; laneˢ; count; opening; Input; Out; react)

-- A branch's row met is a row of its projection, and back.
opaque
  bproj-in : ∀ {A B b} {h : IE A → IE B} {J rx rs k v} → BProj b h J rx rs → (k , out (Tg b v)) ∈ rx
           → Σ Pos λ y → Σ (IE A) λ x → k ≡ y ⊕ [ sub J ] × v ≡ h x × (y , out x) ∈ rs
  bproj-in (keep pr) (here refl) = _ , _ , refl , refl , here refl
  bproj-in (keep pr) (there i) = let (y , x , e₁ , e₂ , j) = bproj-in pr i in y , x , e₁ , e₂ , there j
  bproj-in {b = b} (drop nl pr) (here refl) = ⊥-elim (tagged b nl)
  bproj-in (drop nl pr) (there i) = bproj-in pr i

opaque
  bproj-out : ∀ {A B b} {h : IE A → IE B} {J rx rs y e} → BProj b h J rx rs → (y , e) ∈ rs
            → Σ (IE A) λ x → e ≡ out x × (y ⊕ [ sub J ] , out (Tg b (h x))) ∈ rx
  bproj-out (keep pr) (here refl) = _ , refl , here refl
  bproj-out (keep pr) (there j) = let (x , e , i) = bproj-out pr j in x , e , there i
  bproj-out (drop _ pr) j = let (x , e , i) = bproj-out pr j in x , e , there i

-- A minimum of a nonzero count that is zero is zero at its other side.
⊓-zero : ∀ i j → ¬ i ≡ 0 → i ℕ.⊓ j ≡ 0 → j ≡ 0
⊓-zero zero    _       nz _  = ⊥-elim (nz refl)
⊓-zero (suc _) zero    _  _  = refl
⊓-zero (suc _) (suc _) _  ()

module LaneTot (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Hand; queued-hand; hand-live; module Hand)
  open Lanes {B} op Own (LaneMark laneStart) DoneMark act LaneEmit using (OC; oc-total; oc[]; oc-in; oc-out)

  -- Whether a row lies in a subscription's burst.
  sync? : ∀ c y → Dec (T (inside c y) × rootOf y ≡ rootOf c)
  sync? c y with inside c y | rootOf y ≟ᵖ rootOf c
  ... | true  | yes e = yes (tt , e)
  ... | true  | no ne = no λ (_ , e) → ne e
  ... | false | _     = no λ (t , _) → t

  -- A positive count, from its not being none.
  pos-tot : ∀ {n} → (n ≡ 0 → ⊥) → Σ ℕ λ k → n ≡ suc k
  pos-tot {zero} nz = ⊥-elim (nz refl)
  pos-tot {suc k}  _  = k , refl

  -- No routes at all, none through the lanes.
  lanes-of : ∀ {S} → tot S ≡ 0 → Flat.lanes S ≡ 0
  lanes-of {S} z = ℕP.n≤0⇒n≡0 (subst (Flat.lanes S ≤_) z
    (ℕP.≤-trans (ℕP.m≤n+m (Flat.lanes S) (Flat.outer S)) (ℕP.≤-trans (ℕP.m≤m+n _ (Flat.held S)) (ℕP.m≤m+n _ (Flat.parked S)))))

  -- A ROW OF THE LANES THE SOURCE MEETS IS SOME LANE'S EMIT.
  opaque
    row-emit : ∀ rx₁ {q v rx₂} → Met M (rx₁ ++ (q , out (Ln v)) ∷ rx₂) → Σ Pos λ Q → LaneEmit Q (q , out (Ln v)) v
    row-emit rx₁ {v = v} mt =
      let (rs , pr , run , _) = lane-run mt
          (y , y≡ , j) = bproj-mem pr (∈-++⁺ʳ rx₁ (here refl))
          (Q , a , xo , _ , l , _) = σ₃-lane (proj₁ (run-row∈ run j))
      in Q , a , y , xo , cong (λ k′ → (k′ , out (Ln v))) y≡ , l

  -- A lane's value or completion lies before its step's over.
  row-early : ∀ rx₁ {q x rx₂} → Met M (rx₁ ++ (q , out (Ln x)) ∷ rx₂) → Opens x → Early q
  row-early rx₁ mt o with m-rows (proj₁ (run-row∈ mt (∈-++⁺ʳ rx₁ (here refl)))) tt
  ... | lane {w = w} y = early-inst [ sub w ] (fine-early o (Fit.fine lane-fit y))
    where
      fine-early : ∀ {x y′} → Opens x → Fine x y′ → Early y′
      fine-early o-value e = e
      fine-early o-done  e = e

  -- NO OVER OF A ROW'S INSTANT COMES BEFORE IT, if it lies before the over.
  over-early : ∀ rx₁ {q e rx₂} → Met M (rx₁ ++ (q , e) ∷ rx₂) → Early q
             → ∀ {k b n} → (k , out (Tg b (instEmit (mark over) n))) ∈ rx₁ → instantOf k ≡ instantOf q → ⊥
  over-early rx₁ {q} mt eq {k} i ik =
    let (v , ok′) = late (proj₁ (run-row∈ (run-prefix rx₁ mt) i))
        rq = cong (_∙ []) ik
        (qo , _) = eq (subst Valued rq v)
    in ≺-absurd {k} {q} (met-before rx₁ mt i) (≺-≼-≺ {q} {opos (rootOf q)} {k} qo (subst (λ r → opos r ≼ k) rq (⊑-≼ ok′)))

  -- No routes at all, none held.
  held-of : ∀ {S} → tot S ≡ 0 → Flat.held S ≡ 0
  held-of {S} z = ℕP.n≤0⇒n≡0 (subst (Flat.held S ≤_) z
    (ℕP.≤-trans (ℕP.m≤n+m (Flat.held S) (Flat.outer S ℕ.+ Flat.lanes S)) (ℕP.m≤m+n _ (Flat.parked S))))

  -- THE ROUTES HANDED STAY HELD along the rows read past the base: none
  -- asks them back (`held-on`).
  hand-on : ∀ rx₁ {sb z e rx₂} → Met M (rx₁ ++ (z , e) ∷ rx₂) → (H : Hand rx₁ sb z) → ∀ w {rest} → Hand.r₂ H ≡ w ++ rest
          → ¬ Flat.held (proj₁ (react op (past op init (Hand.r₁ H)) (Hand.xd H))) ≡ 0
          → (OverIn w → Flat.spent (proj₁ (past op (react op (past op init (Hand.r₁ H)) (Hand.xd H)) w)) ≡ false)
          → ¬ Flat.held (proj₁ (past op (react op (past op init (Hand.r₁ H)) (Hand.xd H)) w)) ≡ 0
  hand-on rx₁ {z = z} mt H w {rest} eqw hd lv = held-on op (nameOf z) o w along at hd lv
    where
      open Hand H

      o : Out B
      o = react op (past op init r₁) xd

      along : Along op (nameOf z) o w
      along a {q} {x} c eq = keeps x (trans eqw (trans (cong (_++ rest) eq) (++-assoc a ((q , out x) ∷ c) rest)))
                               (proj₁ (run-row∈ mt (∈-++⁺ˡ in₁))) (inst i)
        where
          i : (q , out x) ∈ r₂
          i = subst (_ ∈_) (sym eqw) (∈-++⁺ˡ (subst (_ ∈_) (sym eq) (∈-++⁺ʳ a (here refl))))

          in₁ : (q , out x) ∈ rx₁
          in₁ = subst (_ ∈_) (sym split) (∈-++⁺ʳ r₁ (there i))

          keeps : ∀ x′ → r₂ ≡ a ++ (q , out x′) ∷ (c ++ rest) → M q (out x′) → instantOf q ≡ instantOf z
                → Keeps (nameOf z) (proj₁ (past op o a)) x′
          keeps nothing                                          _ _ _ = tt
          keeps (just (inj₂ _))                                  _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (value _) _)))         _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark begin) _)))      _ mq iq = trans (named mq) (cong (λ w′ → nm (w′ ∙ [])) iq)
          keeps (just (inj₁ (_ , instEmit (mark (laneDone _)) _))) e _ _ = dones a (c ++ rest) e
          keeps (just (inj₁ (_ , instEmit (mark burstEnd) _)))   e _ _ = bursts a (c ++ rest) e
          keeps (just (inj₁ (_ , instEmit (mark stop) _)))       _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark over) _)))       _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark outerOpen) _)))  _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark outerClose) _))) _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark laneStart) _)))  _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark outerDone) _)))  _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark subscribed) _))) _ _ _ = tt
          keeps (just (inj₁ (_ , instEmit (mark completed) _)))  _ _ _ = tt

  -- A HAND-OFF WHOSE `laneDone` LIES IN A PREFIX LEAVES THE SCAN PAST THE
  -- PREFIX HOLDING, unspent: the routes handed stay held (`hand-on`).
  hand-before : ∀ rx₀ r₁ {Z e r₂} → Met M ((rx₀ ++ r₁) ++ (Z , e) ∷ r₂) → ∀ {sb} (H : Hand (rx₀ ++ r₁) sb Z)
              → Flat.spent (St rx₀) ≡ false → tot (St rx₀) ≡ 0
              → (Σ (List Row) λ m′ → rx₀ ≡ Hand.r₁ H ++ (Hand.d H , out (Hand.xd H)) ∷ m′ × Hand.r₂ H ≡ m′ ++ r₁) → ⊥
  hand-before rx₀ r₁ {Z} mt H sp₀ t0 (m′ , e₁ , e₂) =
    hand-on (rx₀ ++ r₁) mt H m′ e₂ (Hd.held ⊤ (λ _ _ → tt) res) (λ _ → subst (λ S → Flat.spent (proj₁ S) ≡ false) pastA sp₀)
      (subst (λ S → Flat.held (proj₁ S) ≡ 0) pastA (held-of {St rx₀} t0))
    where
      module Hd = Hand H

      t≢f : true ≡ false → ⊥
      t≢f ()

      pastA : past op init rx₀ ≡ past op (react op (past op init Hd.r₁) Hd.xd) m′
      pastA = trans (cong (past op init) e₁) (past-app op init Hd.r₁ (no-end (rx₀ ++ r₁) mt Hd.r₁ Hd.split))

      named′ : Named (nameOf Z) ((Hd.d , out Hd.xd) ∷ m′)
      named′ b {q} {x} c eq = Hd.named₂ b (c ++ r₁)
        (trans (cong ((Hd.d , out Hd.xd) ∷_) e₂) (trans (cong (_++ r₁) eq) (++-assoc b ((q , out x) ∷ c) r₁)))

      res : Live? Hd.r₁ ⊤
      res _ = ¬-not λ e → t≢f (trans (sym (subst (λ S → Flat.spent (proj₁ S) ≡ true) (sym pastA)
                (spent-on op (nameOf Z) (past op init Hd.r₁) ((Hd.d , out Hd.xd) ∷ m′) named′ Hd.at₁ e))) sp₀)

  -- IN A QUEUED LANE'S SUBSCRIBE BURST, THE SCAN IS AT ITS ROW'S INSTANT
  -- AND HOLDS THE ROUTES HANDED IT.
  queued-state : ∀ rx₁ {y v rx₂} (Ov : Set) → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
               → ∀ {Q a} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y
               → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs (y ⊕ [ sub LS.J ])
               → Flat.at (St rx₁) ≡ nameOf (y ⊕ [ sub LS.J ]) × ¬ Flat.held (St rx₁) ≡ 0
  queued-state rx₁ {y} Ov mt xo l nq sy ovf res nx =
    subst (λ S → Flat.at (proj₁ S) ≡ nameOf z) (sym past≡) (at-on op (nameOf z) o r₂ named-r at)
    , λ h₀ → hand-on rx₁ mt H r₂ (sym (++-identityʳ r₂)) (held Ov (proj₁ hl) (proj₂ hl)) lv (subst (λ S → Flat.held (proj₁ S) ≡ 0) past≡ h₀)
    where
      z : Pos
      z = y ⊕ [ sub LS.J ]

      H : Hand rx₁ (sub-at xo l) z
      H = queued-hand rx₁ mt xo l nq sy nx
      open Hand H

      hl : OvBefore r₁ d Ov × Live? r₁ Ov
      hl = hand-live rx₁ mt H ovf res

      o : Out B
      o = react op (past op init r₁) xd

      past≡ : past op init rx₁ ≡ past op o r₂
      past≡ = trans (cong (past op init) split) (past-app op init r₁ (no-end rx₁ mt r₁ split))

      in₁ : ∀ {x} → x ∈ r₂ → x ∈ rx₁
      in₁ {x} i = subst (x ∈_) (sym split) (∈-++⁺ʳ r₁ (there i))

      named-r : Named (nameOf z) r₂
      named-r a {q} {x} c eq = names-of x (begin-named (subst (_ ∈_) (sym eq) (∈-++⁺ʳ a (here refl))))
        where
          begin-named : ∀ {x′} → (q , out x′) ∈ r₂ → ∀ {b n} → x′ ≡ just (inj₁ (b , instEmit (mark begin) n)) → n ≡ nameOf z
          begin-named i refl = trans (named (proj₁ (run-row∈ mt (∈-++⁺ˡ (in₁ i))))) (cong (λ w → nm (w ∙ [])) (inst i))

      lv : OverIn r₂ → Flat.spent (proj₁ (past op o r₂)) ≡ false
      lv (a , k , b , n , c , eq) = lv-at (subst ((k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈_) (sym eq) (∈-++⁺ʳ a (here refl)))
        where
          lv-at : (k , out (just (inj₁ (b , instEmit (mark over) n)))) ∈ r₂ → Flat.spent (proj₁ (past op o r₂)) ≡ false
          lv-at i = subst (λ S → Flat.spent (proj₁ S) ≡ false) past≡ (res (inj₂ (ovf (in₁ i) (inst i))))

  lane-queued : ∀ rx₁ {y v rx₂} (Ov : Set) → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
              → ∀ {Q a} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → ¬ sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y
              → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs′ (y ⊕ [ sub LS.J ])
              → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  lane-queued rx₁ Ov mt xo l nq sy ovf res nx = pos-tot λ z₀ → proj₂ (queued-state rx₁ Ov mt xo l nq sy ovf res (λ e → nx (there (there (there (there (there e))))))) (held-of {St rx₁} z₀)

  -- The real flatMap's outer holds each outer row once.
  opaque
    ro-inj : ∀ r r′ → ro-at r ≡ ro-at r′ → r ≡ r′
    ro-inj r r′ e = ⊕-injˡ r r′ (⊕-injˡ (r ⊕ [ sub q₀ ]) (r′ ⊕ [ sub q₀ ]) (⊕-injˡ ((r ⊕ [ sub q₀ ]) ⊕ [ ix 1 ]) ((r′ ⊕ [ sub q₀ ]) ⊕ [ ix 1 ])
                      (trans (rw r) (trans e (sym (rw r′))))))
      where
        q₀ : Pos
        q₀ = p₀₀ ⊕ [ ix 1 ]

        rw : ∀ x → ((x ⊕ [ sub q₀ ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ] ≡ ro-at x
        rw x = trans (⊕-assoc (x ⊕ [ sub q₀ ]) [ ix 1 ] [ ix 0 ]) (⊕-assoc x [ sub q₀ ] (ix 1 ∷ ix 0 ∷ []))

  -- WITH THE OUTER VALUE'S OPEN MET AND NOTHING PAST THE VALUE MET, the
  -- outer's count is its count ahead of the value, which `cov` holds.
  cv-at : ∀ rx₁ {r a n N} → σ₁ r (out (instEmit (value a) n))
        → (∀ rs₁ {x′} rs₂ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ (r , out x′) ∷ rs₂) → Met σ₁ (rs₁ ++ (r , out x′) ∷ rs₂) → rs₂ ≡ [])
        → (∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ [ (r , out (instEmit (value a) n)) ])
             → Met σ₁ (rs₁ ++ [ (r , out (instEmit (value a) n)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (N , suc k))
        → Any (OpenMark (ro-at r)) rx₁
        → ∀ {rs} → BProj outerB (opening {A} {B}) OS.J rx₁ rs → Met σ₁ rs → Σ ℕ λ k → cnt rs ≡ (N , suc k)
  cv-at rx₁ {r} {a} {n} σr none-past cov oa pr rσ with find oa
  ... | _ , xi , (_ , r′ , _ , _ , eq , refl) with ro-inj r r′ eq
  ...   | refl with bproj-in pr xi
  ...     | y′ , x′ , e₁ , _ , j with ⊕-injˡ r y′ e₁
  ...       | refl with ∈-∃++ j
  ...         | rs₁ , rs₂ , refl with none-past rs₁ rs₂ pr rσ
  ...           | refl with InvAt.func I₁ (proj₁ (proj₁ (run-row∈ rσ (∈-++⁺ʳ rs₁ (here refl))))) (proj₁ σr)
  ...             | refl =
    let (k , c′) = cov rs₁ pr rσ
    in k , trans (from-++ r₀ rs₁ ((r , out (instEmit (value a) n)) ∷ [])) c′

  -- …outside the exempt instants, which the outer covers.
  opaque
    cv-in : ∀ rx₁ {r a n Y} → σ₁ r (out (instEmit (value a) n))
          → (∀ rs₁ {x′} rs₂ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ (r , out x′) ∷ rs₂) → Met σ₁ (rs₁ ++ (r , out x′) ∷ rs₂) → rs₂ ≡ [])
          → ¬ Ex ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) r → rootOf Y ≡ rootOf r → Any (OpenMark (ro-at r)) rx₁
          → ∀ {rs} → BProj outerB (opening {A} {B}) OS.J rx₁ rs → Met σ₁ rs → Σ ℕ λ k → cnt rs ≡ (nameOf Y , suc k)
    cv-in rx₁ σr none-past nr ro = cv-at rx₁ σr none-past λ rs₁ _ rσ →
      let (k , c′) = Held.covered H₁ (σ₁-run rσ) rs₁ [] refl c-value nr in k , trans c′ (cong (_, suc k) (cong nm (sym ro)))

  -- Past the value, the outer meets nothing before a row under it that
  -- everything met lies before.
  none-past-at : ∀ rx₁ {r a n Y} → σ₁ r (out (instEmit (value a) n)) → r ⊑ Y → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ Y)
               → ∀ rs₁ {x′} rs₂ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ (r , out x′) ∷ rs₂) → Met σ₁ (rs₁ ++ (r , out x′) ∷ rs₂) → rs₂ ≡ []
  none-past-at rx₁ σr rY before rs₁ []             _  _  = refl
  none-past-at rx₁ {r} {Y = Y} σr rY before rs₁ ((k , e) ∷ rs₃) pr rσ = ⊥-elim (≺-absurd {k ⊕ [ sub OS.J ]} {Y} kY Yk)
    where
      rk : r ≺ k
      rk with run-tail rs₁ rσ
      ... | _ ∷ᴿ rn = run-after rn (here refl)

      σk : σ₁ k e
      σk = proj₁ (run-row∈ rσ (∈-++⁺ʳ rs₁ (there (here refl))))

      kY : (k ⊕ [ sub OS.J ]) ≺ Y
      kY = before (proj₂ (proj₂ (bproj-out pr (∈-++⁺ʳ rs₁ (there (here refl))))))

      nk : r ⊑ (k ⊕ [ sub OS.J ]) → ⊥
      nk rk′ with ⊑-snoc k rk′
      ... | inj₁ r⊑k = ≺-irrefl {r} (subst (r ≺_) (OuterRow.σ₁-lead σr σk r⊑k) rk)
      ... | inj₂ eq  = ≺-absurd {r} {k} rk (subst (k ≺_) (sym eq) (≺-ext k []))

      Yk : Y ≺ (k ⊕ [ sub OS.J ])
      Yk = past-sub {r} {Y} {k ⊕ [ sub OS.J ]} rY (≺→≼ {r} {k ⊕ [ sub OS.J ]} (≺-trans {r} {k} {k ⊕ [ sub OS.J ]} rk (≺-ext k []))) nk

  -- A LANE SUBSCRIBED AT ITS OUTER VALUE HAS ITS BURST BEFORE THE
  -- CLOSER'S `outerDone`, which lies past everything under the value
  -- (`simultaneous.CloseDone`).
  room-mark : ∀ {Q a y v} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y
            → ∀ {k n} → M k (out (Tg closeB (instEmit (mark outerDone) n))) → (y ⊕ [ sub LS.J ]) ≺ k
  room-mark {y = y} xo l sq sy mk with ro-row xo | close-sent mk
  ... | r , _ , σr , refl | c′ , w′ , σk , refl =
    subst (_≺ (c′ ⊕ [ sub w′ ])) (sym Yr) (CD.below-done σr (proj₁ σk) (_ , refl) (p₀₀ ⊕ [ ix 1 ]) zs′ w′)
    where
      ws : Path
      ws = proj₁ (inside-⊑ (sub-at xo l) y (proj₁ sy))

      zs′ : Path
      zs′ = ix 1 ∷ ix 0 ∷ ix 1 ∷ ws L.++ [ sub LS.J ]

      Yr : (y ⊕ [ sub LS.J ]) ≡ r ⊕ (sub (p₀₀ ⊕ [ ix 1 ]) ∷ zs′)
      Yr = trans (cong (_⊕ [ sub LS.J ]) (trans (proj₂ (inside-⊑ (sub-at xo l) y (proj₁ sy))) (cong (_⊕ ws) sq)))
             (trans (⊕-assoc ((ro-at r) ⊕ [ ix 1 ]) ws [ sub LS.J ])
               (trans (⊕-assoc (ro-at r) [ ix 1 ] (ws L.++ [ sub LS.J ]))
                 (⊕-assoc r (sub (p₀₀ ⊕ [ ix 1 ]) ∷ ix 1 ∷ ix 0 ∷ []) (ix 1 ∷ ws L.++ [ sub LS.J ]))))

  -- A LANE SUBSCRIBED AT ITS OUTER VALUE BURSTS BELOW THE VALUE'S OUTER
  -- ROW.
  room-at : ∀ {r a y v} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y (out v)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
          → Sync (sub-at xo l) y → Σ Path λ ws → (y ⊕ [ sub LS.J ]) ≡ ro-at r ⊕ (ix 1 ∷ ws)
  room-at {r} {y = y} xo l sq sy =
    ws L.++ [ sub LS.J ]
    , trans (cong (_⊕ [ sub LS.J ]) (trans (proj₂ (inside-⊑ (sub-at xo l) y (proj₁ sy))) (cong (_⊕ ws) sq)))
        (trans (⊕-assoc ((ro-at r) ⊕ [ ix 1 ]) ws [ sub LS.J ]) (⊕-assoc (ro-at r) [ ix 1 ] (ws L.++ [ sub LS.J ])))
    where
      ws : Path
      ws = proj₁ (inside-⊑ (sub-at xo l) y (proj₁ sy))

  -- BEFORE THE BURST OF A LANE SUBSCRIBED AT ITS OUTER VALUE, the scan met
  -- the value's open.
  room-opened : ∀ rx₁ {y v rx₂} → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
              → ∀ {Q a} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y
              → ¬ ¬ Any (OpenMark Q) rx₁
  room-opened rx₁ {y} mt xo l sq sy with ro-row xo
  ... | r , n , σr , refl =
    let (ws , Y₁) = room-at xo l sq sy
    in met-open rx₁ mt σr (≺-trans {r ⊕ [ sub OS.J ]} {ro-at r} {y ⊕ [ sub LS.J ]} (J≺ro r)
         (subst (ro-at r ≺_) (sym Y₁) (≺-ext (ro-at r) ws)))

  -- WITH THE OPEN OF A VALUE MET, AT A POINT BEFORE THE BURST OF A LANE
  -- SUBSCRIBED AT IT, the outer's route of the value holds the burst's
  -- instant: the outer meets nothing past the value before the burst does,
  -- and the closer's `outerDone` lies past everything under the value
  -- (`simultaneous.CloseDone`).
  room-tot-ro : ∀ rx₁ {W} (Ov : Set) → Met M (rx₁ ++ W) → ∀ {Q a y v} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v))
              → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ (y ⊕ [ sub LS.J ]))
              → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov
              → (∀ {r a′ n} → σ₁ r (out (instEmit (value a′) n)) → Q ≡ ro-at r
                   → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ [ (r , out (instEmit (value a′) n)) ])
                   → Met σ₁ (rs₁ ++ [ (r , out (instEmit (value a′) n)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf (y ⊕ [ sub LS.J ]) , suc k))
              → Any (OpenMark Q) rx₁
              → ∀ r {n} → σ₁ r (out (instEmit (value a) n)) → Q ≡ ro-at r → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  room-tot-ro rx₁ Ov mw {y = y} xo l sq sy before ovf res cv oa r σr refl =
    let (rs , pr , rσ , _) = OS.run′ (subst (λ d → Run (enter d P) nothing rx₁) (src-op tk env′ m) (run-prefix rx₁ mw))
        (_ , cov) = cv-at rx₁ σr (none-past-at rx₁ σr (sub q₀ ∷ zs′ , Yr) before) (cv σr refl) oa pr rσ
        (_ , k , o) = outer-held-at rx₁ Ov mw Y before ovf res nod rs pr cov
    in k ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S , cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o
    where
      S = St rx₁

      q₀ : Pos
      q₀ = p₀₀ ⊕ [ ix 1 ]

      Y : Pos
      Y = y ⊕ [ sub LS.J ]

      zs′ : Path
      zs′ = ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ (room-at xo l sq sy)

      Yr : Y ≡ r ⊕ (sub q₀ ∷ zs′)
      Yr = trans (proj₂ (room-at xo l sq sy)) (⊕-assoc r (sub q₀ ∷ ix 1 ∷ ix 0 ∷ []) (ix 1 ∷ proj₁ (room-at xo l sq sy)))

      nod : ∀ {k n} → M k (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) → k ≺ Y → instantOf k ≡ instantOf Y → ⊥
      nod {k} mk kY _ = ≺-absurd {k} {Y} kY (room-mark xo l sq sy mk)

  room-tot-at : ∀ rx₁ {W} (Ov : Set) → Met M (rx₁ ++ W) → ∀ {Q a y v} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v))
              → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ (y ⊕ [ sub LS.J ]))
              → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov
              → (∀ {r a′ n} → σ₁ r (out (instEmit (value a′) n)) → Q ≡ ro-at r
                   → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ [ (r , out (instEmit (value a′) n)) ])
                   → Met σ₁ (rs₁ ++ [ (r , out (instEmit (value a′) n)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf (y ⊕ [ sub LS.J ]) , suc k))
              → Any (OpenMark Q) rx₁ → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  room-tot-at rx₁ Ov mw xo l sq sy before ovf res cv oa = ro-row xo |>′ λ (r , _ , σr , qr) → room-tot-ro rx₁ Ov mw xo l sq sy before ovf res cv oa r σr qr

  -- The body of `room-tot`, at the value's row.
  room-tot-r : ∀ rx₁ {W} (Ov : Set) → Met M (rx₁ ++ W) → ∀ {r a y v} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y (out v))
             → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ] → Sync (sub-at xo l) y → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ (y ⊕ [ sub LS.J ]))
             → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs′ (y ⊕ [ sub LS.J ]) → Any (OpenMark (ro-at r)) rx₁
             → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  room-tot-r rx₁ Ov mw {r} {y = y} xo l sq sy before ovf res nx = room-tot-at rx₁ Ov mw xo l sq sy before ovf res cv
    where
      q₀ : Pos
      q₀ = p₀₀ ⊕ [ ix 1 ]

      zs′ : Path
      zs′ = ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ (room-at xo l sq sy)

      Yr : y ⊕ [ sub LS.J ] ≡ r ⊕ (sub q₀ ∷ zs′)
      Yr = trans (proj₂ (room-at xo l sq sy)) (⊕-assoc r (sub q₀ ∷ ix 1 ∷ ix 0 ∷ []) (ix 1 ∷ proj₁ (room-at xo l sq sy)))

      cv≡ : ∀ {r′ a′ n′} → r ≡ r′ → ∀ rs₁ → Met σ₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ])
          → Σ ℕ λ k → cnt rs₁ ≡ (nameOf (y ⊕ [ sub LS.J ]) , suc k)
      cv≡ refl rs₁ rσ =
        let (k , c′) = Held.covered H₁ (σ₁-run rσ) rs₁ [] refl c-value (λ e → nx (subst (Ex cs′) (sym Yr) (ex-below (sub q₀ ∷ zs′) e)))
        in k , trans c′ (cong (_, suc k) (cong nm (sym (trans (cong rootOf Yr) (rootOf-ext r (sub q₀ ∷ zs′))))))

      cv : ∀ {r′ a′ n′} → σ₁ r′ (out (instEmit (value a′) n′)) → ro-at r ≡ ro-at r′
         → ∀ rs₁ → BProj outerB (opening {A} {B}) OS.J rx₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ])
         → Met σ₁ (rs₁ ++ [ (r′ , out (instEmit (value a′) n′)) ]) → Σ ℕ λ k → cnt rs₁ ≡ (nameOf (y ⊕ [ sub LS.J ]) , suc k)
      cv {r′} _ eq rs₁ _ rσ = cv≡ (ro-inj r r′ eq) rs₁ rσ

  -- …outside the exempt instants, which the outer covers.
  room-tot : ∀ rx₁ {W} (Ov : Set) → Met M (rx₁ ++ W) → ∀ {Q a y v} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v))
           → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ (y ⊕ [ sub LS.J ]))
           → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs′ (y ⊕ [ sub LS.J ]) → Any (OpenMark Q) rx₁
           → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  room-tot rx₁ Ov mw {y = y} xo l sq sy before ovf res nx with ro-row xo
  ... | r , _ , _ , refl = room-tot-r rx₁ Ov mw xo l sq sy before ovf res nx

  -- IN THE BURST OF A LANE SUBSCRIBED AT ITS OUTER VALUE, the outer's
  -- route of that value holds it.
  lane-room : ∀ rx₁ {y v rx₂} (Ov : Set) → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
            → ∀ {Q a} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → sub-at xo l ≡ Q ⊕ [ ix 1 ] → Sync (sub-at xo l) y
            → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs′ (y ⊕ [ sub LS.J ])
            → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  lane-room rx₁ Ov mt xo l sq sy ovf res nx = pos-tot λ z₀ → room-opened rx₁ mt xo l sq sy λ oa →
    ℕP.0≢1+n (trans (sym z₀) (proj₂ (room-tot rx₁ Ov mt xo l sq sy (met-before rx₁ mt) ovf res nx oa)))

  -- IN A LANE'S OWN SUBSCRIBE BURST, a route of the outer value that
  -- started the lane holds it, or, for a lane rxjs queued, a route an
  -- ended lane handed on (`held`).
  lane-burst : ∀ rx₁ {y v rx₂} (Ov : Set) → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
             → ∀ {Q a} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out v)) → Sync (sub-at xo l) y
             → OvBefore rx₁ (y ⊕ [ sub LS.J ]) Ov → Live? rx₁ Ov → ¬ Ex cs′ (y ⊕ [ sub LS.J ])
             → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  lane-burst rx₁ Ov mt {Q} xo l sy ovf res nx with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | yes sq = lane-room rx₁ Ov mt xo l sq sy ovf res nx
  ... | no nq  = lane-queued rx₁ Ov mt xo l nq sy ovf res nx

  -- A LANE IS LIVE AT EACH OF ITS CARRIED ROWS: started, not done, not
  -- cut.
  lane-alive : ∀ rx₁ {y v rx₂} → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln v)) ∷ rx₂)
             → ∀ {Q a} → RO Q (out a) → RV.Lane op Q a y (out v) → Carried (out v) → AC.Live [] rx₁ Q
  lane-alive rx₁ mt xo l c-value = lane-live rx₁ mt (_ , _ , xo , refl , l) tt (λ ()) (λ ())
  lane-alive rx₁ mt xo l c-stop  = lane-live rx₁ mt (_ , _ , xo , refl , l) tt (λ ()) (λ ())
  lane-alive rx₁ mt xo l c-over  = lane-live rx₁ mt (_ , _ , xo , refl , l) tt (λ ()) (λ ())
  lane-alive rx₁ mt xo l c-done  = lane-live rx₁ mt (_ , _ , xo , refl , l) tt (λ ()) (λ ())

  -- A ROW OF A LANE'S FINDS A ROUTE: in the lane's burst, or past it the
  -- lane's own, which the lanes counter holds.
  lane-carried : ∀ rx₁ {q x rx₂} (Ov : Set) → Met M (rx₁ ++ (q , out (Ln x)) ∷ rx₂) → Carried (out x)
               → OvBefore rx₁ q Ov → Live? rx₁ Ov → ¬ Ex cs′ q → Σ ℕ λ k → tot (St rx₁) ≡ suc k
  lane-carried rx₁ Ov mt car ovf res nx = row-emit rx₁ mt |>′ λ (Q , a , y , xo , eq , l) →
    carried-at rx₁ Ov xo l eq mt car ovf res nx (sync? (sub-at xo l) y)
    where
      carried-at : ∀ rx₁ {q x rx₂} (Ov : Set) {Q a y} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x))
                 → (q , out (Ln x)) ≡ (y ⊕ [ sub LS.J ] , out (Ln x)) → Met M (rx₁ ++ (q , out (Ln x)) ∷ rx₂) → Carried (out x)
                 → OvBefore rx₁ q Ov → Live? rx₁ Ov → ¬ Ex cs′ q → Dec (Sync (sub-at xo l) y) → Σ ℕ λ k → tot (St rx₁) ≡ suc k
      carried-at rx₁ Ov xo l refl mt car ovf res nx (yes sy) = lane-burst rx₁ Ov mt xo l sy ovf res nx
      carried-at rx₁ Ov {Q = Q} {y = y} xo l refl mt car ovf res nx (no ns) = pos-tot λ z → oc-total Q rx₁ λ (c , oc) →
        let (k , c≡) = lane-own rx₁ mt xo l ns car nx oc
        in lanes-floor rx₁ Ov mt (lane-alive rx₁ mt xo l car) oc
             (trans (cong proj₁ c≡) (cong nm (sym (rootOf-ext y [ sub LS.J ])))) (λ e → ℕP.0≢1+n (trans (sym e) (cong proj₂ c≡)))
             ovf res (lanes-of {St rx₁} z)

  -- A LANE'S VALUE OR COMPLETION: no over of its instant comes first.
  lane-tot : ∀ rx₁ {q x rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (laneB , x)))) ∷ rx₂) → Opens x → ¬ Ex cs′ q
           → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  lane-tot rx₁ mt o = lane-carried rx₁ ⊥ mt (opens-carried o) (λ i ik → over-early rx₁ mt (row-early rx₁ mt o) i ik) [ (λ f → f) , ⊥-elim ]′
    where
      opens-carried : ∀ {x} → Opens x → Carried (out x)
      opens-carried o-value = c-value
      opens-carried o-done  = c-done

  -- A LANE'S LIVE OVER.
  lane-over : ∀ rx₁ {q n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (laneB , instEmit (mark over) n)))) ∷ rx₂)
            → Flat.spent (proj₁ (past op init rx₁)) ≡ false → ¬ Ex cs′ q
            → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  lane-over rx₁ mt sp = lane-carried rx₁ ⊤ mt c-over (λ _ _ → tt) (λ _ → sp)

  value-tot : ∀ rx₁ {q b x rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (b , x)))) ∷ rx₂) → Opens x → ¬ Ex cs′ q
            → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  value-tot rx₁ {b = laneB}  = lane-tot rx₁
  value-tot rx₁ {b = outerB} = outer-tot rx₁
  value-tot rx₁ {b = closeB} = close-tot rx₁

  over-tot : ∀ rx₁ {q b n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (b , instEmit (mark over) n)))) ∷ rx₂)
           → Flat.spent (proj₁ (past op init rx₁)) ≡ false → ¬ Ex cs′ q
           → Σ ℕ λ k → tot (proj₁ (past op init rx₁)) ≡ suc k
  over-tot rx₁ {b = laneB}  = lane-over rx₁
  over-tot rx₁ {b = outerB} = outer-over rx₁
  over-tot rx₁ {b = closeB} mt = ⊥-elim (close-over rx₁ mt)

  -- A LANE'S `laneDone` PAST THE CLOSER'S `outerDone`, UNEXEMPT, WITH NO
  -- OVER OF ITS INSTANT BEFORE IT, finds the scan at its instant, holding
  -- routes: outside its burst, the lane's own, which it tells; in a
  -- queued lane's burst, those handed it.  A lane subscribed at its value
  -- has its burst before the mark.
  done-state : ∀ rx₁ {q kd nl} r {z′ e′ rx₂} → Met M (rx₁ ++ (q , out (Ln (instEmit (mark (laneDone kd)) nl))) ∷ (r ++ (z′ , e′) ∷ rx₂))
             → ¬ Ex cs q → OvBefore rx₁ q ⊥ → (Σ Pos λ k → Σ Pos λ n → M k (out (Tg closeB (instEmit (mark outerDone) n))) × k ≺ q)
             → Flat.at (St rx₁) ≡ nameOf q × ¬ Flat.held (St rx₁) ℕ.+ kd ℕ.⊓ Flat.lanes (St rx₁) ≡ 0
  done-sync : ∀ rx₁ {kd nl} r {z′ e′ rx₂} {Q a y}
            → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone kd)) nl))) ∷ (r ++ (z′ , e′) ∷ rx₂))
            → ¬ Ex cs (y ⊕ [ sub LS.J ]) → OvBefore rx₁ (y ⊕ [ sub LS.J ]) ⊥
            → (Σ Pos λ k → Σ Pos λ n → M k (out (Tg closeB (instEmit (mark outerDone) n))) × k ≺ (y ⊕ [ sub LS.J ]))
            → (xo : RO Q (out a)) (l : RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) nl))) → Sync (sub-at xo l) y
            → Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ])
            → Flat.at (St rx₁) ≡ nameOf (y ⊕ [ sub LS.J ]) × ¬ Flat.held (St rx₁) ℕ.+ kd ℕ.⊓ Flat.lanes (St rx₁) ≡ 0
  done-sync rx₁ r {y = y} mt nx ovf (k , _ , mk , kq) xo l sy (yes sq) = ⊥-elim (≺-absurd {k} {y ⊕ [ sub LS.J ]} kq (room-mark xo l sq sy mk))
  done-sync rx₁ r mt nx ovf kq xo l sy (no nq) =
    proj₁ (queued-state rx₁ ⊥ mt xo l nq sy ovf [ (λ e → e) , ⊥-elim ]′ nx)
    , λ h → proj₂ (queued-state rx₁ ⊥ mt xo l nq sy ovf [ (λ e → e) , ⊥-elim ]′ nx) (ℕP.m+n≡0⇒m≡0 (Flat.held (St rx₁)) h)

  done-emit : ∀ rx₁ {kd nl} r {z′ e′ rx₂} {Q a y}
            → Met M (rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone kd)) nl))) ∷ (r ++ (z′ , e′) ∷ rx₂))
            → ¬ Ex cs (y ⊕ [ sub LS.J ]) → OvBefore rx₁ (y ⊕ [ sub LS.J ]) ⊥
            → (Σ Pos λ k → Σ Pos λ n → M k (out (Tg closeB (instEmit (mark outerDone) n))) × k ≺ (y ⊕ [ sub LS.J ]))
            → (xo : RO Q (out a)) (l : RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) nl))) → Dec (Sync (sub-at xo l) y)
            → Flat.at (St rx₁) ≡ nameOf (y ⊕ [ sub LS.J ]) × ¬ Flat.held (St rx₁) ℕ.+ kd ℕ.⊓ Flat.lanes (St rx₁) ≡ 0
  done-emit rx₁ r mt nx ovf kq xo l (yes sy) = done-sync rx₁ r mt nx ovf kq xo l sy (sub-at xo l ≟ᵖ (_ ⊕ [ ix 1 ]))
  done-emit rx₁ {kd} {nl} r {z′} {e′} {rx₂} {Q} {a} {y} mt nx ovf kq xo l (no ns) = at-q (Flat.at (St rx₁) ≟ᵖ nameOf (y ⊕ [ sub LS.J ])) , held-q
    where
      res : Live? rx₁ ⊥
      res = [ (λ e → e) , ⊥-elim ]′

      le : LaneEmit Q (y ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone kd)) nl))) (instEmit (mark (laneDone kd)) nl)
      le = a , y , xo , refl , l

      lv : AC.Live [] rx₁ Q
      lv = done-live rx₁ mt le

      told-at : ∀ {c} → (Σ ℕ λ j → c ≡ (nameOf y , suc j)) → proj₁ c ≡ nameOf (y ⊕ [ sub LS.J ]) × ¬ proj₂ c ≡ 0
      told-at (j , c≡) = trans (cong proj₁ c≡) (cong nm (sym (rootOf-ext y [ sub LS.J ]))) , λ z₀ → ℕP.0≢1+n (trans (sym z₀) (cong proj₂ c≡))

      told : ∀ {c} → OC Q rx₁ c → proj₁ c ≡ nameOf (y ⊕ [ sub LS.J ]) × ¬ proj₂ c ≡ 0
      told oc = told-at (lane-told oc)
        where
          lane-told : ∀ {c} → OC Q rx₁ c → Σ ℕ λ j → c ≡ (nameOf y , suc j)
          lane-told oc′ = proj₁ (lane-done-own xo l (lane-rows oc′) (own-snoc rx₁ mt xo oc′ le) ns (λ ex → nx (ex-ext [ sub LS.J ] ex)))
                        , trans (sym (cnt-lane oc′)) (proj₂ (lane-done-own xo l (lane-rows oc′) (own-snoc rx₁ mt xo oc′ le) ns (λ ex → nx (ex-ext [ sub LS.J ] ex))))

      mt′ : Met M ((rx₁ ++ (y ⊕ [ sub LS.J ] , out (Ln (instEmit (mark (laneDone kd)) nl))) ∷ r) ++ (z′ , e′) ∷ rx₂)
      mt′ = subst (Met M) (sym (++-assoc rx₁ (_ ∷ r) ((z′ , e′) ∷ rx₂))) mt

      at-q : Dec (Flat.at (St rx₁) ≡ nameOf (y ⊕ [ sub LS.J ])) → Flat.at (St rx₁) ≡ nameOf (y ⊕ [ sub LS.J ])
      at-q (yes e) = e
      at-q (no ne) = ⊥-elim (oc-total Q rx₁ λ (c , oc) → ne (lanes-at rx₁ mt lv oc (proj₁ (told oc)) (proj₂ (told oc))))

      held-q : ¬ Flat.held (St rx₁) ℕ.+ kd ℕ.⊓ Flat.lanes (St rx₁) ≡ 0
      held-q h = oc-total Q rx₁ λ (c , oc) →
        lanes-floor rx₁ ⊥ mt lv oc (proj₁ (told oc)) (proj₂ (told oc)) ovf res
          (⊓-zero kd (Flat.lanes (St rx₁)) (λ k0 → proj₂ (told oc) (trans (done-told (rx₁ ++ _ ∷ r) mt′ rx₁ _ r refl le oc) k0))
            (ℕP.m+n≡0⇒n≡0 (Flat.held (St rx₁)) h))

  done-state rx₁ r mt nx ovf kq with row-emit rx₁ mt
  ... | Q , a , y , xo , refl , l = done-emit rx₁ r mt nx ovf kq xo l (sync? (sub-at xo l) y)
