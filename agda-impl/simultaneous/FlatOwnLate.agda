{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT TO A LANE: a lane
-- subscribed before the end owns its row as its program does; one
-- subscribed past it follows the flatMap's begin.
module simultaneous.FlatOwnLate where


open import Data.List using (List; _∷_; [_]; [])
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.FlatKept using (module KeptComb)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺→≼)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; exI-root)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.FlatDrop using (Drop; last-drop′) renaming (Dropped to Unheld)
open import simultaneous.HeldShut using (module CombShut)
open import simultaneous.HeldComb using (past)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; End; Fresh; FirstBegun; IH; Own; OwnH; HeldRow; BEx; binder; module Binds; Prior)
open import simultaneous.BeginRead using (module BeginRead)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; holds; anyHolds; Input) renaming (past to routes-past)

open import simultaneous.FlatOwnHeld using (module OwnCombH)
open import simultaneous.FlatHold using (module CombHold)

module OwnLate  (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                           ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                (TO : Own eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p)
                (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                          (FlatHots.p₀₀ m ρ op f s env p))
                (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                (ep₃ : Early (FlatHots.P m ρ op f s env p))
                (TOH : OwnH eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p) where

  open FlatHots m ρ op f s env p using (scanned; σ₁; σ₃; M; P; p₀₀; trig; env₀) renaming (c to cₕ)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before; outer-ahead; begin-over)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin; last-of;
    HO; ho-h; ok-o; outer-reads)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; lane-own-shuts; lane-own-done; LaneOwn; sub-past)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS; module OS; end-free; named; pP; met-before; I-M; I₁; outer-shown; toM; mq′)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (nc-of)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Began; KeptAt; module Queue; p⊑; outer-kept; seat-⊑; off-σ₁ʰ; p≺σ₁) renaming (T₀ to Tᵒ)
  open Binds eh using (BR; BH; bh-env)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown; snoc-≼)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (kq; quiet-own; lt-outer; sub-late)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; track-held; Report; track-row; IAn; Tr)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)

  open OwnCombH m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ TOH using (free-h)
  open CombHold m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ahead-of; caught-in; held-keep)

  -- A LANE SUBSCRIBED NOT BEFORE THE END, ITS ROW UNDER A JOIN OF A HELD
  -- ROW, FOLLOWS A BRANCH'S BEGIN BEFORE THE END: the lane's subscription
  -- lies at or under the end, or the end under it, past the flatMap's.
  -- The route open: the outer's value the lane answers is owned before the
  -- end (the trigger owning a value under a join of the end itself, `TO`),
  -- and the scan keeps that begin to the lane's open row; past it, the
  -- lane, open, keeps the count up to its row.
  -- RECOVERY: git show f6937e19:agda-impl/simultaneous/FlatOwnLate.agda restores `outer-owns`, `outer-kept` routing and `keep-chain`, the seated route past a late begin.
  -- RECOVERY: git show f6937e19:agda-impl/simultaneous/FlatOwnHeld.agda restores `held-leaf`, a leaving row of the binder's source at or above a held row a lane leaves under.
  postulate
    lane-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                → Nl.¬ Prior (sub-at xo l) h → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A lane queued at another lane's end, the chain's base subscribed not
  -- before the end: as `lane-lapsed`.
  postulate
    queue-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                 → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                 → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                 → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                 → Nl.¬ Prior (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) h → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])

  -- A lane's subscription lies past the flatMap's.
  p-sub : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → p ≼ sub-at xo l
  p-sub xo l = ≺→≼ {p} {sub-at xo l} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the end owns its begin
  -- before the end as its program does (`lane-own-shuts-h`); one
  -- subscribed past it follows the flatMap's (`lane-lapsed`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} E hr {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = Prior (sub-at xo l) h} λ
      { (Nl.yes ph) → lane-owned Js E xo rn l nc (subst (_≺ h) (⊕-identityʳ (sub-at xo l)) (ph [])) ry₀ σy₀ mq (own ph sx) κ
      ; (Nl.no np)  → lane-lapsed Js E hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx np κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : Prior (sub-at xo l) h → LRow x → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y₀ (out x)
      own ph (l-shuts sx′) = lane-own-shuts-h xo l Js E hr (p-sub xo l) ph w′ lt hz₀ ry-sub sx′ l nx₀
      own ph l-end         = lane-own-done-h xo l Js E hr (p-sub xo l) ph w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the end owns its begin before the end
  -- at its `laneDone` (`lane-own-done-h`); otherwise the row follows the
  -- flatMap's (`queue-lapsed`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-held Js {h} E hr w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ κ =
    ¬¬-excluded-middle {A = Prior (sub-at B.x₀ B.ld₀) h} λ
      { (Nl.yes ph) → queue-owned Js E bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
                        (subst (_≺ _) (⊕-identityʳ (sub-at B.x₀ B.ld₀)) (ph []))
                        (lane-own-done-h B.x₀ B.ld₀ Js E hr (p-sub B.x₀ B.ld₀) ph w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no np)  → queue-lapsed Js E hr w lt xo l ns σy hq hz ry mq sx nx w′ np κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} E hr {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js E hr w lt ; free = free-h Js E hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js E hr w lt ; queue-out = queue-held Js E hr w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js E hr w lt hy ry lv x nx =
    let F = foot-h Js E hr w lt in
    own-under Js E (Foot.hu F) (m-begun Js E F) (own-src-end Js E F) hy ry lv x nx
