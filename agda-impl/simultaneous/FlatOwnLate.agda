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
open import denotation.Laws.Under using (under-c₀)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺→≼)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; exI-root)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (module CombFirst)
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
open import simultaneous.HeldBase using (EnvHeld; Fresh; BEx; binder; module Binds)
open import simultaneous.HeldFirst using (End; FirstBegun; IH; Own; OwnH; HeldRow)
open import simultaneous.BeginRead using (module BeginRead)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP


open import simultaneous.AnnHolds using (between)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-refl; ⊑-≼; ⊕-identityʳ;
  inside-⊑)
open import denotation.Laws.Modulus using (≼-≺-≺; ≺→≼; ≼-or-≻; ≼-split; ≺-ext; ≺-trans; ≺-≼-≺)
open import simultaneous.SObs using (lone; module Elaborate; laneB)
open import simultaneous.OwnKit using (root-mid)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; exI-root; Sync)
open import Data.Bool.Properties using (T?)
open import denotation.Position using (inside)
open import simultaneous.InstEmit using (instEmit; value)
open import simultaneous.HeldBase using (EnvHeld; Fresh; BEx; binder; module Binds)
open import simultaneous.HeldFirst using (End; FirstBegun; IH; Own; OwnH; HeldRow; Begins; end-hot)
open import Data.Unit using (⊤)
open import simultaneous.TimerClimb using (in-binders; outer-cmp; module Climb)
open import simultaneous.HeldBase using (Ann; Bound)
open import simultaneous.HeldFirst using (before-grow)
open import simultaneous.InstEmit using (mark; begin)
open import denotation.Laws.Worlds using (⊕-assoc)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; holds; anyHolds; Input) renaming (past to routes-past)

open import simultaneous.FlatOwnHeld using (module OwnCombH)
open import simultaneous.FlatHold using (module CombHold)
open import simultaneous.ReaderMoves using (hop; h-root; h-in; h-hot)
open import simultaneous.WorldInst using (w-map)
open import denotation.Laws.Worlds using (W; step; timer; join; here; inW; plain-ix; plain-last)
open import denotation.EmissionSet using (at-end)
open import denotation.Position using (last)
open import Tree using (empty)
open import Data.Maybe using (nothing)
open import simultaneous.Counts using (s-value)
open import simultaneous.HeldBase using (lv-out; module OffAt)
open import simultaneous.HeldFirst using (ann-hot; rt)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import Data.Nat using (_<_)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Bool using (T)
open import denotation.Position using (_∙_)
open import denotation.Laws.Worlds using (⊑-cmp; ⊑-snoc)
open import denotation.Laws.Modulus using (≺-irrefl)
open import simultaneous.WorldInst using (from; from-case)
open import simultaneous.LaneHelp using (timer-later)
open import simultaneous.HeldBase using (Outer)
open import simultaneous.HeldFirst using (end-bh)

-- A WORLD UNDER HOTS EACH HOT OR IN A WIDER WORLD, its subscription in
-- that world, lies in it.
mutual
  w-lift : ∀ {H H′ : Pos → Set} {p b} → (∀ {h} → H h → H′ h ⊎ W H′ p h) → W⁼ H′ p b → ∀ {y} → W H b y → W H′ p y
  w-lift f pb (step v pl)          = step (w-lift⁼ f pb v) pl
  w-lift f pb (timer t v lt pl)    = timer t (w-lift⁼ f pb v) lt pl
  w-lift f pb (join (inj₁ hh) v e) = join (f hh) (w-lift⁼ f pb v) e
  w-lift f pb (join (inj₂ u) v e)  = join (inj₂ (w-lift f pb u)) (w-lift⁼ f pb v) e

  w-lift⁼ : ∀ {H H′ : Pos → Set} {p b} → (∀ {h} → H h → H′ h ⊎ W H′ p h) → W⁼ H′ p b → ∀ {y} → W⁼ H b y → W⁼ H′ p y
  w-lift⁼ f pb here    = pb
  w-lift⁼ f pb (inW w) = inW (w-lift f pb w)

-- An empty source's one row lies a plain step below its subscription.
empty-pos : ∀ m′ {Δ′} (ρ′ : DenEnv Δ′) q {h e} → enter (ev m′ (empty {A = ⊤}) ρ′) q h e → h ≡ q ⊕ [ last ]
empty-pos nothing  _ q (at-end , _) = refl
empty-pos (just _) _ q (at-end , _) = refl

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
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; value-held; joined; Joins; value-unlisted; chain-joined; chain-owned; begin-before-done; past-under; off-lane; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before; outer-ahead; begin-over; off-trig)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-sub; ro-row; ro-at; J≺ro; shown-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end; findJ; Quiet; q-mark; q-skip; q-pin; last-of;
    HO; ho-h; ok-o; outer-reads; lane-reads; lane-ok; bh-lh)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; lane-own-shuts; lane-own-done; LaneOwn; sub-past; module CH)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS; module OS; end-free; named; pP; met-before; I-M; I₁; outer-shown; toM; mq′)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (nc-of)
  open KeptComb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (St)
  open Climb eh using (same-flat; newer-flat)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (Began; KeptAt; module Queue; p⊑; outer-kept; seat-⊑; off-σ₁ʰ; p≺σ₁) renaming (T₀ to Tᵒ)
  open Binds eh using (BR; BH; bh-env)
  open LaneFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (begin-shown; snoc-≼)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (kq; quiet-own; lt-outer; sub-late; lane-echo; under-fits; Closes; cl-lane)
  open CombTrack m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (T₀; Tt; Td; module ReportPast; track-held; Report; track-row; IAn; Tr)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (row-clear)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (off-σ₁)

  open OwnCombH m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ TOH using (free-h)
  open CombHold m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ahead-of; caught-in; held-keep; kept-holds)

  -- AN OUTER VALUE IN A LISTED BURST THE END LIES PAST: the outer's count
  -- need not hold its route.
  Exempt : Pos → Pos → Set
  Exempt h r = Σ Pos λ c′ → c′ ∈ cs × Sync c′ r × Nl.¬ c′ ⊑ h × r ≺ h

  -- The trigger's hots, each the environment's or in the flatMap's world.
  ho-lift : ∀ {u} → HO u → Hots env u ⊎ W (Hots env) p u
  ho-lift (inj₁ (_ , s₀)) = inj₂ (subst (W (Hots env) p) (sym (empty-pos m env (p ⊕ [ ix 1 ]) (proj₁ s₀))) (step (inW (step here plain-ix)) plain-last))
  ho-lift (inj₂ b)        = inj₁ (bh-env b)

  ho-pw : W⁼ (Hots env) p (cₕ ⊕ [ ix 1 ])
  ho-pw = inW (step (inW (step here plain-ix)) plain-ix)

  -- A ROW OF A BINDER STRICTLY BELOW THE END, OFF THE BINDER'S EXEMPT
  -- INSTANTS AND OVER LISTED SUBSCRIPTIONS ONLY AT OR ABOVE THE END, IS A
  -- HELD ROW: its binder is bound inside the end's, whose source owns its
  -- leaving rows under it (`EnvHeld.owned`).  A row of the end's own
  -- binder, or one bound outside it, lies under the end nowhere.
  held-row : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {g₀} → BH g₀ → ∀ {l zs} → g₀ ≡ h ⊕ (l ∷ zs)
           → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) g₀ → (∀ {c} → c ∈ cs → c ⊑ g₀ → c ⊑ h) → HeldRow eh p h
  held-row Js {h} E {g₀} bg {l} {zs} eq nx cl = record
    { k = i ; g = g₀ ; row = proj₂ ri ; g-hot = bh-env bg ; under = hy ; clear = cl
    ; owns = λ gy sg lv κ →
        EnvHeld.owned eh i Js (End.K E) o (End.ends E) (End.clear E) (End.via E) (proj₁ (proj₂ ri)) hy nx cl gy sg lv λ (yb , sb , lb , bf , kt) →
          κ (yb , sb , lb , before-grow eh {p} {Bound.at (EnvHeld.bound eh i)} (≺→≼ {Bound.at (EnvHeld.bound eh i)} {p} (OffAt.fresh-at eh fr i)) bf , kt) }
    where
      i = proj₁ (proj₂ (in-binders Γ BR bg))
      ri = proj₂ (proj₂ (in-binders Γ BR bg))

      hy : (h ⊕ [ l ]) ⊑ g₀
      hy = zs , trans eq (sym (⊕-assoc h [ l ] zs))

      o : Outer i (End.K E)
      o with outer-cmp i (End.K E)
      ... | inj₂ (inj₂ sm) = ⊥-elim (same-flat i (End.K E) sm (End.ends E) eq ri)
      ... | inj₂ (inj₁ o′) = ⊥-elim (newer-flat i (End.K E) o′ (End.ends E) eq ri)
      ... | inj₁ o′        = o′

  -- AN OUTER VALUE UNDER THE END, READ OFF A BINDER ROW STRICTLY BELOW
  -- THE END, AHEAD OF A JOIN OF A HELD ROW, PAST A BINDER'S BEGIN PAST THE
  -- FLATMAP'S SUBSCRIPTION, IS OWNED: the row is a held row
  -- (`held-row`), as no listed subscription lies under it, past the
  -- flatMap's and under a binder's begin; the trigger owns the value
  -- (`TOH`).
  outer-deep : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → ∀ {e₁}
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
             → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
             → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj))) → yj ≺ r → p ≺ yj
             → ∀ {g₀ e} → BH g₀ → W⁼ HO (cₕ ⊕ [ ix 1 ]) e → e ≺ g₀ → ∀ {l zs} → g₀ ≡ h ⊕ (l ∷ zs) → (g₀ ⊕ [ sub e ]) ⊑ r
             → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h
  outer-deep Js {h} E hr {r = r} σr rr npr rg nx j ab yr py {g₀} {e} bg v lt′ eq jx =
    TOH Js E (held-row Js E bg eq (λ x → nx (exI-root (sym (rt g₀r)) x)) (λ ci cg → ⊥-elim (value-unlisted σr j ab yr py ci (⊑-trans cg g₀r))))
      (w-lift⁼ ho-lift ho-pw v) lt′ jx rr (lv-out s-value) (proj₁ σr) nx
    where
      g₀r : g₀ ⊑ r
      g₀r = ⊑-trans {g₀} (⊑-snoc⁺ g₀) jx

  -- AN OUTER VALUE UNDER A JOIN OF A ROW AT OR BELOW THE END, AHEAD OF A
  -- JOIN OF A HELD ROW, IS OWNED: the join is no empty frame's, lying
  -- over the subscription, which the value lies off.  A join of the end
  -- itself the trigger owns (`TO`); a deeper one, `outer-deep`.
  outer-hot : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
            → ∀ {e₁}
            → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
            → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
            → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj))) → yj ≺ r → p ≺ yj
            → ∀ {g₀ e} → HO g₀ → W⁼ HO (cₕ ⊕ [ ix 1 ]) e → e ≺ g₀ → h ⊑ g₀ → (g₀ ⊕ [ sub e ]) ⊑ r
            → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h
  outer-hot Js E hr σr rr npr rg nx _ _ _ _ (inj₁ (_ , s₀)) v lt′ hg jx =
    ⊥-elim (npr (⊑-trans {p} (subst (p ⊑_) (sym (empty-pos m env (p ⊕ [ ix 1 ]) (proj₁ s₀))) (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 1 ]))))
                  (⊑-trans (⊑-snoc⁺ _) jx)))
  outer-hot Js {h} E hr {r = r} σr rr npr rg nx _ _ _ _ {g₀} {e} (inj₂ bg) v lt′ ([] , eq) jx =
    TO Js E (w-lift⁼ ho-lift ho-pw v) (subst (e ≺_) g≡ lt′) (subst (λ z → (z ⊕ [ sub e ]) ⊑ r) g≡ jx) rr (lv-out s-value) (proj₁ σr) nx
    where
      g≡ : g₀ ≡ h
      g≡ = trans eq (⊕-identityʳ h)
  outer-hot Js E hr σr rr npr rg nx j ab yr py (inj₂ bg) v lt′ (_ ∷ _ , eq) jx = outer-deep Js E hr σr rr npr rg nx j ab yr py bg v lt′ eq jx

  -- AN OUTER VALUE UNDER THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED:
  -- its world reaches it through a join of a binder row at or below the
  -- end (`outer-hot`).  An end over the outer's subscription reaches the
  -- value only through the subscription, which the value lies off.
  outer-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
               → ∀ {e₁}
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
               → h ⊑ r → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
               → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj))) → yj ≺ r → p ≺ yj
               → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h
  outer-joined Js {h} E hr {r = r} σr rr npr hr⊑ rg nx j ab yr py with hop (inW (outer-reads (proj₁ σr))) hr⊑
  ... | h-root _ br = ⊥-elim (npr (⊑-trans {p} (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ cₕ)) br))
  ... | h-in v = ⊥-elim (proj₂ ok-o (inj₂ (end-hot eh E)) (w-map ho-h v) (⊑-inside (⊑-refl h)))
  ... | h-hot hh v lt′ hg jx = outer-hot Js E hr σr rr npr rg nx j ab yr py hh v lt′ hg jx

  -- THE OUTER OWNS A VALUE A LANE ROW UNDER A JOIN OF A HELD ROW ANSWERS,
  -- the value in the flatMap's own instant, off its subscription and
  -- ahead of the join: a begin of the value's instant the outer keeps to
  -- it, before the end, unless the value lies in a listed burst the end
  -- lies past.  Ahead of the end, the value is owned or in a listed burst
  -- (`outer-ahead`); the value is not the end, a hot row.
  outer-owns : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {e₁}
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
             → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
             → ∀ {X} (j : X ∈ Γ) {yj rj nj} → Ann (EnvHeld.bound eh j) yj (out (rj , just (instEmit (mark begin) nj))) → yj ≺ r → p ≺ yj
             → Nl.¬ Nl.¬ (Begins eh p Tᵒ r (out (instEmit (value a) n)) h ⊎ Exempt h r)
  outer-owns Js {h} E hr {e₁} {r} {a} {n} σr rr npr rg nx j ab yr py κ with ≼-or-≻ h r
  ... | inj₂ rh = outer-ahead σr npr rh λ where
      (inj₁ b)  → κ (inj₁ b)
      (inj₂ ex) → exempt ex
    where
      exempt : Σ Pos (λ c′ → c′ ∈ cs × Sync c′ r) → ⊥
      exempt (c′ , ci , sy) with T? (inside c′ h)
      ... | Nl.yes ih = nx (exI-root (root-h (inside-⊑ c′ h ih)) (End.clear E ci (inside-⊑ c′ h ih)))
        where
          root-h : c′ ⊑ h → rootOf h ≡ rootOf r
          root-h (zs , eq) = trans (cong rootOf eq) (trans (rootOf-ext c′ zs) (sym (proj₂ sy)))
      ... | Nl.no nh = κ (inj₂ (c′ , ci , sy , (λ ch → nh (⊑-inside ch)) , rh))
  ... | inj₁ hr≼ with ≼-split {h} {r} hr≼
  ...   | inj₂ refl = off-σ₁ʰ σr (end-hot eh E) (⊑-refl r)
  ...   | inj₁ hr′ = outer-joined Js E hr σr rr npr (ws , eq′) rg nx j ab yr py λ b → κ (inj₁ b)
    where
      g = HeldRow.g hr
      hg : h ⊑ (g ⊕ [ sub e₁ ])
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (⊑-trans {h ⊕ [ HeldRow.l₀ hr ]} (HeldRow.under hr) (⊑-snoc⁺ g))
      zs = proj₁ hg
      ws = proj₁ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))
      eq′ = proj₂ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))

  -- A lane's subscription lies past the flatMap's.
  p-sub : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → p ≼ sub-at xo l
  p-sub xo l = ≺→≼ {p} {sub-at xo l} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))

  mutual
    -- A QUEUED LANE BEGUN BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT
    -- PAST THE FLATMAP'S SUBSCRIPTION, AT OR BEFORE THE LANE'S, ITS
    -- CHAIN'S BASE DONE AT OR PAST THE END, FOLLOWS A BRANCH'S BEGIN BEFORE
    -- THE END, AS ITS BASE DOES (`chain-owned`).  The base's `laneDone`
    -- lies strictly under the end, before the held row, so the base's
    -- world reads it off a join: a join over the end lies in no world of
    -- a lane; one of the end leaves the base owning its begin
    -- (`lane-own-done`), and one below it, of a held row (`held-row`),
    -- likewise (`lane-own-done-h`), the base joining binder rows late as
    -- the lane does, earlier in the queue.
    chain-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                 → Acc _<_ (CH.rank op l)
                 → ∀ {e₁} → W⁼ BH (sub-at xo l) e₁ → sub-at xo l ≺ HeldRow.g hr → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) p
                 → h ≼ (Queue.w₀ xo l ns ⊕ [ ix 0 ]) → Joins Q a (sub-at xo l) h
    chain-lapsed Js {h} E hr xo l ns (acc rs) w′ sg nxp hd {wb} lb σwb rwb mw j {xj} {aj} {yj} ax ab yjs th py xw =
      from-case (λ px _ → ⊥-elim (CH.Base.out₀ B.B₀ (subst (λ t → Sync t B.c₀) (sym (CH.sub-one op B.x₀ B.l₀ B.ld₀)) (in-c (⊑-snoc B.w₀ px) , cr))))
                (λ w″ iy → ⊥-elim (timer-later w″ (trans (sym rs₀) (cong (_∙ []) iy))))
                (λ {hh} {e′} bh w″ lt″ hy _ →
                   at-join bh w″ lt″ hy (λ hr″ sg″ → lane-late-acc Js E hr″ B.x₀ B.ld₀ (rs B.rank₀) w″ sg″ nxp)
                     (⊑-cmp h (hh ⊕ [ sub e′ ]) hd′ hy))
                (from (lane-reads B.x₀ B.ld₀))
      where
        module B = Queue xo l ns

        d : Pos
        d = B.w₀ ⊕ [ ix 0 ]

        dwb : d ≺ wb
        dwb = ≺-trans {d} {sub-at xo l} {wb} B.before₀ (subst (_≺ wb) (sym (CH.sub-one op xo l lb)) (sub-past xo lb))

        σd = σ₃-before B.x₀ B.runs₀ B.ld₀ B.uncut₀ dwb σwb (λ ())

        ps : p ≺ sub-at B.x₀ B.ld₀
        ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at B.x₀ B.ld₀} (⊑-≼ p⊑) (sub-late B.x₀ B.ld₀)

        rd : rootOf d ≡ rootOf p
        rd = root-mid {p} {d} {wb} (≺-trans {p} {sub-at B.x₀ B.ld₀} {d} ps (sub-past B.x₀ B.ld₀)) dwb rwb

        rs₀ : rootOf d ≡ rootOf (sub-at B.x₀ B.ld₀)
        rs₀ = trans rd (sym (root-mid {p} {sub-at B.x₀ B.ld₀} {d} ps (sub-past B.x₀ B.ld₀) rd))

        nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) d
        nx₀ e = nxp (exI-root rd e)

        yjd : yj ≺ d
        yjd = begin-before-done xo l ns j ab yjs

        -- The base's `laneDone` lies past its burst, as its end does.
        in-c : sub-at B.x₀ B.ld₀ ⊑ B.w₀ ⊎ sub-at B.x₀ B.ld₀ ≡ d → T (inside (sub-at B.x₀ B.ld₀) B.c₀)
        in-c (inj₁ sw) = ⊑-inside {sub-at B.x₀ B.ld₀} {B.c₀} (subst (sub-at B.x₀ B.ld₀ ⊑_) (sym B.ce) (⊑-trans {sub-at B.x₀ B.ld₀} sw (⊑-snoc⁺ B.w₀)))
        in-c (inj₂ eq) = ⊥-elim (≺-irrefl {d} (subst (_≺ d) eq (sub-past B.x₀ B.ld₀)))

        cr : rootOf B.c₀ ≡ rootOf (sub-at B.x₀ B.ld₀)
        cr = trans (cong rootOf B.ce) (trans (rootOf-ext B.w₀ [ last ]) (trans (sym (rootOf-ext B.w₀ [ ix 0 ])) rs₀))

        -- The `laneDone` lies strictly under the end: not the end, a hot
        -- row no lane row lies over, and before the held row under it.
        hd′ : h ⊑ d
        hd′ = [ (λ lt′ → between (proj₁ hg) lt′ (subst (d ≺_) (proj₂ hg) dg))
              , (λ eq → ⊥-elim (off-lane B.x₀ B.ld₀ Js E (subst (d ⊑_) (sym eq) (⊑-refl d)))) ]′ (≼-split {h} {d} hd)
          where
            hg : h ⊑ HeldRow.g hr
            hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

            dg : d ≺ HeldRow.g hr
            dg = ≺-trans {d} {sub-at xo l} {HeldRow.g hr} B.before₀ sg

        Goal = Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])

        -- The base owns its begin before the end, and joins late binder
        -- rows, given its world's join of the end.
        at-own : ∀ {e′} → W⁼ BH (sub-at B.x₀ B.ld₀) e′ → e′ ≺ h → (h ⊕ [ sub e′ ]) ⊑ d → Goal
        at-own w″ lt″ hy =
          chain-owned Js E xo l ns (joined Js E B.x₀ B.ld₀ (sub-before w″ lt″ hy (Lawful.real L₃ σd)))
            (lane-own-done B.x₀ B.ld₀ Js E w″ lt″ hy rs₀ B.ld₀ nx₀) lb σwb rwb mw j ax ab yjs th py xw

        at-join : ∀ {hh e′} → BH hh → W⁼ BH (sub-at B.x₀ B.ld₀) e′ → e′ ≺ hh → (hh ⊕ [ sub e′ ]) ⊑ d
                → ((hr″ : HeldRow eh p h) → sub-at B.x₀ B.ld₀ ≺ HeldRow.g hr″ → Joins B.q₀ B.a₀ (sub-at B.x₀ B.ld₀) h)
                → h ⊑ (hh ⊕ [ sub e′ ]) ⊎ (hh ⊕ [ sub e′ ]) ⊑ h → Goal
        at-join {hh} {e′} bh w″ lt″ hy rec (inj₂ jh) =
          ⊥-elim (proj₂ (lane-ok B.x₀ B.ld₀) (bh-lh (end-bh eh E)) (w-map bh-lh (join (inj₁ bh) w″ lt″)) (⊑-inside jh))
        at-join {hh} {e′} bh w″ lt″ hy rec (inj₁ hj) = snoc-at (⊑-snoc hh hj)
          where
            hhd : hh ⊑ d
            hhd = ⊑-trans {hh} (⊑-snoc⁺ hh) hy

            snoc-at : h ⊑ hh ⊎ h ≡ hh ⊕ [ sub e′ ] → Goal
            snoc-at (inj₂ eq) = ⊥-elim (proj₂ (lane-ok B.x₀ B.ld₀) (bh-lh (end-bh eh E)) (w-map bh-lh (join (inj₁ bh) w″ lt″))
                                  (⊑-inside (subst ((hh ⊕ [ sub e′ ]) ⊑_) (sym eq) (⊑-refl (hh ⊕ [ sub e′ ])))))
            snoc-at (inj₁ ([] , eq)) = at-own w″ (subst (e′ ≺_) hh≡ lt″) (subst (λ z → (z ⊕ [ sub e′ ]) ⊑ d) hh≡ hy)
              where
                hh≡ : hh ≡ h
                hh≡ = trans eq (⊕-identityʳ h)
            snoc-at (inj₁ (_ ∷ _ , eq)) =
              chain-owned Js E xo l ns (rec hr″ (sub-before w″ lt″ hy (Lawful.real L₃ σd))) (lane-own-done-h B.x₀ B.ld₀ Js E hr″ (p-sub B.x₀ B.ld₀) w″ lt″ hy rs₀ B.ld₀ nx₀)
                lb σwb rwb mw j ax ab yjs th py xw
              where
                hr″ : HeldRow eh p h
                hr″ = held-row Js E bh eq (λ x → nx₀ (exI-root (sym (rt hhd)) x)) (λ ci ch → ⊥-elim (past-under j ab py yjd ci (⊑-trans ch hhd)))

    -- A LANE SUBSCRIBED IN ITS WORLD BEFORE A JOIN OF A HELD ROW, BEGUN
    -- BELOW A ROW OF A BINDER THAT BEGAN THE INSTANT PAST THE FLATMAP'S
    -- SUBSCRIPTION, AT OR BEFORE THE LANE'S, FOLLOWS A BRANCH'S BEGIN
    -- BEFORE THE END.  A binder that began ahead of the value the lane
    -- answers began ahead of the join: the outer owns the value
    -- (`outer-owns`), whose begin the lane's follows (`value-held`), and no
    -- such value lies in a listed burst (`value-unlisted`).  One that began
    -- past it, at or before the lane's subscription, leaves the lane
    -- queued, as no binder row lies under a value over a seated lane's
    -- subscription: its chain's base is done before the end
    -- (`chain-joined`) or not (`chain-lapsed`), down the queue.
    lane-late-acc : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                  → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x)) → Acc _<_ (CH.rank op l)
                  → ∀ {e₁} → W⁼ BH (sub-at xo l) e₁ → sub-at xo l ≺ HeldRow.g hr → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) p
                  → Joins Q a (sub-at xo l) h
    lane-late-acc Js {h} E hr xo l ac {e₁} w′ sg nxp {wb} lb σwb rwb mw j {yj = yj} ax ab yjs th py xw with ro-row xo
    ... | r , n , σr , refl = order (≼-or-≻ yj r)
      where
        g = HeldRow.g hr

        yh : Hots env yj
        yh = ann-hot eh j ab

        rsub : r ≺ sub-at xo l
        rsub = ≺-trans {r} {ro-at r} {sub-at xo l} (≺-trans {r} {r ⊕ [ sub OS.J ]} {ro-at r} (≺-ext r []) (J≺ro r)) (ro-sub xo l)

        rZ : r ≺ (g ⊕ [ sub e₁ ])
        rZ = ≺-trans {r} {sub-at xo l} {g ⊕ [ sub e₁ ]} rsub (≺-≼-≺ {sub-at xo l} {g} {g ⊕ [ sub e₁ ]} sg (⊑-≼ (⊑-snoc⁺ g)))

        rr : rootOf r ≡ rootOf p
        rr = root-mid {p} {r} {wb} (p≺σ₁ σr) (≺-trans {r} {sub-at xo l} {wb} rsub (subst (_≺ wb) (sym (CH.sub-one op xo l lb)) (sub-past xo lb))) rwb

        early : yj ≺ r → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])
        early yr κ = outer-owns Js E hr {e₁} σr rr npr rZ (λ ex → nxp (exI-root rr ex)) j ab yr py λ where
            (inj₂ (c′ , ci , sy , _ , _)) → value-unlisted σr j ab yr py ci (inside-⊑ c′ r (proj₁ sy))
            (inj₁ bg) → value-held Js E σr bg xo lb rwb mw j ax ab yr th py xw κ
          where
            npr : Nl.¬ p ⊑ r
            npr pr = OffAt.fresh-row eh fr j ab (between (proj₁ pr) py (subst (yj ≺_) (proj₂ pr) yr))

        queued : r ≺ yj → Nl.Dec (sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]) → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])
        queued ry (Nl.yes se) = ⊥-elim (off-σ₁ʰ σr yh (under-c₀ r (sub-at xo l) yj rs ry yjs))
          where
            rs : r ⊑ sub-at xo l
            rs = subst (r ⊑_) (sym se) (seat-⊑ r)
        queued ry (Nl.no ns) =
          [ (λ hd → chain-lapsed Js E hr xo l ns ac w′ sg nxp hd lb σwb rwb mw j ax ab yjs th py xw)
          , (λ dh → chain-joined Js E xo l ns dh lb σwb rwb mw j ax ab yjs th py xw) ]′ (≼-or-≻ h (Queue.w₀ xo l ns ⊕ [ ix 0 ]))

        order : yj ≼ r ⊎ r ≺ yj → Nl.¬ Nl.¬ Began h (wb ⊕ [ sub LS.J ])
        order (inj₁ le) = [ early , (λ eq _ → off-σ₁ʰ σr yh (subst (r ⊑_) (sym eq) (⊑-refl r))) ]′ (≼-split {yj} {r} le)
        order (inj₂ ry) = queued ry (sub-at xo l ≟ᵖ (ro-at r ⊕ [ ix 1 ]))

  lane-late : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
            → ∀ {Q a y x} (xo : RO Q (out a)) (l : RV.Lane op Q a y (out x))
            → ∀ {e₁} → W⁼ BH (sub-at xo l) e₁ → sub-at xo l ≺ HeldRow.g hr → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) p
            → Joins Q a (sub-at xo l) h
  lane-late Js E hr xo l = lane-late-acc Js E hr xo l (<-wellFounded (CH.rank op l))

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: the lane owns its begin before the end as its
  -- program does (`lane-own-shuts-h`), a begin the flatMap relays
  -- (`lane-owned`), past binder rows joined late (`lane-late`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} E hr {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx =
    lane-owned Js E xo rn l nc ry₀ σy₀ mq (own sx)
      (lane-late Js E hr xo l w′ (sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)) (λ e → nx (exI-root (sym (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀)) e)))
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : LRow x → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y₀ (out x)
      own (l-shuts sx′) = lane-own-shuts-h xo l Js E hr (p-sub xo l) w′ lt hz₀ ry-sub sx′ l nx₀
      own l-end         = lane-own-done-h xo l Js E hr (p-sub xo l) w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base owns its begin before the end at its `laneDone`
  -- (`lane-own-done-h`), past binder rows joined late (`lane-late`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-held Js {h} E hr w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ =
    queue-owned Js E bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
      (lane-late Js E hr B.x₀ B.ld₀ w′ (sub-before w′ lt hz₀ (Lawful.real L₃ σd)) (λ e → nx (exI-root (sym ryJ) e)))
      (lane-own-done-h B.x₀ B.ld₀ Js E hr (p-sub B.x₀ B.ld₀) w′ lt hz₀ rs B.ld₀ (λ e → nx (exI-root (trans rw (sym ryJ)) e)))
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

      ryJ : rootOf (y ⊕ [ sub LS.J ]) ≡ rootOf p
      ryJ = trans (rootOf-ext y [ sub LS.J ]) ry

      σd = σ₃-before B.x₀ B.runs₀ B.ld₀ B.uncut₀ wy σy (λ ())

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
