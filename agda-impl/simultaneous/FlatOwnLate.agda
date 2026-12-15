{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT TO A LATE LANE: the
-- lane's row comes past a begin the flatMap keeps past the held source's
-- late begin, as the lane is seated at an outer value or queued, or the
-- lane lapsed for the held row.
module simultaneous.FlatOwnLate where


open import Data.List using (List; _∷_; [_]; [])
open import simultaneous.LaneFirst using (module LaneFirst)
open import simultaneous.TrackHeld using (module CombTrack)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.AnnHolds using (between; unflat)
open import simultaneous.Layers using (run-row)
open import simultaneous.HeldBack using (src-ann)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.FlatKept using (module KeptComb)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (InvAt; Hots; GoodEnv; Ok; Lawful; W⁼; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl;
  ⊑-≼; ⊕-identityʳ; inside-⊑)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-or-≻; ≼-split; ≼-refl; ≼-trans)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB)
open import simultaneous.OwnKit using (root-mid)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm; Sync; c-value)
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
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Bool.Properties using (T?)
open import Relation.Nullary.Decidable using (decidable-stable)
open import denotation.Position using (_<ᵖ_; inside)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LastBegin using (kept-last)
open import simultaneous.ColdRuns using (run-order)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.FlatBegun using (module CombBegun)
open import simultaneous.HeldBase using (EnvHeld; End; KeptTo; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder;
  module Binds; Prior; Leaves; EarlyFor; root-inst; Begins; before-past; end-hot; ann-hot)
open import simultaneous.BeginRead using (module BeginRead)
import denotation.Laws.Worlds as Wl
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Unit using (⊤; tt)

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
open import simultaneous.HeldBase using (lv-out)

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

-- NOTHING PAST A SUBSCRIPTION LEADS A POSITION BELOW IT: such a position
-- leads the subscription or lies below it.
prior-off : ∀ {s h x} → Prior s h → s ⊑ x → h ⊑ x → ⊥
prior-off {s} {h} pr sx hx with ⊑-cmp h s hx sx
... | inj₁ hs        = ≺-irrefl {h} (≼-≺-≺ {h} {s} {h} (⊑-≼ hs) (subst (_≺ h) (⊕-identityʳ s) (pr [])))
... | inj₂ (zs , eq) = ≺-irrefl {h} (subst (_≺ h) (sym eq) (pr zs))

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
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before)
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

  open OwnCombH m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ TOH using (KeptPast; Lapsed; Late; begin-before; begin-holds; end-or; free-h; held-end; late-begin)
  open CombHold m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ahead-of; caught-in; held-keep)

  -- TWO KEEPS CHAIN: a begin kept to a row, and a begin at or ahead of
  -- that row kept to a later one of its instant, keep the first begin to
  -- the later row.  A cut past the first row holds the second begin.
  keep-chain : ∀ {qb u xu qb′ xb q} → KeptAt qb u → KeptAt qb′ q → M qb′ (out xb) → qb′ ≼ u
             → M u (out xu) → u ≺ q → nameOf u ≡ nameOf q → KeptAt qb q
  keep-chain {u = u} {qb′ = qb′} ku kq mb bu mu uq nu rx₀ mx bi qi at sp t0 with ahead-of rx₀ mx mu uq qi
  ... | inj₂ (_ , ui) = ku rx₀ mx bi ui (trans at (sym nu)) sp t0
  ... | inj₁ (e , ui) with ≼-split {qb′} {u} bu
  ...   | inj₁ lt   = kq rx₀ mx (caught-in rx₀ mx mb lt ui) qi at sp t0
  ...   | inj₂ refl = kq rx₀ mx (e , ui) qi at sp t0

  -- AN OUTER VALUE IN A LISTED BURST THE END LIES PAST: the outer's count
  -- need not hold its route.
  Exempt : Pos → Pos → Set
  Exempt h r = Σ Pos λ c′ → c′ ∈ cs × Sync c′ r × Nl.¬ c′ ⊑ h × r ≺ h

  -- AN OUTER VALUE UNDER THE END, READ OFF A BINDER ROW STRICTLY BELOW
  -- THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED.
  postulate
    outer-deep : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
               → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
               → ∀ {g₀ e} → BH g₀ → W⁼ HO (cₕ ⊕ [ ix 1 ]) e → e ≺ g₀ → ∀ {l zs} → g₀ ≡ h ⊕ (l ∷ zs) → (g₀ ⊕ [ sub e ]) ⊑ r
               → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h

  -- AN OUTER VALUE UNDER THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED:
  -- its world reaches it through a join of a binder row at or below the
  -- end, the subscription and its empty frame lying ahead of the end.  A
  -- join of the end itself the trigger owns (`TO`).
  outer-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
               → h ⊑ r → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
               → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h
  outer-joined Js {h} E hr ep′ w lt {r} σr rr npr hr⊑ rg nx with hop (inW (outer-reads (proj₁ σr))) hr⊑
  ... | h-root hb = ⊥-elim (prior-off (HeldRow.before hr) (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ cₕ)) hb)
  ... | h-in v = ⊥-elim (proj₂ ok-o (inj₂ (end-hot eh E)) (w-map ho-h v) (⊑-inside (⊑-refl h)))
  ... | h-hot (inj₁ (_ , s₀)) _ _ hg _ =
    ⊥-elim (prior-off (HeldRow.before hr) (subst (p ⊑_) (sym (empty-pos m env (p ⊕ [ ix 1 ]) (proj₁ s₀))) (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 1 ])))) hg)
  ... | h-hot {g₀} {e} (inj₂ bg) v lt′ ([] , eq) jx =
    TO Js E (w-lift⁼ lift pw v) (subst (e ≺_) g≡ lt′) (subst (λ z → (z ⊕ [ sub e ]) ⊑ r) g≡ jx) rr (lv-out s-value) (proj₁ σr) nx
    where
      g≡ : g₀ ≡ h
      g≡ = trans eq (⊕-identityʳ h)
      pw : W⁼ (Hots env) p (cₕ ⊕ [ ix 1 ])
      pw = inW (step (inW (step here plain-ix)) plain-ix)
      lift : ∀ {u} → HO u → Hots env u ⊎ W (Hots env) p u
      lift (inj₁ (_ , s₀)) = inj₂ (subst (W (Hots env) p) (sym (empty-pos m env (p ⊕ [ ix 1 ]) (proj₁ s₀))) (step (inW (step here plain-ix)) plain-last))
      lift (inj₂ b)        = inj₁ (bh-env b)
  ... | h-hot (inj₂ bg) v lt′ (_ ∷ _ , eq) jx = outer-deep Js E hr ep′ w lt σr rr npr rg nx bg v lt′ eq jx

  -- THE OUTER OWNS A VALUE A LANE ROW UNDER A JOIN OF A HELD ROW ANSWERS,
  -- the value in the flatMap's own instant, off its subscription and
  -- ahead of the join: a begin of the value's instant the outer keeps to
  -- it, before the end, unless the value lies in a listed burst the end
  -- lies past.  Ahead of the end and off the bursts, the outer's count
  -- holds the value's route (`Held.covered`), from the last begin of its
  -- name (`kept-last`); the value is not the end, a hot row.
  outer-owns : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
             → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
             → Nl.¬ Nl.¬ (Begins eh p Tᵒ r (out (instEmit (value a) n)) h ⊎ Exempt h r)
  outer-owns Js {h} E hr ep′ {e₁} w lt {r} {a} {n} σr rr npr rg nx κ with ≼-or-≻ h r
  ... | inj₂ rh = Reached.reach (ev m trig env₀) (cₕ ⊕ [ ix 1 ]) I₁ (proj₁ σr) tt λ (rs , run) →
      ¬¬-excluded-middle {A = Ex ((cₕ ⊕ [ ix 1 ]) ∷ p ∷ cs) r} λ where
        (Nl.yes (here (ins , _)))         → npr (⊑-trans {p} (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ cₕ)) (inside-⊑ _ r ins))
        (Nl.yes (there (here (ins , _)))) → npr (inside-⊑ p r ins)
        (Nl.yes (there (there ex)))       → exempt (find ex)
        (Nl.no nex) →
          let (_ , eq) = Held.covered H₁ run rs [] refl c-value nex
              (yb , mem , kt) = kept-last (λ x _ y _ → InvAt.func I₁ x y) run eq
              yr = run-order rs run mem (here refl)
          in κ (inj₁ (yb , proj₁ (run-row run (∈-++⁺ˡ mem)) , yr , inj₁ (≺-trans {yb} {r} {h} yr rh) , kt))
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
  ...   | inj₁ hr′ = outer-joined Js E hr ep′ w lt σr rr npr (ws , eq′) rg nx λ b → κ (inj₁ b)
    where
      g = HeldRow.g hr
      hg : h ⊑ (g ⊕ [ sub e₁ ])
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (⊑-trans {h ⊕ [ sub (HeldRow.e₀ hr) ]} (HeldRow.under hr) (⊑-snoc⁺ g))
      zs = proj₁ hg
      ws = proj₁ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))
      eq′ = proj₂ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))

  -- NO OUTER VALUE LIES UNDER A BEGIN OF A HELD ROW'S SOURCE: under the
  -- begin lies only what its kind fits (`echo-sort`).
  postulate
    begin-over : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
               → σ₁ r (out (instEmit (value a) n)) → yb ⊑ r → ⊥

  -- NO OUTER VALUE LIES AT OR UNDER A BEGIN OF A HELD ROW'S SOURCE, nor
  -- the begin under the value: the begin's annotation is a binder row
  -- (`src-ann`), and no binder row lies under a row of the outer.
  begin-apart : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
              → σ₁ r (out (instEmit (value a) n)) → yb ⊑ r ⊎ r ⊑ yb → ⊥
  begin-apart hr sy σr (inj₁ yr) = begin-over hr sy σr yr
  begin-apart hr {yb} {r = r} sy σr (inj₂ ry) =
    src-ann (HeldRow.Bk hr) sy λ (_ , an) → off-σ₁ʰ σr (ann-hot eh (HeldRow.k hr) an) (⊑-trans {r} ry (⊑-snoc⁺ yb))

  -- A VALUE AT OR OVER A SUBSCRIPTION PAST A HELD SOURCE'S BEGIN OPENS
  -- PAST ALL OF THE BEGIN: the begin lies at or before the subscription,
  -- and neither over nor under the value (`begin-apart`).
  late-prior : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb r a n} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb))
             → σ₁ r (out (instEmit (value a) n)) → ∀ {s} → r ⊑ s → Nl.¬ Prior s yb → Nl.¬ Nl.¬ Prior yb (r ⊕ [ sub OS.J ])
  late-prior hr {yb} {r = r} sy σr {s} rs np κ =
    np λ zs → decidable-stable (T? ((s ⊕ zs) <ᵖ yb)) λ nz → κ (λ ws → past-sub (ws , refl) (yu rz (ys zs nz)) ny)
    where
      u = r ⊕ [ sub OS.J ]

      apart : yb ⊑ r ⊎ r ⊑ yb → ⊥
      apart = begin-apart hr sy σr

      ys : ∀ zs → Nl.¬ ((s ⊕ zs) ≺ yb) → yb ≼ (s ⊕ zs)
      ys zs nz = [ (λ le → le) , (λ lt′ → ⊥-elim (nz lt′)) ]′ (≼-or-≻ yb (s ⊕ zs))

      rz : ∀ {zs} → r ⊑ (s ⊕ zs)
      rz {zs} = ⊑-trans {r} rs (zs , refl)

      yu : ∀ {z} → r ⊑ z → yb ≼ z → yb ≼ u
      yu {z} rzz ybz = [ (λ le → le) , (λ uy → ⊥-elim (apart (inj₂ (over uy)))) ]′ (≼-or-≻ yb u)
        where
          over : u ≺ yb → r ⊑ yb
          over uy with ≼-split {yb} {z} ybz
          ... | inj₂ refl = rzz
          ... | inj₁ lt′  =
            let (ws , eq) = between (proj₁ rzz) (≺-trans {r} {u} {yb} (≺-ext r []) uy) (subst (yb ≺_) (proj₂ rzz) lt′)
            in ws , eq

      ny : Nl.¬ yb ⊑ u
      ny yu′ = [ (λ yr → apart (inj₁ yr)) , (λ eq → apart (inj₂ ([ sub OS.J ] , eq))) ]′ (⊑-snoc r yu′)

  -- NO BEGIN OF A HELD ROW'S SOURCE LIES IN A LISTED BURST OVER THE
  -- FLATMAP'S SUBSCRIPTION, past it: a listed burst is a subscription's,
  -- whose rows begin no instant.
  postulate
    begin-unlisted : ∀ {h} (hr : HeldRow eh p h) → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → p ≺ yb
                   → ∀ {c′} → c′ ∈ cs → c′ ⊑ p → c′ ⊑ yb → ⊥

  -- A LATE LANE SEATED AT AN OUTER VALUE IN A LISTED BURST THE END LIES
  -- PAST IS NONE: the burst lies over the flatMap's subscription, before
  -- the held source's begin, and over the lane's subscription, at or past
  -- it, so over the begin (`begin-unlisted`).
  seated-exempt : ∀ {h} (hr : HeldRow eh p h)
                → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → Prior p yb
                → ∀ {S} → Nl.¬ Prior S yb
                → ∀ {r a′ n} → σ₁ r (out (instEmit (value a′) n)) → r ⊑ S → Exempt h r → ⊥
  seated-exempt hr {yb} sy py {S} np {r} σr rS (c′ , ci , sy′ , _ , _) =
    np λ zs → decidable-stable (T? ((S ⊕ zs) <ᵖ yb)) λ nz →
      begin-unlisted hr sy pyb ci cp (cy zs nz)
    where
      pyb : p ≺ yb
      pyb = subst (_≺ yb) (⊕-identityʳ p) (py [])

      cr : c′ ⊑ r
      cr = inside-⊑ c′ r (proj₁ sy′)

      cp : c′ ⊑ p
      cp = let (ws , eq) = between (proj₁ cr) (proj₁ (proj₂ fr) ci) (subst (p ≺_) (proj₂ cr) (p≺σ₁ σr)) in ws , eq

      cy : ∀ zs → Nl.¬ ((S ⊕ zs) ≺ yb) → c′ ⊑ yb
      cy zs nz with ≼-split {yb} {S ⊕ zs} ([ (λ le → le) , (λ lt′ → ⊥-elim (nz lt′)) ]′ (≼-or-≻ yb (S ⊕ zs)))
      ... | inj₂ refl = ⊑-trans {c′} cr (⊑-trans {r} rS (zs , refl))
      ... | inj₁ lt′  =
        let cS = ⊑-trans {c′} cr (⊑-trans {r} rS (zs , refl))
            (ws , eq) = between (proj₁ cS) (≼-≺-≺ {c′} {p} {yb} (⊑-≼ cp) pyb) (subst (yb ≺_) (proj₂ cS) lt′)
        in ws , eq

  -- A LATE LANE SEATED AT AN OUTER VALUE, ITS ROW UNDER A JOIN OF A HELD
  -- ROW, COMES PAST A BEGIN OF ITS INSTANT THE FLATMAP KEEPS TO THE
  -- VALUE'S OPEN ROW, PAST THE HELD SOURCE'S LATE BEGIN: the outer owns
  -- the value (`outer-owns`), whose open row opens past the begin
  -- (`late-prior`) and ahead of the lane's row; no seat lies in a listed
  -- burst the end lies past (`seated-exempt`).
  past-seated : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {Q a y₀ x} (xo : RO Q (out a)) (l : RV.Lane op Q a y₀ (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
              → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
              → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
              → ∀ {yb nb} → HeldRow.Sk hr yb (out (instEmit (mark begin) nb)) → Prior p yb → Nl.¬ Prior (sub-at xo l) yb
              → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])
  past-seated Js {h} E hr ep′ {e₁} w lt {y₀ = y₀} {x} xo l se hz₀ ry₀ w′ σy₀ mq nx {yb} sy py np κ with ro-row xo
  ... | r , n , σr , refl =
    outer-owns Js E hr ep′ w lt σr rr npr rZ (λ ex → nx (exI-root rq ex)) λ where
     (inj₂ xe) → seated-exempt hr sy py np σr rs xe
     (inj₁ (yo , to , yor , yoh , kp)) →
        late-prior hr sy σr rs np λ pu →
       let σyo : σ₁ yo (out (instEmit (mark begin) (nameOf r)))
           σyo = to , λ {c′} ce → ≼-trans {yo} {r} {c′} (≺→≼ {yo} {r} yor) (proj₂ σr ce)
           bz : (yo ⊕ [ sub OS.J ]) ≺ u
           bz = ≺-trans {yo ⊕ [ sub OS.J ]} {r} {u} (past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {r} yor) (unflat I₁ (proj₁ σyo) (proj₁ σr) yor)) (≺-ext r [])
       in outer-shown σyo (mq′ mq) (≺→≼ {yo ⊕ [ sub OS.J ]} {q} (≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq)) λ (_ , _ , mo , _ , _ , pn) →
       outer-shown σr (mq′ mq) (≺→≼ {u} {q} uq) λ (_ , _ , mo′ , _ , _ , pn′) →
       κ ( yo ⊕ [ sub OS.J ] , outerB , u , _
         , subst (λ z → M (yo ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) (shown-at (toM mo) (pn refl))
         , bz , before-past eh {p} {h} {yo} [ sub OS.J ] (λ lt′ → past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {h} lt′) (off-σ₁ σyo (End.K E) (End.ends E))) yoh
         , outer-kept σr kp (shown-at (toM mo) (pn refl)) (shown-at (toM mo′) (pn′ refl)) , shown-at (toM mo′) (pn′ refl)
         , uq , cong nm (trans (rootOf-ext r [ sub OS.J ]) rq) , pu )
    where
      q = y₀ ⊕ [ sub LS.J ]
      u = r ⊕ [ sub OS.J ]
      g = HeldRow.g hr
      Z = g ⊕ [ sub e₁ ]

      rs : r ⊑ sub-at xo l
      rs = subst (r ⊑_) (sym se) (seat-⊑ r)

      ry′ : r ≺ y₀
      ry′ = ≼-≺-≺ {r} {sub-at xo l} {y₀} (⊑-≼ rs) (sub-past xo l)

      rr : rootOf r ≡ rootOf p
      rr = root-mid {p} {r} {y₀} (p≺σ₁ σr) ry′ ry₀

      rq : rootOf r ≡ rootOf q
      rq = trans rr (sym (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀))

      sg : sub-at xo l ≺ g
      sg = sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)

      rZ : r ≺ Z
      rZ = [ (λ Zr → ⊥-elim (≺-irrefl {g} (≼-≺-≺ {g} {sub-at xo l} {g}
                (≼-trans {g} {Z} {sub-at xo l} (⊑-≼ (⊑-snoc⁺ g)) (≼-trans {Z} {r} {sub-at xo l} Zr (⊑-≼ rs))) sg)))
           , (λ lt′ → lt′) ]′ (≼-or-≻ Z r)

      npr : Nl.¬ p ⊑ r
      npr pr = np λ zs → let (ws , eq) = ⊑-trans {p} pr (⊑-trans {r} rs (zs , refl)) in subst (_≺ yb) (sym eq) (py ws)

      nr : Nl.¬ r ⊑ y₀
      nr ry = [ (λ rZ′ → [ off-σ₁ʰ σr (HeldRow.g-hot hr) , (λ eq → ≺-irrefl {r} (subst (r ≺_) (sym eq) rZ)) ]′ (⊑-snoc g rZ′))
              , (λ Zr → ≺-irrefl {r} (≺-≼-≺ {r} {Z} {r} rZ (⊑-≼ Zr))) ]′ (⊑-cmp r Z ry hz₀)

      uq : u ≺ q
      uq = ≺-≼-≺ {u} {y₀} {q} (past-sub (⊑-snoc⁺ r) (≺→≼ {r} {y₀} ry′) nr) (⊑-≼ (⊑-snoc⁺ y₀))

  -- A late lane queued at another lane's end, its row under a join of a
  -- held row, subscribed off the join: as `past-seated`, the chain's base
  -- answering a value past the begin.
  postulate
    late-chained : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                 → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
                 → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                 → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                 → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                 → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                 → Nl.¬ Prior (sub-at xo l) yb
                 → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])

  -- A LATE LANE'S ROW UNDER A JOIN OF A HELD ROW COMES PAST A BEGIN OF ITS
  -- INSTANT THE FLATMAP KEEPS TO A ROW PAST THE HELD SOURCE'S LATE BEGIN,
  -- as its lane is seated (`past-seated`) or queued (`late-chained`).
  late-seated : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
              → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
              → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
              → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
              → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
              → Nl.¬ Prior (sub-at xo l) yb
              → Nl.¬ Nl.¬ KeptPast h yb (y₀ ⊕ [ sub LS.J ])
  late-seated Js E hr ep′ w lt {Q} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | Nl.yes se = past-seated Js E hr ep′ w lt xo l se hz₀ ry₀ w′ σy₀ mq nx sy (proj₂ ep′ gg sg lv sy ybg kt) np
  ... | Nl.no ns  = late-chained Js E hr w lt xo rn l nc ns hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np

  -- A LANE LAPSED FOR A HELD ROW FOLLOWS A BRANCH'S BEGIN BEFORE THE END:
  -- subscribed past the end but before the held source's kept begins, one
  -- of them below a row of a binder the flatMap joined late, the flatMap's
  -- begin of the lane row's instant lies below that row too.
  postulate
    lane-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                → Lapsed hr (sub-at xo l) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A lane queued at another lane's end, the chain's base lapsed: as
  -- `lane-lapsed`.
  postulate
    queue-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                 → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                 → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                 → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                 → Lapsed hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])

  -- A late lane queued at another lane's end: as `late-seated`, the
  -- chain's base spawned past the begin.
  postulate
    late-queued : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                → ∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                → Nl.¬ Prior (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) yb
                → Nl.¬ Nl.¬ KeptPast h yb (y ⊕ [ sub LS.J ])

  -- A LATE LANE'S ROW UNDER A JOIN OF A HELD ROW FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the flatMap keeps a begin of its instant to a row past
  -- the held source's late begin (`late-seated`, `late-queued`).  A held
  -- row not its binder's end holds the instant from that begin to the
  -- lane's row (`begin-holds`); one that is its end, which releases the
  -- instant before the lane's row, is an end for the lane (`held-end`),
  -- whose begin before it the flatMap keeps to the row, and the binder
  -- holds the instant up to that begin (`begin-before`): the keeps chain.
  late-began : ∀ {h} (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out (just (inj₁ (laneB , x)))) → LRow x
             → ∀ {S} → Nl.¬ EarlyFor hr S
             → (∀ {g₀ e yb} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
                → Nl.¬ Prior S yb → Nl.¬ Nl.¬ KeptPast h yb q)
             → (Lapsed hr S → Nl.¬ Nl.¬ Began h q)
             → (Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end → Nl.¬ Nl.¬ Began (HeldRow.g hr) q)
             → Nl.¬ Nl.¬ Began h q
  late-began {h} hr ep′ {e₁} w lt {q} hz rq mq lx {S} ne kp ks bg κ =
    late-begin hr w lt hz rq mq lx {S} ne [ late , (λ la → ks la κ) ]′
    where
      late : Late hr S → ⊥
      late (g₀ , e , yb , gg , sg , lv , sy , ybg , kt , np) =
        kp gg sg lv sy ybg kt np λ (qb , br , u , xu , mb , qbu , qbh , ku , mu , uq , nu , pu) →
        let py : Prior p yb
            py = proj₂ ep′ gg sg lv sy ybg kt
            fin : KeptAt qb q → ⊥
            fin kq = κ (qb , br , mb , ≺-trans {qb} {u} {q} qbu uq , qbh , kq)
            tu : ∀ {t} → yb ⊑ t → t ≺ u
            tu ybt = subst (_≺ u) (sym (proj₂ ybt)) (pu (proj₁ ybt))
        in [ (λ ae → bg ae λ { (qb′ , br′ , mb′ , qb′q , inj₂ sb , kq′) → κ (qb′ , br′ , mb′ , qb′q , inj₂ sb , kq′)
                             ; (qb′ , br′ , mb′ , qb′q , inj₁ qb′g , kq′) →
               let nb = named mb′
                   rbg = trans (root-inst {qb′} {q} (name-eq {qb′} {q} (sym nb)))
                           (trans (cong rootOf (proj₂ hz)) (trans (rootOf-ext (HeldRow.g hr ⊕ [ sub e₁ ]) (proj₁ hz)) (rootOf-ext (HeldRow.g hr) [ sub e₁ ])))
               in [ (λ bu → fin (keep-chain ku kq′ mb′ bu mu uq nu))
                  , (λ ub → begin-before hr qb′g rbg mb′ gg sg lv sy ybg py (λ zs → ≺-trans {yb ⊕ zs} {u} {qb′} (pu zs) ub) kt λ (t , xt , mt , ybt , hd) →
                      fin (keep-chain (held-keep (subst (λ n → M qb (out (just (inj₁ (br , instEmit (mark begin) n))))) nb mb) ku mu (trans nu nb) mt (tu ybt) ub hd)
                                      kq′ mb′ (≼-refl {qb′}) mb′ qb′q (sym nb)))
                  ]′ (≼-or-≻ qb′ u) })
           , (λ nd → begin-holds hr nd hz mq gg sg lv sy ybg py kt λ (t , xt , mt , ybt , hd) →
               fin (held-keep mb ku mu nu mt (tu ybt) uq hd))
           ]′ (end-or hr)

  -- A lane's subscription lies past the flatMap's.
  p-sub : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → p ≼ sub-at xo l
  p-sub xo l = ≺→≼ {p} {sub-at xo l} (≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l))

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the row's begins owns its
  -- begin before the end as its program does (`lane-own-shuts-h`); one
  -- subscribed past them follows the flatMap's (`late-began`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} E hr ep′ {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at xo l)} λ
      { (Nl.yes ea) → lane-owned Js E xo rn l nc (subst (_≺ h) (⊕-identityʳ (sub-at xo l)) (proj₁ ea [])) ry₀ σy₀ mq (own ea sx) κ
      ; (Nl.no ne)  → late-began hr ep′ w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                        (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq sx {sub-at xo l} ne
                        (λ gg sg lv sy ybg kt np → late-seated Js E hr ep′ w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx gg sg lv sy ybg kt np)
                        (lane-lapsed Js E hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx)
                        (λ ae → lane-owned Js (held-end E hr ae) xo rn l nc (sub-before w′ lt hz₀ (Lawful.real L₃ σy₀)) ry₀ σy₀ mq (own-end ae sx)) κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : EarlyFor hr (sub-at xo l) → LRow x → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y₀ (out x)
      own ea (l-shuts sx′) = lane-own-shuts-h xo l Js E hr (p-sub xo l) ea w′ lt hz₀ ry-sub sx′ l nx₀
      own ea l-end         = lane-own-done-h xo l Js E hr (p-sub xo l) ea w′ lt hz₀ ry-sub l nx₀
      own-end : (ae : Ann (EnvHeld.bound eh (HeldRow.k hr)) (HeldRow.g hr) end) → LRow x → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) (HeldRow.g hr) y₀ (out x)
      own-end ae (l-shuts sx′) = lane-own-shuts xo l Js (held-end E hr ae) w′ lt hz₀ ry-sub sx′ l nx₀
      own-end ae l-end         = lane-own-done xo l Js (held-end E hr ae) w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the row's begins owns its begin before
  -- the end at its `laneDone` (`lane-own-done-h`); otherwise the row
  -- follows the flatMap's (`late-began`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Began h (y ⊕ [ sub LS.J ])
  queue-held Js E hr ep′ w lt {y = y} xo l ns σy hq hz ry mq sx nx w′ κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at B.x₀ B.ld₀)} λ
      { (Nl.yes ea) → queue-owned Js E bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
                        (subst (_≺ _) (⊕-identityʳ (sub-at B.x₀ B.ld₀)) (proj₁ ea []))
                        (lane-own-done-h B.x₀ B.ld₀ Js E hr (p-sub B.x₀ B.ld₀) ea w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no ne)  → late-began hr ep′ w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq sx {sub-at B.x₀ B.ld₀} ne
                        (λ gg sg lv sy ybg kt np → late-queued Js E hr w lt xo l ns σy hq hz ry mq sx nx w′ gg sg lv sy ybg kt np)
                        (queue-lapsed Js E hr w lt xo l ns σy hq hz ry mq sx nx w′)
                        (λ ae → queue-owned Js (held-end E hr ae) bu (HeldRow.g-hot hr) w lt (free-h Js E hr w lt) xo l ns σy hq hz ry mq nx
                                  (sub-before w′ lt hz (InvAt.real I-M mq))
                                  (lane-own-done B.x₀ B.ld₀ Js (held-end E hr ae) w′ lt hz₀ rs B.ld₀
                                    (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e)))) κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h) → EarlyFor hr p
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} E hr ep′ {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js E hr ep′ w lt ; free = free-h Js E hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js E hr ep′ w lt ; queue-out = queue-held Js E hr ep′ w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js E hr ep′ w lt hy ry lv x nx =
    let F = foot-h Js E hr ep′ w lt in
    own-under Js E (Foot.hu F) (m-begun Js E F) (own-src-end Js E F) hy ry lv x nx
