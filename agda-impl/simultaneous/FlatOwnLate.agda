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


open import simultaneous.AnnHolds using (between; unflat)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; _≺_; _≼_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼;
  ⊕-identityʳ; inside-⊑)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-irrefl; ≺-trans; ≺-ext; ≺→≼; ≼-or-≻; ≼-split; ≼-trans)
open import simultaneous.SObs using (lone; module Elaborate; laneB; outerB)
open import simultaneous.OwnKit using (root-mid)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; exI-root; nameOf; nm; Sync)
open import Data.Bool.Properties using (T?)
open import denotation.Position using (inside)
open import simultaneous.InstEmit using (instEmit; mark; begin; value)
open import simultaneous.HeldBase using (EnvHeld; End; Fresh; FirstBegun; IH; Own; OwnH; HeldRow; BEx; binder; module Binds; Prior;
  Begins; Before; before-past; end-hot)
open import Data.Unit using (⊤)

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
open import simultaneous.HeldBase using (lv-out; lv-end; Ann; Leaves; FitsI; i-mark; KeptTo; module OffAt; Bound)
open import denotation.EmissionSet using (Ev; end; skip; pin; Proper)
open import simultaneous.Sends using (w-done)
open import simultaneous.Counts using (s-done)
open import simultaneous.HeldRead using (ann-row; ann-just; ann-none; nameOf-rl)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import simultaneous.AnnHolds using (flat-past)
open import simultaneous.IdleAt using (module SrcLaws)
open import simultaneous.HeldBack using (src-ann)
open import denotation.Laws.Worlds using (InvAt)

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
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt; lane-end; queue-end; sub-before; outer-ahead; begin-over; off-trig)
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

  -- AN OUTER VALUE UNDER THE END, READ OFF A BINDER ROW STRICTLY BELOW
  -- THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED.
  postulate
    outer-deep : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
               → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
               → ∀ {g₀ e} → BH g₀ → W⁼ HO (cₕ ⊕ [ ix 1 ]) e → e ≺ g₀ → ∀ {l zs} → g₀ ≡ h ⊕ (l ∷ zs) → (g₀ ⊕ [ sub e ]) ⊑ r
               → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h

  -- AN OUTER VALUE UNDER THE END, AHEAD OF A JOIN OF A HELD ROW, IS OWNED:
  -- its world reaches it through a join of a binder row at or below the
  -- end, the subscription and its empty frame lying ahead of the end.  A
  -- join of the end itself the trigger owns (`TO`).
  outer-joined : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
               → h ⊑ r → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
               → Nl.¬ Nl.¬ Begins eh p Tᵒ r (out (instEmit (value a) n)) h
  outer-joined Js {h} E hr w lt {r} σr rr npr hr⊑ rg nx with hop (inW (outer-reads (proj₁ σr))) hr⊑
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
  ... | h-hot (inj₂ bg) v lt′ (_ ∷ _ , eq) jx = outer-deep Js E hr w lt σr rr npr rg nx bg v lt′ eq jx

  -- THE OUTER OWNS A VALUE A LANE ROW UNDER A JOIN OF A HELD ROW ANSWERS,
  -- the value in the flatMap's own instant, off its subscription and
  -- ahead of the join: a begin of the value's instant the outer keeps to
  -- it, before the end, unless the value lies in a listed burst the end
  -- lies past.  Ahead of the end, the value is owned or in a listed burst
  -- (`outer-ahead`); the value is not the end, a hot row.
  outer-owns : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → rootOf r ≡ rootOf p → Nl.¬ p ⊑ r
             → r ≺ (HeldRow.g hr ⊕ [ sub e₁ ]) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) r
             → Nl.¬ Nl.¬ (Begins eh p Tᵒ r (out (instEmit (value a) n)) h ⊎ Exempt h r)
  outer-owns Js {h} E hr {e₁} w lt {r} {a} {n} σr rr npr rg nx κ with ≼-or-≻ h r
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
  ...   | inj₁ hr′ = outer-joined Js E hr w lt σr rr npr (ws , eq′) rg nx λ b → κ (inj₁ b)
    where
      g = HeldRow.g hr
      hg : h ⊑ (g ⊕ [ sub e₁ ])
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (⊑-trans {h ⊕ [ HeldRow.l₀ hr ]} (HeldRow.under hr) (⊑-snoc⁺ g))
      zs = proj₁ hg
      ws = proj₁ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))
      eq′ = proj₂ (between {h} {r} zs hr′ (subst (r ≺_) (proj₂ hg) rg))

  -- A lane's leaving row fits no kind and closes nothing.
  lrow-fit : ∀ {κ x} → LRow x → FitsI κ (out x) × Nl.¬ Closes (out x) → ⊥
  lrow-fit (l-shuts s-value) (() , _)
  lrow-fit (l-shuts s-done)  (i-mark nw _ , _) = nw w-done
  lrow-fit l-end             (_ , nc)          = nc cl-lane

  -- A HELD ROW A LANE LEAVES UNDER IS ITS BINDER'S END, OR SHOWS A LEAVING
  -- ROW OF ITS SOURCE at or above it: no leaving row lies under a quiet
  -- row, the lane echoing its kind (`lane-echo`).
  row-leaf : ∀ {h} (hr : HeldRow eh p h) → ∀ {Q a y x} (xo : RO Q (out a)) → RV.Lane op Q a y (out x) → LRow x → HeldRow.g hr ⊑ y
           → Ann (HeldRow.Bk hr) (HeldRow.g hr) end
             ⊎ (Nl.¬ (HeldRow.ag hr ≡ end) × Σ Pos λ g₀ → Σ (Ev (IE (HeldRow.X hr))) λ e → g₀ ⊑ HeldRow.g hr × HeldRow.Sk hr g₀ e × Leaves e)
  row-leaf {h} hr xo l lx gy = go (HeldRow.ag hr) (HeldRow.row hr)
    where
      K = HeldRow.k hr
      b = HeldRow.Bk hr
      g = HeldRow.g hr

      pg : p ≺ g
      pg = ≺-≼-≺ {p} {h} {g} (subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr [])) (⊑-≼ {h} {g} (⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)))

      not-at : ∀ {Z} (j : Z ∈ Γ) → Nl.¬ (g ⊑ Bound.at (EnvHeld.bound eh j))
      not-at j ga = ≺-irrefl {p} (≺-trans {p} {Bound.at (EnvHeld.bound eh j)} {p}
                      (≺-≼-≺ {p} {g} {Bound.at (EnvHeld.bound eh j)} pg (⊑-≼ ga)) (OffAt.fresh-at eh fr j))

      quiet : ∀ {ag} → Proper (Ann b) g ag → Quiet ag → ⊥
      quiet pr qe = lrow-fit lx (lane-echo xo (kq qe) (binder Γ BR K (_ , pr)) (off-trig K (proj₁ pr) pg)
                                  (under-fits (kq qe) K pr not-at (quiet-own K pr qe)) l gy)

      go : ∀ ag → Proper (Ann b) g ag
         → Ann b g end ⊎ (Nl.¬ (ag ≡ end) × Σ Pos λ g₀ → Σ (Ev (IE (HeldRow.X hr))) λ e → g₀ ⊑ g × HeldRow.Sk hr g₀ e × Leaves e)
      go skip    pr = ⊥-elim (quiet pr q-skip)
      go (pin _) pr = ⊥-elim (quiet pr q-pin)
      go end     pr = inj₁ (proj₁ pr)
      go (out (_ , just (instEmit (mark _) _))) pr = ⊥-elim (quiet pr q-mark)
      go (out (_ , just (instEmit (value _) _))) pr with ann-row b (proj₁ pr)
      ... | pre , w₀ , _ , mt , _ , rl , ann-just = inj₂ ((λ ()) , w₀ , _ , rl , proj₁ (run-row∈ mt (∈-++⁺ʳ pre (here refl))) , lv-out s-value)
      go (out (_ , nothing)) pr with ann-row b (proj₁ pr)
      ... | pre , w₀ , _ , mt , _ , rl , ann-none = inj₂ ((λ ()) , w₀ , end , rl , proj₁ (run-row∈ mt (∈-++⁺ʳ pre (here refl))) , lv-end)

  -- A SEATED LANE LAPSED FOR A HELD ROW, PAST AN OUTER'S BEGIN THE
  -- FLATMAP DROPS before the lane's row, THE ROW ITS BINDER'S END.
  postulate
    rebegun-end : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {r a n} → σ₁ r (out (instEmit (value a) n))
                → ∀ {y₀ x} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y₀ (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
                → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Prior (sub-at xo l) h
                → ∀ {qb} → M qb (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y₀ ⊕ [ sub LS.J ]))))))
                → qb ≺ (r ⊕ [ sub OS.J ]) → Before eh p h qb → KeptAt qb (r ⊕ [ sub OS.J ])
                → Nl.¬ KeptAt qb (y₀ ⊕ [ sub LS.J ]) → Ann (HeldRow.Bk hr) (HeldRow.g hr) end
                → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A SEATED LANE LAPSED FOR A HELD ROW, PAST AN OUTER'S BEGIN THE
  -- FLATMAP DROPS before the lane's row, ITS BINDER BEGUN AT OR BEFORE THE
  -- SUBSCRIPTION, OR PAST THE OUTER VALUE: the row follows a later begin,
  -- below a row of a binder the flatMap joined late.
  --
  -- The held binder's source joins the end past the outer's join, the
  -- lane's seat lying before the held row.  Joined ahead of the
  -- flatMap's drop of the end's binder, that binder's tracker holds the
  -- instant from its end row's report (`past` of an end row tells the
  -- routes held) through the drop, which lies under the end at the
  -- dropper's join: the outer's keep runs on and the drop is refuted.
  -- Joined past it, the lane's late join of the held row begins again
  -- below a shown row, unless the lane already holds the instant from a
  -- begin of a binder that itself began in the end's cascade, joined
  -- past the dropper: such a begin is neither before the end nor shown.
  -- That case is the open question: a counterexample, or excluded.
  postulate
    rebegun-late : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {r a n} → σ₁ r (out (instEmit (value a) n))
                 → ∀ {y₀ x} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y₀ (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
                 → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                 → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Prior (sub-at xo l) h
                 → ∀ {qb} → M qb (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y₀ ⊕ [ sub LS.J ]))))))
                 → qb ≺ (r ⊕ [ sub OS.J ]) → Before eh p h qb → KeptAt qb (r ⊕ [ sub OS.J ])
                 → Nl.¬ KeptAt qb (y₀ ⊕ [ sub LS.J ])
                 → ∀ {g₀ e} → g₀ ⊑ HeldRow.g hr → HeldRow.Sk hr g₀ e → Leaves e
                 → ∀ {yb} → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → Before eh p h yb
                 → KeptTo (HeldRow.Sk hr) yb g₀ e → (p ≺ yb → yb ≺ r → ⊥)
                 → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A SEATED LANE LAPSED FOR A HELD ROW, PAST AN OUTER'S BEGIN THE
  -- FLATMAP DROPS before the lane's row: the held row shows a leaving row
  -- of its source (`row-leaf`), past a begin of its name its source keeps
  -- to it (`HeldRow.owns`).  A begin past the subscription and ahead of
  -- the outer value lies off the value (`begin-over`), and the binder's
  -- tracker holds its instant from there through the lane's row
  -- (`kept-holds`), so past the outer's keep to the value the flatMap
  -- keeps it on (`held-keep`).
  seated-rebegun : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                 → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                 → ∀ {r a n} → σ₁ r (out (instEmit (value a) n))
                 → ∀ {y₀ x} (xo : RO (ro-at r) (out a)) (l : RV.Lane op (ro-at r) a y₀ (out x)) → sub-at xo l ≡ ro-at r ⊕ [ ix 1 ]
                 → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                 → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                 → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Prior (sub-at xo l) h
                 → ∀ {qb} → M qb (out (just (inj₁ (outerB , instEmit (mark begin) (nameOf (y₀ ⊕ [ sub LS.J ]))))))
                 → qb ≺ (r ⊕ [ sub OS.J ]) → Before eh p h qb → KeptAt qb (r ⊕ [ sub OS.J ])
                 → Nl.¬ KeptAt qb (y₀ ⊕ [ sub LS.J ])
                 → ∀ {xu} → M (r ⊕ [ sub OS.J ]) (out xu) → rootOf r ≡ rootOf p → (r ⊕ [ sub OS.J ]) ≺ (y₀ ⊕ [ sub LS.J ])
                 → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  seated-rebegun Js {h} E hr {e₁} w lt {r} σr {y₀} {x} xo l se hz₀ ry₀ w′ σy₀ mq sx nx np {qb} mbq bz bf ku nk mu rr uq κ
    with row-leaf hr xo l sx (⊑-trans {HeldRow.g hr} (⊑-snoc⁺ (HeldRow.g hr)) hz₀)
  ... | inj₁ aE = rebegun-end Js E hr w lt σr xo l se hz₀ ry₀ w′ σy₀ mq sx nx np mbq bz bf ku nk aE κ
  ... | inj₂ (nd , g₀ , e , gg , sg , lv) =
    HeldRow.owns hr gg sg lv λ (yb , sy , ybg , ybh , kt) →
      rebegun-late Js E hr w lt σr xo l se hz₀ ry₀ w′ σy₀ mq sx nx np mbq bz bf ku nk gg sg lv sy ybg ybh kt (early sy ybg kt) κ
    where
      K  = HeldRow.k hr
      bK = HeldRow.Bk hr
      g  = HeldRow.g hr
      q  = y₀ ⊕ [ sub LS.J ]
      u  = r ⊕ [ sub OS.J ]
      I  = IAn K
      ag = proj₁ (HeldRow.row hr)

      gq : g ⊑ q
      gq = ⊑-trans {g} (⊑-snoc⁺ g) (⊑-trans {g ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))

      g₀q : g₀ ⊑ q
      g₀q = ⊑-trans {g₀} gg gq

      at-g : ∀ {ya a′} → Ann bK ya (out a′) → ya ≺ q → ya ≼ g
      at-g {ya} an yq gy = unflat I ag an gy (between (proj₁ gq) gy (subst (ya ≺_) (proj₂ gq) yq))

      end-q : ∀ {yE} → Ann bK yE end → q ≺ yE
      end-q {yE} aE = subst (_≺ yE) (sym (proj₂ gq)) (flat-past I ag aE gE (proj₁ gq))
        where
          gE : g ≺ yE
          gE with ≼-split {g} {yE} (proj₂ (HeldRow.row hr) aE)
          ... | inj₁ lt′ = lt′
          ... | inj₂ ge  = ⊥-elim (nd (InvAt.func I ag (subst (λ v → Ann bK v end) (sym ge) aE)))

      nu : nameOf u ≡ nameOf q
      nu = cong nm (trans (rootOf-ext r [ sub OS.J ]) (trans rr (sym (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀))))

      early : ∀ {yb} → HeldRow.Sk hr yb (out (instEmit (mark begin) (nameOf g₀))) → yb ≺ g₀ → KeptTo (HeldRow.Sk hr) yb g₀ e
            → p ≺ yb → yb ≺ r → ⊥
      early {yb} sy ybg kt py yr =
        kept-holds K at-g end-q mq gg (nameOf-rl g₀q) sg lv sy ybg pyb
          (λ zs → ≺-≼-≺ {yb ⊕ zs} {g₀} {q} (SrcLaws.past bK zs sy sg ybg) (⊑-≼ g₀q)) kt
          λ (t , _ , mt , ybt , hd) →
            nk (held-keep mbq ku mu nu mt (≺-trans {t} {r} {u} (past-sub ybt (≺→≼ {yb} {r} yr) (begin-over K sy py σr)) (≺-ext r [])) uq hd)
        where
          npy : Nl.¬ p ⊑ yb
          npy pyb′ = src-ann bK sy λ (_ , an) → OffAt.fresh-row eh fr K an (⊑-trans {p} pyb′ (⊑-snoc⁺ yb))

          pyb : Prior p yb
          pyb zs = past-sub (zs , refl) (≺→≼ {p} {yb} py) npy

  -- A LANE QUEUED AT ANOTHER LANE'S END, LAPSED FOR A HELD ROW, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END.
  postulate
    queued-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                  → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                  → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                  → Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ]
                  → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                  → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                  → Nl.¬ Prior (sub-at xo l) h → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])

  -- A SEATED LANE LAPSED FOR A HELD ROW, ITS ROW UNDER A JOIN OF THE ROW:
  -- the outer owns the value the lane answers (`outer-owns`), whose begin
  -- the scan shows and keeps to the value's open row (`outer-kept`), and
  -- on to the lane's row unless the flatMap drops it (`seated-rebegun`); no
  -- such value lies in a listed burst before the end, for the lane's
  -- subscription, at or over it, would then lie wholly before the end.
  seated-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {Q a y₀ x} (xo : RO Q (out a)) (l : RV.Lane op Q a y₀ (out x)) → sub-at xo l ≡ Q ⊕ [ ix 1 ]
                → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
                → Nl.¬ Prior (sub-at xo l) h → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  seated-lapsed Js {h} E hr {e₁} w lt {y₀ = y₀} {x} xo l se hz₀ ry₀ w′ σy₀ mq sx nx np κ with ro-row xo
  ... | r , n , σr , refl =
    outer-owns Js E hr w lt σr rr npr rZ (λ ex → nx (exI-root rq ex)) λ where
      (inj₂ (_ , _ , _ , _ , rh)) → np (prior-r rh)
      (inj₁ (yo , to , yor , yoh , kp)) →
        let σyo : σ₁ yo (out (instEmit (mark begin) (nameOf r)))
            σyo = to , λ {c′} ce → ≼-trans {yo} {r} {c′} (≺→≼ {yo} {r} yor) (proj₂ σr ce)
            bz : (yo ⊕ [ sub OS.J ]) ≺ u
            bz = ≺-trans {yo ⊕ [ sub OS.J ]} {r} {u} (past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {r} yor) (unflat I₁ (proj₁ σyo) (proj₁ σr) yor)) (≺-ext r [])
        in outer-shown σyo (mq′ mq) (≺→≼ {yo ⊕ [ sub OS.J ]} {q} (≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq)) λ (_ , _ , mo , _ , _ , pn) →
           outer-shown σr (mq′ mq) (≺→≼ {u} {q} uq) λ (_ , _ , mo′ , _ , _ , pn′) →
           let mb  = shown-at (toM mo) (pn refl)
               mu  = shown-at (toM mo′) (pn′ refl)
               mbq = subst (λ z → M (yo ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (cong nm rq) mb
               bf  = before-past eh {p} {h} {yo} [ sub OS.J ] (λ lt′ → past-sub (⊑-snoc⁺ yo) (≺→≼ {yo} {h} lt′) (off-σ₁ σyo (End.K E) (End.ends E))) yoh
               ku  = outer-kept σr kp mb mu
           in ¬¬-excluded-middle {A = KeptAt (yo ⊕ [ sub OS.J ]) q} λ
                { (Nl.yes kq) → κ (yo ⊕ [ sub OS.J ] , outerB , mbq , ≺-trans {yo ⊕ [ sub OS.J ]} {u} {q} bz uq , bf , kq)
                ; (Nl.no nk)  → seated-rebegun Js E hr w lt σr xo l se hz₀ ry₀ w′ σy₀ mq sx nx np mbq bz bf ku nk mu rr uq κ }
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

      -- The lane's subscription, over the flatMap's, would lie wholly
      -- before the end.
      npr : Nl.¬ p ⊑ r
      npr pr = np λ zs → let (ws , eq) = ⊑-trans {p} pr (⊑-trans {r} rs (zs , refl)) in subst (_≺ h) (sym eq) (HeldRow.before hr ws)

      -- A value wholly before the end puts its seat there.
      prior-r : r ≺ h → Prior (sub-at xo l) h
      prior-r rh zs = past-sub (⊑-trans {r} rs (zs , refl)) (≺→≼ {r} {h} rh) (off-σ₁ʰ σr (end-hot eh E))

      nr : Nl.¬ r ⊑ y₀
      nr ry = [ (λ rZ′ → [ off-σ₁ʰ σr (HeldRow.g-hot hr) , (λ eq → ≺-irrefl {r} (subst (r ≺_) (sym eq) rZ)) ]′ (⊑-snoc g rZ′))
              , (λ Zr → ≺-irrefl {r} (≺-≼-≺ {r} {Z} {r} rZ (⊑-≼ Zr))) ]′ (⊑-cmp r Z ry hz₀)

      uq : u ≺ q
      uq = ≺-≼-≺ {u} {y₀} {q} (past-sub (⊑-snoc⁺ r) (≺→≼ {r} {y₀} ry′) nr) (⊑-≼ (⊑-snoc⁺ y₀))

  -- A LANE SUBSCRIBED NOT BEFORE THE END, ITS ROW UNDER A JOIN OF A HELD
  -- ROW, FOLLOWS A BRANCH'S BEGIN BEFORE THE END, as it is seated
  -- (`seated-lapsed`) or queued (`queued-lapsed`).
  -- DEAD ROUTE: dropping `HeldRow.before` so a lane past the end takes its own `IH.own-held`: `OwnH` then claims streams subscribed in the end's cascade, false for a connect there whose body's begins all follow its own binder's begin past the end.
  lane-lapsed : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh p h)
              → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
              → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
              → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
              → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
              → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ])
              → Nl.¬ Prior (sub-at xo l) h → Nl.¬ Nl.¬ Began h (y₀ ⊕ [ sub LS.J ])
  lane-lapsed Js E hr w lt {Q} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx np with sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ])
  ... | Nl.yes se = seated-lapsed Js E hr w lt xo l se hz₀ ry₀ w′ σy₀ mq sx nx np
  ... | Nl.no ns  = queued-lapsed Js E hr w lt xo rn l nc ns hz₀ ry₀ w′ σy₀ mq sx nx np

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
