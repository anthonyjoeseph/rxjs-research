{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT A HELD BINDER'S ROW GAVE IT AS ITS SCAN DOES: the
-- held row is a foot of its readers' joins (`OwnComb.Foot`) as the older
-- end is, the trigger owning what it leaves under them, so the scan's
-- source rows owe what they owe at the end.  What differs is a lane's row:
-- a lane subscribed past the end began nothing before it, so the begin is
-- its outer's or an older lane's.
module simultaneous.FlatOwnHeld where

open import Data.List using (List; _∷_; [_]; [])
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; out; end; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; W⁼; Real; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; ⊑-cmp; ⊑-snoc; ⊑-refl; ⊑-≼;
  world-after⁼; real-last; ⊕-identityʳ; inside-⊑)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺-trans; ≺-ext)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.SObs using (lone; module Elaborate; Branch)
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-ext; exI-root; nameOf; nm)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.CombFirst using (EarlyFor; module CombFirst)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.FlatKeep using (module OwnKeep)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.FlatOwn using (module OwnComb)
open import simultaneous.FlatOwnEnd using (module OwnEnd)
open import simultaneous.ParkKept using (module ParkKeep)
open import simultaneous.TrackShows using (pos)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnH; HeldRow; BEx; binder; module Binds)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Routes)

module OwnCombH (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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

  open FlatHots m ρ op f s env p using (scanned; σ₃; M)
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot; lane-owned; lane-root; queue-owned; module QueueAt)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (LRow; l-shuts; l-end)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts-h; lane-own-done-h; LaneOwn)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Begun; KeptAt; module Queue)
  open Binds eh using (BR; BH)
  open ParkKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Holding; park-kept; kept-after)

  -- NO LISTED SUBSCRIPTION LIES OVER A ROW UNDER A JOIN OF A HELD ROW
  -- outside the older binder's exemptions: one at or below the older end
  -- is exempt there, and every other is a subscription before the
  -- flatMap's, which is before the end, lying at or past the end.
  free-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
         → Real (HeldRow.g hr ⊕ [ sub e₁ ]) → ∀ {y} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y
         → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Ex cs y
  free-h Js {h} aH hr {e₁} w lt rz {y} (zs , refl) nx ex =
    let (c , ci , iy , rc) = find ex
    in [ (λ cz → [ (λ cg → [ (λ ch → nx (exI-root (sym ryh) (EnvHeld.clear eh ci Js aH (⊑-inside ch , trans (sym ryh) rc))))
                           , (λ hc → ≺-irrefl {c} (≺-≼-≺ {c} {h} {c} (≺-trans {c} {p} {h} (proj₁ (proj₂ fr) ci) ph) (⊑-≼ {h} {c} hc)))
                           ]′ (⊑-cmp c h {g} cg hg))
                 , (λ cZ → past-join ci (subst (Z ⊑_) (sym cZ) (⊑-refl Z))) ]′ (⊑-snoc g cz))
       , past-join ci ]′ (⊑-cmp c Z (inside-⊑ _ _ iy) (zs , refl))
    where
      g : Pos
      g = HeldRow.g hr

      Z : Pos
      Z = g ⊕ [ sub e₁ ]

      hg : h ⊑ g
      hg = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr)

      ph : p ≺ h
      ph = subst (_≺ h) (⊕-identityʳ p) (HeldRow.before hr [])

      gh : rootOf g ≡ rootOf h
      gh = let (ks , eq) = hg in trans (cong rootOf eq) (rootOf-ext h ks)

      ryh : rootOf (Z ⊕ zs) ≡ rootOf h
      ryh = trans (rootOf-ext Z zs) (trans (rootOf-ext g [ sub e₁ ]) gh)

      past-join : ∀ {c} → c ∈ cs → Z ⊑ c → ⊥
      past-join {c} ci zc =
        ≺-irrefl {c} (≺-≼-≺ {c} {Z} {c} (≺-trans {c} {g} {Z} (≺-trans {c} {e₁} {g} (≺-≼-≺ {c} {p} {e₁} (proj₁ (proj₂ fr) ci) (world-after⁼ w (real-last g rz))) lt)
                                                (≺-ext g [])) (⊑-≼ {Z} {c} zc))

  -- THE SCAN'S REPORT OF A HELD BINDER'S BEGIN of an instant, before the
  -- older end: the tracker's row under the binder's begin row, before a
  -- row of the instant.
  record BeginReport {h} (hr : HeldRow eh p h) (q : Pos) : Set where
    field
      ya      : Pos
      a       : AIE (HeldRow.X hr)
      J       : Pos
      ann     : Ann (EnvHeld.bound eh (HeldRow.k hr)) ya (out a)
      begins  : proj₂ a ≡ just (instEmit (mark begin) (nameOf q))
      ya-h    : ya ≺ h
      r       : Routes
      row     : M (ya ⊕ [ sub J ]) (out (just (inj₂ (pos (HeldRow.k hr) , r))))
      before  : (ya ⊕ [ sub J ]) ≺ q
      rooted  : rootOf (ya ⊕ [ sub J ]) ≡ rootOf q

  postulate
    -- THE HELD BINDER REPORTS ITS BEGIN BEFORE THE END, AND BEFORE A ROW
    -- UNDER A JOIN OF THE HELD ROW: the binder's source begins before the
    -- end (`HeldRow.owns`), its annotation shows the begin, and the
    -- tracker reports it.
    held-track : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ BeginReport hr q

    -- THE BINDER'S REPORT OF ITS BEGIN HOLDS THE INSTANT UP TO A ROW UNDER
    -- A JOIN OF THE HELD ROW: the binder's count, kept from its begin to
    -- the held row (`HeldRow.owns`), keeps its watch live, and its next
    -- report falls past the held row's cascade.
    held-holds : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → (B : BeginReport hr q)
               → Holding (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) q

  -- WHERE A ROW'S BEGIN LIES AGAINST THE BINDER'S REPORT OF ITS BEGIN: a
  -- branch's begin of the row's instant before the row and the older end,
  -- past the report or counted up to it.
  Origin : ∀ {h} (hr : HeldRow eh p h) (q : Pos) → BeginReport hr q → Set
  Origin {h} hr q B = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q)))))
    × qb ≺ q × qb ≺ h
    × ((BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≺ qb ⊎ KeptAt qb (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]))

  -- A ROW UNDER A JOIN OF A HELD ROW, in the flatMap's own instant, WITH
  -- A BEGIN PLACED AGAINST THE BINDER'S REPORT, FOLLOWS IT: one past the
  -- report keeps it vacuously, one kept up to it is kept past it, the
  -- binder holding the instant.
  held-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → ((B : BeginReport hr q) → Nl.¬ Nl.¬ Origin hr q B)
             → Nl.¬ Nl.¬ Begun h q
  held-begun Js aH hr w lt hz rq mq nx og κ =
    held-track Js aH hr w lt hz rq mq nx λ B →
    og B λ (qb , br , mb , qbq , qbh , kk) →
    κ ( qb , br , mb , qbq , qbh
      , park-kept mb (BeginReport.row B) (BeginReport.before B) (cong nm (BeginReport.rooted B))
          ([ kept-after , (λ k → k) ]′ kk) (held-holds Js aH hr w lt hz rq mq nx B) )

  postulate
    -- A LANE SUBSCRIBED OFF A JOIN OF A HELD ROW, NOT BEFORE THE ROW'S
    -- BEGINS, HAS A BEGIN OF ITS ROW'S INSTANT PLACED AGAINST THE BINDER'S
    -- REPORT: subscribed past a begin of the binder's source, by an outer
    -- value past it, the outer's begin is counted up to the report.
    held-lane-origin : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                     → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                     → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
                     → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
                     → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
                     → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ EarlyFor hr (sub-at xo l)
                     → (B : BeginReport hr (y₀ ⊕ [ sub LS.J ])) → Nl.¬ Nl.¬ Origin hr (y₀ ⊕ [ sub LS.J ]) B

    -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW, ITS
    -- CHAIN'S BASE NOT SUBSCRIBED BEFORE THE ROW'S BEGINS, HAS A BEGIN OF
    -- ITS ROW'S INSTANT PLACED AGAINST THE BINDER'S REPORT, as a lane
    -- does (`held-lane-origin`).
    held-queue-origin : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                      → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                      → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
                      → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
                      → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
                      → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
                      → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁
                      → Nl.¬ EarlyFor hr (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns))
                      → (B : BeginReport hr (y ⊕ [ sub LS.J ])) → Nl.¬ Nl.¬ Origin hr (y ⊕ [ sub LS.J ]) B

  -- A LANE ROW UNDER A JOIN OF A HELD ROW, ITS LANE SUBSCRIBED OFF THE
  -- JOIN in its world: a lane subscribed before the row's begins owns its
  -- begin before the end as its program does (`lane-own-shuts-h`).
  lane-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
            → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
            → ∀ {Q a y₀ x} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
            → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p → W⁼ BH (sub-at xo l) e₁
            → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → LRow x
            → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
  lane-held Js {h} aH hr {e₁} w lt {y₀ = y₀} {x} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at xo l)} λ
      { (Nl.yes ea) → lane-owned Js aH xo rn l nc σy₀ mq (own ea sx) κ
      ; (Nl.no ne)  → held-begun Js aH hr w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                        (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq nx
                        (held-lane-origin Js aH hr w lt xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx ne) κ }
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)
      ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
      ry-sub = lane-root xo l σy₀ ry₀
      own : EarlyFor hr (sub-at xo l) → LRow x → Nl.¬ Nl.¬ LaneOwn xo Js h y₀ (out x)
      own ea (l-shuts sx′) = lane-own-shuts-h xo l Js aH hr ea w′ lt hz₀ ry-sub sx′ l nx₀
      own ea l-end         = lane-own-done-h xo l Js aH hr ea w′ lt hz₀ ry-sub l nx₀

  -- A LANE QUEUED AT ANOTHER LANE'S END UNDER A JOIN OF A HELD ROW: a
  -- chain's base subscribed before the row's begins owns its begin before
  -- the end at its `laneDone` (`lane-own-done-h`).
  queue-held : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) (ns : Nl.¬ sub-at xo l ≡ Q ⊕ [ ix 1 ])
             → σ₃ y (out x) → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ sub-at xo l → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub LS.J ])
             → rootOf y ≡ rootOf p → M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
             → W⁼ BH (sub-at (Queue.x₀ xo l ns) (Queue.ld₀ xo l ns)) e₁ → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])
  queue-held Js aH hr w lt {y = y} xo l ns σy hq hz ry mq nx w′ κ =
    ¬¬-excluded-middle {A = EarlyFor hr (sub-at B.x₀ B.ld₀)} λ
      { (Nl.yes ea) → queue-owned Js aH bu (HeldRow.g-hot hr) w lt (free-h Js aH hr w lt) xo l ns σy hq hz ry mq nx
                        (lane-own-done-h B.x₀ B.ld₀ Js aH hr ea w′ lt hz₀ rs B.ld₀
                          (λ e → nx (exI-root (trans rw (sym (trans (rootOf-ext y [ sub LS.J ]) ry))) e))) κ
      ; (Nl.no ne)  → held-begun Js aH hr w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq nx
                        (held-queue-origin Js aH hr w lt xo l ns σy hq hz ry mq nx w′ ne) κ }
    where
      bu : BH (HeldRow.g hr)
      bu = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
      open QueueAt bu xo l ns hq ry

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} aH hr {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js aH hr w lt ; free = free-h Js aH hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = lane-held Js aH hr w lt ; queue-out = queue-held Js aH hr w lt }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js aH hr w lt hy ry lv x nx =
    let F = foot-h Js aH hr w lt in
    own-under Js aH (Foot.hu F) (m-begun Js aH F) (own-src-end Js aH F) hy ry lv x nx
