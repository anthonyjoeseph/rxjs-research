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
open import simultaneous.Routed using (Held; Early; Placed; ExI; Ex; exI-root; nameOf; nm)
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
  open OwnComb m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Foot)
  open OwnEnd m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (own-under; m-begun; own-src-end)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module LS)
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Begun; KeptAt)
  open Binds eh using (BR; BH)
  open ParkKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Holding; park-kept; kept-after)

  -- THE SCAN'S REPORT OF A HELD BINDER'S BEGIN of an instant, before the
  -- older end: the tracker's row under the binder's begin row, from which
  -- the binder holds the instant up to a row.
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
      holding : Holding (ya ⊕ [ sub J ]) q

  postulate
    -- THE HELD BINDER'S REPORT OF ITS BEGIN BEFORE THE END HOLDS THE
    -- INSTANT UP TO A ROW UNDER A JOIN OF THE HELD ROW: the binder's begin
    -- (`HeldRow.owns`) is counted up to the held row, so every report of
    -- the binder between holds the instant, and none falls between the
    -- held row's report and a row of the held row's own cascade.
    held-track : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ BeginReport hr q

    -- A ROW UNDER A JOIN OF A HELD ROW HAS A BRANCH'S BEGIN BEFORE THE
    -- OLDER END, PAST THE BINDER'S REPORT OF ITS BEGIN OR KEPT UP TO IT.
    -- A lane reading the join subscribed before the binder's begin forwards
    -- it, past the report.  One subscribed after it was subscribed by an
    -- outer value past the begin, so the outer's begin is counted up to the
    -- report.  A queued lane's chain base splits the same way.
    held-origin : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
                → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → (B : BeginReport hr q)
                → Nl.¬ Nl.¬ Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q)))))
                    × qb ≺ q × qb ≺ h
                    × ((BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]) ≺ qb ⊎ KeptAt qb (BeginReport.ya B ⊕ [ sub (BeginReport.J B) ]))

  -- A ROW UNDER A JOIN OF A HELD ROW, in the flatMap's own instant,
  -- FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END: one past the binder's
  -- report of its begin keeps it vacuously, one kept up to it is kept past
  -- it, the binder holding the instant.
  held-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  held-begun Js aH hr w lt hz rq mq nx κ =
    held-track Js aH hr w lt hz rq mq nx λ B →
    held-origin Js aH hr w lt hz rq mq nx B λ (qb , br , mb , qbq , qbh , kk) →
    κ ( qb , br , mb , qbq , qbh
      , park-kept mb (BeginReport.row B) (BeginReport.before B) (cong nm (BeginReport.rooted B))
          ([ kept-after , (λ k → k) ]′ kk) (BeginReport.holding B) )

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

  -- A held row is a foot of the joins its readers make: the trigger owns
  -- what it leaves under them (`TOH`).
  foot-h : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
         → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr → Foot Js h
  foot-h Js {h} aH hr {e₁} w lt = record
    { u = HeldRow.g hr ; e₁ = e₁ ; u-hot = HeldRow.g-hot hr ; hu = ⊑-trans {h} (⊑-snoc⁺ h) (HeldRow.under hr) ; w = w ; lt = lt
    ; to = TOH Js aH hr w lt ; free = free-h Js aH hr w lt
    ; bh = binder Γ BR (HeldRow.k hr) (_ , HeldRow.row hr)
    ; lane-out = λ {_} {_} {y₀} xo rn l nc hz₀ ry₀ w′ σy₀ mq sx nx →
                   held-begun Js aH hr w lt (⊑-trans {HeldRow.g hr ⊕ [ sub e₁ ]} hz₀ (⊑-snoc⁺ y₀))
                     (trans (rootOf-ext y₀ [ sub LS.J ]) ry₀) mq nx
    ; queue-out = λ {_} {_} {y} xo l ns σy hq hz ry mq nx w′ →
                    held-begun Js aH hr w lt hz (trans (rootOf-ext y [ sub LS.J ]) ry) mq nx }

  own-comb-h : OwnH eh scanned p
  own-comb-h Js aH hr w lt hy ry lv x nx =
    let F = foot-h Js aH hr w lt in
    own-under Js aH (Foot.hu F) (m-begun Js aH F) (own-src-end Js aH F) hy ry lv x nx
