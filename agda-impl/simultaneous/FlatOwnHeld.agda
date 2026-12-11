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
open import Data.Sum using (inj₁; inj₂; [_,_]′)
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
open import simultaneous.SObs using (lone; module Elaborate)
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
  open OwnKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Begun)
  open Binds eh using (BR; BH)
  open ParkKeep m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ TO tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Holding; park-kept)

  postulate
    -- THE HELD ROW'S BINDER HOLDS THE INSTANT FROM ITS REPORT OF THE ROW
    -- TO A ROW UNDER A JOIN OF IT: the scan's tracker reads the binder's
    -- row before the row's readers do, its routes of the instant counted
    -- (`HeldRow.owns`), and no other report of the binder falls between,
    -- the row under the join lying in the held row's own cascade.
    held-track : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
               → Nl.¬ Nl.¬ Σ Pos λ t → Σ Routes λ r → HeldRow.g hr ⊑ t × M t (out (just (inj₂ (pos (HeldRow.k hr) , r))))
                   × t ≺ q × rootOf t ≡ rootOf q × Holding t q

    -- THE SCAN'S REPORT OF A HELD ROW FOLLOWS A BRANCH'S BEGIN BEFORE THE
    -- OLDER END, KEPT UP TO IT.  The risk: the outer completing while every
    -- lane of the instant is silent cuts the outer's routes, and they park
    -- only if a connect in scope already holds the instant; the held row's
    -- binder begins it before the end, but its begin need not precede the
    -- outer's completion.
    held-start : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
               → ∀ {t r} → HeldRow.g hr ⊑ t → M t (out (just (inj₂ (pos (HeldRow.k hr) , r)))) → rootOf t ≡ rootOf p
               → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) t → Nl.¬ Nl.¬ Begun h t

  -- A begin kept up to a row the instant is held from stays kept past it.
  park-begun : ∀ {h t xt q} → M t (out xt) → t ≺ q → nameOf t ≡ nameOf q → Holding t q → Begun h t → Begun h q
  park-begun {t = t} {q = q} mt tq nt hd (qb , br , mb , qbt , qbh , kt) =
    qb , br , subst (λ z → M qb (out (just (inj₁ (br , instEmit (mark begin) z))))) nt mb , ≺-trans {qb} {t} {q} qbt tq , qbh
       , park-kept mb mt tq nt kt hd

  -- A ROW UNDER A JOIN OF A HELD ROW, in the flatMap's own instant,
  -- FOLLOWS A BRANCH'S BEGIN BEFORE THE OLDER END: the one the binder's
  -- report of the row follows, which the binder's holding keeps.
  held-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → (hr : HeldRow eh p h)
             → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ HeldRow.g hr
             → ∀ {q x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q (out x)
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  held-begun Js aH hr w lt hz rq mq nx κ =
    held-track Js aH hr w lt hz rq mq nx λ (t , r , gt , mt , tq , rt , hd) →
    held-start Js aH hr gt mt (trans rt rq) (λ e → nx (exI-root rt e)) λ bt →
    κ (park-begun mt tq (cong nm rt) hd bt)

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
