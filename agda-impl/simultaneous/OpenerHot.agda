{-# OPTIONS --guardedness #-}

-- WHERE A ROW OF THE FLATMAP'S SCAN TAKES A BINDER TIMER'S INSTANT FROM:
-- the derivation placing it in its world (`From`) climbs down the scan's
-- subscriptions, the lanes, the closer, the outer, its empty source, to a
-- row of a hot the flatMap reads.  None of those subscriptions takes the
-- instant off its own: their instants are exempt.  None takes it off a
-- timer of its own world: the binder's end row of the instant is a row of
-- a hot that world reads, and no world reaches over one (`Disj`).
module simultaneous.OpenerHot where

import Data.List as L
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; empty)
open import denotation.Position using (Pos; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (DenEnv; enter; hot; end)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Disj; ok-step; Lawful; W; _⊑_; ⊑-inside; InvAt; ⊑-trans; ⊑-snoc⁺)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; exI-root)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh; Bound; Ann; Outside; module Binds; binder; under-root)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.LaneLocal using (inv-ev)
open import denotation.Events using (fresh)
open import denotation.Position using (_≟ᵖ_; root)
open import simultaneous.SObs using (lone)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE)


module OpenerHot (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; I₁; I₂; I₃; cs′; pP; ok₀′)

  -- Under a binder's row, one step down.
  Under : Pos → Set
  Under y = ¬ ¬ Σ Pos λ h → Σ Pos λ e₂ → BH h × (h ⊕ [ sub e₂ ]) ⊑ y

  -- A binder's row, or under one.
  Climbs : Pos → Set
  Climbs y = ¬ ¬ (BH y ⊎ Σ Pos λ h → Σ Pos λ e₂ → BH h × (h ⊕ [ sub e₂ ]) ⊑ y)

  module Climb {X} (J : X ∈ Γ) {t e l} (w : W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l))
               {yE} (aE : Ann (EnvHeld.bound eh J) yE end) (iE : instant yE ≡ cascade t e l) where
    -- A ROW OF A HOT THE FLATMAP READS, IN A BINDER TIMER'S INSTANT,
    -- outside the exempt instants, IS A BINDER'S ROW OR LIES UNDER ONE: a
    -- binder's own row is one; any other hot is an enclosing flatMap's,
    -- whose rows climb the way this module's do.
    postulate
      env-climb : ∀ {h} → Hots env h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h

    bE : Hots env yE
    bE = bh-env (binder Γ BR J (end , ann-proper (EnvHeld.bound eh J) aE tt))

    lift : ∀ {y} → Under y → Climbs y
    lift u κ = u (λ x → κ (inj₂ x))

    -- One subscription past the flatMap's, in its instant, whose hots
    -- hold the binder's end and climb.
    via : ∀ {H q} → Disj H q → H yE → p ⊑ q → instant q ≡ instant p
        → (∀ {h} → H h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h)
        → ∀ {y} → From H q y → instant y ≡ cascade t e l → ¬ ExI cs′ y → Under y
    via dj hE pq iq hq (f-root _ r) iy nx κ = nx (pastI (pastI (pastI (pastI (atI (cong (_∙ []) (trans r iq)))))))
    via dj hE pq iq hq (f-timer w′ r) iy nx κ = dj hE w′ (⊑-inside (under-root yE (trans iE (sym (trans (sym r) iy)))))
    via dj hE pq iq hq (f-hot {h} {e₂} hh _ _ hy r) iy nx κ =
      hq hh (trans (sym r) iy) (λ x → nx (exI-root (cong (_∙ []) (sym r)) x))
        [ (λ bh → κ (h , e₂ , bh , hy)) , (λ (h′ , e′ , bh′ , u) → κ (h′ , e′ , bh′ , ⊑-trans u (⊑-trans (⊑-snoc⁺ h) hy))) ]′

    climb₀ : ∀ {h} → Hots env₀ h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₀ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (ok-step p ok)) bE (⊑-snoc⁺ p) (instant-⊕ p [ ix 1 ]) env-climb
              (from (InvAt.world (inv-ev m empty env gd (p ⊕ [ ix 1 ]) (ok-step p ok)) r)) ih nx)
    climb₀ (inj₂ x) = env-climb x

    climb₁ : ∀ {h} → Hots (hot σ₁ ∷ env₀) h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₁ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (ok-step c ok₀′)) (inj₂ bE) (⊑-trans (⊑-snoc⁺ p) (⊑-snoc⁺ c))
              (trans (instant-⊕ c [ ix 1 ]) (instant-⊕ p [ ix 0 ])) climb₀ (from (InvAt.world I₁ r)) ih nx)
    climb₁ (inj₂ x) = climb₀ x

    climb₂ : ∀ {h} → Hots (hot σ₂ ∷ hot σ₁ ∷ env₀) h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₂ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (ok-step p₀ ok₁)) (inj₂ (inj₂ bE)) (⊑-trans (⊑-snoc⁺ p) (⊑-trans (⊑-snoc⁺ c) (⊑-snoc⁺ p₀)))
              (trans (instant-⊕ p₀ [ ix 1 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ])))
              climb₁ (from (InvAt.world I₂ r)) ih nx)
    climb₂ (inj₂ x) = climb₁ x

    climb₃ : ∀ {h} → Hots env′ h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₃ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (ok-step p₀₀ ok₂)) (inj₂ (inj₂ (inj₂ bE)))
              (⊑-trans (⊑-snoc⁺ p) (⊑-trans (⊑-snoc⁺ c) (⊑-trans (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))))
              (trans (instant-⊕ p₀₀ [ ix 1 ]) (trans (instant-⊕ p₀ [ ix 0 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ]))))
              climb₂ (from (InvAt.world I₃ r)) ih nx)
    climb₃ (inj₂ x) = climb₂ x

    -- A ROW OF THE SCAN IN THE BINDER TIMER'S INSTANT, outside the exempt
    -- instants, LIES UNDER A BINDER'S ROW.
    m-hot : ∀ {y e′} → M y e′ → instant y ≡ cascade t e l → ¬ ExI cs′ y → Under y
    m-hot z = via (proj₂ ok₃) (inj₂ (inj₂ (inj₂ (inj₂ bE)))) pP
                (trans (instant-⊕ p₀₀ [ ix 0 ]) (trans (instant-⊕ p₀ [ ix 0 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ]))))
                climb₃ (from (InvAt.world I-M z))
