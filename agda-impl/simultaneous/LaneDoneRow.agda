{-# OPTIONS --safe --guardedness #-}

-- A LANE PART'S SHARE ENDING, THE LANE SHOWS ITS `laneDone` IN THAT
-- INSTANT (`done-row`), the upward mirror of `simultaneous.LaneInnerEnd`.
-- The frame reads the share, so its second piece ends where the share
-- does and its third shows the `laneDone`; the scan folds the frame up to
-- it, the map shows it, and each layer above shows it.
module simultaneous.LaneDoneRow where

open import Data.Bool using (not; T)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (Pos; ix; root; instant; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; hot; enter; out; end; Proper; _≺_; module Op)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.CutEnv using (upto; Cutoff; ev; fin-sub; ListedEnv)
open import simultaneous.SObs using (lone; lanePart; burstPart; module Elaborate)
open import simultaneous.InstEmit using (laneStart; laneDone)
open import simultaneous.LaneLayers using (under-refl; under-⊕; under-≺)
open import simultaneous.ConcatThree using (module Three)
open import simultaneous.LaneStart using (module C; fins; Sh; sh-past; laneAt; mm-eq; h₁-eq)
open import simultaneous.LaneUp using (module Lift)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; laneStep; undone; marked; piece; shareˢ; counted; framed; laneSrc)

module _ {Θ B Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B) (ρ : DenEnv Θ) where
  open Lift ρ′ o ρ using (p0→; p0←; p1→; p1←)

  ld : IE B
  ld = marked (laneDone 0)

  -- The lane part's third piece, read through the elaboration.
  p2→ : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (ev m (piece {B = B} lanePart 2) (h′ ∷ h ∷ ρ)) s y e → enter (Op.of (ld ∷ [])) s y e
  p2→ (upto _ _) h h′ s r = r

  p2← : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (Op.of (ld ∷ [])) s y e → enter (ev m (piece {B = B} lanePart 2) (h′ ∷ h ∷ ρ)) s y e
  p2← (upto _ _) h h′ s r = r

  module Core (gL : ListedEnv ρ) (m : Cutoff) (s : Pos) where
    open C ρ′ o ρ m using (MM; H₁; H₂; Bp; module FiniteLane)
    open FiniteLane (fins ρ′ o ρ gL m) using (frame-fin; share-fin)
    open Lift.Core ρ′ o ρ gL m s using (P; val-up)

    ShE : EmissionSet (IE B)
    ShE = enter (ev m (Sh ρ′ o ρ lanePart) (H₁ P ∷ ρ)) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ])

    -- THE LANE SHOWS ITS `laneDone` IN ITS SHARE'S ENDING INSTANT: the
    -- frame's second piece reads the share and ends one label under its end,
    -- and its third, queued there, shows the `laneDone`.
    core-row : ∀ {H p} → InvAt H p ShE → ∀ {e} → ShE e end
             → ¬ ¬ Σ Pos λ f′ → Σ (IE B) λ v → enter MM s f′ (out v) × T (not (undone v)) × instant f′ ≡ instant e
    core-row I {e} se κ = val-up Th.row Pw λ (b , r) → κ (Th.w , _ , r , tt , Th.w-inst)
      where
        Q′ : Pos
        Q′ = P ⊕ [ ix 0 ]

        Qe : (Q′ ⊕ [ ix 1 ]) ≺ e
        Qe = sh-past ρ′ o ρ m lanePart (H₁ P) (Q′ ⊕ [ ix 1 ]) se

        Tp : EmissionSet (IE B)
        Tp = Proper ShE

        te : Tp e end
        te = se , λ {c} ce lt → ≺-irrefl {c} (subst (c ≺_) (sym (end-uniq I ce se)) lt)

        tu : ∀ {c} → Tp c end → c ≡ e
        tu (x , _) = end-uniq I x se

        q₂e : (Bp P ⊕ [ ix 2 ]) ≺ e
        q₂e = ≺-trans {Bp P ⊕ [ ix 2 ]} {Q′ ⊕ [ ix 1 ]} {e} (under-≺ Q′ (s≤s z≤n) (under-⊕ (under-refl (Bp P)) (ix 2))) Qe

        module Th = Three (λ j → ev m (piece {B = B} lanePart j) (H₂ P lanePart ∷ H₁ P ∷ ρ)) (Bp P) (marked laneStart) ld Tp {e}
          (p0→ m (H₁ P) (H₂ P lanePart)) (p0← m (H₁ P) (H₂ P lanePart)) (p1→ m (H₁ P) (H₂ P lanePart)) (p1← m (H₁ P) (H₂ P lanePart))
          (p2→ m (H₁ P) (H₂ P lanePart)) (p2← m (H₁ P) (H₂ P lanePart)) te tu (fin-sub (λ x → _ , proj₁ x) (share-fin lanePart P)) (frame-fin lanePart P) q₂e

        Pw : P ≺ Th.w
        Pw = ≺-trans {P} {Q′} {Th.w} (≺-ext P []) (≺-trans {Q′} {Q′ ⊕ [ ix 1 ]} {Th.w} (≺-ext Q′ []) (≺-trans {Q′ ⊕ [ ix 1 ]} {e} {Th.w} Qe Th.e≺w))

  -- At the core's hot, the core's `laneDone`, through the one equation of the merge.
  done-at : ListedEnv ρ → ∀ m s {h} → h ≡ C.H₁ ρ′ o ρ m (laneAt s)
          → ∀ {H p} → InvAt H p (enter (ev m (Sh ρ′ o ρ lanePart) (h ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
          → ∀ {e} → enter (ev m (Sh ρ′ o ρ lanePart) (h ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) e end
          → ¬ ¬ Σ Pos λ f′ → Σ (IE B) λ v
              → enter (ev m (flatMap (mergeᶠ nothing) (λ k → shareˢ (laneSrc ρ′ o k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))) ρ) s f′ (out v)
              × T (not (undone v)) × instant f′ ≡ instant e
  done-at gL m s refl I se κ = Core.core-row gL m s I se
    λ (f′ , v , r , u , i) → κ (f′ , v , subst (λ d → enter d s f′ (out v)) (sym (mm-eq ρ′ o ρ m)) r , u , i)

  -- The lane part's share, as the elaboration builds it, is the core's.
  done-row : ListedEnv ρ → ∀ m s {H p} → InvAt H p (enter (ev m (Sh ρ′ o ρ lanePart) (hot (Proper (enter (ev m empty ρ) (laneAt s ⊕ [ ix 1 ]))) ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
           → ∀ {e} → enter (ev m (Sh ρ′ o ρ lanePart) (hot (Proper (enter (ev m empty ρ) (laneAt s ⊕ [ ix 1 ]))) ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) e end
           → ¬ ¬ Σ Pos λ f′ → Σ (IE B) λ v
               → enter (ev m (flatMap (mergeᶠ nothing) (λ k → shareˢ (laneSrc ρ′ o k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))) ρ) s f′ (out v)
               × T (not (undone v)) × instant f′ ≡ instant e
  done-row gL m s = done-at gL m s (h₁-eq ρ′ o ρ m (laneAt s))
