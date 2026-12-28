{-# OPTIONS --safe --guardedness #-}

-- A ROW OF THE LANE PART'S FRAME IS THE LANE'S, read up through the
-- frame's scan, its map, both connects and the parts' merge (`Core`): a
-- skip as it is, a value as the scan tells it once it has folded the
-- frame's values before it, which `denotation.Laws.Fold` gives
-- classically.  So is a row of the frame's connected piece, but its end,
-- whether or not the share ever ends.
module simultaneous.LaneUp where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (Pos; ix; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; hot; enter; out; skip; Proper; Work; at-out; _≺_; module Op)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import simultaneous.CutEnv using (upto; Cutoff; ev; few; fin-tr; ListedEnv)
open import simultaneous.SObs using (lone; lanePart; burstPart; module Elaborate)
open import simultaneous.InstEmit using (laneStart)
open import simultaneous.ConcatThree using (module Mid)
open import simultaneous.LaneStart using (module C; fins; Sh; laneAt; z₀; mm-eq; h₁-eq)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; laneStep; marked; piece; shareˢ; counted; framed; laneSrc)

module Lift {Θ B Γ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ′ → X ∈ ⊤ ∷ Θ) (o : Obs Timeline Γ′ B) (ρ : DenEnv Θ) where

  -- The lane part's first two pieces, read through the elaboration.
  p0→ : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (ev m (piece {B = B} lanePart 0) (h′ ∷ h ∷ ρ)) s y e → enter (Op.of (marked laneStart ∷ [])) s y e
  p0→ (upto _ _) h h′ s r = r

  p0← : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (Op.of (marked laneStart ∷ [])) s y e → enter (ev m (piece {B = B} lanePart 0) (h′ ∷ h ∷ ρ)) s y e
  p0← (upto _ _) h h′ s r = r

  p1→ : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter (ev m (piece {B = B} lanePart 1) (h′ ∷ h ∷ ρ)) s y e → enter h′ s y e
  p1→ (upto _ _) h h′ s r = r

  p1← : ∀ m (h : Den ⊤) (h′ : Den (IE B)) s {y e} → enter h′ s y e → enter (ev m (piece {B = B} lanePart 1) (h′ ∷ h ∷ ρ)) s y e
  p1← (upto _ _) h h′ s r = r

  -- The frame's connected piece's subscription.
  zOf : Pos → Pos
  zOf P = (((P ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

  module Core (gL : ListedEnv ρ) (m : Cutoff) (s : Pos) where
    open C ρ′ o ρ m using (MM; Sv; Fr; H₁; H₂; Bp; module Frame; module Rise; part-up; module FiniteLane)
    open FiniteLane (fins ρ′ o ρ gL m) using (frame-fin)

    P : Pos
    P = laneAt s

    FrE : EmissionSet (IE B)
    FrE = enter (Fr lanePart (H₁ P) (H₂ P lanePart)) (Bp P)

    -- A row of the lane part's connect is the merge's.
    up : ∀ {y e} → enter (Sv lanePart) P y e → P ≺ y → Work e → enter MM s y e
    up = part-up (fins ρ′ o ρ gL m) s (at-out , of-reach s 0 (lanePart ∷ burstPart ∷ []) {s ⊕ [ ix 0 ]} {out lanePart})

    -- A value of the frame, as the scan tells it.
    val-up : ∀ {y a} → FrE y (out a) → P ≺ y → ¬ ¬ Σ (Routes × IE B) λ b → enter MM s y (out (proj₂ (laneStep b a)))
    val-up fr Py κ = fold laneStep z₀ FrE (few (fin-tr (frame-fin lanePart P))) fr λ (b , ac) → κ (b , up (Rise.val-up (fins ρ′ o ρ gL m) lanePart P ac) Py tt)

    module M = Mid (λ j → ev m (piece {B = B} lanePart j) (H₂ P lanePart ∷ H₁ P ∷ ρ)) (Bp P) (marked laneStart) (Proper (enter (ev m (Sh ρ′ o ρ lanePart) (H₁ P ∷ ρ)) ((P ⊕ [ ix 0 ]) ⊕ [ ix 1 ])))
                   (p0→ m (H₁ P) (H₂ P lanePart)) (p0← m (H₁ P) (H₂ P lanePart)) (p1→ m (H₁ P) (H₂ P lanePart)) (p1← m (H₁ P) (H₂ P lanePart)) (frame-fin lanePart P)

    -- A ROW OF THE CONNECTED PIECE, BUT ITS END, IS THE LANE'S: a skip as it
    -- is, a value as the scan tells it.
    past : ∀ {y} → zOf P ≺ y → P ≺ y
    past {y} = ≺-trans {P} {zOf P} {y} (≺-trans {P} {P ⊕ [ ix 0 ]} {zOf P} (≺-ext P []) (≺-trans {P ⊕ [ ix 0 ]} {Bp P} {zOf P} (≺-ext (P ⊕ [ ix 0 ]) [])
                 (≺-trans {Bp P} {Bp P ⊕ [ ix 1 ]} {zOf P} (≺-ext (Bp P) []) (≺-ext (Bp P ⊕ [ ix 1 ]) []))))

    rd-skip : ∀ {y} → enter (H₂ P lanePart) (zOf P) y skip → zOf P ≺ y → enter MM s y skip
    rd-skip r zy = up (Rise.skip-up (fins ρ′ o ρ gL m) lanePart P (M.row r zy tt)) (past zy) tt

    rd-val : ∀ {y v} → enter (H₂ P lanePart) (zOf P) y (out v) → zOf P ≺ y → ¬ ¬ Σ (Routes × IE B) λ b → enter MM s y (out (proj₂ (laneStep b v)))
    rd-val r zy = val-up (M.row r zy tt) (past zy)

  -- THE LANE AS THE ELABORATION BUILDS IT: its share at the lane `s`, the
  -- frame's read of it, and the parts' merge.
  -- The share under the hot `h` of the lane's blocker.
  ShH : Cutoff → Pos → Den ⊤ → EmissionSet (IE B)
  ShH m s h = enter (ev m (Sh ρ′ o ρ lanePart) (h ∷ ρ)) ((laneAt s ⊕ [ ix 0 ]) ⊕ [ ix 1 ])

  -- The blocker's hot, as the elaboration builds it.
  E₀ : Cutoff → Pos → Den ⊤
  E₀ m s = hot (Proper (enter (ev m empty ρ) (laneAt s ⊕ [ ix 1 ])))

  ShL : Cutoff → Pos → EmissionSet (IE B)
  ShL m s = ShH m s (E₀ m s)

  zL : Pos → Pos
  zL s = zOf (laneAt s)

  RdH : Cutoff → Pos → Den ⊤ → EmissionSet (IE B)
  RdH m s h = enter (hot (Proper (ShH m s h))) (zL s)

  RdL : Cutoff → Pos → EmissionSet (IE B)
  RdL m s = RdH m s (E₀ m s)

  MML : Cutoff → Pos → EmissionSet (IE B)
  MML m s = enter (ev m (flatMap (mergeᶠ nothing) (λ k → shareˢ (laneSrc ρ′ o k) (counted (framed k))) (of (lanePart ∷ burstPart ∷ []))) ρ) s

  -- At the core's hot, the core's rows, through the one equation of the merge.
  skip-at : ListedEnv ρ → ∀ m s {h} → h ≡ C.H₁ ρ′ o ρ m (laneAt s) → ∀ {y} → RdH m s h y skip → zL s ≺ y → MML m s y skip
  skip-at gL m s refl {y} r zy = subst (λ d → enter d s y skip) (sym (mm-eq ρ′ o ρ m)) (Core.rd-skip gL m s r zy)

  val-at : ListedEnv ρ → ∀ m s {h} → h ≡ C.H₁ ρ′ o ρ m (laneAt s) → ∀ {y v} → RdH m s h y (out v) → zL s ≺ y
         → ¬ ¬ Σ (Routes × IE B) λ b → MML m s y (out (proj₂ (laneStep b v)))
  val-at gL m s refl {y} {v} r zy κ = Core.rd-val gL m s r zy
    λ (b , x) → κ (b , subst (λ d → enter d s y (out (proj₂ (laneStep b v)))) (sym (mm-eq ρ′ o ρ m)) x)

  up-skip : ListedEnv ρ → ∀ m s {y} → RdL m s y skip → zL s ≺ y → MML m s y skip
  up-skip gL m s = skip-at gL m s (h₁-eq ρ′ o ρ m (laneAt s))

  up-val : ListedEnv ρ → ∀ m s {y v} → RdL m s y (out v) → zL s ≺ y → ¬ ¬ Σ (Routes × IE B) λ b → MML m s y (out (proj₂ (laneStep b v)))
  up-val gL m s = val-at gL m s (h₁-eq ρ′ o ρ m (laneAt s))
