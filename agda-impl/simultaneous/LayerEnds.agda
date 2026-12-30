{-# OPTIONS --safe --guardedness #-}

-- WHERE A JOINER ENDS: past its outer's end, read off the denotation;
-- so over an `each` of a hot, past the hot's.
module simultaneous.LayerEnds where

open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; switchᶠ; exhaustᶠ; of; connected)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (end)
import denotation.EmissionSet as ES
open import denotation.Laws.Cut using (capprox; each-cut)
open import denotation.Laws.Modulus using (≼-trans)
open import denotation.Laws.Reads using (row-is)
open import adequacy.LaneEnd using (join-end; done-over)

-- A JOINER ENDS PAST ITS OUTER'S END.
fm-ended : ∀ op {X Y : Set} (F : X → ES.Den Y) (O : ES.Den X) p {k} → ES.enter (ES.Op.flatMap op F O) p k end → ES.Ended (ES.enter O p) k
fm-ended (mergeᶠ nothing)  F O p x = done-over (mergeᶠ nothing) {F = F} {O = ES.enter O p} (join-end (mergeᶠ nothing) F (ES.enter O p) (proj₁ x))
fm-ended (mergeᶠ (just m)) F O p x = done-over (mergeᶠ (just m)) {F = F} {O = ES.enter O p} (join-end (mergeᶠ (just m)) F (ES.enter O p) (proj₁ x))
fm-ended switchᶠ                 F O p x = done-over switchᶠ {F = F} {O = ES.enter O p} (join-end switchᶠ F (ES.enter O p) (proj₁ x))
fm-ended exhaustᶠ                F O p x = done-over exhaustᶠ {F = F} {O = ES.enter O p} (join-end exhaustᶠ F (ES.enter O p) (proj₁ x))

-- A JOINER OVER AN `each` OF A HOT ENDS PAST THE HOT'S END, its
-- branches read off the tree: a branch function spelled at the use meets
-- the tree's own only by unfolding the denotation, so the branches are
-- never spelled.
each-ended-at : ∀ {Γ X Y Z} c₁ K n {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → ∀ {k} → ES.enter (capprox K n o ρ) c₁ k end → ES.Ended (ES.enter (ES.hot t) c₁) k
each-ended-at c₁ K n {op = op} {g = g} {i} gv refl ρ t eq {k} x = proj₁ E₁ , proj₁ (proj₂ E₁) , ≼-trans {proj₁ E₁} {proj₁ E₀} {k} (proj₂ (proj₂ E₁)) (proj₂ (proj₂ E₀))
  where
    O : ES.Den _
    O = ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t)
    E₀ : ES.Ended (ES.enter O c₁) k
    E₀ = fm-ended op (λ a → capprox K n (g a) ρ) O c₁
           (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ k end) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x))
    E₁ : ES.Ended (ES.enter (ES.hot t) c₁) (proj₁ E₀)
    E₁ = fm-ended (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t) c₁ (proj₁ (proj₂ E₀))
