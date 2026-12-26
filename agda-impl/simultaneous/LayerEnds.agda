{-# OPTIONS --safe --guardedness #-}

-- WHERE A JOINER AND THE CLOSER END: past their outer's end, read off
-- the denotation; and a row of a joiner over an `each` of a hot, under
-- the hot's end, is its reading of it.
module simultaneous.LayerEnds where

open import Data.List using (List; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Empty using (⊥)
import Data.List as L
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)
open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; switchᶠ; exhaustᶠ; of; connected)
open import denotation.Position using (Pos; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (end; _≺_)
open import denotation.Laws.Worlds using (Ok; _⊑_; Lawful; W; W⁼; InvD)
open import simultaneous.RowUnder using (module Under)
import denotation.Laws.Worlds as Wd
open import simultaneous.InvReads using (inv-capproxʳ; Vars; Reads)
open import denotation.Laws.Cut using (capprox; each-cut)
open import denotation.Laws.Reads using (row-is; capprox-reads) renaming (module Reads to EvReads)
import denotation.EmissionSet as ES
open import adequacy.LaneEnd using (join-end; done-over)
open import denotation.Laws.Modulus using (≼-trans)
import quickcheck.Tabled as Tb
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)

-- A JOINER ENDS PAST ITS OUTER'S END.
fm-ended : ∀ op {X Y : Set} (F : X → ES.Den Y) (O : ES.Den X) p {k} → ES.enter (ES.Op.flatMap op F O) p k end → ES.Ended (ES.enter O p) k
fm-ended (mergeᶠ nothing)  F O p x = done-over (mergeᶠ nothing) {F = F} {O = ES.enter O p} (join-end (mergeᶠ nothing) F (ES.enter O p) (proj₁ x))
fm-ended (mergeᶠ (just m)) F O p x = done-over (mergeᶠ (just m)) {F = F} {O = ES.enter O p} (join-end (mergeᶠ (just m)) F (ES.enter O p) (proj₁ x))
fm-ended switchᶠ                 F O p x = done-over switchᶠ {F = F} {O = ES.enter O p} (join-end switchᶠ F (ES.enter O p) (proj₁ x))
fm-ended exhaustᶠ                F O p x = done-over exhaustᶠ {F = F} {O = ES.enter O p} (join-end exhaustᶠ F (ES.enter O p) (proj₁ x))

-- THE JOINER OVER AN `each` OF A HOT, its branches read off the tree: a
-- branch function spelled at the use meets the tree's own only by
-- unfolding the denotation, so the branches are never spelled.
core-under-at : ∀ {Γ X Y Z} (H : Pos → Set) (c₁ es : Pos) (ok : Ok H c₁) (no-c₁ : W⁼ H c₁ es → ⊥) K n
                {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → {H′ : Pos → Set} → Lawful t → t es end → (c₁ ⊕ [ last ]) ≺ es → InvD H (ES.hot t)
              → (∀ {h} → H′ h → H h) → (∀ {h} → H′ h → ¬ es ⊑ h)
              → (U : Vars Γ) → (∀ a → Reads n U (g a)) → (∀ {W} (j : W ∈ Γ) → U j → InvD H′ (lookup ρ j))
              → ∀ {l e} → ES.enter (capprox K n o ρ) c₁ l e → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
core-under-at H c₁ es ok no-c₁ K n {op = op} {g = g} {i} gv refl ρ t eq L te lp It i₁ i₂ U rg ux {l} {e} x le =
  Under.CoreUnder.core-under H c₁ es ok no-c₁ t gv (λ a → capprox K n (g a) ρ) L te lp It i₁ i₂
    (λ a → inv-capproxʳ K n (g a) ρ U (rg a) ux) op
    (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ l e) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x)) le

-- A JOINER OVER AN `each` OF A HOT ENDS PAST THE HOT'S END, its
-- branches read off the tree as `core-under-at`'s are.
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
