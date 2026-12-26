{-# OPTIONS --safe --guardedness #-}

-- A ROW'S CHILD AMONG ITS SIBLINGS: a child of a live row seen from
-- another subscription under the row, and what being twin to a later
-- child says of a pair.
module simultaneous.OwnSib where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; subst; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≺_)
open import denotation.Laws.Worlds using (⊑-≼)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; asRead; asRoot; Order; Twin; inst-ˡ; _⊕ˡ_; linked-l; linked-r*; lane-up; lane-inj; ns-ix; ψ)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableFair using (Fair; fair; Live; clears; roots; seat-lanes)
open import simultaneous.TableEnv using (RestAt; own-lane)
open import simultaneous.PosDown using (lane-dn)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A row whose later child is twin to a pair, before it on both sides, is
-- its creator.
past-behind : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → q ≺ y → q* ≺ y* → Order asRoot q q* y y*
past-behind {q} {q*} {y} {y*} (_ , i , _) lt lt* =
  mk⇔ (λ _ → lt*) (λ _ → lt)
  , mk⇔ (λ e → trans (sym (inst-⊕ q* [ ix 2 ])) (Equivalence.to i (trans (inst-⊕ q [ ix 2 ]) e)))
        (λ e → trans (sym (inst-⊕ q [ ix 2 ])) (Equivalence.from i (trans (inst-⊕ q* [ ix 2 ]) e)))
  , (λ yq → ⊑-≼ yq lt) , (λ yq → ⊑-≼ yq lt*)

-- A LIVE ROW'S CHILD, fair to another subscription under the row it is
-- twin to: it lies in the row's lanes alone, whose readers are fair to
-- whatever subscribes under the row.
own-sib : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {p p*}
            {R : Rel Sp P Q H H* p p*} → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {q e} → TR (P N) q e → Unpinned e → ¬ Rel.Late R N q
        → ∀ j m* ms* l ls l* ls* → Twin (q ⊕ [ ix j ]) (Rel.φ R N q ⊕ˡ (m* ∷ ms*)) (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*))
        → Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix j ]) (Rel.φ R N q ⊕ˡ (m* ∷ ms*))
own-sib {Γ} {Ψ = Ψ} {ρ} {R = R} Rs N {q} x un nl j m* ms* l ls l* ls* tw =
  fair tw (linked-r* (linked-l (RestAt.linked Rs N x un nl) (ix j)) (m* ∷ ms*)) (clears s) (seat-lanes s) rf
    (λ e e* → roots (RestAt.own-seat Rs N x un nl l ls l* ls*)
      (trans (inst-ˡ q (l ∷ ls)) (trans (sym (inst-⊕ q [ ix j ])) e)) (trans (inst-ˡ (Rel.φ R N q) (l* ∷ ls*)) (trans (sym (inst-ˡ (Rel.φ R N q) (m* ∷ ms*))) e*)))
  where
    s = RestAt.own-seat Rs N x un nl (ix j) [] m* ms*

    rf : ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live Ψ ρ N i h → q ⊕ [ ix j ] ≡ h ⊕ˡ (sub v ∷ ys) → Rel.φ R N q ⊕ˡ (m* ∷ ms*) ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)
       → Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRead v v*
    rf i {h} {v} {ys} {v*} {ys*} lv eq eq* with lane-up q (ix j ∷ []) {h} {v} {ys} ns-ix eq
    ... | ys′ , e′ with own-lane Rs N x un nl i {h} {v} {ys′} lv e′
    ...   | w* , ws , ew , G =
      subst (Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRead v)
        (lane-inj (ψ (Ψ i N) h) {w*} {v*} {ws L.++ (m* ∷ ms*)} {ys*}
          (trans (sym (lane-dn {Rel.φ R N q} {ψ (Ψ i N) h} {w*} {ws} (m* ∷ ms*) ew)) eq*))
        (G l ls l* ls*)
