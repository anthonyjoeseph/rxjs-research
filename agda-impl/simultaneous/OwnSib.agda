{-# OPTIONS --guardedness #-}

-- A ROW'S CHILD AMONG ITS SIBLINGS: a child of a live row seen from
-- another subscription under the row, and what being twin to a later
-- child says of a pair.
module simultaneous.OwnSib where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool.Properties using (T-≡)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _<_)
open import Data.Nat.Properties using (n≮n)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Function using (mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; ix-<)
open import denotation.EmissionSet using (Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.TablePos using (asRow; Twin; inst-ˡ; _⊕ˡ_; other; under-past; linked-l; linked-r*; lane-up; lane-inj; ns-ix; ψ)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableFair using (Fair; fair; Fresh; Live; clears; in-lane; roots; seat-lanes)
open import simultaneous.TableEnv using (RestAt; own-lane)
open import simultaneous.PosDown using (lane-dn)
open import simultaneous.SibFair using (sib-off)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- What lies under an earlier child lies before a later one.
under-first : ∀ {q y} i j → i < j → (q ⊕ [ ix i ]) ⊑ y → y ≺ (q ⊕ [ ix j ])
under-first {q} {y} i j lt = under-past {q ⊕ [ ix i ]} {q ⊕ [ ix j ]} {y} (sib-off q (λ { refl → n≮n i lt })) (Equivalence.from T-≡ (<ᵖ-part q [] [] (ix-< lt)))

-- Two rows past a pair, under both of it or neither: twin to it where
-- twin to its later children.
past-over : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → (q ⊑ y → y ≺ (q ⊕ [ ix 2 ])) → q* ≼ y* → q ⊑ y → q* ⊑ y*
past-over {q} {q*} {y} {y*} (o , _ , _ , _ , nq , _) lo p≼ qy =
  sub-between (⊑-snoc⁺ q*) p≼ (≺→≼ {y*} {q* ⊕ [ ix 2 ]} (other {q* ⊕ [ ix 2 ]} {y*} nq (λ h → ≺-absurd {y} {q ⊕ [ ix 2 ]} (lo qy) (Equivalence.from o h))))

past-twin : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → q ≺ y → ¬ q ⊑ y → q* ≺ y* → ¬ q* ⊑ y* → Twin q q* y y*
past-twin {q} {q*} {y} {y*} (_ , i , _) lt nq lt* nq* =
  mk⇔ (λ _ → lt*) (λ _ → lt)
  , mk⇔ (λ e → trans (sym (inst-⊕ q* [ ix 2 ])) (Equivalence.to i (trans (inst-⊕ q [ ix 2 ]) e)))
        (λ e → trans (sym (inst-⊕ q [ ix 2 ])) (Equivalence.from i (trans (inst-⊕ q* [ ix 2 ]) e)))
  , nq , (λ yq → ⊑-≼ yq lt) , nq* , (λ yq → ⊑-≼ yq lt*)

-- A LIVE ROW'S CHILD, fair to another subscription under the row it is
-- twin to: it lies in the row's lanes alone, whose readers are fair to
-- whatever subscribes under the row.
own-sib : ∀ {Γ A} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {f f* Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
            {R : Rel Sp P Q p p*} → RestAt Ψ ρ f f* R → ∀ N ⦃ _ : OkAt Sp N ⦄ {q e} → TR (P N) q e → Unpinned e → ¬ Rel.Late R N q
        → ∀ j m* ms* l ls l* ls* → Twin (q ⊕ [ ix j ]) (Rel.φ R N q ⊕ˡ (m* ∷ ms*)) (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*))
        → Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix j ]) (Rel.φ R N q ⊕ˡ (m* ∷ ms*))
own-sib {Γ} {Ψ = Ψ} {ρ} {R = R} Rs N {q} x un nl j m* ms* l ls l* ls* tw =
  fair tw (linked-r* (linked-l (RestAt.linked Rs N x un nl) (ix j)) (m* ∷ ms*)) (clears s) (seat-lanes s) rf fr
    (λ e e* → roots (RestAt.own-seat Rs N x un nl l ls l* ls*)
      (trans (inst-ˡ q (l ∷ ls)) (trans (sym (inst-⊕ q [ ix j ])) e)) (trans (inst-ˡ (Rel.φ R N q) (l* ∷ ls*)) (trans (sym (inst-ˡ (Rel.φ R N q) (m* ∷ ms*))) e*)))
  where
    s = RestAt.own-seat Rs N x un nl (ix j) [] m* ms*

    rf : ∀ {X} (i : X ∈ Γ) {h v ys v* ys*} → Live Ψ ρ N i h → q ⊕ [ ix j ] ≡ h ⊕ˡ (sub v ∷ ys) → Rel.φ R N q ⊕ˡ (m* ∷ ms*) ≡ ψ (Ψ i N) h ⊕ˡ (sub v* ∷ ys*)
       → Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRow v v*
    rf i {h} {v} {ys} {v*} {ys*} lv eq eq* with lane-up q (ix j ∷ []) {h} {v} {ys} ns-ix eq
    ... | ys′ , e′ with own-lane Rs N x un nl i {h} {v} {ys′} lv e′
    ...   | w* , ws , ew , G , _ =
      subst (Fair Ψ ρ N (q ⊕ˡ (l ∷ ls)) (Rel.φ R N q ⊕ˡ (l* ∷ ls*)) asRow v)
        (lane-inj (ψ (Ψ i N) h) {w*} {v*} {ws L.++ (m* ∷ ms*)} {ys*}
          (trans (sym (lane-dn {Rel.φ R N q} {ψ (Ψ i N) h} {w*} {ws} (m* ∷ ms*) ew)) eq*))
        (G l ls l* ls*)

    fr : ∀ {X} (i : X ∈ Γ) {h v ys} → Live Ψ ρ N i h → q ⊕ [ ix j ] ≡ h ⊕ˡ (sub v ∷ ys) → Fresh Ψ ρ N v
    fr i {h} {v} {ys} lv eq = proj₂ (proj₂ (proj₂ (proj₂ (in-lane s i {h} {v} {ys} lv eq))))
