{-# OPTIONS --guardedness #-}

-- TWO SUBSCRIPTIONS UNDER ONE POSITION, each down its own plain label:
-- twin to each other (`sib-twin`), and, their parent cutting the scope
-- alike, linked and seated, each seen from the other as another part's
-- (`sib-fair`): a lane of one is a lane of the parent, so of the other.
module simultaneous.SibFair where

open import Data.Bool using (true)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (<-cmp)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.EmissionSet using (_≺_)
open import denotation.Events using (<ᵖ-part; ix-<)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊑-≼; ⊕-injʳ)
open import denotation.Position using (Label; ix; sub; _⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.CutAlike using (al-twin)
open import simultaneous.TablePos using (Linked; linked-l; linked-r; NoSub; ns-ix; lane-up; Twin; twin-ext; ψ; _⊕ˡ_)
open import simultaneous.TableDen using (Maps; AlignedAt; alignedAt-⊕)
open import simultaneous.TableFair using (SeatedAt; seat-at; Fair; fair; fair-dn; lane-of; lane-at-dn)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TakeCut using (inst-⊕)

sib-lt : ∀ p {i j} → ¬ i ≡ j → ∀ p* → (p ⊕ [ ix i ]) ≺ (p ⊕ [ ix j ]) → (p* ⊕ [ ix i ]) ≺ (p* ⊕ [ ix j ])
sib-lt p {i} {j} ne p* h with <-cmp i j
... | tri< lt _ _ = Equivalence.from T-≡ (<ᵖ-part p* [] [] (ix-< lt))
... | tri≈ _ eq _ = ⊥-elim (ne eq)
... | tri> _ _ gt = ⊥-elim (≺-absurd {p ⊕ [ ix i ]} {p ⊕ [ ix j ]} h (Equivalence.from T-≡ (<ᵖ-part p [] [] (ix-< gt))))

sib-off : ∀ p {i j} → ¬ i ≡ j → ¬ (p ⊕ [ ix i ]) ⊑ (p ⊕ [ ix j ])
sib-off p ne le with ⊑-snoc p le
... | inj₁ u = ≺-irrefl {p} (≺-≼-≺ {p} {p ⊕ [ _ ]} {p} (≺-ext p []) (⊑-≼ u))
... | inj₂ e with ⊕-injʳ p p e
...   | refl = ne refl

sib-twin : ∀ p p* {i j} → ¬ i ≡ j → Twin (p ⊕ [ ix i ]) (p* ⊕ [ ix i ]) (p ⊕ [ ix j ]) (p* ⊕ [ ix j ])
sib-twin p p* {i} {j} ne =
  mk⇔ (sib-lt p ne p*) (sib-lt p* ne p)
  , mk⇔ (λ _ → trans (inst-⊕ p* [ ix i ]) (sym (inst-⊕ p* [ ix j ]))) (λ _ → trans (inst-⊕ p [ ix i ]) (sym (inst-⊕ p [ ix j ])))
  , sib-off p ne , sib-off p (λ e → ne (sym e)) , sib-off p* ne , sib-off p* (λ e → ne (sym e))

-- The one seen from the other, any plain labels further down.
sib-fair : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N c c*} → AlignedAt Ψ ρ N c c* → Linked c c* → SeatedAt Ψ ρ N c c*
         → ∀ {i j} → ¬ i ≡ j → ∀ (ys ys* : List Label) → NoSub (ix i ∷ ys) → NoSub (ix i ∷ ys*)
         → Fair Ψ ρ N (c ⊕ [ ix i ] ⊕ˡ ys) (c* ⊕ [ ix i ] ⊕ˡ ys*) true (c ⊕ [ ix j ]) (c* ⊕ [ ix j ])
sib-fair {Ψ = Ψ} {ρ} {N} {c} {c*} al lk st {i} {j} ne ys ys* ns ns* =
  fair (twin-ext [] [] ys ys* (sib-twin c c* (λ e → ne (sym e)))) (linked-r (linked-l lk (ix j)) (ix j)) (λ k {h} {e} → al-twin {Ψ = Ψ} {ρ} {N} alj k {h} {e})
    (λ _ k {h} {e} {x} {zs} → lane-of {Ψ = Ψ} {ρ} {N} alj k {h} {e} {x} {zs})
    (λ _ k {h} {e} {x} {zs} {x*} {zs*} r eq e* → fair-dn (ix i ∷ ys) (ix i ∷ ys*) ns
       (seated k {h} {e} {x} {x*} r (lane-up c (ix j ∷ []) {h} {x} {zs} ns-ix eq) (lane-up c* (ix j ∷ []) {_} {x*} {zs*} ns-ix e*)))
    (λ _ → lane-at-dn {Ψ = Ψ} {ρ} {N} {c} {c*} (ix i ∷ ys) (ix i ∷ ys*) ns (lane-of {Ψ = Ψ} {ρ} {N} al))
    (λ _ k {h} {e} {v} {zs} {v*} {zs*} r eq e* _ → fair-dn (ix j ∷ []) (ix j ∷ []) ns-ix
       (seated k {h} {e} {v} {v*} r (lane-up c (ix i ∷ ys) {h} {v} {zs} ns eq) (lane-up c* (ix i ∷ ys*) {_} {v*} {zs*} ns* e*)))
  where
    alj = alignedAt-⊕ {Ψ = Ψ} {ρ} {N} al (ix j) (ix j) (λ ())

    -- A lane of the parent's, its reader seen from the parent.
    seated : ∀ {X} (k : X ∈ _) {h e x x*} → Rows (lookup (ρ N) k) h e → (Σ (List Label) λ zs → c ≡ h ⊕ˡ (sub x ∷ zs))
           → (Σ (List Label) λ zs* → c* ≡ ψ (Ψ k N) h ⊕ˡ (sub x* ∷ zs*)) → Fair Ψ ρ N c c* true x x*
    seated k {h} {e} {x} {x*} r (zs , eq) (zs* , e*) = seat-at {Ψ = Ψ} {ρ} {N} st k {h} {e} {x} {zs} {x*} {zs*} r eq e*
