{-# OPTIONS --guardedness #-}

-- TWO SUBSCRIPTIONS UNDER ONE POSITION, each down its own plain label:
-- twin to each other (`sib-twin`), and, their parent linked and seated,
-- each seen from the other as another part's (`sib-fair`): a lane of one
-- is a lane of the parent, so of the other.
module simultaneous.SibFair where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (<-cmp)
open import Data.Product using (_,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.EmissionSet using (_≺_)
open import denotation.Events using (<ᵖ-part; ix-<)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-snoc; ⊑-≼; ⊕-injʳ; Ok; W⁼; here; step; plain-ix; leads; w-up; not-up)
open import denotation.Position using (Label; ix; _⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.TablePos using (asRow; Linked; linked-l; linked-r; Twin; twin-ext; _⊕ˡ_)
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableFair using (Seated; clears; in-lane; free; roots; seat-at; seat-dn; seat-lanes; Fair; fair; fair-dn; lane-back; lane-same)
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

-- One leads nothing in the other's world: the parent's holds no hot row.
sib-apart : ∀ {H p x} → Ok H p → ∀ {i j} → ¬ i ≡ j → W⁼ H (p ⊕ [ ix j ]) x → ¬ (p ⊕ [ ix i ]) ⊑ x
sib-apart {p = p} (rp , dj) {i} {j} ne w = leads dj (step here plain-ix) up (sib-off p ne) w
  where
    up : ¬ W⁼ _ (p ⊕ [ ix j ]) (p ⊕ [ ix i ])
    up v with w-up plain-ix v
    ... | inj₂ v′ = not-up rp v′ (⊑-refl p)
    ... | inj₁ eq with ⊕-injʳ p p eq
    ...   | refl = ne refl

-- The one seen from the other, any labels further down.
sib-fair : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N c c*} → Linked c c* → Seated Ψ ρ N c c*
         → ∀ {i j} → ¬ i ≡ j → ∀ (ys ys* : List Label)
         → Fair Ψ ρ N (c ⊕ [ ix i ] ⊕ˡ ys) (c* ⊕ [ ix i ] ⊕ˡ ys*) asRow (c ⊕ [ ix j ]) (c* ⊕ [ ix j ])
sib-fair {c = c} {c*} lk st {i} {j} ne ys ys* =
  fair (twin-ext [] [] ys ys* (sib-twin c c* (λ e → ne (sym e)))) (linked-r (linked-l lk (ix j)) (ix j)) (clears sj) (seat-lanes sj)
    (λ k {h} {x} {zs} {x*} {zs*} l e e* →
      let (ys′ , e′) = lane-back {u = c} [ ix j ] (free st) k {h} {x} {zs} l e
          (ws , ew)  = lane-same {u = c} {c*} [ ix j ] (seat-lanes st) k {h} {x} {ys′} {x*} {zs*} l e′ e*
      in fair-dn (ix i ∷ ys) (ix i ∷ ys*) (seat-at st k {h} {x} {ys′} {x*} {ws} l e′ ew))
    (λ k {h} {x} {zs} l e → proj₂ (proj₂ (proj₂ (proj₂ (in-lane sj k {h} {x} {zs} l e)))))
    (λ e e* → fair-dn (ix i ∷ ys) (ix i ∷ ys*) (roots st (trans (sym (inst-⊕ c [ ix j ])) e) (trans (sym (inst-⊕ c* [ ix j ])) e*)))
  where
    sj = seat-dn [ ix j ] [ ix j ] st
