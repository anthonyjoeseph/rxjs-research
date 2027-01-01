{-# OPTIONS --safe --guardedness #-}

-- SMALL FACTS ABOUT PAIRS OF POSITIONS and the tests made of them: what is
-- under a subscription's siblings (`home-by`), what is not under a position
-- (`Off`), and conditionals alike branch for branch.
module library.OffPairs where

import Data.List as L
import Data.List.Relation.Unary.All as All
import denotation.EmissionSet as ES
import quickcheck.Tabled as Tb
import denotation.Laws.Worlds as W
open import Data.Bool using (T; Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂; [_,_])
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; ix; sub; _⊕_; inside)
open import denotation.EmissionSet using (EmissionSet; _≺_; end)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼)
open import quickcheck.Tabled.Exact using (_∷_)
open import library.TableKit using (Rows)
open import library.TablePos using (asRow; asRoot; Order; Twin)
open import library.Readings using (inst-⊕)
open import library.TableFair using (Meet)
open import Data.List.Relation.Unary.Any using (here)
open import denotation.Up using (up; up-⊕)
open import library.TabRows using (module TabRows)
open import library.TableRows using (RjRow; unpin)
open import library.SibPos using (sib-in; sib-out)

-- A table's rows but those under a position.
Off : ∀ {X : Set} → Pos → EmissionSet X → EmissionSet X
Off k t y e = t y e × ¬ (k ⊑ y)

open TabRows using (endAt; endsOf; endAt-I; ends-tr)

-- The first of some positions, or a default.
headOr : Pos → List Pos → Pos
headOr d []      = d
headOr d (c ∷ _) = c

false≢true : ¬ (false ≡ true)
false≢true ()

-- A rejoined row read through a reader's image: its end on the
-- elaborated reader's end or a default, any other row on its hot row's.
reader-cases : ∀ {X : Set} q (L : Tb.Listed X) (G : Pos → Set) (b : Bool) d (cs : List Pos) (img : Pos → Pos) {k e}
             → RjRow q L k e → (e ≡ end → b ≡ true) → G d → (∀ {c} → c ∈ cs → G c)
             → (∀ {h e₀} → Rows L h e₀ → q ≺ h → k ≡ h ⊕ [ sub q ] → b ≡ false → ¬ e₀ ≡ end → G (img h))
             → G (if b then headOr d cs else img (up k))
reader-cases q L G true  d []       img _ _ gd gc _ = gd
reader-cases q L G true  d (c ∷ cs) img _ _ gd gc _ = gc (here refl)
reader-cases q L G false d cs img (inj₁ (h , e₀ , m , qh , kk , ee)) eb _ _ gi =
  subst (λ z → G (img z)) (sym (trans (cong up kk) (up-⊕ h (sub q)))) (gi m qh kk refl (λ e0 → false≢true (eb (trans ee (cong unpin e0)))))
reader-cases q L G false d cs img (inj₂ (_ , _ , _ , _ , ee)) eb _ _ _ = ⊥-elim (false≢true (eb ee))

-- PARTNERS ORDERED AGAINST BOTH SIBLINGS OF A SUBSCRIPTION LIE UNDER IT
-- TOGETHER.
home-by : ∀ c c* {b b*} → Meet asRow (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) b b* → Meet asRow (c ⊕ [ ix 2 ]) (c* ⊕ [ ix 2 ]) b b*
        → T (inside (c ⊕ [ ix 1 ]) b) → T (inside (c* ⊕ [ ix 1 ]) b*)
home-by c c* {b} {b*} (o₀ , _ , u₀) (o₂ , _ , u₂) ins with sib-out c b ins
... | a₀ , b₂ = sib-in c* b* (Equivalence.to o₀ a₀) u₀ (λ lt → ≺-absurd {b} {c ⊕ [ ix 2 ]} b₂ (Equivalence.from o₂ lt)) u₂

meet-swap : ∀ {u u* y y*} → Meet asRow u u* y y* → Meet asRow u* u y* y
meet-swap (o , a , c) = mk⇔ (Equivalence.from o) (Equivalence.to o) , c , a

-- Rows late alike on each branch of a test are late alike under it.
put-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → A → A′) → (c ≡ false → B → B′) → (if c then A else B) → (if c′ then A′ else B′)
put-if true  refl t _ = t refl
put-if false refl _ f = f refl

late-if : ∀ (c : Bool) {c′} {A A′ B B′ : Set} → c ≡ c′ → (c ≡ true → ¬ A → ¬ A′) → (c ≡ false → ¬ B → ¬ B′)
        → ¬ (if c then A else B) → ¬ (if c′ then A′ else B′)
late-if true  refl t _ = t refl
late-if false refl _ f = f refl

-- A row whose later child is twin to a pair, before it on both sides, is
-- its creator.
past-behind : ∀ {q q* y y*} → Twin (q ⊕ [ ix 2 ]) (q* ⊕ [ ix 2 ]) y y* → q ≺ y → q* ≺ y* → Order asRoot q q* y y*
past-behind {q} {q*} {y} {y*} (_ , i , _) lt lt* =
  mk⇔ (λ _ → lt*) (λ _ → lt)
  , mk⇔ (λ e → trans (sym (inst-⊕ q* [ ix 2 ])) (Equivalence.to i (trans (inst-⊕ q [ ix 2 ]) e)))
        (λ e → trans (sym (inst-⊕ q [ ix 2 ])) (Equivalence.from i (trans (inst-⊕ q* [ ix 2 ]) e)))
  , (λ yq → ⊑-≼ yq lt) , (λ yq → ⊑-≼ yq lt*)
