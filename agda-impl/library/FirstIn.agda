{-# OPTIONS --safe --guardedness #-}

-- THE FIRST VALUE PAST A POSITION, among a list's rows, at or before one
-- given (`FirstIn`).
module library.FirstIn where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import denotation.Position using (Pos; _<ᵖ_)
open import denotation.EmissionSet using (pin; skip; _≼_; _≺_; out; end)
open import denotation.Laws.Modulus using (≼-trans; ≺-trans; ≼-refl; ≺→≼; ≺-irrefl)
open import library.HorizonJoin using (module JoinBd)
import quickcheck.Tabled as Tb
open import library.TableKit using (TR)
open import library.TableFair using (LinkedOn; lv-of; Fair; module BdFair; Hung; seat-dn) renaming (seat-of to seated-at)

open JoinBd using (outerB; laneB; laneH)

------------------------------------------------------------------------
-- The first value past a position, among a list's, at or before one given.
module _ {X : Set} (q : Pos) where

  FirstIn : List (Tb.Row X) → List (Tb.Row X) → Pos → Set
  FirstIn all rs c = Σ Pos λ q₁ → Σ X λ a₁ → (q₁ , out a₁) ∈ all × q ≺ q₁ × q₁ ≼ c × (∀ {q₂ a₂} → (q₂ , out a₂) ∈ rs → q ≺ q₂ → q₂ ≺ q₁ → ⊥)

  first-in : ∀ {all : List (Tb.Row X)} rs → (∀ {r} → r ∈ rs → r ∈ all) → ∀ {c b} → (c , out b) ∈ all → q ≺ c → FirstIn all rs c
  first-in [] _ {c} m lt = c , _ , m , lt , ≼-refl {c} , λ ()
  first-in {all} ((y , e) ∷ rs) sb {c} m lt = pick e (sb (here refl)) (first-in rs (λ x → sb (there x)) m lt)
    where
      pick : ∀ e′ → (y , e′) ∈ all → FirstIn all rs c → FirstIn all ((y , e′) ∷ rs) c
      pick (out d) my r₀@(q₁ , a₁ , m₁ , l₁ , le , mn) with T? (q <ᵖ y) | T? (y <ᵖ q₁)
      ... | yes qy | yes yq = y , d , my , qy , ≼-trans {y} {q₁} {c} (≺→≼ {y} {q₁} yq) le
                            , λ { (here refl) _ yy → ≺-irrefl {y} yy ; {q₂} (there x) h h′ → mn x h (≺-trans {q₂} {y} {q₁} h′ yq) }
      ... | no nq  | _      = q₁ , a₁ , m₁ , l₁ , le , λ { (here refl) h _ → nq h ; (there x) → mn x }
      ... | yes _  | no ny  = q₁ , a₁ , m₁ , l₁ , le , λ { (here refl) _ h → ny h ; (there x) → mn x }
      pick end     _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }
      pick skip    _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }
      pick (pin _) _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }

  first-after : ∀ (m : Maybe (Tb.Listed X)) {q′ a′} → TR m q′ (out a′) → q ≺ q′
              → Σ Pos λ q₁ → Σ X λ a₁ → TR m q₁ (out a₁) × q ≺ q₁ × q₁ ≼ q′ × (∀ {q₂ a₂} → TR m q₂ (out a₂) → q ≺ q₂ → q₂ ≺ q₁ → ⊥)
  first-after (just L) (_ , refl , m) lt =
    let (q₁ , a₁ , m₁ , l₁ , le , mn) = first-in (Tb.rows L) (λ x → x) m lt
    in q₁ , a₁ , (L , refl , m₁) , l₁ , le , λ { (_ , refl , x) → mn x }
