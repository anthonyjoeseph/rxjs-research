{-# OPTIONS --guardedness #-}

-- AN ANNOTATION HANGS WHERE ITS SOURCE DOES: its body reads every
-- boundary of the source's hot with the source's own tag
-- (`annotate-to`), and it holds its source's burst again itself.  So it
-- tags a boundary as its source does, or as held by its own subscription
-- in the burst (`annotate-bd`).
module simultaneous.AnnBd where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; mergeᶠ; flatMap; of)
open import Data.Maybe using (just)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; _≼_; module Values; module Bounded)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼)
import quickcheck.Tabled as Tb
open import simultaneous.ColdOrder using (part)
open import simultaneous.Horizon using (Tag; free; held; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (Cut; BdEnv; bd)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (of2; Of2; o₀; o₁)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; annotate)
open JoinBd using (outerB; laneB; laneH)
open ConnBd using (bodyB; burstB; echoB; keptB)

-- A concat's first lane is subscribed at once, so it hangs where that
-- lane does.
first-bd : ∀ n {Γ X} (f : Bool → Obs Timeline Γ X) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) C₀ {N b g}
         → bd n (f true) ρ uρ β (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]) N b g
         → bd n (flatMap (mergeᶠ (just 1)) f (of (true ∷ false ∷ []))) ρ uρ β C₀ N b g
first-bd n {Γ} f ρ uρ β C₀ {N} = go
  where
    O = Cut n (of {Γ = Γ} (true ∷ false ∷ [])) ρ C₀ N

    v₀ : O (C₀ ⊕ [ ix 0 ]) (out true)
    v₀ = Equivalence.from (of2 (3 + N) n true false C₀) o₀

    min₀ : ∀ {k b} → O k (out b) → (C₀ ⊕ [ ix 0 ]) ≼ k
    min₀ x with Equivalence.to (of2 (3 + N) n true false C₀) x
    ... | o₀ = ≼-refl {C₀ ⊕ [ ix 0 ]}
    ... | o₁ = ≺→≼ {C₀ ⊕ [ ix 0 ]} {C₀ ⊕ [ ix 1 ]} (part C₀ [] [] refl)

    nth₀ : Values.Nth O 0 (C₀ ⊕ [ ix 0 ]) true
    nth₀ = Values.first v₀ min₀

    go : ∀ {b g} → bd n (f true) ρ uρ β (C₀ ⊕ [ ix 0 ] ⊕ [ ix 1 ]) N b g
       → bd n (flatMap (mergeᶠ (just 1)) f (of (true ∷ false ∷ []))) ρ uρ β C₀ N b g
    go {g = free}   y = laneB v₀ (0 , true , nth₀) (0 , _ , (nth₀ , Bounded.room (s≤s z≤n)) , y) λ ()
    go {g = held _} y = laneH v₀ (0 , true , nth₀) (0 , _ , (nth₀ , Bounded.room (s≤s z≤n)) , y) λ ()

-- A SOURCE BOUNDARY IS ANNOTATED, its tag kept.
annotate-to : ∀ n {Γ A} (s : Obs Timeline Γ (IE A)) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g}
            → bd n s ρ uρ β (p ⊕ [ ix 1 ]) N b g → bd n (annotate s) ρ uρ β p N b g
annotate-to n s ρ uρ β p x = bodyB (first-bd n _ _ _ _ (p ⊕ [ ix 0 ]) x)

-- AN ANNOTATED BOUNDARY IS ITS SOURCE'S, its tag kept or held in the
-- burst by the annotation.
annotate-bd : ∀ n {Γ A} (s : Obs Timeline Γ (IE A)) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g}
            → bd n (annotate s) ρ uρ β p N b g
            → Σ Tag λ g₀ → bd n s ρ uρ β (p ⊕ [ ix 1 ]) N b g₀ × (g ≡ g₀ ⊎ g ≡ held p × T (inside (p ⊕ [ ix 1 ]) b))
annotate-bd n s ρ uρ β p (bodyB (outerB ()))
annotate-bd n s ρ uρ β p (bodyB (laneB {a = true} _ _ (_ , _ , _ , y) _))      = _ , y , inj₁ refl
annotate-bd n s ρ uρ β p (bodyB (laneB {a = false} _ _ (_ , _ , _ , ()) _))
annotate-bd n s ρ uρ β p (bodyB (laneH {a = true} _ _ (_ , _ , _ , y) _))      = _ , y , inj₁ refl
annotate-bd n s ρ uρ β p (bodyB (laneH {a = false} _ _ (_ , _ , _ , ()) _))
annotate-bd n s ρ uρ β p (burstB x i)  = _ , x , inj₂ (refl , i)
annotate-bd n s ρ uρ β p (echoB x _ _) = _ , x , inj₁ refl
annotate-bd n s ρ uρ β p (keptB x _ _) = _ , x , inj₁ refl
