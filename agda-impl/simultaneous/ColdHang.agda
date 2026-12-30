{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATED COLD'S HANGS (`hang→`, `hang←`): its tree's are the
-- elaborated cold's next step at `c₀`.  Every other leaf of the plumbing
-- is an `of`, which hangs nowhere.
module simultaneous.ColdHang where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; From; fixed; ending)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (o₀; of2)
open import simultaneous.Horizon using (held)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (BdEnv; bd; cold-bd)
open import simultaneous.ColdRows using (module At)
open import simultaneous.ColdCat using (module Cat)

open Elaborate {C = Timeline} ending using (coldˢ; render)
open JoinBd using (outerB; laneB; laneH)

module Hang {A : Set} (n : ℕ) {Δ : List Set} (ρ : ℕ → All Tb.Listed Δ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Δ) (m : From A 0) (P : Pos) where
  open At {A} P using (C₀; c₀)
  module C (N : ℕ) = Cat (3 + N) n (ρ N) (uρ N) m P

  hang→ : ∀ {N b g} → bd n (coldˢ (fixed m)) ρ uρ β P N b g → cold-bd (fixed m) c₀ N b g
  hang→ (laneB _ _ () _)
  hang→ (laneH _ _ () _)
  hang→ (outerB (outerB ()))
  hang→ {N} (outerB (laneB {a = true} x _ l _)) with Equivalence.to (of2 (3 + N) n true false {ρ = ρ N} P) x
  ... | o₀ = cat→ l
    where
      cat→ : ∀ {b g} → bd n (C.catted N) ρ uρ β C₀ N b g → cold-bd (fixed m) c₀ N b g
      cat→ (outerB ())
      cat→ (laneB {a = true} _ _ (_ , _ , su , y) _) with C.cold-sub→ N su
      ... | refl = y
      cat→ (laneB {a = false} _ _ (_ , _ , _ , ()) _)
      cat→ (laneH {a = true} _ _ (_ , _ , _ , () , _) _)
      cat→ (laneH {a = false} _ _ (_ , _ , _ , ()) _)
  hang→ (outerB (laneB {a = false} _ _ () _))
  hang→ {N} (outerB (laneH {a = true} x _ l _)) with Equivalence.to (of2 (3 + N) n true false {ρ = ρ N} P) x
  ... | o₀ = ⊥-elim (cat-free l)
    where
      cat-free : ∀ {b r} → bd n (C.catted N) ρ uρ β C₀ N b (held r) → ⊥
      cat-free (outerB ())
      cat-free (laneH {a = true} _ _ (_ , _ , _ , () , _) _)
      cat-free (laneH {a = false} _ _ (_ , _ , _ , ()) _)
  hang→ (outerB (laneH {a = false} _ _ () _))

  hang← : ∀ {N b g} → cold-bd (fixed m) c₀ N b g → bd n (coldˢ (fixed m)) ρ uρ β P N b g
  hang← {N} (refl , y) = outerB (laneB (Equivalence.from (of2 (3 + N) n true false {ρ = ρ N} P) o₀) tt
    (laneB (Equivalence.from (of2 (3 + N) n true false {ρ = ρ N} C₀) o₀) (C.idx₀ N) (0 , c₀ , C.cold-sub N , refl , y) (λ ())) (λ ()))
