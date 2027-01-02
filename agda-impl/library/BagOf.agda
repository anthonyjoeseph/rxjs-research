{-# OPTIONS --safe --guardedness #-}

-- A COMPLETED RUN AS A BAG OF VALUES: what it shows up to reordering, and
-- what a run read through another keeps of it.
module library.BagOf where

import Data.List as L
open import denotation.EmissionSet using (Ev; out; skip; end; pin; enter; EmissionSet; _≺_; _≼_; Few; Truncate; Ended; ⟦_⟧;
  module Joining; module Bounded; module Values) renaming (After to Past)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Merged using (reached; val-end) renaming (whole to few-all)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Prefix
import Data.List.Relation.Binary.Prefix.Heterogeneous.Properties as Prefix
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap; ↭-refl; ↭-trans; ↭-reflexive) renaming (refl to same; trans to then)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.Unique.Propositional.Properties as Unique
open import Data.List using (List; []; _∷_; concatMap)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import denotation.Position using (Pos)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Read using ([]; _∷_)
open import library.Stamps using (values; Ends)
open import library.Programs using (steady; Unbatched)
open import library.SameList using ([]; Rising)
open import library.Reading using (Read; []; keep; drop)
open import library.Runs using (Live; Finishes)
open import Data.Bool using (if_then_else_)
open import Data.Maybe using (just)
open import Tree using (map)
open import denotation.EmissionSet using (out; skip; end; pin)
open import library.LayoutRows using (Rows)
open import library.KeptLists using ([]; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ˡ; shifts)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)

-- Completes, with these values in some order, and never hangs.
Shows : ∀ {A} → Unbatched steady [] A → List A → Set
Shows s bs = Live s × Σ _ λ us → Finishes s us × us ↭ bs

rising-unique : ∀ {X : Set} {xs : List (Pos × X)} → Rising xs → Unique xs
rising-unique = AllPairs.map λ { {q , _} lt refl → ≺-irrefl {q} lt }

concatMap-↭ : ∀ {A B : Set} (h : A → List B) {xs ys} → xs ↭ ys → concatMap h xs ↭ concatMap h ys
concatMap-↭ h same         = ↭-refl
concatMap-↭ h (prep x p)   = ++⁺ˡ (h x) (concatMap-↭ h p)
concatMap-↭ h (swap x y p) = ↭-trans (shifts (h x) (h y)) (++⁺ˡ (h y) (++⁺ˡ (h x) (concatMap-↭ h p)))
concatMap-↭ h (then p q)   = ↭-trans (concatMap-↭ h p) (concatMap-↭ h q)

-- A run read through another has its values, and its end.
module _ {A : Set} {M : Pos → Pos → Set} where
  same-values : ∀ {rs rs′ : Rows A} → Read just M rs rs′ → values rs ≡ values rs′
  same-values []                        = refl
  same-values (keep {e = out a} _ refl r) = cong (a ∷_) (same-values r)
  same-values (keep {e = skip} _ refl r)  = same-values r
  same-values (keep {e = pin _} _ refl r) = same-values r
  same-values (keep {e = end} _ refl r)   = same-values r
  same-values (drop () _)

  same-ends : ∀ {rs rs′ : Rows A} → Read just M rs rs′ → Ends rs → Ends rs′
  same-ends (keep _ refl _) (here eq) = here eq
  same-ends (keep _ refl r) (there i) = there (same-ends r i)
  same-ends (drop () _) _
