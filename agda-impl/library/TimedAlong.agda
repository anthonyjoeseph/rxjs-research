{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM'S VALUES WITH THEIR TICKS, pushed through: each replaced by a
-- list at its own tick, and the list cut where a `takeWhile` stops.
module library.TimedAlong where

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
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import denotation.Position using (ix; _⊕_; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.Read using ([]; Run; _∷_)
open import library.Layers using (run-past-end; prefix-end; laneRows)
open import library.Stamps using (Met; Ends)
open import library.Programs using (steady; events; Unbatched)
open import library.SameList using ([])
open import library.LaidOut using (takeRows; takeWhile-laid)
open import library.Reading using ([])
open import library.Runs using (timed)
open import Data.Bool using (Bool; true; false)
open import Tree using (takeWhile; map)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet)
open import library.Prefixes using (prefix-ext; prefix-++; prefix-self)
open import library.Stepped using (through)
open import library.Finishing using (timed-++; takeRows-ends; Halted)
open import library.LayoutRows using (Rows)
open import library.LaidOut using (from; onto)
open import library.KeptLists using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)

-- Each value's list, all of it at the value's tick.
along : ∀ {A B : Set} → (A → List B) → List (ℕ × A) → List (ℕ × B)
along f []             = []
along f ((t , a) ∷ xs) = L.map (t ,_) (f a) ++ along f xs

along-pre : ∀ {A B : Set} (f : A → List B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (along f xs) (along f ys)
along-pre f []         = []
along-pre f (_∷_ {a = t , a} refl p) = prefix-++ (L.map (t ,_) (f a)) (along-pre f p)

through-pre : ∀ {A : Set} (p : A → Bool) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (through p xs) (through p ys)
through-pre p []         = []
through-pre p (_∷_ {a = x} refl q) with p x
... | true  = refl ∷ through-pre p q
... | false = refl ∷ []

timed-pre : ∀ {A : Set} {rs ss : Rows A} → Prefix _≡_ rs ss → Prefix _≡_ (timed rs) (timed ss)
timed-pre {rs = rs} p = let (ws , eq) = prefix-ext p in subst (Prefix _≡_ (timed rs)) (sym (trans (cong timed eq) (timed-++ rs ws))) (prefix-self (timed rs) (timed ws))

lane-timed : ∀ {B : Set} q i (ys : List B) rs → timed (laneRows q i ys ++ rs) ≡ L.map (tick q ,_) ys ++ timed rs
lane-timed q i []       rs = refl
lane-timed q i (y ∷ ys) rs =
  cong₂ _∷_ (cong (_, y) (trans (effect-tick (q ⊕ [ ix 1 ]) _) (effect-tick q _))) (lane-timed q (suc i) ys rs)

module _ {A : Set} (p : A → Bool) where
  private
    p′ : ℕ × A → Bool
    p′ r = p (proj₂ r)

  takeRows-timed : ∀ {t : EmissionSet A} {c rx} → Run t c rx → timed (takeRows true p rx) ≡ through p′ (timed rx)
  takeRows-timed []                        = refl
  takeRows-timed (_∷_ {q = q} {e = out a} _ run) with p a
  ... | true  = cong ((tick q , a) ∷_) (takeRows-timed run)
  ... | false = cong (λ t → [ (t , a) ]) (effect-tick q [ ix 0 ])
  takeRows-timed (_∷_ {e = skip} _ run)    = takeRows-timed run
  takeRows-timed (_∷_ {e = pin _} _ run)   = takeRows-timed run
  takeRows-timed (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  while-read : ∀ (s : Unbatched steady [] A) {rs} → Met (events (takeWhile true p s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (through p′ (timed rx)) × (Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx))
  while-read s {rs} m = laid (from (takeWhile-laid true p s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (takeRows true p rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (timed rs) (through p′ (timed rx)) × (Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx))
      laid (rx , mx , q) = rx , mx , subst (Prefix _≡_ (timed rs)) (takeRows-timed mx) (timed-pre q) , ended
        where
          ended : Ends rs → Halted p rx × timed rs ≡ through p′ (timed rx)
          ended e = takeRows-ends p rx (subst Ends eq e) , trans (cong timed eq) (takeRows-timed mx)
            where eq = prefix-end (onto (takeWhile-laid true p s) mx) q e
