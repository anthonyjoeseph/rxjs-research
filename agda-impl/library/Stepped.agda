{-# OPTIONS --safe --guardedness #-}

-- WHAT A MACHINE SHOWS, step by step over its list (`stepped`): all of an
-- `of` at once, and a `takeWhile` up to its first failing value.
module library.Stepped where

open import Data.Bool using (Bool; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Sum as Sum
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Tree using (map)
open import denotation.Read using ([]; _∷_)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Layers using (laneRows)
open import library.Prefixes using (prefix-++)
open import library.Stamps using (Ends)
open import library.Runs using (timed)
open import library.PrefixRows using (ofRows)

------------------------------------------------------------------------
-- The values of the simplest programs

-- All of them at once.
instantly : ∀ {A : Set} → List A → List (ℕ × A)
instantly = L.map (0 ,_)

ofRows-timed : ∀ {A : Set} i (xs : List A) → timed (ofRows i xs) ≡ instantly xs
ofRows-timed i []       = refl
ofRows-timed i (x ∷ xs) = cong ((0 , x) ∷_) (ofRows-timed (suc i) xs)

------------------------------------------------------------------------
-- What a machine shows

stepped : ∀ {S A B : Set} → (S → A → S × List B) → S → List A → List B
stepped f z []       = []
stepped f z (a ∷ as) = proj₂ (f z a) ++ stepped f (proj₁ (f z a)) as

lane-ends : ∀ {B : Set} q i (ys : List B) {rs} → Ends (laneRows q i ys ++ rs) → Ends rs
lane-ends q i []       e         = e
lane-ends q i (y ∷ ys) (here ())
lane-ends q i (y ∷ ys) (there e) = lane-ends q (suc i) ys e

------------------------------------------------------------------------
-- `takeWhile` with its failing value

-- Up to the first value that fails, and it.
through : ∀ {X : Set} → (X → Bool) → List X → List X
through p []       = []
through p (x ∷ xs) = if p x then x ∷ through p xs else [ x ]

stepped-pre : ∀ {S A B : Set} (f : S → A → S × List B) z {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (stepped f z xs) (stepped f z ys)
stepped-pre f z []                          = []
stepped-pre f z (_∷_ {a = a} refl p) = prefix-++ (proj₂ (f z a)) (stepped-pre f (proj₁ (f z a)) p)
