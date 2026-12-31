{-# OPTIONS --safe --guardedness #-}

-- THE BATCHER AS LISTS: over what it reads, each item with its instant's
-- rank, the batches released (`shed`), then the one held (`held`), are the
-- spec's grouping of the values read, once each value has the rank of the
-- batch it joins and none has it past a release (`Good`).
module sobs.proof.batchSimultaneous.BatchList where

open import Data.Bool using (false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; _∷ʳ_; concat)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd)
open import sobs.implementation.InstEmit using (value; begin)
open import library.Readings using (closed; closed-snoc)
open import sobs.implementation.Operators using (module Operators)
import sobs.proof.Spec as Grouping

open Grouping _≟_ using (batchFrom; batchSimultaneousᴰ)
open Operators {C = Timeline} ending using (Read; emit; over; done)

------------------------------------------------------------------------
-- What is released, and what is held

batch : ∀ {A : Set} → ℕ → List A → List (ℕ × List A)
batch n []       = []
batch n (v ∷ vs) = (n , v ∷ vs) ∷ []

shed : ∀ {A : Set} → List A → List (ℕ × Read A) → List (ℕ × List A)
shed vs []                         = []
shed vs ((n , emit (value a)) ∷ W) = shed (vs ∷ʳ a) W
shed vs ((n , emit begin) ∷ W)     = shed vs W
shed vs ((n , over) ∷ W)           = batch n vs ++ shed [] W
shed vs ((n , done) ∷ W)           = batch n vs ++ shed [] W

held : ∀ {A : Set} → List A → List (ℕ × Read A) → List A
held vs []                         = vs
held vs ((n , emit (value a)) ∷ W) = held (vs ∷ʳ a) W
held vs ((n , emit begin) ∷ W)     = held vs W
held vs ((n , over) ∷ W)           = held [] W
held vs ((n , done) ∷ W)           = held [] W

-- The values read.
taken : ∀ {A : Set} → List (ℕ × Read A) → List (ℕ × A)
taken []                         = []
taken ((n , emit (value a)) ∷ W) = (n , a) ∷ taken W
taken ((n , emit begin) ∷ W)     = taken W
taken ((n , over) ∷ W)           = taken W
taken ((n , done) ∷ W)           = taken W

-- The rank of the batch held, if one is.
rank : ∀ {A : Set} → Maybe ℕ → List (ℕ × Read A) → Maybe ℕ
rank m []                         = m
rank m ((n , emit (value a)) ∷ W) = rank (just n) W
rank m ((n , emit begin) ∷ W)     = rank m W
rank m ((n , over) ∷ W)           = rank nothing W
rank m ((n , done) ∷ W)           = rank nothing W

rank-++ : ∀ {A : Set} m (U W : List (ℕ × Read A)) → rank m (U ++ W) ≡ rank (rank m U) W
rank-++ m []                         W = refl
rank-++ m ((n , emit (value a)) ∷ U) W = rank-++ (just n) U W
rank-++ m ((n , emit begin) ∷ U)     W = rank-++ m U W
rank-++ m ((n , over) ∷ U)           W = rank-++ nothing U W
rank-++ m ((n , done) ∷ U)           W = rank-++ nothing U W

------------------------------------------------------------------------
-- The grouping

Is : ℕ → Maybe ℕ → Set
Is n nothing  = ⊤
Is n (just k) = k ≡ n

Good : ∀ {A : Set} → Maybe ℕ → List (ℕ × Read A) → Set
Good m []                         = ⊤
Good m ((n , emit (value a)) ∷ W) = Is n m × Good (just n) W
Good m ((n , emit begin) ∷ W)     = Good m W
Good m ((n , over) ∷ W)           = Is n m × All (λ v → n ≢ proj₁ v) (taken W) × Good nothing W
Good m ((n , done) ∷ W)           = Is n m × All (λ v → n ≢ proj₁ v) (taken W) × Good nothing W

-- A batch is held under a rank, or nothing is.
data Holds {A : Set} : Maybe ℕ → List A → Set where
  none : Holds nothing []
  some : ∀ {n v vs} → Holds (just n) (v ∷ vs)

-- The spec's grouping, a batch perhaps already open.
cont : ∀ {A : Set} → Maybe ℕ → List A → List (ℕ × A) → List (ℕ × List A)
cont nothing  vs xs = batchSimultaneousᴰ xs
cont (just n) vs xs = batchFrom n vs xs

pending : ∀ {A : Set} → Maybe ℕ → List A → List (ℕ × List A)
pending nothing  vs = []
pending (just n) vs = (n , vs) ∷ []

private
  same : ∀ {A : Set} n (vs : List A) a X → batchFrom n vs ((n , a) ∷ X) ≡ batchFrom n (vs ∷ʳ a) X
  same n vs a X with n ≟ n
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  fresh : ∀ {A : Set} n (vs : List A) X → All (λ v → n ≢ proj₁ v) X → batchFrom n vs X ≡ (n , vs) ∷ batchSimultaneousᴰ X
  fresh n vs []            _        = refl
  fresh n vs ((k , v) ∷ X) (ne ∷ _) with n ≟ k
  ... | yes e = ⊥-elim (ne e)
  ... | no _  = refl

  snoc-holds : ∀ {A : Set} n (vs : List A) a → Holds (just n) (vs ∷ʳ a)
  snoc-holds n []      a = some
  snoc-holds n (_ ∷ _) a = some

  shut-run : ∀ {A : Set} {m n} {vs : List A} W → Holds m vs → Is n m → All (λ v → n ≢ proj₁ v) (taken W)
           → shed [] W ++ pending (rank nothing W) (held [] W) ≡ batchSimultaneousᴰ (taken W)
           → (batch n vs ++ shed [] W) ++ pending (rank nothing W) (held [] W) ≡ cont m vs (taken W)
  shut-run W none i f e = e
  shut-run {n = n} W (some {v = v} {vs}) refl f e = trans (cong ((n , v ∷ vs) ∷_) e) (sym (fresh n (v ∷ vs) (taken W) f))

-- WHAT IS RELEASED, THEN WHAT IS HELD, is the grouping of the values read.
grouped-run : ∀ {A : Set} {m} {vs : List A} W → Holds m vs → Good m W
            → shed vs W ++ pending (rank m W) (held vs W) ≡ cont m vs (taken W) × Holds (rank m W) (held vs W)
grouped-run [] none _ = refl , none
grouped-run [] some _ = refl , some
grouped-run ((n , emit (value a)) ∷ W) none (_ , g) = grouped-run W some g
grouped-run ((n , emit (value a)) ∷ W) (some {v = v} {vs}) (refl , g) =
  let (e , h) = grouped-run W (snoc-holds n (v ∷ vs) a) g in trans e (sym (same n (v ∷ vs) a (taken W))) , h
grouped-run ((n , emit begin) ∷ W) h g = grouped-run W h g
grouped-run ((n , over) ∷ W) h (i , f , g) = let (e , h′) = grouped-run W none g in shut-run W h i f e , h′
grouped-run ((n , done) ∷ W) h (i , f , g) = let (e , h′) = grouped-run W none g in shut-run W h i f e , h′

-- Nothing held, all of it is out.
all-out : ∀ {A : Set} (W : List (ℕ × Read A)) → Good nothing W → rank nothing W ≡ nothing → shed [] W ≡ batchSimultaneousᴰ (taken W) × held [] W ≡ []
all-out W g r with rank nothing W | grouped-run W none g
all-out W g refl | .nothing | e , h = trans (sym (++-identityʳ _)) e , empty h
  where
    empty : ∀ {vs} → Holds nothing vs → vs ≡ []
    empty none = refl

-- A batch held, all but the last group is out.
but-last : ∀ {A : Set} (W : List (ℕ × Read A)) {n} → Good nothing W → rank nothing W ≡ just n → shed [] W ≡ closed false (batchSimultaneousᴰ (taken W))
but-last W g r with rank nothing W | grouped-run W none g
but-last W g refl | .(just _) | e , _ = trans (sym (closed-snoc (shed [] W) _)) (cong (closed false) e)

-- Every value goes out, released or held.
mutual
  every : ∀ {A : Set} (vs : List A) W → concat (L.map proj₂ (shed vs W)) ++ held vs W ≡ vs ++ L.map proj₂ (taken W)
  every vs []                         = sym (++-identityʳ vs)
  every vs ((n , emit (value a)) ∷ W) = trans (every (vs ∷ʳ a) W) (++-assoc vs [ a ] _)
  every vs ((n , emit begin) ∷ W)     = every vs W
  every vs ((n , over) ∷ W)           = every-shut vs n W
  every vs ((n , done) ∷ W)           = every-shut vs n W

  private
    every-shut : ∀ {A : Set} (vs : List A) n W → concat (L.map proj₂ (batch n vs ++ shed [] W)) ++ held [] W ≡ vs ++ L.map proj₂ (taken W)
    every-shut []       n W = every [] W
    every-shut (v ∷ vs) n W = trans (++-assoc (v ∷ vs) (concat (L.map proj₂ (shed [] W))) (held [] W)) (cong ((v ∷ vs) ++_) (every [] W))

------------------------------------------------------------------------
-- Lists in order

private
  behind : ∀ {T : Set} {x : Pos × T} {us vs} → All (λ v → proj₁ x ≺ proj₁ v) us → ∀ {t} → t ∈ x ∷ vs → t ∈ us → t ∈ vs
  behind a (there i) _ = i
  behind {x = x} a (here refl) i = ⊥-elim (≺-irrefl {proj₁ x} (lookup a i))

-- Two lists in order holding the same are one.
ascending : ∀ {T : Set} {xs ys : List (Pos × T)} → AllPairs (λ x y → proj₁ x ≺ proj₁ y) xs → AllPairs (λ x y → proj₁ x ≺ proj₁ y) ys
          → (∀ {t} → t ∈ xs → t ∈ ys) → (∀ {t} → t ∈ ys → t ∈ xs) → xs ≡ ys
ascending []         []         _ _ = refl
ascending []         (_ ∷ _)    _ g with g (here refl)
... | ()
ascending (_ ∷ _)    []         f _ with f (here refl)
... | ()
ascending {xs = x ∷ xs} {y ∷ ys} (ax ∷ sx) (ay ∷ sy) f g with f (here refl) | g (here refl)
... | there m   | there m′  = ⊥-elim (≺-absurd {proj₁ x} {proj₁ y} (lookup ax m′) (lookup ay m))
... | here refl | _         = cong (x ∷_) (ascending sx sy (λ i → behind ax (f (there i)) i) (λ i → behind ay (g (there i)) i))
... | there _   | here refl = cong (x ∷_) (ascending sx sy (λ i → behind ax (f (there i)) i) (λ i → behind ay (g (there i)) i))
