{-# OPTIONS --safe --guardedness #-}

-- THE SHAPES THE COMPOSITE LAWS SPEAK OF: what a list of buffers, of
-- reports or of pairs must look like, a pipeline beside the list
-- functions it stands for, and a finite tree of results.
module composite.proof.Shapes where

open import Data.Bool using (Bool; false)
open import Data.List using (List; []; _∷_; _++_; length; concatMap; filterᵇ; takeWhileᵇ)
import Data.List as L
open import Data.List.NonEmpty using (tail)
open import Data.List.Scans.Base using (scanl⁺)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; pred; _<_; _≤_; _+_)
open import Data.Product using (_×_; Σ; _,_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (map; scan; takeWhile)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (end; enter; ⟦_⟧)
open import library.Readings using (instantOf)
open import library.Stamps using (Met; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.implementation.Operators using (filter; Report; opened; closed; said)

------------------------------------------------------------------------
-- Buffers

-- Each of `n`, but the last, which holds one to `n`.
Sized : ∀ {A : Set} → ℕ → List (List A) → Set
Sized n []           = ⊤
Sized n (b ∷ [])     = 0 < length b × length b ≤ n
Sized n (b ∷ c ∷ bs) = length b ≡ n × Sized n (c ∷ bs)

------------------------------------------------------------------------
-- Pairs

-- The last pair of a batch pairs a value with its image.
Settled : ∀ {A B : Set} → (A → B) → List (A × B) → Set
Settled f []             = ⊤
Settled f ((a , b) ∷ []) = b ≡ f a
Settled f (_ ∷ p ∷ ps)   = Settled f (p ∷ ps)

------------------------------------------------------------------------
-- Reports

-- Never more than `n` lanes started and not completed, `k` now.
AtMost : ∀ {A B : Set} → ℕ → ℕ → List (Report A B) → Set
AtMost n k []              = ⊤
AtMost n k (opened _ ∷ rs) = k < n × AtMost n (suc k) rs
AtMost n k (said _ _ ∷ rs) = 0 < k × AtMost n k rs
AtMost n k (closed _ ∷ rs) = 0 < k × AtMost n (pred k) rs

-- Every report is of the lane last started.
Latest : ∀ {A B : Set} → Maybe A → List (Report A B) → Set
Latest m []              = ⊤
Latest m (opened a ∷ rs) = Latest (just a) rs
Latest m (said a _ ∷ rs) = m ≡ just a × Latest m rs
Latest m (closed a ∷ rs) = m ≡ just a × Latest m rs

-- The values lanes were started for, in order.
started : ∀ {A B : Set} → List (Report A B) → List A
started []              = []
started (opened a ∷ rs) = a ∷ started rs
started (_ ∷ rs)        = started rs

------------------------------------------------------------------------
-- Programs

-- Completes within the call that subscribes it.
SyncAt : ∀ {A} → Unbatched [] A → Pos → Set
SyncAt s p = Σ Pos λ c → enter (⟦ plain s ⟧ []ᴬ) p c end × instantOf c ≡ instantOf p

Sync : ∀ {A} → Unbatched [] A → Set
Sync s = ∀ p → SyncAt s p

-- The same values in the same order, whenever they are shown.
SameValues : ∀ {A} → Unbatched [] A → Unbatched [] A → Set
SameValues s t = within s t × within t s
  where
    within : ∀ {A} → Unbatched [] A → Unbatched [] A → Set
    within s t = ∀ {rs} → Met (events s) rs → Σ _ λ rs′ → Met (events t) rs′ × values rs ≡ values rs′ × (Ends rs → Ends rs′)

-- One-source operators in a row, each beside its list function.
data Pipeline : Set → Set → Set₁ where
  done       : ∀ {A} → Pipeline A A
  mapᵖ       : ∀ {A B C} → (A → B) → Pipeline B C → Pipeline A C
  filterᵖ    : ∀ {A B} → (A → Bool) → Pipeline A B → Pipeline A B
  scanᵖ      : ∀ {A B C} → (B → A → B) → B → Pipeline B C → Pipeline A C
  takeWhileᵖ : ∀ {A B} → (A → Bool) → Pipeline A B → Pipeline A B

piped : ∀ {A B} → Pipeline A B → Unbatched [] A → Unbatched [] B
piped done             s = s
piped (mapᵖ f p)       s = piped p (map f s)
piped (filterᵖ q p)    s = piped p (filter q s)
piped (scanᵖ f z p)    s = piped p (scan f z s)
piped (takeWhileᵖ q p) s = piped p (takeWhile false q s)

listed : ∀ {A B} → Pipeline A B → List A → List B
listed done             xs = xs
listed (mapᵖ f p)       xs = listed p (L.map f xs)
listed (filterᵖ q p)    xs = listed p (filterᵇ q xs)
listed (scanᵖ f z p)    xs = listed p (tail (scanl⁺ f z xs))
listed (takeWhileᵖ q p) xs = listed p (takeWhileᵇ q xs)

------------------------------------------------------------------------
-- A finite tree of results

data Rose (A : Set) : Set where
  rose : A → List (Rose A) → Rose A

kids : ∀ {A} → Rose A → List (Rose A)
kids (rose _ ts) = ts

-- A node, then each of its kids' trees whole.
mutual
  preorder : ∀ {A} → Rose A → List (Rose A)
  preorder (rose a ts) = rose a ts ∷ preorders ts

  preorders : ∀ {A} → List (Rose A) → List (Rose A)
  preorders []       = []
  preorders (t ∷ ts) = preorder t ++ preorders ts

mutual
  size : ∀ {A} → Rose A → ℕ
  size (rose _ ts) = suc (sizes ts)

  sizes : ∀ {A} → List (Rose A) → ℕ
  sizes []       = 0
  sizes (t ∷ ts) = size t + sizes ts

-- A row of nodes, then the row of all their kids, `n` rows deep; a tree
-- is no deeper than it is large.
rowsOf : ∀ {A} → ℕ → List (Rose A) → List (Rose A)
rowsOf zero    ts = []
rowsOf (suc n) ts = ts ++ rowsOf n (concatMap kids ts)

levelorder : ∀ {A} → Rose A → List (Rose A)
levelorder t = rowsOf (size t) (t ∷ [])
