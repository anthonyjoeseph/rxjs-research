{-# OPTIONS --safe --guardedness #-}

-- NO INSTANT IS BATCHED TWICE.  A grouping never leaves two groups side
-- by side at one stamp, and what the batcher shows begins a grouping, so
-- its batches grouped again are each a group alone.
module composite.proof.batchSimultaneous.Once where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Relation.Nullary using (yes; no)

open import library.Prefixes using (closed-prefix; prefix-trans)
open import library.Stamps using (Met; ranked; stampedᴰ)
open import sobs.proof.Relations using (batched; stampedᴮ; grouped)
import sobs.proof.Spec as Grouping
open import library.Programs using (steady; events; Unbatched)
open import sobs.proof.Statement using (module Spec; spec)

open Grouping _≟_ using (batchFrom; batchSimultaneousᴰ)

-- No two side by side at one stamp.
Fresh : ∀ {X : Set} → List (ℕ × X) → Set
Fresh = Linked λ x y → proj₁ x ≢ proj₁ y

fresh-prefix : ∀ {X : Set} {xs ys : List (ℕ × X)} → Prefix _≡_ xs ys → Fresh ys → Fresh xs
fresh-prefix []                    _        = []
fresh-prefix (refl ∷ [])           _        = [-]
fresh-prefix (refl ∷ (refl ∷ p)) (ne ∷ f) = ne ∷ fresh-prefix (refl ∷ p) f

from-fresh : ∀ {A : Set} i (vs : List A) xs → Σ (List A) λ us → Σ _ λ gs → batchFrom i vs xs ≡ (i , us) ∷ gs × Fresh ((i , us) ∷ gs)
from-fresh i vs [] = vs , [] , refl , [-]
from-fresh i vs ((j , v) ∷ xs) with i ≟ j
... | yes _ = from-fresh i (vs ∷ʳ v) xs
... | no ne with from-fresh j (v ∷ []) xs
...   | us , gs , eq , f = vs , _ , cong ((i , vs) ∷_) eq , ne ∷ f

groups-fresh : ∀ {A : Set} (xs : List (ℕ × A)) → Fresh (batchSimultaneousᴰ xs)
groups-fresh []             = []
groups-fresh ((i , v) ∷ xs) with batchFrom i (v ∷ []) xs | from-fresh i (v ∷ []) xs
... | _ | _ , _ , refl , f = f

each-alone : ∀ {X : Set} (xs : List (ℕ × X)) → Fresh xs → batchSimultaneousᴰ xs ≡ L.map (λ g → proj₁ g , [ proj₂ g ]) xs
each-alone []       _ = refl
each-alone (x ∷ xs) f = go x xs f
  where
    go : ∀ {X : Set} (x : ℕ × X) xs → Fresh (x ∷ xs) → batchFrom (proj₁ x) [ proj₂ x ] xs ≡ L.map (λ g → proj₁ g , [ proj₂ g ]) (x ∷ xs)
    go x []       _ = refl
    go x (y ∷ ys) (ne ∷ f) with proj₁ x ≟ proj₁ y
    ... | yes eq = ⊥-elim (ne eq)
    ... | no _   = cong (_ ∷_) (go y ys f)

-- Stated of the grouping: the batcher itself reads marks, and what it
-- sends carries none.
batched-once : ∀ {A} (s : Unbatched steady [] A) {rs} → Met (ranked (batched s)) rs
  → batchSimultaneousᴰ (stampedᴮ rs) ≡ L.map (λ g → proj₁ g , [ proj₂ g ]) (stampedᴮ rs)
batched-once s {rs} m = go (proj₁ (spec .Spec.over-plain s) m)
  where
    go : (Σ _ λ rs′ → Σ Bool λ ov → Met (ranked (events s)) rs′ × _ × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴰ rs′)))
       → batchSimultaneousᴰ (stampedᴮ rs) ≡ L.map (λ g → proj₁ g , [ proj₂ g ]) (stampedᴮ rs)
    go (rs′ , ov , _ , _ , p) = each-alone (stampedᴮ rs) (fresh-prefix (prefix-trans p (closed-prefix ov (batchSimultaneousᴰ (stampedᴰ rs′)))) (groups-fresh (stampedᴰ rs′)))
