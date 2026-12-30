{-# OPTIONS --safe --guardedness #-}

-- THE ROWS OF AN `of`, listed at any cut: one per item and an end
-- (`of-rows`).
module simultaneous.OfRows where

open import Data.Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (Timeline; ofᴱ)
open import denotation.EmissionSet using (Ev; out; skip; end; EmissionSet; Work; LaneOf; Ended; _≺_; _≼_; module Merge)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺→≼)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; of-is; UncutEnv; walkN)
open import simultaneous.ListTR using (laneD; ent; tr-at; at-tr)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableRows using (part-≺)

------------------------------------------------------------------------
-- An `of`

data OfRow {X : Set} (p : Pos) (xs : List X) : Pos → Ev X → Set where
  oi : (i : Fin (length xs)) → OfRow p xs (p ⊕ [ ix (toℕ i) ]) (out (lookup xs i))
  oe : OfRow p xs (p ⊕ [ last ]) end

private
  -- The same, its items numbered from `j`.
  data OfFrom {X : Set} (p : Pos) (j : ℕ) (xs : List X) : Pos → Ev X → Set where
    fi : ∀ {m} (i : Fin (length xs)) → m ≡ j + toℕ i → OfFrom p j xs (p ⊕ [ ix m ]) (out (lookup xs i))
    fe : OfFrom p j xs (p ⊕ [ last ]) end

  walk→ : ∀ {X : Set} p j (xs : List X) {k e} → (k , e) ∈ walkN (suc (length xs)) (ofᴱ p j xs) → OfFrom p j xs k e
  walk→ p j []       (here refl) = fe
  walk→ p j (x ∷ xs) (here refl) = fi fz (sym (+-identityʳ j))
  walk→ p j (x ∷ xs) (there m) with walk→ p (suc j) xs m
  ... | fi i eq = fi (fs i) (trans eq (sym (+-suc j (toℕ i))))
  ... | fe      = fe

  walk← : ∀ {X : Set} p j (xs : List X) {k e} → OfFrom p j xs k e → (k , e) ∈ walkN (suc (length xs)) (ofᴱ p j xs)
  walk← p j []       fe          = here refl
  walk← p j (x ∷ xs) (fi fz eq) with trans eq (+-identityʳ j)
  ... | refl = here refl
  walk← p j (x ∷ xs) (fi (fs i) eq) = there (walk← p (suc j) xs (fi i (trans eq (+-suc j (toℕ i)))))
  walk← p j (x ∷ xs) fe          = there (walk← p (suc j) xs fe)

  from→ : ∀ {X : Set} {p} {xs : List X} {k e} → OfFrom p 0 xs k e → OfRow p xs k e
  from→ (fi i refl) = oi i
  from→ fe          = oe

  from← : ∀ {X : Set} {p} {xs : List X} {k e} → OfRow p xs k e → OfFrom p 0 xs k e
  from← (oi i) = fi i refl
  from← oe     = fe

of-rows : ∀ {Γ} {X : Set} K n (xs : List X) {ρ : All Tb.Listed Γ} p {k e} → TR (listC K n (of xs) ρ p) k e ⇔ OfRow p xs k e
of-rows K n xs p = mk⇔ (λ r → from→ (walk→ p 0 xs (tr-at (of-is K n xs p) r))) (λ o → at-tr (of-is K n xs p) (walk← p 0 xs (from← o)))
