{-# OPTIONS --safe --guardedness #-}

-- THE ROWS OF A LITERAL LIST: of one value or none, and where any of them
-- lies.
module library.ShortRows where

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
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat using (_≤_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import denotation.Position using (ix; _⊕_; last)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc⁺)
open import denotation.Read using ([]; _∷_)
open import library.SameList using ([])
open import library.Reading using ([])
open import Data.Bool using (true; false; if_then_else_)
open import denotation.EmissionSet using (out; InE; at-out; on-out; at-end)
open import library.KeptLists using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import denotation.Events using (ofᴱ)
open import denotation.Laws.Worlds.Leaves using (of-idx)

-- A list of one, or none.
one-row : ∀ {A : Set} b {a : A} {s k e} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k e → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
one-row true  at-out          = inj₁ refl
one-row true  (on-out at-end) = inj₂ refl
one-row false at-end          = inj₂ refl

one-val : ∀ {A : Set} b {a c : A} {s k} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k (out c) → b ≡ true × c ≡ a × k ≡ s ⊕ [ ix 0 ]
one-val true  at-out      = refl , refl , refl
one-val true  (on-out ())
one-val false ()

of-under : ∀ {X : Set} {s i} {xs : List X} {k e} → InE (ofᴱ s i xs) k e → s ⊑ k
of-under {s = s} {i} {xs} x = go (of-idx s i xs x)
  where
    go : ∀ {k} → (Σ _ λ j → i ≤ j × k ≡ s ⊕ [ ix j ]) ⊎ k ≡ s ⊕ [ last ] → s ⊑ k
    go (inj₁ (_ , _ , refl)) = ⊑-snoc⁺ s
    go (inj₂ refl)           = ⊑-snoc⁺ s
