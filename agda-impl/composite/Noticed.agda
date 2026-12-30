{-# OPTIONS --safe --guardedness #-}

-- `notices(s)`, SUBSCRIBED ANYWHERE: a value it tells is one of `s`'s,
-- where `s` shows it.
module composite.Noticed where

open import Data.Bool using (false)
open import Data.Empty using (⊥)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import Tree using (of; map)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (out; map-out; on-out; EmissionSet; enter; ⟦_⟧)
open import denotation.Laws.Worlds using (Ok)
open import simultaneous.SObs using (SObs; plain)
open import composite.Behind using (module Then)
open import composite.Reading using (at-root; module Elsewhere)

module Notices {A : Set} (s : SObs [] A) {p : Pos} (ok : Ok (λ _ → ⊥) p) where
  open Then {ρ = []} (λ ()) (map just s) (of [ nothing ]) ok public
  open Elsewhere s at-root (ok-lane x₀) public using (from-there; to-there)

  -- The source where the notices read it.
  Source : EmissionSet A
  Source = enter (⟦ plain s ⟧ []) p₀

  a-value : ∀ {q a} → JoinT q (out (just a)) → Source q (out a)
  a-value x = go (value-of x)
    where
      go : ∀ {q a} → First q (out (just a)) ⊎ (Σ Pos λ u → Turn u × enter (F false) u q (out (just a))) → Source q (out a)
      go (inj₁ (map-out y , _))     = y
      go (inj₂ (_ , _ , on-out () , _))
