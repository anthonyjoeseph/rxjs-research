{-# OPTIONS --safe --guardedness #-}

-- WHAT A SUBTERM'S RECORD KEEPS OF A PAIR OUTSIDE IT (`Parts`):
-- `library.TableFair.PartsOf` at its own rows, map and puts.
module simultaneous.RelParts where

import Data.List as L
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)

open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; ending)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (module Elaborate)
open import library.Horizon using (Tag)
open import simultaneous.RelRecord using (Rel)
open import library.TableDen using (Maps)
open import library.TableKit using (TR)

open Elaborate {C = Timeline} ending using (IE)
open import library.TableFair using (PartsOf)

Parts : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {p p*}
      → Rel Sp P Q H H* p p* → ℕ → Pos → Pos → (Pos → Set) → Set₁
Parts Ψ ρ {P = P} R N = PartsOf Ψ ρ N (TR (P N)) (Rel.φ R N) (Rel.Put R N) (Rel.Late R N)
