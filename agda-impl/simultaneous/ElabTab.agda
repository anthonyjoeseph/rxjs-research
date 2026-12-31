{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATION'S TABLES: a plain scope's image in the elaborated scope
-- (`Ren`), an elaborated program's cuts (`TabE`), those of a plain
-- program's elaboration (`Tab*`), and a hot's reader (`hotᴱ`).
module simultaneous.ElabTab where

open import Data.List using (List; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; ending)
import denotation.EmissionSet as ES
import denotation.Laws.Connect as Cn
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (_∷_)
import quickcheck.Tabled.Exact as Ex
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import simultaneous.SObs using (module Elaborate)
open import library.Listing using (listC)

open Elaborate {C = Timeline} ending using (IE; elab)

-- The elaboration's scope for a plain scope.
Ren : List Set → List Set → Set₁
Ren Γ Δ = ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ

-- One more binder in the elaboration's scope.
wk : ∀ {Γ Δ X} → Ren Γ Δ → Ren Γ (X ∷ Δ)
wk ρι j = there (ρι j)

TabE : ∀ {Δ A} → ℕ → Obs Timeline Δ (IE A) → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
TabE n e ρ* p N = listC (3 + N) n e (ρ* N) p

-- A hot's reader's program.
hotᴱ : ∀ {Γ Δ X} → Ren Γ Δ → X ∈ Γ → Obs Timeline Δ (IE X)
hotᴱ ρι i = connected (ρι (∈-map⁺ IE i))

Tab* : ∀ {Γ Δ A} → ℕ → Ren Γ Δ → Obs Timeline Γ A → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
Tab* n ρι o = TabE n (elab ρι o)
