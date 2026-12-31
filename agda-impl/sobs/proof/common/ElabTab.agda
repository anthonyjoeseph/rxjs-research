{-# OPTIONS --safe --guardedness #-}

-- AN ELABORATED PROGRAM, whatever elaborated it: a plain scope's image in
-- its scope (`Ren`), a program in every such scope (`Elabs`), a flatMap's
-- parts (`FlatE`), a program's cuts (`TabE`), and a hot's reader (`hotᴱ`).
module sobs.proof.common.ElabTab where

open import Data.List using (List; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)

open import Tree using (Obs; Later; FlatOp; flatMap; connected)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline; ending)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (_∷_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Bool using (Bool; true; false)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import sobs.implementation.InstEmit using (IE)
open import sobs.implementation.Operators using (module Operators)

open import library.Listing using (listC)

open Operators {C = Timeline} ending using (blockˢ; begins; values)

-- The elaboration's scope for a plain scope.
Ren : List Set → List Set → Set₁
Ren Γ Δ = ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ

-- One more binder in the elaboration's scope.
wk : ∀ {Γ Δ X} → Ren Γ Δ → Ren Γ (X ∷ Δ)
wk ρι j = there (ρι j)

-- A program's elaboration, in every scope its own may be read into.
Elabs : List Set → Set → Set₁
Elabs Γ A = ∀ {Δ} → Ren Γ Δ → Obs Timeline Δ (IE A)

-- A deferred program's, likewise.
Laters : List Set → Set → Set₁
Laters Γ A = ∀ {Δ} → Ren Γ Δ → Later Timeline Δ (IE A)

-- A FLATMAP'S ELABORATED PARTS, whatever its children elaborate to: its
-- source's two lanes, the blocker first; each value's lane; and the
-- body's two, the source's begins first, then the flatMap over its
-- values.
record FlatE (Δ : List Set) (A B : Set) : Set₁ where
  field
    srcᵉ       : Bool → Obs Timeline (⊤ ∷ Δ) (IE A)
    laneᵉ      : A → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
    outᵉ       : FlatOp → Bool → Obs Timeline (IE A ∷ ⊤ ∷ Δ) (IE B)
    src-block  : srcᵉ true ≡ blockˢ
    out-begins : ∀ op → outᵉ op true ≡ begins
    out-flat   : ∀ op → outᵉ op false ≡ flatMap op laneᵉ values

TabE : ∀ {Δ A} → ℕ → Obs Timeline Δ (IE A) → (ℕ → All Tb.Listed Δ) → Pos → ℕ → Maybe (Tb.Listed (IE A))
TabE n e ρ* p N = listC (3 + N) n e (ρ* N) p

-- A hot's reader's program.
hotᴱ : ∀ {Γ Δ X} → Ren Γ Δ → X ∈ Γ → Obs Timeline Δ (IE X)
hotᴱ ρι i = connected (ρι (∈-map⁺ IE i))
