{-# OPTIONS --guardedness #-}

-- A HOT'S READER READS ITS HOT'S ROWS (`OffHot`): each live row lies one
-- label under a live hot row, its image under the hot row's image, and
-- each put row so off a put hot row; or it is the end of a reader
-- subscribed past the hot's end, under the reader's own subscription on
-- both sides, its only row.
module simultaneous.HotOff where

open import Data.List using (List; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; last; sub; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Unpinned)
import quickcheck.Tabled as Tb
open import simultaneous.TableDen using (Maps)
open import simultaneous.TableFair using (Hid; Lanes; Live)
open import simultaneous.TablePos using (_⊕ˡ_; ψ)

-- Where a hot row lies, `h` imaged or put at `h*`: at its image where it
-- is live, and in the image's lanes where it is in the row's.
record Lies {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (h h* : Pos) : Set₁ where
  constructor lies
  field
    itself : ∀ {X} (i : X ∈ Γ) → Live Ψ ρ N i h → h* ≡ ψ (Ψ i N) h
    within : Lanes Ψ ρ N h h*
open Lies public

-- A row `y` and where it is shown or put, `m`, read off a hot row `C`
-- holds of: one label under it, and so off its image; or the reader's
-- only row, its own end.
data ReadAt {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N (C : Pos → Pos → Set) (Sole : Set) (q q* y m : Pos) : Set₁ where
  laned : ∀ {h h*} ws → C h h* → y ≡ h ⊕ [ sub q ] → m ≡ h* ⊕ˡ (sub q* ∷ ws) → Lies Ψ ρ N h h* → ReadAt Ψ ρ N C Sole q q* y m
  gone  : ∀ ws → Sole → y ≡ q ⊕ [ last ] → m ≡ q* ⊕ˡ ws → ReadAt Ψ ρ N C Sole q q* y m

-- A live hot row at its image, and a row at its put.
Shown : ∀ {Γ X} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → X ∈ Γ → Pos → Pos → Set
Shown Ψ ρ N i h m = Live Ψ ρ N i h × m ≡ ψ (Ψ i N) h

-- A table whose every row is its own end.
Lone : ∀ {X : Set} → EmissionSet X → Pos → Set
Lone t q = ∀ {y e} → t y e → y ≡ q ⊕ [ last ]

record OffHot {Γ X A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (i : X ∈ Γ) (N : ℕ) (q q* : Pos)
              (t : EmissionSet A) (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late : Pos → Set) : Set₁ where
  field
    rows : ∀ {y e} → t y e → Unpinned e → ¬ Late y → ReadAt Ψ ρ N (Shown Ψ ρ N i) (Lone t q) q q* y (φ y)
    puts : ∀ {y e m} → t y e → Put y m → ReadAt Ψ ρ N (Hid (lookup (ρ N) i) (Ψ i N)) (Lone t q) q q* y m
