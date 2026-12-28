{-# OPTIONS --safe --guardedness #-}

-- WHAT NEVER OVERRUNS A CUT THREE ROWS DEEP (`Still`): a program whose
-- every leaf stops within three rows and which defers nothing.  The
-- elaboration's own plumbing is all of this kind, so an elaborated
-- program overruns only where a child of the plain one does.
module simultaneous.OverStill where

open import Data.Empty using (⊥)
open import Data.List using (List; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
import quickcheck.Tabled as Tb
open import simultaneous.InstEmit using (InstEmit)
open import simultaneous.Overrun using (Over; Beyond; outer; lane; source; body)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; reader)

Still : ∀ {Γ A} → Obs Timeline Γ A → Set
Still (cold c)          = ∀ {p b} → ¬ Beyond 3 c p b
Still empty             = ⊤
Still (of xs)           = ⊤
Still (map f s)         = Still s
Still (scan f z s)      = Still s
Still (takeWhile i k s) = Still s
Still (flatMap op f s)  = Still s × (∀ a → Still (f a))
Still (connect s b)     = Still s × Still b
Still (connected i)     = ⊤
Still (defer l)         = ⊥

still : ∀ {Γ A} K n (o : Obs Timeline Γ A) (ρ : All Tb.Listed Γ) p → 3 ≤ K → Still o → ∀ {b} → ¬ Over K n o ρ p b
still K n (cold c)          ρ p le s (e , x , d)   = s (e , x , ≤-trans le d)
still K n empty             ρ p le s ()
still K n (of xs)           ρ p le s ()
still K n (map f o)         ρ p le s v             = still K n o ρ p le s v
still K n (scan f z o)      ρ p le s v             = still K n o ρ p le s v
still K n (takeWhile i k o) ρ p le s v             = still K n o ρ p le s v
still K n (flatMap op f o)  ρ p le s (outer v)     = still K n o ρ p le (proj₁ s) v
still K n (flatMap op f o)  ρ p le s (lane {a = a} {s = q} _ v) = still K n (f a) ρ q le (proj₂ s a) v
still K n (connect o b)     ρ p le s (source v)    = still K n o ρ _ le (proj₁ s) v
still K n (connect o b)     ρ p le s (body {l} _ v) = still K n b _ _ le (proj₂ s) v
still K n (connected i)     ρ p le s ()

-- A hot's reader.
read-still : ∀ {Γ X} K n (o : Obs Timeline Γ (AIE X)) (ρ : All Tb.Listed Γ) p → 3 ≤ K → Still o → ∀ {b} → ¬ Over K n (reader o) ρ p b
read-still K n o ρ p le s = still K n (reader o) ρ p le (s , λ a → tt , λ b → tt)
