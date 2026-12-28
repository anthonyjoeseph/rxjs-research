{-# OPTIONS --safe --guardedness #-}

-- WHAT NEVER OVERRUNS A CUT (`Still`): a program with no timeline of its
-- own, which defers nothing.  The
-- elaboration's own plumbing is all of this kind, so an elaborated
-- program overruns only where a child of the plain one does.
module simultaneous.OverStill where

open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fixed; fresh)
import quickcheck.Tabled as Tb
open import simultaneous.Overrun using (Over; outer; lane; source; body)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; reader)

Still : ∀ {Γ A} → Obs Timeline Γ A → Set
Still (cold (fixed m))  = ⊥
Still (cold (fresh f))  = ⊤
Still empty             = ⊤
Still (of xs)           = ⊤
Still (map f s)         = Still s
Still (scan f z s)      = Still s
Still (takeWhile i k s) = Still s
Still (flatMap op f s)  = Still s × (∀ a → Still (f a))
Still (connect s b)     = Still s × Still b
Still (connected i)     = ⊤
Still (defer l)         = ⊥

still : ∀ {Γ A} K n (o : Obs Timeline Γ A) (ρ : All Tb.Listed Γ) p → Still o → ∀ {b} → ¬ Over K n o ρ p b
still K n (cold (fresh f))  ρ p s ()
still K n empty             ρ p s ()
still K n (of xs)           ρ p s ()
still K n (map f o)         ρ p s v             = still K n o ρ p s v
still K n (scan f z o)      ρ p s v             = still K n o ρ p s v
still K n (takeWhile i k o) ρ p s v             = still K n o ρ p s v
still K n (flatMap op f o)  ρ p s (outer v)     = still K n o ρ p (proj₁ s) v
still K n (flatMap op f o)  ρ p s (lane {a = a} {s = q} _ v) = still K n (f a) ρ q (proj₂ s a) v
still K n (connect o b)     ρ p s (source v)    = still K n o ρ _ (proj₁ s) v
still K n (connect o b)     ρ p s (body {l} _ v) = still K n b _ _ (proj₂ s) v
still K n (connected i)     ρ p s ()

-- A hot's reader.
read-still : ∀ {Γ X} K n (o : Obs Timeline Γ (AIE X)) (ρ : All Tb.Listed Γ) p → Still o → ∀ {b} → ¬ Over K n (reader o) ρ p b
read-still K n o ρ p s = still K n (reader o) ρ p (s , λ a → tt , λ b → tt)
