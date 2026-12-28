{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATED COLD OVERRUNS where the cold itself does, subscribed at
-- `c₀` (`cold-over`): every other leaf of the plumbing is written out in
-- full, and a minted name's cold is over within two rows.
module simultaneous.ColdOver where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_; _≤_; s≤s)
open import Data.Nat.Properties using (m≤m+n)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import denotation.Position using (Pos; _≟ᵖ_; root)
open import denotation.Events using (Timeline; From; fixed; fresh; start; timelineAt)
open import denotation.EmissionSet using (InE; at-out; at-skip; at-end; on-out; on-skip)
open import denotation.Laws.ColdInv using (depth)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (Tag; val; cdone; tick; lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (o₀; of2)
open import simultaneous.ColdRows using (module At)
open import simultaneous.ColdCat using (module Cat)
open import simultaneous.Overrun using (Over; Beyond; outer; lane)
open import simultaneous.OverStill using (Still; still)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (coldˢ; render)

private
  mint-deep : ∀ {q b e} (x : InE (start q (timelineAt (fresh (λ p → p)) q)) b e) → 3 ≤ depth x → ⊥
  mint-deep at-out                    ()
  mint-deep (on-out at-skip)          (s≤s ())
  mint-deep (on-out (on-skip at-end)) (s≤s (s≤s ()))

  render-still : ∀ {A : Set} {Γ : List Set} (x : Bool × Tag A) → Still (render {Γ} x)
  render-still (false , val _) = tt
  render-still (true , val _)  = (λ { (_ , x , d) → mint-deep x d }) , (λ _ → tt)
  render-still (true , cdone)  = λ { (_ , x , d) → mint-deep x d }
  render-still (false , cdone) = tt
  render-still (false , tick)  = tt
  render-still (true , tick)   = tt

module _ {A : Set} (n N : ℕ) {Δ : List Set} (ρ : All Tb.Listed Δ) (uρ : UncutEnv ρ) (m : From A 0) (P : Pos) where
  open At {A} P using (C₀; c₀)
  private module C = Cat (3 + N) n ρ uρ m P

  cold-over : ∀ {b} → Over (3 + N) n (coldˢ (fixed m)) ρ P b → Beyond (3 + N) (fixed m) c₀ b
  cold-over (lane {a = x} _ v) = ⊥-elim (still (3 + N) n (render x) ρ _ (m≤m+n 3 N) (render-still x) v)
  cold-over (outer (outer ()))
  cold-over (outer (lane {a = false} _ ()))
  cold-over (outer (lane {a = true} (x , refl) v)) with Equivalence.to (of2 (3 + N) n true false {ρ = ρ} P) x
  ... | o₀ = cat v
    where
      cat : ∀ {b} → Over (3 + N) n C.catted ρ C₀ b → Beyond (3 + N) (fixed m) c₀ b
      cat (outer ())
      cat (lane {a = false} _ ())
      cat (lane {a = true} (_ , su) y) with C.cold-sub→ su
      ... | refl = y
