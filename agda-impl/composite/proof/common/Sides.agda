{-# OPTIONS --safe --guardedness #-}

-- THE TWO LANES OF `merge s t`, subscribed anywhere, over any lawful
-- hots: a value of the merge is a value of one of them, and the merge is
-- done where both are.
module composite.proof.common.Sides where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (of)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.EmissionSet using (Ev; out; end; at-out; on-out; at-end; _≼_; Ended; LaneOf; DenEnv; enter; ⟦_⟧; module Joining)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import denotation.Laws.Worlds using (Ok; Hots; GoodEnv)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (module Joined; val-end)

module Sides {Γ : List Set} {A : Set} {ρ : DenEnv Γ} (g : GoodEnv ρ) (s t : Unbatched Γ A) {p : Pos} (ok : Ok (Hots ρ) p) where
  q₀ q₁ e₀ p₀ p₁ : Pos
  q₀ = p ⊕ [ ix 0 ]
  q₁ = p ⊕ [ ix 1 ]
  e₀ = p ⊕ [ last ]
  p₀ = q₀ ⊕ [ ix 1 ]
  p₁ = q₁ ⊕ [ ix 1 ]

  pick : Bool → Unbatched Γ A
  pick b = if b then s else t

  src : Unbatched Γ Bool
  src = of (true ∷ false ∷ [])

  open Joined {ρ = ρ} g (λ b → plain (pick b)) (plain src) ok public

  x₀ : o q₀ (out true)
  x₀ = at-out , of-reach p 0 _ {e = out true}

  x₁ : o q₁ (out false)
  x₁ = on-out at-out , of-reach p 0 _ {e = out false}

  y₀ : o e₀ end
  y₀ = on-out (on-out at-end) , of-reach p 0 _ {e = end}

  ok₀ : Ok (Hots ρ) p₀
  ok₀ = ok-lane x₀
  ok₁ : Ok (Hots ρ) p₁
  ok₁ = ok-lane x₁

  S T : Pos → Ev A → Set
  S = enter (⟦ plain s ⟧ ρ) p₀
  T = enter (⟦ plain t ⟧ ρ) p₁

  -- Each value, and what a value of the source is.
  split : ∀ {q b} → o q (out b) → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false)
  split (at-out , _)                 = inj₁ (refl , refl)
  split (on-out at-out , _)          = inj₂ (refl , refl)
  split (on-out (on-out ()) , _)

  -- A value of the merge is one of a slot's.
  from-slot : ∀ {k a} → JoinT k (out a) → S k (out a) ⊎ T k (out a)
  from-slot (Joining.lane x _ (l , _) _ _) with split x
  ... | inj₁ (refl , refl) = inj₁ l
  ... | inj₂ (refl , refl) = inj₂ l
  from-slot (Joining.run () _)

  of-left : ∀ {k a} → S k (out a) → JoinT k (out a)
  of-left y = J.lane x₀ tt (past x₀ y) (λ ()) tt

  of-right : ∀ {k a} → T k (out a) → JoinT k (out a)
  of-right y = J.lane x₁ tt (past x₁ y) (λ ()) tt

  -- The merge is done where all three parts are.
  parts : ∀ {c} → Done c → Ended S c × Ended T c
  parts {c} ((e , y , le) , h) = part x₀ , part x₁
    where
      part : ∀ {q b} → o q (out b) → Ended (enter (⟦ plain (pick b) ⟧ ρ) (q ⊕ [ ix 1 ])) c
      part {q} x = let (d , (z , _) , dc) = h x tt (≺-≼-≺ {q} {e} {c} (val-end io x y) le) (λ ()) in d , z , dc

  whole-done : ∀ {c} → e₀ ≼ c → Ended S c → Ended T c → Done c
  whole-done {c} le (d , y , dc) (d′ , y′ , dc′) = (e₀ , y₀ , le) , λ x _ _ _ → by x
    where
      by : ∀ {q b} → o q (out b) → Ended (LaneOf F q b) c
      by x with split x
      ... | inj₁ (refl , refl) = d , past x₀ y , dc
      ... | inj₂ (refl , refl) = d′ , past x₁ y′ , dc′
