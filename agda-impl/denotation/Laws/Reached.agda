{-# OPTIONS --safe --guardedness #-}

-- THE MEANING IS REACHED: up to a row with finitely many before it, every
-- approximant past their count agrees with the meaning.  An approximant
-- stops short at a cut `defer`, which shows nothing; with `m` rows before
-- a row, the `m`-th approximant has unfolded every `defer` they need.
module denotation.Laws.Reached where

open import Data.List using (length)
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (DenEnv; Few; enter; approx; ⟦_⟧)
open import denotation.Laws using (from)
open import denotation.Laws.Count using (ag-cnt)
open import denotation.Laws.Modulus using (AgreeTo)
open import denotation.Laws.Worlds using (Ok; Hots; InvEnv; ⊑-refl)

reached : ∀ {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → InvEnv (Hots ρ) ρ → ∀ p → Ok (Hots ρ) p
        → ∀ {q} → Few (enter (⟦ o ⟧ ρ) p) q
        → Σ ℕ λ N → ∀ m → N ≤ m → AgreeTo q (enter (⟦ o ⟧ ρ) p) (enter (approx m o ρ) p)
reached o ρ g p ok {q} (ks , h) =
  length ks , λ m le → ag-cnt (from m o ρ g p ok) q (inj₁ (ks , le , λ x kq → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (h x kq))))
