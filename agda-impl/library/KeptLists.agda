{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS RUN IN TURN (`Kept`): a list of values' programs, each to its
-- end from one tick to the next, none hiding anything at a given tick.
module library.KeptLists where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Few; module Bounded; module Values; module Joining) renaming (After to Past)
open import denotation.Read using ([])
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Programs using (steady; Unbatched)
open import library.SameList using (later; Over)
open import library.SameList using ([])
open import library.ClearOf using (Clear)

-- These values' programs run to their ends in turn from tick `u`, the
-- last over by `w`, none hiding anything at tick `K`.
data Kept {A B : Set} (f : A → Unbatched steady [] B) (K : ℕ) : ℕ → List A → List (ℕ × B) → ℕ → Set where
  []  : ∀ {u} → Kept f K u [] [] u
  _∷_ : ∀ {u a as vs d bs w} → Over (f a) vs d × Clear (f a) (u + d) K → Kept f K (u + d) as bs w → Kept f K u (a ∷ as) (later u vs ++ bs) w

module _ {A B : Set} {f : A → Unbatched steady [] B} where

  kept-snoc : ∀ {K u as bs w a vs d} → Kept f K u as bs w → Over (f a) vs d → Clear (f a) (w + d) K → Kept f K u (as ∷ʳ a) (bs ++ later w vs) (w + d)
  kept-snoc {u = u} {vs = vs} [] ov cl = subst (λ z → Kept f _ _ _ z _) (++-identityʳ (later u vs)) ((ov , cl) ∷ [])
  kept-snoc (_∷_ {u} {vs = vs} {bs = bs} p ps) ov cl = subst (λ z → Kept f _ _ _ z _) (sym (++-assoc (later u vs) bs _)) (p ∷ kept-snoc ps ov cl)

  -- The last of them.
  kept-last : ∀ {K u} as {a bs w} → Kept f K u (as ∷ʳ a) bs w
            → Σ _ λ bs₀ → Σ ℕ λ w₀ → Σ _ λ vs → Σ ℕ λ d → Kept f K u as bs₀ w₀ × Over (f a) vs d × Clear (f a) (w₀ + d) K × w ≡ w₀ + d
  kept-last []       ((ov , cl) ∷ []) = _ , _ , _ , _ , [] , ov , cl , refl
  kept-last (_ ∷ as) (p ∷ ps)         = let (_ , w₀ , vs , d , qs , ov , cl , eq) = kept-last as ps in _ , w₀ , vs , d , p ∷ qs , ov , cl , eq

nonempty : ∀ {X : Set} (ys : List X) {y} → ys ++ [ y ] ≡ [] → ⊥
nonempty []      ()
nonempty (_ ∷ _) ()
