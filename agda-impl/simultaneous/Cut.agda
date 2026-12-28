{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM'S CUTS (`Cut`), and the scope a connect's body reads: its
-- source's hot, listed at the same cut, then the rest (`bodyρ`).
module simultaneous.Cut where

open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_,_; proj₁; proj₂)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Proper; _≼_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact using (proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.ListTR using (self-exact)
open import simultaneous.TablePos using (after-ok)

-- The cut at `N`: the listing at depth `N`, three rows deep at least.
Cut : ∀ {Γ A} → ℕ → Obs Timeline Γ A → (ℕ → All Tb.Listed Γ) → Pos → ℕ → EmissionSet A
Cut n o ρ p N = TR (listC (3 + N) n o (ρ N) p)

-- A connect's source, listed in full under the connect's second label.
srcL : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → Pos → ℕ → Tb.Listed A
srcL n s uρ p N = proj₁ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))

-- The scope a connect's body reads: the source's hot, then the rest.
bodyρ : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → Pos → ℕ → All Tb.Listed (A ∷ Γ)
bodyρ n s {ρ} uρ p N = hotOf (srcL n s uρ p N) ∷ ρ N

bodyU : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p → ∀ N → UncutEnv (bodyρ n s uρ p N)
bodyU n s uρ p N = proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , uρ N

-- A hot's rows are its source's proper rows.
hot-ex : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p N
       → Exact (hotOf (srcL n s uρ p N)) (Proper (Cut n s ρ (p ⊕ [ ix 1 ]) N))
hot-ex n s uρ p N = proper-exact (self-exact (proj₁ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ])))))
                                 (proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))))

-- Each lies past its source's subscription.
hot-after : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p {N y e}
          → Rows (hotOf (srcL n s uρ p N)) y e → (p ⊕ [ ix 1 ]) ≼ y
hot-after n s {ρ} uρ p {N} x = after-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]) (proj₁ (sound (hot-ex n s uρ p N) x))
