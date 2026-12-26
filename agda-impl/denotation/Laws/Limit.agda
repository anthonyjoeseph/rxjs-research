{-# OPTIONS --safe --guardedness #-}

-- THE INFINITE CASE, ONCE.  An emission set is a LIMIT of stages when up
-- to any position with finitely many rows before it every late enough
-- stage agrees with it (`Limit`).  A run is the limit of its finite
-- cuts, a meaning of its approximants, and of its finite cuts too.
--
-- So a proof about a run is written over a stage: a property read off
-- the rows up to a position (`Local`) that every stage has where it
-- agrees with the limit is the limit's (`transfer`).  Where the stages
-- are finite cuts, it is a proof over finite lists.
--
-- A proof about two runs takes a stage late enough for both: what holds
-- eventually of each holds eventually of the two (`both`), whichever
-- settles first.
module denotation.Laws.Limit where

open import Data.Nat using (ℕ; _≤_; _⊔_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ; _×_; _,_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (EmissionSet; Few)
open import denotation.Laws.Modulus using (AgreeTo)

-- At every late enough stage.
Eventually : (ℕ → Set) → Set
Eventually P = Σ ℕ λ N → ∀ m → N ≤ m → P m

both : ∀ {P Q : ℕ → Set} → Eventually P → Eventually Q → Eventually λ m → P m × Q m
both (N₁ , p) (N₂ , q) = N₁ ⊔ N₂ , λ m le → p m (≤-trans (m≤m⊔n N₁ N₂) le) , q m (≤-trans (m≤n⊔m N₁ N₂) le)

-- What follows at any such stage, follows.
at-stage : ∀ {P : ℕ → Set} {Z : Set} → Eventually P → (∀ m → P m → Z) → Z
at-stage (N , p) f = f N (p N ≤-refl)

Limit : ∀ {A} → (ℕ → EmissionSet A) → EmissionSet A → Set
Limit c t = ∀ {q} → Few t q → Eventually λ m → AgreeTo q t (c m)

-- Read off the rows up to a position.
Local : ∀ {A} → (EmissionSet A → Pos → Set) → Set₁
Local {A} S = ∀ {t t′ : EmissionSet A} {q} → AgreeTo q t t′ → S t′ q → S t q

transfer : ∀ {A} {c : ℕ → EmissionSet A} {t S} → Limit c t → Local S
         → ∀ {q} → (∀ m → AgreeTo q t (c m) → S (c m) q) → Few t q → S t q
transfer lim loc h fw = at-stage (lim fw) λ m ag → loc ag (h m ag)
