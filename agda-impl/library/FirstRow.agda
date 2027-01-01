{-# OPTIONS --safe --guardedness #-}

-- THE FIRST ROW OF AN INSTANT in a list of rows, or that it has none
-- (`first?`).
module library.FirstRow where

import Data.List as L
open import Data.Fin using () renaming (zero to fzero; suc to fsuc)
import quickcheck.Tabled as Tb
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_; yes; no)
open import denotation.Position using (Pos; Instant; _≟ⁱ_)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; Unpinned; _≼_)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-refl; ≼-or-≻; ≺→≼)
open import library.Readings using (instantOf)

-- THE FIRST UNPINNED ROW OF AN INSTANT, where there is one.
First : ∀ {X : Set} → L.List (Pos × Ev X) → Instant → Set
First {X} xs i = Σ Pos λ k₀ → Σ (Ev X) λ e₀ → (k₀ , e₀) ∈ xs × Unpinned e₀ × instantOf k₀ ≡ i
               × (∀ {k e} → (k , e) ∈ xs → Unpinned e → instantOf k ≡ i → k₀ ≼ k)

unpinned? : ∀ {X : Set} (e : Ev X) → Unpinned e ⊎ ¬ Unpinned e
unpinned? (out _) = inj₁ tt
unpinned? skip    = inj₁ tt
unpinned? end     = inj₁ tt
unpinned? (pin _) = inj₂ λ ()

first? : ∀ {X : Set} (xs : L.List (Pos × Ev X)) i → First xs i ⊎ (∀ {k e} → (k , e) ∈ xs → Unpinned e → ¬ instantOf k ≡ i)
first? [] i = inj₂ λ ()
first? ((c , e) ∷ xs) i with first? xs i | unpinned? e | instantOf c ≟ⁱ i
... | inj₂ n | inj₂ pd | _      = inj₂ λ { (here refl) un _ → pd un ; (there m) → n m }
... | inj₂ n | inj₁ _  | no ne  = inj₂ λ { (here refl) _ → ne ; (there m) → n m }
... | inj₂ n | inj₁ un | yes eq = inj₁ (c , e , here refl , un , eq , λ { (here refl) _ _ → ≼-refl {c} ; (there m) u q → ⊥-elim (n m u q) })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₂ pd | _     = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) u _ → ⊥-elim (pd u) ; (there m) → le m })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₁ _  | no ne = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) _ q → ⊥-elim (ne q) ; (there m) → le m })
... | inj₁ (k₀ , e₀ , m₀ , un₀ , eq₀ , le) | inj₁ un | yes eq with ≼-or-≻ k₀ c
...   | inj₁ kc = inj₁ (k₀ , e₀ , there m₀ , un₀ , eq₀ , λ { (here refl) _ _ → kc ; (there m) → le m })
...   | inj₂ ck = inj₁ (c , e , here refl , un , eq , λ { (here refl) _ _ → ≼-refl {c} ; {k} (there m) u q → ≺→≼ {c} {k} (≺-≼-≺ {c} {k₀} {k} ck (le m u q)) })
