{-# OPTIONS --safe --guardedness #-}

-- WHAT WOULD STAND WHERE `Rel.bcorr` STANDS (`Hangs`): facts of each
-- side's cuts alone, and of the pair only that a settled row and a
-- settled row's placement lie before each elaborated hang.  From it, what
-- the root and `rel-pull` read off the matching for a value: a settled
-- row's image is settled (`clear→`), a value whose image is settled is
-- settled (`clear←-val`), and a deeper cut's value before the elaborated
-- hangs is the shallower's, settled there (`pull-val`).
module scratch.Target where

open import Data.Empty using (⊥)
open import Data.List using (_∷_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _≟ᵖ_; root; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; pin; Unpinned; _≺_)
open import denotation.Laws.Worlds using (_⊑_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.TableCorr using (Rel; OkAt; Corr; Stable)
open import simultaneous.TableKit using (TR)
open import scratch.NextRow using (Next; PutSame; module Back)
open import scratch.LeafSim using (module Terminates)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

record Hangs {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
             (R : Rel Sp P Q H H* s s*) : Set where
  open Rel R
  private
    module HP = Cuts (λ M → TR (P M)) H
    module HQ = Cuts (λ M → TR (Q M)) H*
  field
    -- each side alone
    next      : Next (λ M → TR (P M)) H
    next*     : Next (λ M → TR (Q M)) H*
    off-row   : ∀ {N b g y e} → H N b g → TR (P N) y e → ¬ b ⊑ y
    off-pin   : ∀ {N N′ b g y r} → H N b g → TR (P N′) y (pin r) → ¬ b ⊑ r
    xflat     : ∀ {N N′ y e l ys e′} → TR (P N) y e → TR (P N′) (y ⊕ (l ∷ ys)) e′ → ⊥
    xgap      : ∀ {N N′ b g y e l ys} → H N b g → TR (P N′) y e → b ≡ y ⊕ (l ∷ ys) → ⊥
    -- the pair, across cuts
    put-same  : PutSame R
    put-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l v a} → TR (P N) k e → Put N k l → TR (P N) v (out a) → v ≺ k → φ N v ≺ l
    -- the pair, plain to elaborated
    ahead     : ∀ {N N′ b* g*} ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ (le : N ≤ N′) → H* N b* g* → Terminates.Ahead R le b*
    ahead-put : ∀ {N b* g* k e l} ⦃ _ : OkAt Sp N ⦄ → H* N b* g* → TR (P N) k e → Put N k l → HP.Clear N k → l ≺ b*
    -- the pair, elaborated to plain, for a row that shows nothing
    skip-back : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k skip → ¬ Late N k → HQ.Clear N (φ N k) → HP.Clear N k
    -- a run that halts
    none      : ∀ {N} ⦃ _ : OkAt Sp N ⦄ → (∀ {b g} → ¬ H N b g) → ∀ {b* g*} → ¬ H* N b* g*

module Use {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
           (R : Rel Sp P Q H H* s s*) (G : Hangs R) where
  open Rel R
  open Hangs G
  module HP = Cuts (λ M → TR (P M)) H
  module HQ = Cuts (λ M → TR (Q M)) H*

  clear→ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late N k → HP.Clear N k → HQ.Clear N (φ N k)
  clear→ x un nl cl bd* = ahead ≤-refl bd* x x un nl cl

  clear←-val : ∀ {N N′ k a} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N < N′ → TR (P N) k (out a) → HQ.Clear N (φ N k) → HP.Clear N k
  clear←-val {N} lt x cl* with Corr.row→ (corr N) x tt
  ... | inj₁ ((e′ , y , m) , nl) with proj₁ m tt
  ...   | v , refl , rd = Back.clear-back R lt next (λ {b} {g} → off-row {b = b} {g}) (λ {b} {g} → off-pin {b = b} {g}) x tt nl y (_ , rd) cl*

  pull-val : ∀ {N N′ k a} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N < N′ → TR (P N′) k (out a) → ¬ Late N′ k → HQ.Clear N (φ N′ k)
           → TR (P N) k (out a) × ¬ Late N k × φ N k ≡ φ N′ k × HP.Clear N k
  pull-val lt x nl cl* =
    let (x₀ , nl₀ , eq) = Stable.pull stable (<⇒≤ lt) x tt nl cl*
    in x₀ , nl₀ , eq , clear←-val lt x₀ (subst (HQ.Clear _) (sym eq) cl*)
