{-# OPTIONS --safe --guardedness #-}

-- WHAT A JOINER'S CORE TELLS OF ITS SOURCE'S OWN ROWS (`SrcSeen`), past
-- what its record says of the core's.  Two rows of the source's outlive
-- the core: its end, where the core ends on it, and its pins.  An
-- elaborated flatMap shows either one past the core, under the source's
-- image or put and not the core's, so what subscribes there, and what
-- sees it, is asked of the source's record here rather than the core's.
module simultaneous.SrcSeen where

open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Data.Sum using (inj₁)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; pin; end; _≺_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag)
open import simultaneous.HorizonCorr using (module Inter; module SubX)
open import simultaneous.OwnRows using (Own; OwnPut; _∪²_)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; asPut; asRoot; _⊕ˡ_)
open import simultaneous.TableFair using (EnvCut; Fair; BdFair; Parts)
open import simultaneous.TableDen using (Maps)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A SOURCE'S PINS SHOWN PAST THE CORE: each one label under the source's
-- put, on an elaborated row of the source's.
SrcShown : ∀ {A X : Set} → EmissionSet A → EmissionSet X → (Pos → Pos → Set) → Pos → Pos → Set
SrcShown {X = X} L L* Put k l = (Σ Pos λ r → L k (pin r)) × (Σ Pos λ l′ → Put k l′ × l ≡ l′ ⊕ [ ix 0 ] × Σ (Ev X) λ e → L* l′ e)

-- A correspondence ordering those too orders the rest.
fewer : ∀ {ℓ : Level} {Row φ Puts More} {Bd Bd* : Pos → Tag → Set} {X : Pos → Pos → Set ℓ}
      → Inter.BCorrX Row φ (Puts ∪² More) Bd Bd* X → Inter.BCorrX Row φ Puts Bd Bd* X
fewer = SubX.restrict (λ r → r) inj₁ (λ b → b) (λ b → b) (λ b → b) (λ b → b)

-- A pair seen as a creator from whatever subscribes under one of the
-- source's ends.
EndSees : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) → EmissionSet A → (Pos → Pos) → Pos → Pos → Set₁
EndSees Ψ ρ N L σ z z* = ∀ {k} → L k end → ∀ l ls h t → Fair Ψ ρ N (k ⊕ˡ (l ∷ ls)) (σ k ⊕ˡ (h ∷ t)) asRoot z z*

-- The core's record `R` against its source's `S`, the core elaborated at
-- `c`, which reads the source, both subscribed under `p`.
record SrcSeen {Γ A B} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed B)} {Q} {H H* : ℕ → Pos → Set} {PO : ℕ → Maybe (Tb.Listed A)} {QO : ℕ → Maybe (Tb.Listed (IE A))} {HO HO* : ℕ → Pos → Set} {p s* c}
               (p* : Pos) (R : Rel Sp P Q H H* p c) (S : Rel Sp PO QO HO HO* p s*) : Set₁ where
  field
    -- a core end whose image is a read by the core is the source's end
    src-end   : ∀ N ⦃ _ : OkAt Sp N ⦄ {k m} → TR (P N) k end → Rel.φ R N k ≡ m ⊕ [ sub c ] → TR (PO N) k end × m ≡ Rel.φ S N k
    -- the core puts nothing at its end
    end-noput : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → TR (P N) k end → ¬ Rel.Put R N k l
    -- the core's rows and puts from under a source end, and a source end
    -- and a source pin's put from under a core row
    end-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → TR (PO N) k end → ∀ l ls h t
              → Parts Ψ ρ R N (k ⊕ˡ (l ∷ ls)) (Rel.φ S N k ⊕ˡ (h ∷ t)) (λ y → ¬ y ≡ k)
    below-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k y e} → TR (PO N) k end → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
              → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ zs) (Rel.φ S N k ⊕ˡ zs*)
    below-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ y e} → TR (PO N) k (pin r) → Rel.Put S N k l′ → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
              → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
    -- a source pin's connect past a core row's image is past the row
    pin-past  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ p′ y e} → TR (PO N) k (pin r) → Rel.Put S N k l′ → TR (QO N) l′ (pin p′) → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y
              → Rel.φ R N y ≺ p′ → y ≺ r
    -- the core's boundary pairs seen as creators under a source end too,
    -- and ordering the source's pins as shown past the core
    bcorr-end : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N) ∪² SrcShown (TR (PO N)) (TR (QO N)) (Rel.Put S N)) (Rel.Bd R N) (Rel.Bd* R N)
                  (λ z z* → (EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (P N)) (Rel.φ R N) (Rel.Late R N) z z*) × EndSees Ψ ρ N (TR (PO N)) (Rel.φ S N) z z*)

-- THE PAIRS A LAYER CARRIES OUT: its boundaries' cut alike, seen as its
-- rows are, and ordering the source's pins as shown past the core.
Carried : ∀ {Γ A B} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed B)} {Q} {H H* : ℕ → Pos → Set} {PO : ℕ → Maybe (Tb.Listed A)} {QO : ℕ → Maybe (Tb.Listed (IE A))} {HO HO* : ℕ → Pos → Set} {q s* c}
          (p p* : Pos) (R : Rel Sp P Q H H* q c) (S : Rel Sp PO QO HO HO* q s*) → ℕ → Set₁
Carried Ψ ρ {P = P} {PO = PO} {QO} p p* R S N =
  Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N) ∪² SrcShown (TR (PO N)) (TR (QO N)) (Rel.Put S N)) (Rel.Bd R N) (Rel.Bd* R N)
    (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (P N)) (Rel.φ R N) (Rel.Late R N) z z*)
