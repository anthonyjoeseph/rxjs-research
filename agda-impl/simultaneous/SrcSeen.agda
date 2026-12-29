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
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; end; _≺_)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; asPut; _⊕ˡ_)
open import simultaneous.TableFair using (Fair; Parts)
open import simultaneous.TableDen using (Maps)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- The core's record `R` against its source's `S`, the core elaborated at
-- `c`, which reads the source, both subscribed under `p`.
record SrcSeen {Γ A B} (Ψ : Maps Γ) (ρ : All Table Γ) {P : Table B} {Q} {H H* : Pos → Set} {PO : Table A} {QO : Table (IE A)} {HO HO* : Pos → Set} {p s* c}
               (p* : Pos) (R : Rel P Q H H* p c) (S : Rel PO QO HO HO* p s*) : Set₁ where
  field
    -- a core end whose image is a read by the core is the source's end
    src-end   : ∀ {k m} → TR P k end → Rel.φ R k ≡ m ⊕ [ sub c ] → TR PO k end × m ≡ Rel.φ S k
    -- the core puts nothing at its end
    end-noput : ∀ {k l} → TR P k end → ¬ Rel.Put R k l
    -- the core's rows and puts from under a source end, and a source end
    -- and a source pin's put from under a core row
    end-below : ∀ {k} → TR PO k end → ∀ l ls h t
              → Parts Ψ ρ R (k ⊕ˡ (l ∷ ls)) (Rel.φ S k ⊕ˡ (h ∷ t)) (λ y → ¬ y ≡ k)
    below-end : ∀ {k y e} → TR PO k end → TR P y e → Unpinned e → ¬ Rel.Late R y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
              → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*)) asRow (k ⊕ˡ zs) (Rel.φ S k ⊕ˡ zs*)
    below-pin : ∀ {k r l′ y e} → TR PO k (pin r) → Rel.Put S k l′ → TR P y e → Unpinned e → ¬ Rel.Late R y → ¬ k ≡ y → ∀ l ls l* ls* zs zs*
              → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (Rel.φ R y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
    -- a source pin's connect past a core row's image is past the row
    pin-past  : ∀ {k r l′ p′ y e} → TR PO k (pin r) → Rel.Put S k l′ → TR QO l′ (pin p′) → TR P y e → Unpinned e → ¬ Rel.Late R y
              → Rel.φ R y ≺ p′ → y ≺ r
