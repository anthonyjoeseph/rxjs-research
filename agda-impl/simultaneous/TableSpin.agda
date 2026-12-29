{-# OPTIONS --safe --guardedness #-}

-- A SPIN'S RECORD (`spin-tab`): a `defer` cut at depth zero lists its
-- first rows, skips at the subscription's ticks, alike on both sides.
-- Each plain tick is imaged on the elaborated tick of its index; nothing
-- is put late.  Both overrun as they are subscribed, in one instant.
module simultaneous.TableSpin where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; tick; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; pin; Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext)
open import denotation.Laws.Cut using (ix-asc; ix-back)
open import quickcheck.Tabled using (Table)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.Listing using (spinRows)
open import simultaneous.BurstRest using (Both; both; burst-rest)
open import simultaneous.TableOf using (at-ix)
open import simultaneous.TableCorr using (Side; Corr; Rel)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableEnv using (Rest)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableKit using (TR; M; m-ss)
open import simultaneous.TakeCut using (inst-⊕)

open import simultaneous.SpinKit using (S; sp→; sp←; lastL; lastL-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The record

module SpinTab {A : Set} (K : ℕ) (p p* : Pos) where

  P : Table A
  P = S K p

  Q : Table (IE A)
  Q = S K p*

  φ′ : Pos → Pos
  φ′ k = p* ⊕ [ lastL k ]

  φ-ix : ∀ i → φ′ (p ⊕ [ ix i ]) ≡ p* ⊕ [ ix i ]
  φ-ix i = cong (λ l → p* ⊕ [ l ]) (lastL-⊕ p (ix i))

  Put′ : Pos → Pos → Set
  Put′ _ _ = ⊥

  -- Every tick in the subscription's instant.
  same : ∀ {X : Set} {q k} {e : Ev X} → TR (S K q) k e → instantOf k ≡ instantOf q
  same {q = q} x with sp→ x
  ... | i , _ , refl , _ = inst-⊕ q [ ix i ]

  corr′ : Corr p p* φ′ Put′ (λ _ → ⊥) (λ _ → ⊥) (TR P) (TR Q)
  corr′ = record
    { row→ = row→′
    ; late-put = λ ()
    ; pin→ = pin→′
    ; put-before = λ _ ()
    ; pin-before = λ _ ()
    ; shown← = shown←′
    ; place = λ y _ → inj₁ (inj₁ (same y))
    ; mono = λ x x′ un un′ _ _ → mono′ x x′ un un′
    ; inst = λ {k} {k′} x x′ _ _ _ _ →
        mk⇔ (λ _ → trans (same x) (sym (same x′)))
            (λ _ → trans (inst-⊕ p* [ lastL k ]) (sym (inst-⊕ p* [ lastL k′ ])))
    ; home = λ {k} x _ _ → mk⇔ (λ _ → same x) (λ _ → inst-⊕ p* [ lastL k ]) }
    where
      row→′ : ∀ {k e} → TR P k e → Unpinned e
            → ((Σ (Ev (IE A)) λ e′ → TR Q (φ′ k) e′ × M e e′) × ¬ ⊥) ⊎ (e ≡ skip × ⊥ × Corr.PutAt corr′ k)
      row→′ x _ with sp→ x
      ... | i , lt , refl , refl = inj₁ ((skip , subst (λ z → TR Q z skip) (sym (φ-ix i)) (sp← lt) , m-ss {A}) , (λ ()))

      pin→′ : ∀ {k r} → TR P k (pin r) → Corr.PinAt corr′ k r
      pin→′ x with sp→ x
      ... | _ , _ , _ , ()

      shown←′ : ∀ {l e′} → TR Q l e′ → Shown (One valuesOf) e′
              → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ k × TR P k e × Unpinned e × ¬ ⊥ × M e e′
      shown←′ y sh with sp→ y
      ... | _ , _ , _ , refl = ⊥-elim sh

      mono′ : ∀ {k k′ e e′} → TR P k e → TR P k′ e′ → Unpinned e → Unpinned e′ → k ≺ k′ → φ′ k ≺ φ′ k′
      mono′ x x′ _ _ lt with sp→ x | sp→ x′
      ... | i , _ , refl , _ | j , _ , refl , _ = subst₂ _≺_ (sym (φ-ix i)) (sym (φ-ix j)) (ix-asc p* (ix-back p lt))

  rel′ : Side P p → Side Q p* → (tick p ≤ tick p*) → Rel P Q (_≡ p) (_≡ p*) p p*
  rel′ S S* le = record
    { φ = φ′ ; Put = Put′ ; Late = λ _ → ⊥ ; Hd = λ _ → ⊥ ; corr = corr′
    ; side = S ; side* = S*
    ; over = λ { refl → p , refl , le }
    ; after-φ = λ {k} _ _ _ → ≺→≼ {p*} {p* ⊕ [ lastL k ]} (≺-ext p* []) }

spin-tab : ∀ {A} K p p* → Side {A} (spinRows K p) p → Side {IE A} (spinRows K p*) p*
         → (tick p ≤ tick p*) → Rel {A} (spinRows K p) (spinRows K p*) (_≡ p) (_≡ p*) p p*
spin-tab K p p* = SpinTab.rel′ K p p*

-- THE SPIN'S ORDER FACTS: each tick a step of the subscription's burst,
-- imaged at the same step.
spin-order : ∀ {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) K p p* S S* le
           → Aligned Ψ ρ p p* → LinkedOn Ψ ρ p p* → Rest Ψ ρ (spin-tab {A} K p p* S S* le)
spin-order {A = A} Ψ ρ K p p* S S* le = burst-rest p p* Ψ ρ (spin-tab K p p* S S* le) (λ x → rows x) (λ ())
  where
    open SpinTab {A} K p p* using (P; φ′; φ-ix)

    rows : ∀ {k e} → TR P k e → Both p p* k (φ′ k)
    rows x with sp→ x
    ... | i , _ , refl , _ = subst (Both p p* (p ⊕ [ ix i ])) (sym (φ-ix i)) (both (at-ix i))
