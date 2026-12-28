{-# OPTIONS --safe --guardedness #-}

-- A SPIN'S RECORD (`spin-tab`): a `defer` cut at depth zero lists its
-- first rows, skips at the subscription's ticks, alike on both sides.
-- Each plain tick is imaged on the elaborated tick of its index; nothing
-- is put late.  Both overrun as they are subscribed, in one instant.
module simultaneous.TableSpin where

open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _+_; _≤_)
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
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (_⊣_)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.Listing using (spinRows)
open import simultaneous.BurstRest using (Both; both; burst-rest)
open import simultaneous.TableOf using (at-ix)
open import simultaneous.TableCorr using (Side; Corr; Rel; OkAt)
open import simultaneous.TableDen using (Maps; Aligned)
open import simultaneous.TableEnv using (Rest)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableKit using (TR; M; m-ss)
open import simultaneous.TakeCut using (inst-⊕)

open import simultaneous.SpinKit using (S; sp→; sp←; lastL; lastL-⊕)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The record

module SpinTab {A : Set} (p p* : Pos) where

  P : ℕ → Maybe (Tb.Listed A)
  P N = S (3 + N) p

  Q : ℕ → Maybe (Tb.Listed (IE A))
  Q N = S (3 + N) p*

  φ′ : ℕ → Pos → Pos
  φ′ _ k = p* ⊕ [ lastL k ]

  φ-ix : ∀ {N} i → φ′ N (p ⊕ [ ix i ]) ≡ p* ⊕ [ ix i ]
  φ-ix i = cong (λ l → p* ⊕ [ l ]) (lastL-⊕ p (ix i))

  Put′ : ℕ → Pos → Pos → Set
  Put′ _ _ _ = ⊥

  -- Every tick in the subscription's instant.
  same : ∀ {X : Set} {N q k} {e : Ev X} → TR (S N q) k e → instantOf k ≡ instantOf q
  same {q = q} x with sp→ x
  ... | i , _ , refl , _ = inst-⊕ q [ ix i ]

  corr′ : ∀ N → Corr p p* (φ′ N) (Put′ N) (λ _ → ⊥) (λ _ → ⊥) (TR (P N)) (TR (Q N))
  corr′ N = record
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
      row→′ : ∀ {k e} → TR (P N) k e → Unpinned e
            → ((Σ (Ev (IE A)) λ e′ → TR (Q N) (φ′ N k) e′ × M e e′) × ¬ ⊥) ⊎ (e ≡ skip × ⊥ × Corr.PutAt (corr′ N) k)
      row→′ x _ with sp→ x
      ... | i , lt , refl , refl = inj₁ ((skip , subst (λ z → TR (Q N) z skip) (sym (φ-ix {N} i)) (sp← lt) , m-ss {A}) , (λ ()))

      pin→′ : ∀ {k r} → TR (P N) k (pin r) → Corr.PinAt (corr′ N) k r
      pin→′ x with sp→ x
      ... | _ , _ , _ , ()

      shown←′ : ∀ {l e′} → TR (Q N) l e′ → Shown (One valuesOf) e′
              → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ′ N k × TR (P N) k e × Unpinned e × ¬ ⊥ × M e e′
      shown←′ y sh with sp→ y
      ... | _ , _ , _ , refl = ⊥-elim sh

      mono′ : ∀ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
      mono′ x x′ _ _ lt with sp→ x | sp→ x′
      ... | i , _ , refl , _ | j , _ , refl , _ = subst₂ _≺_ (sym (φ-ix {N} i)) (sym (φ-ix {N} j)) (ix-asc p* (ix-back p lt))

  rel′ : Side P p → Side Q p* → ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p ≤ tick p*) → Rel Sp P Q (λ _ → _≡ p) (λ _ → _≡ p*) p p*
  rel′ S S* {Sp} le = record
    { φ = φ′ ; Put = Put′ ; Late = λ _ _ → ⊥ ; Hd = λ _ _ → ⊥ ; corr = λ N → corr′ N
    ; side = S ; side* = S*
    ; over = λ { N refl → p , refl , le N }
    ; after-φ = λ {_} {k} _ _ _ → ≺→≼ {p*} {p* ⊕ [ lastL k ]} (≺-ext p* []) }

spin-tab : ∀ {A} p p* → Side {A} (λ N → just (spinRows (3 + N) p ⊣ false)) p → Side {IE A} (λ N → just (spinRows (3 + N) p* ⊣ false)) p*
         → ∀ {Sp} → (∀ N ⦃ _ : OkAt Sp N ⦄ → tick p ≤ tick p*) → Rel {A} Sp (λ N → just (spinRows (3 + N) p ⊣ false)) (λ N → just (spinRows (3 + N) p* ⊣ false)) (λ _ → _≡ p) (λ _ → _≡ p*) p p*
spin-tab p p* = SpinTab.rel′ p p*

-- THE SPIN'S ORDER FACTS: each tick a step of the subscription's burst,
-- imaged at the same step.
spin-order : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) p p* S S* {Sp} le
           → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ (spin-tab {A} p p* S S* {Sp} le)
spin-order {A = A} Ψ ρ p p* S S* {Sp} le = burst-rest p p* Ψ ρ (spin-tab p p* S S* le) (λ N x → rows N x) (λ _ ())
  where
    open SpinTab {A} p p* using (P; φ′; φ-ix)

    rows : ∀ N {k e} → TR (P N) k e → Both p p* k (φ′ N k)
    rows N x with sp→ x
    ... | i , _ , refl , _ = subst (Both p p* (p ⊕ [ ix i ])) (sym (φ-ix {N} i)) (both (at-ix i))
