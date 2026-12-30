{-# OPTIONS --safe --guardedness #-}

-- A CORRESPONDENCE GROWN BY PINS ON BOTH SIDES (`PinGrow`): the plain run
-- gains the pins a source shows, the elaborated one those pins' marks and
-- others that show nothing.  A pin gained is put where the source's
-- connect marks it, and homed at a row of the plain run's in its instant;
-- every other fact is the smaller run's.
module simultaneous.PinGrow where

open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; out; skip; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-trans)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Attribution using (Live; One; Shown)
open import simultaneous.LayerGrow using (PlacedRow)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableCorr using (Corr; Muted)
open import simultaneous.TableKit using (M)

open Elaborate {C = Timeline} ending using (IE)

module PinGrow {A : Set} {s s* s*′ : Pos} {φ : Pos → Pos} {Put : Pos → Pos → Set} {Late Hd : Pos → Set}
  {Pd P : EmissionSet A} {L* K* : EmissionSet (IE A)} (C : Corr s s* φ Put Late Hd Pd L*)
  (sub : ∀ {k e} → Pd k e → P k e) (keep : ∀ {k e} → P k e → Unpinned e → Pd k e) (func : ∀ {k e e′} → P k e → P k e′ → e ≡ e′)
  (SrcPut : Pos → Pos → Set) where

  private
    module C = Corr C

  -- The smaller run's puts, and a gained pin's.
  Put⁺ : Pos → Pos → Set
  Put⁺ k l = (Put k l × Σ (Ev A) λ e₀ → Pd k e₀) ⊎ SrcPut k l

  Late⁺ : Pos → Set
  Late⁺ k = (Σ (Ev A) λ e → Pd k e) × Late k

  nl-keep : ∀ {k e} → P k e → Unpinned e → ¬ Late⁺ k → ¬ Late k
  nl-keep x u nl lt = nl ((_ , keep x u) , lt)

  Imaged : Pos → Ev A → Set
  Imaged k e = Σ (Ev (IE A)) λ e′ → K* (φ k) e′ × M e e′

  Homed : Pos → Set
  Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → P k₀ e₀ × Unpinned e₀ × ¬ Late⁺ k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  PutAt : Pos → Set
  PutAt k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → K* l e′ × Put⁺ k l) × Homed k

  PinPut : Pos → Pos → Set
  PinPut k r = Σ Pos λ l → Σ Pos λ p′ → K* l (pin p′) × SrcPut k l × (∀ {k₀ a} → P k₀ (out a) → φ k₀ ≺ p′ → k₀ ≺ r)

  -- An unpinned row of the plain run's before a position in its instant.
  Before : Pos → Set
  Before k = Σ Pos λ l → Σ (Ev A) λ e → P l e × Unpinned e × l ≺ k × instantOf l ≡ instantOf k

  module Go (to* : ∀ {k e} → L* k e → K* k e)
    (src-pin : ∀ {k l} → SrcPut k l → Σ Pos λ r → P k (pin r))
    (pin-by : ∀ {k r} → P k (pin r) → Pd k (pin r) ⊎ (PinPut k r × (instantOf k ≡ instantOf s ⊎ Before k)))
    (src-before : ∀ {k l k′ e′} → SrcPut k l → P k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′)
    (shown : ∀ {l e} → K* l e → Shown (One valuesOf) e → L* l e)
    (ins : instantOf s* ≡ instantOf s*′)
    (placed : ∀ {m e} → K* m e → Live K* m → PlacedRow s* φ Late Pd L* m ⊎ Hd m) where

    imaged : ∀ {k e} → C.Imaged k e → Imaged k e
    imaged (e′ , y , m) = e′ , to* y , m

    homed : ∀ {k} → C.Homed k → Homed k
    homed (inj₁ eq) = inj₁ eq
    homed (inj₂ (k₀ , e₀ , x , un , nl , im , lt , eq)) = inj₂ (k₀ , e₀ , sub x , un , (λ l → nl (proj₂ l)) , imaged im , lt , eq)

    putAt : ∀ {k e} → Pd k e → C.PutAt k → PutAt k
    putAt x ((l , e′ , y , pl) , hm) = (l , e′ , to* y , inj₁ (pl , _ , x)) , homed hm

    row→ : ∀ {k e} → P k e → Unpinned e → (Imaged k e × ¬ Late⁺ k) ⊎ (e ≡ skip × Late⁺ k × PutAt k)
    row→ x un with C.row→ (keep x un) un
    ... | inj₁ (im , nl)      = inj₁ (imaged im , λ l → nl (proj₂ l))
    ... | inj₂ (eq , lt , pa) = inj₂ (eq , ((_ , keep x un) , lt) , putAt (keep x un) pa)

    late-put : ∀ {k e} → Late⁺ k → P k e → e ≡ skip × PutAt k
    late-put ((_ , x₁) , lt) x with func (sub x₁) x
    ... | refl = let (eq , pa) = C.late-put lt x₁ in eq , putAt x₁ pa

    -- A pin homed at an earlier row, imaged or late in its turn.
    homed-by : ∀ {k} → instantOf k ≡ instantOf s ⊎ Before k → Homed k
    homed-by (inj₁ eq) = inj₁ eq
    homed-by {k} (inj₂ (l , e , x , un , lt , eq)) with row→ x un
    ... | inj₁ (im , nl)                 = inj₂ (l , e , x , un , nl , im , lt , eq)
    ... | inj₂ (_ , _ , _ , inj₁ e₁)     = inj₁ (trans (sym eq) e₁)
    ... | inj₂ (_ , _ , _ , inj₂ (k₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , lt₀ , eq₀)) =
          inj₂ (k₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , ≺-trans {k₀} {l} {k} lt₀ lt , trans eq₀ eq)

    PinAt : Pos → Pos → Set
    PinAt k r = (Σ Pos λ l → Σ Pos λ p′ → K* l (pin p′) × Put⁺ k l × (∀ {k₀ a} → P k₀ (out a) → φ k₀ ≺ p′ → k₀ ≺ r)) × Homed k

    pin→ : ∀ {k r} → P k (pin r) → PinAt k r
    pin→ x with pin-by x
    ... | inj₂ ((l , p′ , y , pl , past) , hm) = (l , p′ , y , inj₂ pl , past) , homed-by hm
    ... | inj₁ x′ = let ((l , p′ , y , pl , past) , hm) = C.pin→ x′ in
                    (l , p′ , to* y , inj₁ (pl , _ , x′) , λ x₀ lt → past (keep x₀ tt) lt) , homed hm

    before : ∀ {k e l k′ e′} → e ≡ skip ⊎ (Σ Pos λ r → e ≡ pin r) → P k e → Put⁺ k l → P k′ e′ → Unpinned e′ → ¬ Late⁺ k′ → k ≺ k′ → l ≼ φ k′
    before _                 _ (inj₂ sp)            x′ un′ nl lt = src-before sp x′ un′ (nl-keep x′ un′ nl) lt
    before mu                x (inj₁ (pl , _ , x₀)) x′ un′ nl lt with func (sub x₀) x
    before (inj₁ refl)       x (inj₁ (pl , _ , x₀)) x′ un′ nl lt | refl = C.put-before x₀ pl (keep x′ un′) un′ (nl-keep x′ un′ nl) lt
    before (inj₂ (_ , refl)) x (inj₁ (pl , _ , x₀)) x′ un′ nl lt | refl = C.pin-before x₀ pl (keep x′ un′) un′ (nl-keep x′ un′ nl) lt

    mute : ∀ {k l} → P k skip → Put⁺ k l → Σ (Ev (IE A)) λ e* → K* l e* × Muted e*
    mute x (inj₂ sp) with src-pin sp
    ... | (_ , x′) with func x x′
    ...   | ()
    mute x (inj₁ (pl , _ , x₀)) with func (sub x₀) x
    ... | refl = let (e* , y , mu) = C.put-mute x₀ pl in e* , to* y , mu

    place : ∀ {m} → PlacedRow s* φ Late Pd L* m ⊎ Hd m → PlacedRow s*′ φ Late⁺ P K* m ⊎ Hd m
    place (inj₂ h) = inj₂ h
    place (inj₁ (inj₁ eq)) = inj₁ (inj₁ (trans eq ins))
    place {m} (inj₁ (inj₂ (k , e , x , un , nl , im , ld , eq))) = inj₁ (inj₂ (k , e , sub x , un , (λ l → nl (proj₂ l)) , imaged im , leads ld , eq))
      where
        leads : φ k ≼ m ⊎ (∀ {k′ e′} → Pd k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
              → φ k ≼ m ⊎ (∀ {k′ e′} → P k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
        leads (inj₁ le) = inj₁ le
        leads (inj₂ ld) = inj₂ (λ x′ un′ i → ld (keep x′ un′) un′ i)

    shown← : ∀ {l e′} → K* l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ k × P k e × Unpinned e × ¬ Late⁺ k × M e e′
    shown← y sh = let (k , e , eq , x , un , nl , m) = C.shown← (shown y sh) sh in k , e , eq , sub x , un , (λ l → nl (proj₂ l)) , m

    grown : Corr s s*′ φ Put⁺ Late⁺ Hd P K*
    grown = record
      { row→ = row→
      ; late-put = late-put
      ; pin→ = pin→
      ; put-before = λ x pl x′ un′ nl lt → before (inj₁ refl) x pl x′ un′ nl lt
      ; put-mute = mute
      ; pin-before = λ x pl x′ un′ nl lt → before (inj₂ (_ , refl)) x pl x′ un′ nl lt
      ; shown← = shown←
      ; place = λ y lv → place (placed y lv)
      ; mono = λ x x′ un un′ nl nl′ → C.mono (keep x un) (keep x′ un′) un un′ (nl-keep x un nl) (nl-keep x′ un′ nl′)
      ; inst = λ x x′ un un′ nl nl′ → C.inst (keep x un) (keep x′ un′) un un′ (nl-keep x un nl) (nl-keep x′ un′ nl′)
      ; home = λ {k} x un nl → subst (λ i → instantOf (φ k) ≡ i ⇔ instantOf k ≡ instantOf s) ins (C.home (keep x un) un (nl-keep x un nl)) }
