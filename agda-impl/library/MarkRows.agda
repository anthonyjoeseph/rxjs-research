{-# OPTIONS --safe --guardedness #-}

-- A ROW ONLY A CONTEXT ADDS: a pin or a skip (`MarkEv`), hidden from
-- whoever reads values; and a connect's row, its body's or a source row's
-- mark one label down.
module library.MarkRows where

open import Data.List using (_∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.Maybe using (just)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′) renaming (map₁ to ⊎-map₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Tree using (Obs; connect)
open import denotation.Position using (Pos; ix; inside; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; ends; hotOf; connRows; module ConnL)
open import quickcheck.Tabled.Exact.Base using (single⁻; when⁻; if⁻; cm⁻; bind⁻)
open import library.Attribution using (Shown)
open import library.Listing using (listC; listC-is)
open import library.TableKit using (TR)

-- A row only a context adds: a pin or a skip.
MarkEv : ∀ {X : Set} → Ev X → Set
MarkEv e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

mark-hidden : ∀ {X : Set} {Sh : X → Set} {e : Ev X} → MarkEv e → ¬ Shown Sh e
mark-hidden (inj₁ refl)       ()
mark-hidden (inj₂ (_ , refl)) ()

-- The same correspondence, each put carrying the elaborated row it is on:
-- a context that keeps that row reads it there, whatever it adds.  What it
-- calls heard may be read as anything that implies.
OnRow : ∀ {X : Set} → (Pos → Pos → Set) → EmissionSet X → Pos → Pos → Set
OnRow {X} Put L* k l = Put k l × Σ (Ev X) (L* l)

------------------------------------------------------------------------
-- A connect's rows

module _ {A B : Set} (p : Pos) (σ : Tb.Listed A) (β : Tb.Listed B) where
  open ConnL p σ β using (unsub; shown)

  private
    unsub⁻ : ∀ es {k e₀ q e} → (q , e) ∈ unsub es (k , e₀) → q ≡ k ⊕ [ ix 0 ] × MarkEv e
    unsub⁻ es {k} {pin p′} h with when⁻ h
    ... | (_ , refl) = refl , inj₂ (p′ , refl)
    unsub⁻ es {k} {out _}  h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl
    unsub⁻ es {k} {skip}   h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl
    unsub⁻ es {k} {end}    h with when⁻ h
    ... | (_ , refl) = refl , inj₁ refl

    shown⁻ : ∀ es {k e₀ q e} → (q , e) ∈ shown es (k , e₀) → q ≡ k ⊕ [ ix 0 ] × MarkEv e
    shown⁻ es {k} {e₀} h with if⁻ {b = inside (p ⊕ [ ix 1 ]) k} h
    ... | inj₁ (_ , h′) with single⁻ h′
    ...   | refl = refl , inj₂ (p , refl)
    shown⁻ es {k} {e₀} h | inj₂ (_ , h′) = unsub⁻ es {k} {e₀} h′

  -- A connect's row is its body's, or a mark one label down from its
  -- source's.
  conn-rows⁻ : ∀ {q e} → (q , e) ∈ rows (connRows p σ β)
             → (q , e) ∈ rows β ⊎ Σ Pos λ k → Σ (Ev A) λ e₀ → (k , e₀) ∈ rows σ × q ≡ k ⊕ [ ix 0 ] × MarkEv e
  conn-rows⁻ m with ∈-++⁻ (rows β) m
  ... | inj₁ h = inj₁ h
  ... | inj₂ h with cm⁻ {xs = rows σ} h
  ...   | ((k , e₀) , km , h′) = inj₂ (k , e₀ , km , shown⁻ (ends (rows β)) {k} {e₀} h′)

-- A CONNECT'S ROW is its body's, or a source row's mark one label down.
opaque
  conn-out : ∀ {Γ A B} N n (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (ρ : All Tb.Listed Γ) p {σ h}
           → listC N n s ρ (p ⊕ [ ix 1 ]) ≡ just σ → h ≡ hotOf σ
           → ∀ {q e} → TR (listC N n (connect s b) ρ p) q e
           → TR (listC N n b (h ∷ ρ) (p ⊕ [ ix 0 ])) q e
             ⊎ Σ Pos λ k → Σ (Ev A) λ e₀ → TR (listC N n s ρ (p ⊕ [ ix 1 ])) k e₀ × q ≡ k ⊕ [ ix 0 ] × MarkEv e
  conn-out N n s b ρ p {σ} eq refl (L , eL , m) with bind⁻ {m = listC N n s ρ (p ⊕ [ ix 1 ])} (trans (sym (listC-is N n (connect s b) ρ p)) eL)
  ... | (σ′ , eσ′ , e₁) with trans (sym eq) eσ′
  ...   | refl with bind⁻ {m = listC N n b (hotOf σ ∷ ρ) (p ⊕ [ ix 0 ])} e₁
  ...     | (β , eβ , refl) =
    [ (λ h → inj₁ (β , eβ , h)) , (λ { (k , e₀ , km , qe , mk) → inj₂ (k , e₀ , (σ , eq , km) , qe , mk) }) ]′ (conn-rows⁻ p σ β m)
