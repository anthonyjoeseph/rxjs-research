{-# OPTIONS --safe --guardedness #-}

-- A PAIR OF POSITIONS CUTTING ROWS ALIKE: the plain rows before the one
-- are those whose images lie before the other (`Btw`), the placed rows
-- those placed before it (`PW`).  A term's rows with an image are its
-- `Own`, its placements `OwnPut`.
module simultaneous.OwnRows where

open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; Unpinned; EmissionSet; _≺_)

-- The rows `R` lie before `z` exactly when their images lie before `z*`.
Btw : (Pos → Set) → (Pos → Pos) → Pos → Pos → Set
Btw R φ z z* = ∀ {k} → R k → (k ≺ z → φ k ≺ z*) × (φ k ≺ z* → k ≺ z)

-- A late row before `z` has its placement before `z*`.
PB : (Pos → Pos → Set) → Pos → Pos → Set
PB P z z* = ∀ {k l} → P k l → k ≺ z → l ≺ z*

-- A late row whose placement is before `z*` lies before `z`.
PA : (Pos → Pos → Set) → Pos → Pos → Set
PA P z z* = ∀ {k l} → P k l → l ≺ z* → k ≺ z

-- A term's own rows: unpinned and not late.
Own : ∀ {A} → EmissionSet A → (Pos → Set) → Pos → Set
Own {A} L Late k = Σ (Ev A) λ e → L k e × Unpinned e × ¬ Late k

OwnPut : ∀ {A} → EmissionSet A → (Pos → Pos → Set) → Pos → Pos → Set
OwnPut {A} L Put k l = Σ (Ev A) (L k) × Put k l

infixr 4 _∪_ _∪²_
_∪_ : (Pos → Set) → (Pos → Set) → Pos → Set
(R ∪ R′) k = R k ⊎ R′ k

_∪²_ : (Pos → Pos → Set) → (Pos → Pos → Set) → Pos → Pos → Set
(P ∪² P′) k l = P k l ⊎ P′ k l

pb-∪ : ∀ {P P′ z z*} → PB P z z* → PB P′ z z* → PB (P ∪² P′) z z*
pb-∪ b b′ (inj₁ x) = b x
pb-∪ b b′ (inj₂ x) = b′ x

pa-∪ : ∀ {P P′ z z*} → PA P z z* → PA P′ z z* → PA (P ∪² P′) z z*
pa-∪ a a′ (inj₁ x) = a x
pa-∪ a a′ (inj₂ x) = a′ x

-- Placements lie on one side of a pair as their late rows do.
PW : (Pos → Pos → Set) → Pos → Pos → Set
PW P z z* = PB P z z* × PA P z z*

pw-∪ : ∀ {P P′ z z*} → PW P z z* → PW P′ z z* → PW (P ∪² P′) z z*
pw-∪ {P} {P′} {z} {z*} (b , a) (b′ , a′) = pb-∪ {P} {P′} {z} {z*} b b′ , pa-∪ {P} {P′} {z} {z*} a a′

pw-sub : ∀ {P P′ : Pos → Pos → Set} {z z*} → (∀ {k l} → P k l → P′ k l) → PW P′ z z* → PW P z z*
pw-sub f (b , a) = (λ x → b (f x)) , (λ x → a (f x))
