{-# OPTIONS --safe --guardedness #-}

-- AN EXHAUST'S LANES, ONE BY ONE: if each value run lies `Apart` from the
-- lane before it, so do any two values run.
module composite.proof.common.OneByOne where

open import Data.Empty using (⊥-elim)
open import Data.Product using (proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Den; out; end; EmissionSet; _≺_; _≼_; LaneOf; module ExhaustOn)
open import denotation.Laws.JoinInv using (cur-last)
open import denotation.Laws.Modulus using (≼-antisym; ≼-split; ≼-or-≻)
open import adequacy.Admit using (module ExCur)

module _ {A B : Set} (f : A → Den B) (o : EmissionSet A) (func : ∀ {q e e′} → o q e → o q e′ → e ≡ e′)
         (Apart : Pos → Pos → Set) (join : ∀ {x y z} → Apart x y → Apart y z → Apart x z)
         (gap : ∀ {q a c z} → o q (out a) → LaneOf f q a c end → c ≺ z → Apart q z) where
  open ExhaustOn (LaneOf f) o using (Cur; Run; cur₀; run; drop)

  -- The last value run, by a row, is the row's own or apart from every
  -- value run before.
  spaced : ∀ {z r} → Cur z r → ∀ {y} → Run y → y ≼ z → y ≡ r ⊎ Apart y r
  spaced {z} (cur₀ x mn) {y} ry le = inj₁ (≼-antisym {y} {z} le (mn (proj₂ (cur-last ry))))
  spaced {z} (run {q₁} {r₁} cu xr l cz x lt nx) {y} ry le = go (≼-split {y} {z} le)
    where
      go : y ≺ z ⊎ y ≡ z → y ≡ z ⊎ Apart y z
      go (inj₂ e)  = inj₁ e
      go (inj₁ yz) = inj₂ (by (spaced cu ry (before (≼-or-≻ y q₁))))
        where
          before : y ≼ q₁ ⊎ q₁ ≺ y → y ≼ q₁
          before (inj₁ le) = le
          before (inj₂ gt) = ⊥-elim (nx (proj₂ (cur-last ry)) gt yz)

          by : y ≡ r₁ ⊎ Apart y r₁ → Apart y z
          by (inj₁ refl) = gap xr l cz
          by (inj₂ ap)   = join ap (gap xr l cz)
  spaced {z} (drop {q₁} {r₁} cu xr no x lt nx) {y} ry le = go (≼-split {y} {z} le)
    where
      go : y ≺ z ⊎ y ≡ z → y ≡ r₁ ⊎ Apart y r₁
      go (inj₁ yz) = spaced cu ry (before (≼-or-≻ y q₁))
        where
          before : y ≼ q₁ ⊎ q₁ ≺ y → y ≼ q₁
          before (inj₁ le) = le
          before (inj₂ gt) = ⊥-elim (nx (proj₂ (cur-last ry)) gt yz)
      go (inj₂ refl) = inj₁ (sym (ExCur.cur-fun f o func (drop cu xr no x lt nx) ry))
