{-# OPTIONS --safe --guardedness #-}

-- WHERE A WORLD POSITION'S INSTANT COMES FROM: the subscription's own,
-- below it, a timer created in the world, or a hot row joined below it.
-- A row's instant is read off the derivation that places it.
module simultaneous.WorldInst where

open import Data.List using ([_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

open import denotation.Position using (Pos; instant; cascade; fired; _▸_; _⊕_; sub)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (W; W⁼; step; timer; join; here; inW; _⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺)
open import Data.Sum using (inj₁; inj₂)
open import denotation.Laws.Instants using (instant-⊕)

data From (H : Pos → Set) (p y : Pos) : Set where
  f-root  : p ⊑ y → instant y ≡ instant p → From H p y
  f-timer : ∀ {t e l} → W H p (fired t e ▸ l) → instant y ≡ cascade t e l → From H p y
  f-hot   : ∀ {h e} → H h → W⁼ H p e → e ≺ h → (h ⊕ [ sub e ]) ⊑ y → instant y ≡ instant h → From H p y

-- Its cases, as a function: a caller with a long context splits it
-- without abstracting that context.
from-case : ∀ {H p y} {C : Set} → (p ⊑ y → instant y ≡ instant p → C)
          → (∀ {t e l} → W H p (fired t e ▸ l) → instant y ≡ cascade t e l → C)
          → (∀ {h e} → H h → W⁼ H p e → e ≺ h → (h ⊕ [ sub e ]) ⊑ y → instant y ≡ instant h → C)
          → From H p y → C
from-case r _ _ (f-root px i)        = r px i
from-case _ t _ (f-timer w i)        = t w i
from-case _ _ h (f-hot hh w eh hy i) = h hh w eh hy i

private
  shift : ∀ {H p x y} → x ⊑ y → instant y ≡ instant x → From H p x → From H p y
  shift xy e (f-root px r) = f-root (⊑-trans px xy) (trans e r)
  shift _ e (f-timer w r) = f-timer w (trans e r)
  shift xy e (f-hot h w eh hy r) = f-hot h w eh (⊑-trans hy xy) (trans e r)

opaque
  from⁼ : ∀ {H p y} → W⁼ H p y → From H p y
  from : ∀ {H p y} → W H p y → From H p y

  from⁼ {p = p} here = f-root (⊑-refl p) refl
  from⁼ (inW w) = from w

  from (step {x} {l} v _)               = shift (⊑-snoc⁺ x) (instant-⊕ x [ l ]) (from⁼ v)
  from (timer t v lt pl)                = f-timer (timer t v lt pl) refl
  from (join {h} {e} (inj₁ hh) v eh)   = f-hot hh v eh (⊑-refl (h ⊕ [ sub e ])) (instant-⊕ h _)
  from (join {h} {e} (inj₂ u) _ _)      = shift (⊑-snoc⁺ h) (instant-⊕ h _) (from u)

-- A world under fewer hots is one under more.
mutual
  w-map : ∀ {H H′ : Pos → Set} → (∀ {h} → H h → H′ h) → ∀ {p y} → W H p y → W H′ p y
  w-map f (step v pl)          = step (w-map⁼ f v) pl
  w-map f (timer t v lt pl)    = timer t (w-map⁼ f v) lt pl
  w-map f (join (inj₁ hh) v e) = join (inj₁ (f hh)) (w-map⁼ f v) e
  w-map f (join (inj₂ u) v e)  = join (inj₂ (w-map f u)) (w-map⁼ f v) e

  w-map⁼ : ∀ {H H′ : Pos → Set} → (∀ {h} → H h → H′ h) → ∀ {p y} → W⁼ H p y → W⁼ H′ p y
  w-map⁼ f here    = here
  w-map⁼ f (inW w) = inW (w-map f w)
