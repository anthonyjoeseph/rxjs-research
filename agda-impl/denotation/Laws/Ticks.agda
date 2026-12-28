{-# OPTIONS --safe --guardedness #-}

-- A WORLD IN TIME.  A world's positions lie no earlier in time than the
-- world (`w-tick`), and a position's time orders it before any later one's
-- (`tick-lt`).
module denotation.Laws.Ticks where

open import Data.Empty using (⊥-elim)
open import Data.List using ([_])
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Relation.Nullary using (yes; no)

open import denotation.Position using (Pos; cascade; _∙_; tick; sub)
open import denotation.Simultaneity using (earlier-tick; effect-tick)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Laws.Worlds using (W; W⁼; step; timer; join; here; inW; Ok)

-- Of two ticks, the earlier's positions come first.
tick-lt : ∀ {x y} → tick x ℕ.< tick y → x ≺ y
tick-lt {x} {cascade t e l ∙ q} lt = Equivalence.from T-≡ (earlier-tick x e l q lt)

tick-≺ : ∀ {x y} → x ≺ y → tick x ℕ.≤ tick y
tick-≺ {x} {y} xy with tick y ℕ.<? tick x
... | yes lt = ⊥-elim (≺-absurd {x} {y} xy (tick-lt {y} {x} lt))
... | no ge  = ℕP.≮⇒≥ ge

tick-≼ : ∀ {x y} → x ≼ y → tick x ℕ.≤ tick y
tick-≼ {x} {y} xy with tick y ℕ.<? tick x
... | yes lt = ⊥-elim (xy (tick-lt {y} {x} lt))
... | no ge  = ℕP.≮⇒≥ ge

mutual
  w-tick : ∀ {H p x} → W H p x → tick p ℕ.≤ tick x
  w-tick {p = p} (step {x} {l} v _)      = subst (tick p ℕ.≤_) (sym (effect-tick x [ l ])) (w-tick⁼ v)
  w-tick (timer t v lt _)                 = ℕP.≤-trans (w-tick⁼ v) (ℕP.<⇒≤ lt)
  w-tick {p = p} (join {h} {e} _ v eh)    = subst (tick p ℕ.≤_) (sym (effect-tick h [ sub e ])) (ℕP.≤-trans (w-tick⁼ v) (tick-≺ {e} {h} eh))

  w-tick⁼ : ∀ {H p x} → W⁼ H p x → tick p ℕ.≤ tick x
  w-tick⁼ here    = ℕP.≤-refl
  w-tick⁼ (inW w) = w-tick w

------------------------------------------------------------------------
-- More hot rows, the world no smaller

mutual
  w-mono : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W H p w → W H′ p w
  w-mono f (step w l)           = step (w-mono⁼ f w) l
  w-mono f (timer i w lt pl)    = timer i (w-mono⁼ f w) lt pl
  w-mono f (join (inj₁ h) w eh) = join (inj₁ (f h)) (w-mono⁼ f w) eh
  w-mono f (join (inj₂ v) w eh) = join (inj₂ (w-mono f v)) (w-mono⁼ f w) eh

  w-mono⁼ : ∀ {H H′ : Pos → Set} {p w} → (∀ {h} → H h → H′ h) → W⁼ H p w → W⁼ H′ p w
  w-mono⁼ f here    = here
  w-mono⁼ f (inW w) = inW (w-mono f w)

-- Fewer hot rows, still admissible.
ok-mono : ∀ {H H′ : Pos → Set} {p} → (∀ {h} → H h → H′ h) → Ok H′ p → Ok H p
ok-mono f (r , dj) = r , λ hh w i → dj (f hh) (w-mono f w) i
