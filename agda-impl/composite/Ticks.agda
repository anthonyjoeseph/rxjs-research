{-# OPTIONS --safe --guardedness #-}

-- POSITIONS IN ORDER LIE IN TIME'S ORDER, and a world's positions no
-- earlier than the world.
module composite.Ticks where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.List using ([_])
open import Data.Nat using (_≤_; _<?_; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≤; ≮⇒≥)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Relation.Nullary using (yes; no)

open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Laws.Worlds using (W; W⁼; step; timer; join; told; inW)
open import denotation.Position using (_∙_; cascade; frame; sub; tick)
open import denotation.Simultaneity using (earlier-tick; effect-tick)

tick-≺ : ∀ {x y} → x ≺ y → tick x ≤ tick y
tick-≺ {frame ∙ _} _ = z≤n
tick-≺ {cascade t e l ∙ q} {y} xy with tick y <? t
... | yes lt = ⊥-elim (≺-absurd {cascade t e l ∙ q} {y} xy (subst T (sym (earlier-tick y e l q lt)) tt))
... | no ge  = ≮⇒≥ ge

mutual
  w-tick : ∀ {H p x} → W H p x → tick p ≤ tick x
  w-tick {p = p} (step {x} {l} v _)   = subst (tick p ≤_) (sym (effect-tick x [ l ])) (w-tick⁼ v)
  w-tick (timer t v lt _)              = ≤-trans (w-tick⁼ v) (<⇒≤ lt)
  w-tick {p = p} (join {h} {e} _ v eh) = subst (tick p ≤_) (sym (effect-tick h [ sub e ])) (≤-trans (w-tick⁼ v) (tick-≺ {e} {h} eh))
  w-tick (told {frame ∙ _} v)          = w-tick⁼ v
  w-tick (told {cascade _ _ _ ∙ _} v)  = w-tick⁼ v

  w-tick⁼ : ∀ {H p x} → W⁼ H p x → tick p ≤ tick x
  w-tick⁼ W⁼.here = ≤-refl
  w-tick⁼ (inW w) = w-tick w
