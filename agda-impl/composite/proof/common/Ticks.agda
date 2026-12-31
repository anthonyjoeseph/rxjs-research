{-# OPTIONS --safe --guardedness #-}

-- POSITIONS IN ORDER LIE IN TIME'S ORDER.
module composite.proof.common.Ticks where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (_≤_; _<?_; z≤n)
open import Data.Nat.Properties using (≮⇒≥)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Relation.Nullary using (yes; no)

open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Position using (_∙_; cascade; frame; tick)
open import denotation.Simultaneity using (earlier-tick)

tick-≺ : ∀ {x y} → x ≺ y → tick x ≤ tick y
tick-≺ {frame ∙ _} _ = z≤n
tick-≺ {cascade t e l ∙ q} {y} xy with tick y <? t
... | yes lt = ⊥-elim (≺-absurd {cascade t e l ∙ q} {y} xy (subst T (sym (earlier-tick y e l q lt)) tt))
... | no ge  = ≮⇒≥ ge
