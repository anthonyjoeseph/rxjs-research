{-# OPTIONS --safe --guardedness #-}

module simultaneous.OwnKit where

open import Data.List using ([_])
import Data.List as L
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
import Relation.Nullary as Nl

open import denotation.Position using (root; _≟ᵖ_; sub; _⊕_; instant; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; _≺_)
open import denotation.Read using (Visible)
open import simultaneous.CutEnv using (GoodEnv)
open import denotation.Laws.Worlds using (Hots; Ok; Lawful; InvAt; W; W⁼; world-after; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot; shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.HeldSrc using (Opens; o-value; o-done)
open import simultaneous.CombSent using (Closing; closing-mark; closing-value)
open import simultaneous.HeldBase using (Leaves; lv-out; lv-end)
open import simultaneous.HeldFirst using (root-inst; sandwich)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; react; combined; Out; onMark; anew; share; Input; opening)

-- A row below a step lies below what the step hangs on, unless it hangs
-- on the step's own row.
drop-sub : ∀ {h e₁} y₀ {l} → Nl.¬ y₀ ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ l ]) → (h ⊕ [ sub e₁ ]) ⊑ y₀
drop-sub {h} y₀ nh hz with ⊑-snoc y₀ hz
... | inj₁ h0 = h0
... | inj₂ eq = ⊥-elim (nh (subst (y₀ ⊑_) (⊕-injˡ y₀ h (sym eq)) (⊑-refl y₀)))

-- Rows sharing a root share an instant.
inst-root : ∀ {a b} → rootOf a ≡ rootOf b → instant a ≡ instant b
inst-root {_ ∙ _} {_ ∙ _} refl = refl

-- A row between two rows of one instant is of that instant.
root-mid : ∀ {a b c} → a ≺ b → b ≺ c → rootOf c ≡ rootOf a → rootOf b ≡ rootOf a
root-mid {a} {b} {c} ab bc ca = root-inst {b} {a} (sandwich {a} {b} {c} ab bc (inst-root {c} {a} ca))

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

vis-lv : ∀ {B} {e : _} → Leaves {B} e → Visible e
vis-lv (lv-out _) = tt
vis-lv lv-end     = tt

shuts-of : ∀ {B} {x : IE B} → Opens x → Shuts x
shuts-of o-value = s-value
shuts-of o-done  = s-done

-- A closing row opens nothing.
closing-opens : ∀ {B} {x : IE B} → Closing x → Opens x → ⊥
closing-opens cl o-value = closing-value cl
closing-opens cl o-done  = closing-mark cl (λ ()) (λ ())
