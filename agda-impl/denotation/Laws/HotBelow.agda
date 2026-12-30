{-# OPTIONS --safe --guardedness #-}

-- WHAT A WORLD REACHES UNDER A POSITION outside it: nothing, unless a hot
-- row lies there; and a first child in a world has its parent in it.
module denotation.Laws.HotBelow where

open import Data.List using ([_])
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Laws.Worlds using (W; W⁼; here; inW; step; timer; join; told; top; _⊑_; ⊕-injˡ; ⊕-injʳ; step≢root)

-- WITH NO HOT ROW UNDER `y`, NO WORLD ROW LIES UNDER IT: a world reaches
-- inside `y` only through its subscription or a hot row.
module _ {H : Pos → Set} {s y : Pos} (hy : ∀ {h} → H h → y ⊑ h → ⊥)
         (dj : ∀ {w} → W H s w → w ≡ y → ⊥) (sy : y ⊑ s → ⊥) where

-- A world's point one first child down, short of the world's start: its
-- parent is in the world too.
w-down : ∀ {H s z x} → W⁼ H s z → z ≡ x ⊕ [ ix 0 ] → (s ≡ x ⊕ [ ix 0 ] → ⊥) → W⁼ H s x
w-down here eq ne = ⊥-elim (ne eq)
w-down {H} {s} {x = x} (inW (step {x′} w _)) eq _ = subst (W⁼ H s) (⊕-injˡ x′ x eq) w
w-down {x = x} (inW (timer t _ _ _)) eq _ = ⊥-elim (step≢root x _ (sym eq))
w-down {x = x} (inW (told {e} _)) eq _ with ⊕-injʳ (top e) x eq
... | ()
w-down {x = x} (inW (join {h} _ _ _)) eq _ with ⊕-injʳ h x eq
... | ()
