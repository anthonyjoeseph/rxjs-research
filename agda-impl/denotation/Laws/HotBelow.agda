{-# OPTIONS --safe --guardedness #-}

-- WHAT A WORLD REACHES UNDER A POSITION outside it: nothing, unless a hot
-- row lies there; and a first child in a world has its parent in it.
module denotation.Laws.HotBelow where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import denotation.Position using (Pos; Path; sub; ix; _⊕_; _∙_; fired; _▸_)
open import denotation.EmissionSet using (_≼_)
open import denotation.Laws.Worlds using (W; W⁼; here; inW; step; timer; join; told; top; top-leads; ⊑-trans; Real; _⊑_; ⊑-snoc; ⊕-assoc; real-init; real-last;
  world-after⁼; ⊕-injˡ; ⊕-injʳ; step≢root)
open import denotation.Laws.Modulus using (≼-trans)

-- What leads a minted position is it.
lead-mint : ∀ {y t e l} → y ⊑ (fired t e ▸ l) → y ≡ fired t e ▸ l
lead-mint {_ ∙ []}      ([] , refl) = refl
lead-mint {_ ∙ []}      (_ ∷ _ , ())
lead-mint {_ ∙ (_ ∷ _)} (_ , ())

-- WITH NO HOT ROW UNDER `y`, NO WORLD ROW LIES UNDER IT: a world reaches
-- inside `y` only through its subscription or a hot row.
module _ {H : Pos → Set} {s y : Pos} (hy : ∀ {h} → H h → y ⊑ h → ⊥)
         (dj : ∀ {w} → W H s w → w ≡ y → ⊥) (sy : y ⊑ s → ⊥) where

  off-hot : ∀ {z} → W H s z → y ⊑ z → ⊥
  off-hot (step {x} {l} w pl) yz with ⊑-snoc x yz
  ... | inj₂ eq = dj (step w pl) (sym eq)
  off-hot (step here pl)     yz | inj₁ yx = sy yx
  off-hot (step (inW w) pl)  yz | inj₁ yx = off-hot w yx
  off-hot (timer t w lt pl) yz = dj (timer t w lt pl) (sym (lead-mint yz))
  off-hot (told {e} w) yz with ⊑-snoc (top e) yz
  ... | inj₂ eq = dj (told w) (sym eq)
  off-hot (told here)          yz | inj₁ ye = sy (⊑-trans ye (top-leads s))
  off-hot (told {e} (inW w))   yz | inj₁ ye = off-hot w (⊑-trans ye (top-leads e))
  off-hot (join {h} {e} hw w eh) yz with ⊑-snoc h yz
  ... | inj₂ eq = dj (join hw w eh) (sym eq)
  off-hot (join (inj₂ wh) w eh) yz | inj₁ yh = off-hot wh yh
  off-hot (join (inj₁ hh) w eh) yz | inj₁ yh = hy hh yh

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
