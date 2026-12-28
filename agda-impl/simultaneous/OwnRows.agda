{-# OPTIONS --safe --guardedness #-}

-- A TERM'S OWN ROWS: unpinned and not late, so with an image under the
-- term's map.
module simultaneous.OwnRows where

open import Data.Product using (Σ; _×_)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; Unpinned; EmissionSet)

Own : ∀ {A} → EmissionSet A → (Pos → Set) → Pos → Set
Own {A} L Late k = Σ (Ev A) λ e → L k e × Unpinned e × ¬ Late k
