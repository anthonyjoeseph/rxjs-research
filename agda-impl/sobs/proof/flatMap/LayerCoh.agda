{-# OPTIONS --safe --guardedness #-}

-- A FLATMAP'S MAP IS ITS LANES': a record that reads as the lanes'
-- flatMap's with the source's pins put (`Over`) is alike wherever those
-- two are (`over-same`).  The reading is stated
-- once over the layers' own names, and compared over variables, so no
-- fact about two flatMaps ever unfolds either.
module sobs.proof.flatMap.LayerCoh where

open import Data.List using ([_])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)

open import denotation.Position using (Pos; ix; _⊕_)
open import sobs.proof.common.RelRecord using (Rel; Same; same; φ≡; nl→; lt→; put→)

-- What the layers add to the lanes' flatMap's map: which of its puts are
-- rows, where the source's pins are, and which of the source's puts are
-- rows.
record Frame : Set₁ where
  field
    Shown  : ℕ → Pos → Set
    Listed : ℕ → Pos → Set
    Pinned : ℕ → Pos → Set
    Sourced : ℕ → Pos → Set

-- The layers' puts: a lanes' put that is a row, and a source pin's, one
-- label down.
PutAt : ∀ {A B Sp P₁ Q₁ H₁ J₁ p c P₂ Q₂ H₂ J₂ o} → Frame → Rel {B} Sp P₁ Q₁ H₁ J₁ p c → Rel {A} Sp P₂ Q₂ H₂ J₂ p o → ℕ → Pos → Pos → Set
PutAt F Rc Ro N k l = ((Rel.Put Rc N k l × Frame.Shown F N l) × Frame.Listed F N k)
                    ⊎ Frame.Pinned F N k × (Σ Pos λ l′ → Rel.Put Ro N k l′ × l ≡ l′ ⊕ [ ix 0 ] × Frame.Sourced F N l′)

-- A record as the layers over a lanes' record and a source's.
record Over {A B Sp P Q H J p p* P₁ Q₁ H₁ J₁ c P₂ Q₂ H₂ J₂ o}
            (F : Frame) (R : Rel {B} Sp P Q H J p p*) (Rc : Rel {B} Sp P₁ Q₁ H₁ J₁ p c) (Ro : Rel {A} Sp P₂ Q₂ H₂ J₂ p o) : Set where
  open Frame F
  field
    φ-at  : ∀ N k → Rel.φ R N k ≡ Rel.φ Rc N k
    late⇒ : ∀ {N k} → Rel.Late R N k → Listed N k × Rel.Late Rc N k
    late⇐ : ∀ {N k} → Listed N k × Rel.Late Rc N k → Rel.Late R N k
    put⇒  : ∀ {N k l} → Rel.Put R N k l → PutAt F Rc Ro N k l
    put⇐  : ∀ {N k l} → PutAt F Rc Ro N k l → Rel.Put R N k l

over-same : ∀ {A B Sp P Q H J p p* P₁ Q₁ H₁ J₁ c P₂ Q₂ H₂ J₂ o Sp′ P′ Q′ H′ J′ p′ p*′ P₁′ Q₁′ H₁′ J₁′ c′ P₂′ Q₂′ H₂′ J₂′ o′ F}
              {R : Rel {B} Sp P Q H J p p*} {Rc : Rel {B} Sp P₁ Q₁ H₁ J₁ p c} {Ro : Rel {A} Sp P₂ Q₂ H₂ J₂ p o}
              {R′ : Rel {B} Sp′ P′ Q′ H′ J′ p′ p*′} {Rc′ : Rel {B} Sp′ P₁′ Q₁′ H₁′ J₁′ p′ c′} {Ro′ : Rel {A} Sp′ P₂′ Q₂′ H₂′ J₂′ p′ o′}
          → Over F R Rc Ro → Over F R′ Rc′ Ro′ → ∀ {N y} → Same Rc Rc′ N y → Same Ro Ro′ N y → Same R R′ N y
over-same {F = F} {R} {Rc} {Ro} {R′} {Rc′} {Ro′} O O′ {N} {y} cc sc = same φe nle lte pte
  where
    φe : Rel.φ R N y ≡ Rel.φ R′ N y
    φe = trans (Over.φ-at O N y) (trans (φ≡ cc) (sym (Over.φ-at O′ N y)))

    nle : (Rel.Late R N y → _) → Rel.Late R′ N y → _
    nle nl lt = let r , l = Over.late⇒ O′ lt in nl→ cc (λ lt₀ → nl (Over.late⇐ O (r , lt₀))) l

    lte : Rel.Late R N y → Rel.Late R′ N y
    lte l = let r , lc = Over.late⇒ O l in Over.late⇐ O′ (r , lt→ cc lc)

    through : ∀ {l} → PutAt F Rc Ro N y l → PutAt F Rc′ Ro′ N y l
    through (inj₁ ((pu , e) , r)) = inj₁ ((put→ cc pu , e) , r)
    through (inj₂ (rt , l′ , pu , e)) = inj₂ (rt , l′ , put→ sc pu , e)

    pte : ∀ {l} → Rel.Put R N y l → Rel.Put R′ N y l
    pte pu = Over.put⇐ O′ (through (Over.put⇒ O pu))
