{-# OPTIONS --safe --guardedness #-}

-- BETWEEN TWO SIBLING SUBSCRIPTIONS, UNDER THE ONE BETWEEN THEM: past the
-- connect's body subscription and not under it, at or before the slot
-- after its source and not under that, a position lies under the
-- source's subscription; and every position under it lies so.
module simultaneous.SibPos where

open import Data.Bool using (T; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.Nat using (suc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (ix; sub; last; shut; _∙_; _⊕_; inside; insideᵗ; isLt; cmpPath; cmpLabel; cmpInstant; _<ᵖ_; lt; eq;
  gt)
open import denotation.EmissionSet using (_≺_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Simultaneity using (eqˡ; eqⁱ)
open import denotation.Laws.Worlds using (_⊑_; inside-⊑; ⊕-assoc)

private
  sibᵗ : ∀ r k → T (isLt (cmpPath (r ++ [ ix 0 ]) k)) → (∀ ws → k ≡ (r ++ [ ix 0 ]) ++ ws → ⊥)
       → ¬ T (isLt (cmpPath (r ++ [ ix 2 ]) k)) → (∀ ws → k ≡ (r ++ [ ix 2 ]) ++ ws → ⊥) → T (insideᵗ (r ++ [ ix 1 ]) k)
  sibᵗ []      []                            () _ _ _
  sibᵗ []      (ix 0 ∷ [])                   () _ _ _
  sibᵗ []      (ix 0 ∷ k@(_ ∷ _))            _ u _ _ = u k refl
  sibᵗ []      (ix 1 ∷ k)                    _ _ _ _ = _
  sibᵗ []      (ix 2 ∷ [])                   _ _ _ w = w [] refl
  sibᵗ []      (ix 2 ∷ (_ ∷ _))              _ _ n _ = ⊥-elim (n _)
  sibᵗ []      (ix (suc (suc (suc _))) ∷ _)  _ _ n _ = ⊥-elim (n _)
  sibᵗ []      (sub _ ∷ _)                   _ _ n _ = ⊥-elim (n _)
  sibᵗ []      (last ∷ _)                    _ _ n _ = ⊥-elim (n _)
  sibᵗ []      (shut _ _ ∷ _)                _ _ n _ = ⊥-elim (n _)
  sibᵗ (_ ∷ _) []                            () _ _ _
  sibᵗ (x ∷ r) (a ∷ k) h u n w with cmpLabel x a in c
  ... | lt = ⊥-elim (n _)
  ... | gt = ⊥-elim h
  ... | eq with eqˡ x a c
  ...   | refl = sibᵗ r k h (λ ws e → u ws (cong (x ∷_) e)) n (λ ws e → w ws (cong (x ∷_) e))

sib-in : ∀ c b → (c ⊕ [ ix 0 ]) ≺ b → ¬ (c ⊕ [ ix 0 ]) ⊑ b → ¬ (c ⊕ [ ix 2 ]) ≺ b → ¬ (c ⊕ [ ix 2 ]) ⊑ b → T (inside (c ⊕ [ ix 1 ]) b)
sib-in (i ∙ r) (j ∙ k) h u n w with cmpInstant i j in c
... | lt = ⊥-elim (n _)
... | gt = ⊥-elim h
... | eq with eqⁱ i j c
...   | refl = sibᵗ r k h (λ ws e → u (ws , cong (i ∙_) e)) n (λ ws e → w (ws , cong (i ∙_) e))

sib-out : ∀ c b → T (inside (c ⊕ [ ix 1 ]) b) → (c ⊕ [ ix 0 ]) ≺ b × b ≺ (c ⊕ [ ix 2 ])
sib-out c b i with inside-⊑ (c ⊕ [ ix 1 ]) b i
... | w , refl = subst (λ v → T ((c ⊕ [ ix 0 ]) <ᵖ v)) (sym (⊕-assoc c [ ix 1 ] w)) (≡→T (<ᵖ-part c {ix 0} {ix 1} [] w refl))
                , subst (λ v → T (v <ᵖ (c ⊕ [ ix 2 ]))) (sym (⊕-assoc c [ ix 1 ] w)) (≡→T (<ᵖ-part c {ix 1} {ix 2} w [] refl))
  where
    ≡→T : ∀ {x} → x ≡ true → T x
    ≡→T refl = _
