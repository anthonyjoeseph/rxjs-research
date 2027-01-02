{-# OPTIONS --safe --guardedness #-}

-- A VALUE REPLACED BY A LIST: `spread` laid out over its source
-- (`spread-laid`), each value's rows in place of it.
module composite.proof.common.Layout where

open import Data.List using (List; []; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; [])
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import denotation.Position using (root)
open import denotation.EmissionSet using (⟦_⟧)
open import denotation.Read using ([])
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Layers using (inv-at; at-func; run-row; snoc-view; eachRows; module EachLayer)
open import library.Stamps using (Met)
open import library.Programs using (steady; Unbatched; plain)
open import composite.implementation.Operators using (spread)
open import library.LaidOut using (Laid)

------------------------------------------------------------------------
-- A value replaced by a list

module _ {A B : Set} (f : A → List B) (s : Unbatched steady [] A) where
  open EachLayer f (⟦ plain s ⟧ []) root (inv-at (plain s)) using (E; S; vis; vis-anc; seenS; found; module Over)

  private
    there-on : ∀ {rx} → Met S rx → Met E (eachRows f rx)
    there-on {rx} m = let (rs , run , _ , _ , eq , _) = Over.each-go rx m (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) m in subst (Met E) eq run

    back-on : ∀ {rs} → Met E rs → Σ _ λ rx → Met S rx × Prefix _≡_ rs (eachRows f rx)
    back-on {rs} m with snoc-view rs
    ... | inj₁ refl = [] , [] , []
    ... | inj₂ (ys , (k , e) , refl) with run-row m (∈-++⁺ʳ ys (here refl))
    ...   | kE , vi with vis kE vi
    ...     | q , v with vis-anc v
    ...       | e₀ , x₀ , vi₀ with reach (plain s) (simulated (plain s)) [] (seenS x₀ vi₀) vi₀ tt
    ...         | rs″ , mS with found (at-func (plain (spread f s))) m v rs″ mS
    ...           | rs′ , _ , longer , _ , eq = rs″ ++ [ (q , e₀) ] , mS , subst (Prefix _≡_ _) eq longer

  spread-laid : Laid s (spread f s) (eachRows f)
  spread-laid = record { onto = there-on ; from = back-on }
