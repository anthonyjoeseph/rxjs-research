{-# OPTIONS --safe --guardedness #-}

-- ROWS STREWN over the rows of one source: each at one of finitely many
-- places, or a fixed step under a source row.  Merging rows so strewn
-- leaves them strewn, one step deeper at most.
module composite.proof.common.Strewn where

open import Data.List using (List; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; Path; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; out; LaneOf; module Joining; module Merge)
open import denotation.Laws.Worlds using (⊕-assoc)

module _ (Base : Pos → Set) where
  Strewn : List Pos → List Path → Pos → Set
  Strewn fixed paths k = k ∈ fixed ⊎ Σ Pos λ y → Base y × Σ Path λ zs → zs ∈ paths × k ≡ y ⊕ zs

-- One effect under.
deeper : List Pos → List Pos
deeper = L.map (_⊕ [ ix 0 ])

longer : List Path → List Path
longer = L.map (_++ [ ix 0 ])

module _ {Base : Pos → Set} where
  strewnˡ : ∀ {f f′ p p′ k} → Strewn Base f p k → Strewn Base (f ++ f′) (p ++ p′) k
  strewnˡ (inj₁ i)                     = inj₁ (∈-++⁺ˡ i)
  strewnˡ (inj₂ (y , b , zs , i , eq)) = inj₂ (y , b , zs , ∈-++⁺ˡ i , eq)

  strewnʳ : ∀ {f f′ p p′ k} → Strewn Base f′ p′ k → Strewn Base (f ++ f′) (p ++ p′) k
  strewnʳ {f} (inj₁ i)                             = inj₁ (∈-++⁺ʳ f i)
  strewnʳ {p = p} (inj₂ (y , b , zs , i , eq)) = inj₂ (y , b , zs , ∈-++⁺ʳ p i , eq)

  strewn-on : ∀ ws {f p k} → Strewn Base f p k → Strewn Base (L.map (_⊕ ws) f) (L.map (_++ ws) p) (k ⊕ ws)
  strewn-on ws (inj₁ i)                        = inj₁ (∈-map⁺ (_⊕ ws) i)
  strewn-on ws (inj₂ (y , b , zs , i , refl)) = inj₂ (y , b , zs ++ ws , ∈-map⁺ (_++ ws) i , ⊕-assoc y zs ws)

  strewn-under : ∀ {f p k} → Strewn Base f p k → Strewn Base (deeper f) (longer p) (k ⊕ [ ix 0 ])
  strewn-under = strewn-on [ ix 0 ]

  strewn-merge : ∀ {A B : Set} {f : A → Den B} {o : EmissionSet A} {fs ps} → (∀ {q e} → o q e → Strewn Base fs ps q)
               → (∀ {q a k e} → o q (out a) → LaneOf f q a k e → Strewn Base fs ps k)
               → ∀ {k e} → Merge.JoinT f o k e → Strewn Base (fs ++ deeper fs) (ps ++ longer ps) k
  strewn-merge so sl (Joining.val x)               = strewnʳ (strewn-under (so x))
  strewn-merge so sl (Joining.step x)              = strewnˡ (so x)
  strewn-merge so sl (Joining.opin x)              = strewnˡ (so x)
  strewn-merge so sl (Joining.oend x _)            = strewnˡ (so x)
  strewn-merge so sl (Joining.opass x _)           = strewnˡ (so x)
  strewn-merge so sl (Joining.lane x _ l _ _)      = strewnˡ (sl x l)
  strewn-merge so sl (Joining.lend x _ l _ _ _)    = strewnˡ (sl x l)
  strewn-merge so sl (Joining.lpass x _ l _ _ _)   = strewnˡ (sl x l)
  strewn-merge so sl (Joining.left x _ l _ _)      = strewnˡ (sl x l)
