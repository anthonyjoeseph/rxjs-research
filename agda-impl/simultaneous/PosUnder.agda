{-# OPTIONS --safe --guardedness #-}

-- POSITIONS UNDER A POSITION: what lies past one lies past everything
-- under it, or is under it itself; and a child's order is its parent's
-- against anything the parent does not lead.
module simultaneous.PosUnder where

open import Data.Bool using (true; false; T; not)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (inside; ix; sub; last; _⊕_)
open import denotation.Events using (<ᵖ-apart; <ᵖ-part)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺-irrefl; ≺→≼; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (_⊑_; ⊕-assoc; ⊕-identityʳ; ⊑-refl; ⊑-snoc⁺; ⊑-trans; ⊑-inside; inside-⊑)

-- Past a position and not under it: past everything under it.
past-sub : ∀ {b y k} → b ⊑ y → b ≼ k → ¬ b ⊑ k → y ≺ k
past-sub {b} {k = k} (zs , refl) bk nb with ≼-split {b} {k} bk
... | inj₂ refl = ⊥-elim (nb (⊑-refl b))
... | inj₁ lt   = Equivalence.from T-≡ (<ᵖ-apart b k zs (Equivalence.to T-≡ lt) (λ ys eq → nb (ys , eq)))

-- Between a position and one under it: under it too.
sub-between : ∀ {b y q} → b ⊑ y → b ≼ q → q ≼ y → b ⊑ q
sub-between {b} {y} {q} by bq qy with T? (inside b q)
... | yes ins = inside-⊑ b q ins
... | no nins = ⊥-elim (qy (past-sub by bq (λ h → nins (⊑-inside h))))

-- Past a position not under it: past its children.
past-child : ∀ {o b} l → o ≺ b → ¬ o ⊑ b → (o ⊕ [ l ]) ≺ b
past-child {o} {b} l lt nsub = Equivalence.from T-≡ (<ᵖ-apart o b [ l ] (Equivalence.to T-≡ lt) (λ ys eq → nsub (ys , eq)))

-- Leading no position: nor do its children.
under-child : ∀ {b q} l → ¬ q ⊑ b → ¬ (q ⊕ [ l ]) ⊑ b
under-child {b} {q} l nqb h = nqb (⊑-trans (⊑-snoc⁺ q) h)

not-T : ∀ {x} → ¬ T x → T (not x)
not-T {false} _ = tt
not-T {true}  n = ⊥-elim (n tt)

T-not : ∀ {x} → T (not x) → ¬ T x
T-not {false} _ ()
T-not {true}  ()

-- Past a position: past its first child, unless over that.
ix0-first : ∀ {j z} → j ≺ z → ¬ (j ⊕ [ ix 0 ]) ⊑ z → (j ⊕ [ ix 0 ]) ≺ z
ix0-first {j} {z} lt nj with T? (inside j z)
... | no ni = past-child {j} {z} (ix 0) lt (λ h → ni (⊑-inside h))
... | yes ins with inside-⊑ j z ins
...   | [] , refl                  = ⊥-elim (≺-irrefl {j} (subst (j ≺_) (⊕-identityʳ j) lt))
...   | (ix zero ∷ ys) , refl      = ⊥-elim (nj (ys , sym (⊕-assoc j [ ix 0 ] ys)))
...   | (ix (suc _) ∷ ys) , refl   = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)
...   | (sub _ ∷ ys) , refl        = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)
...   | (last ∷ ys) , refl         = Equivalence.from T-≡ (<ᵖ-part j [] ys refl)

-- A row made at a row's first child keeps that row's order against a pair
-- no made row lies over.
first-child : ∀ {j j* z z*} → (j ≺ z → j* ≺ z*) × (j* ≺ z* → j ≺ z)
            → ¬ (j ⊕ [ ix 0 ]) ⊑ z → ¬ (j* ⊕ [ ix 0 ]) ⊑ z*
            → ((j ⊕ [ ix 0 ]) ≺ z → (j* ⊕ [ ix 0 ]) ≺ z*) × ((j* ⊕ [ ix 0 ]) ≺ z* → (j ⊕ [ ix 0 ]) ≺ z)
first-child {j} {j*} {z} {z*} (f , b) n n* =
  (λ lt → ix0-first (f (≺-trans {j} {j ⊕ [ ix 0 ]} {z} (≺-ext j []) lt)) n*)
  , (λ lt → ix0-first (b (≺-trans {j*} {j* ⊕ [ ix 0 ]} {z*} (≺-ext j* []) lt)) n)

-- A position not under `p`: before `p`'s child exactly when before `p`.
off-child : ∀ {p k} l → ¬ p ⊑ k → (k ≺ p → k ≺ (p ⊕ [ l ])) × (k ≺ (p ⊕ [ l ]) → k ≺ p)
off-child {p} {k} l np = (λ lt → ≺-trans {k} {p} {p ⊕ [ l ]} lt (≺-ext p [])) , back
  where
    back : k ≺ (p ⊕ [ l ]) → k ≺ p
    back lt with ≼-or-≻ p k
    ... | inj₂ kp = kp
    ... | inj₁ pk = ⊥-elim (np (sub-between {p} {p ⊕ [ l ]} {k} (⊑-snoc⁺ p) pk (≺→≼ {k} {p ⊕ [ l ]} lt)))
