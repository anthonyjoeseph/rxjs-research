{-# OPTIONS --safe --guardedness #-}

-- A REJOINED ROW: a hot's row past the subscription one `sub` down, a pin
-- read as a skip.  A rejoined end is the hot's end, a rejoined value the
-- hot's value.
module library.Rejoined where

open import Data.Bool using (if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; sub; last; _⊕_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; _≺_; EmissionSet)
open import denotation.Laws.Worlds using (_⊑_; InvAt; ⊑-trans; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Count using (child)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; rejoin)
open import quickcheck.Tabled.Exact.Base using (cm⁺; when⁺; fromT)
open import library.TableRows using (RjRow; rejoin-inv; unpin)

-- A rejoined row: a row past the subscription one `sub` down, a pin as a
-- skip.
rejoin-skip : ∀ {X : Set} q (L : Tb.Listed X) {k e} → (k , e) ∈ rows L → q ≺ k → (∀ {a} → ¬ e ≡ out a) → ¬ e ≡ end
            → (k ⊕ [ sub q ] , skip) ∈ rows (rejoin q L)
rejoin-skip q L {e = skip}  m qk _  _  = cm⁺ m (when⁺ (fromT qk))
rejoin-skip q L {e = pin _} m qk _  _  = cm⁺ m (when⁺ (fromT qk))
rejoin-skip q L {e = out _} m qk no _  = ⊥-elim (no refl)
rejoin-skip q L {e = end}   m qk _  ne = ⊥-elim (ne refl)

rejoin-end : ∀ {X : Set} q (L : Tb.Listed X) {k} → (k , end) ∈ rows L → q ≺ k → (k ⊕ [ sub q ] , end) ∈ rows (rejoin q L)
rejoin-end q L {k} m qk =
  cm⁺ m (subst (λ b → (k ⊕ [ sub q ] , end) ∈ (if b then [ k ⊕ [ sub q ] , end ] else [ q ⊕ [ last ] , end ])) (sym (fromT qk)) (here refl))

-- A rejoined end is a hot end, a rejoined value a hot value.
unpin-end : ∀ {X : Set} {e₀ : Ev X} → end ≡ unpin e₀ → e₀ ≡ end
unpin-end {e₀ = end}   refl = refl
unpin-end {e₀ = out _} ()
unpin-end {e₀ = skip}  ()
unpin-end {e₀ = pin _} ()

skip≢end : ∀ {X W : Set} → _≡_ {A = Ev X} skip end → W
skip≢end ()

-- A rejoined end, the hot's rows all past the reader, is the hot's end
-- one `sub` down.
rejoined-end : ∀ {X : Set} q (L : Tb.Listed X) {c} → (∀ {k e} → (k , e) ∈ rows L → q ≺ k) → (c , end) ∈ rows (rejoin q L)
             → Σ Pos λ es → (es , end) ∈ rows L × c ≡ es ⊕ [ sub q ]
rejoined-end q L sp r = back (rejoin-inv q L r)
  where
    back : ∀ {c} → RjRow q L c end → Σ Pos λ es → (es , end) ∈ rows L × c ≡ es ⊕ [ sub q ]
    back (inj₁ (h , _ , mh , _ , eq , ee)) = h , subst (λ e → (h , e) ∈ rows L) (unpin-end ee) mh , eq
    back (inj₂ (_ , mh , nlt , _ , _))     = ⊥-elim (nlt (sp mh))

unpin-out : ∀ {X : Set} {e₀ : Ev X} {x} → out x ≡ unpin e₀ → e₀ ≡ out x
unpin-out {e₀ = out _} refl = refl
unpin-out {e₀ = end}   ()
unpin-out {e₀ = skip}  ()
unpin-out {e₀ = pin _} ()

-- Of two rows of a flat table, the first before: the first is no prefix
-- of the second, so what lies two labels under it lies before the
-- second.
below-before : ∀ {C : Set} {H s} {X : EmissionSet C} → InvAt H s X → ∀ {q c e e′} → X q e → X c e′ → q ≺ c → ∀ l l′
             → ((q ⊕ [ l ]) ⊕ [ l′ ]) ≺ c
below-before {X = X} I {q} {c} {e′ = e′} x x′ qc l l′ = go (child {q} {c} l qc)
  where
    no-pre : q ⊑ c → ⊥
    no-pre ([] , eq)     = ≺-irrefl {c} (subst (_≺ c) (trans (sym (⊕-identityʳ q)) (sym eq)) qc)
    no-pre (m ∷ ms , eq) = InvAt.flat I x (subst (λ z → X z e′) eq x′)

    go : q ⊑ c ⊎ (q ⊕ [ l ]) ≺ c → ((q ⊕ [ l ]) ⊕ [ l′ ]) ≺ c
    go (inj₁ le) = ⊥-elim (no-pre le)
    go (inj₂ lt) with child {q ⊕ [ l ]} {c} l′ lt
    ... | inj₂ lt′ = lt′
    ... | inj₁ le  = ⊥-elim (no-pre (⊑-trans {q} {q ⊕ [ l ]} {c} ([ l ] , refl) le))
