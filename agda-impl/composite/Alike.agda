{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS BUILT ALIKE OVER RELATED VALUES.  `Alike G R s t`: `s` and `t`
-- are the same tree but for their values, which `R` relates, and for a
-- `map` one side may have alone.  An operator that never inspects its
-- values takes related sources to related programs, so it commutes with
-- `map`: relate a value to its image.
module composite.Alike where

open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out; end)
open import simultaneous.Layers using (at)

Rel : Set → Set → Set₁
Rel A B = A → B → Set

-- The handles in scope, related one by one.
data Handles : List Set → List Set → Set₁ where
  []  : Handles [] []
  _∷_ : ∀ {A B Γ Δ} → Rel A B → Handles Γ Δ → Handles (A ∷ Γ) (B ∷ Δ)

data Handle : ∀ {Γ Δ A B} → Handles Γ Δ → Rel A B → A ∈ Γ → B ∈ Δ → Set₁ where
  here  : ∀ {A B Γ Δ} {R : Rel A B} {G : Handles Γ Δ} → Handle (R ∷ G) R (here refl) (here refl)
  there : ∀ {A B X Y Γ Δ} {R : Rel A B} {S : Rel X Y} {G : Handles Γ Δ} {i j} → Handle G R i j → Handle (S ∷ G) R (there i) (there j)

mutual
  data Alike {Γ Δ} (G : Handles Γ Δ) : ∀ {A B} → Rel A B → Obs Timeline Γ A → Obs Timeline Δ B → Set₁ where
    coldᵃ      : ∀ {A} {R : Rel A A} (c : Timeline A) → (∀ a → R a a) → Alike G R (cold c) (cold c)
    emptyᵃ     : ∀ {A B} {R : Rel A B} → Alike G R empty empty
    ofᵃ        : ∀ {A B} {R : Rel A B} {xs ys} → Pointwise R xs ys → Alike G R (of xs) (of ys)
    mapᵃ       : ∀ {A B X Y} {R : Rel A B} {S : Rel X Y} {f g s t} → (∀ {a b} → R a b → S (f a) (g b))
               → Alike G R s t → Alike G S (map f s) (map g t)
    mapʳ       : ∀ {A B Y} {R : Rel A B} {S : Rel A Y} {g s t} → (∀ {a b} → R a b → S a (g b))
               → Alike G R s t → Alike G S s (map g t)
    scanᵃ      : ∀ {A B X Y} {R : Rel A B} {S : Rel X Y} {f g y z s t} → (∀ {x y a b} → S x y → R a b → S (f x a) (g y b)) → S y z
               → Alike G R s t → Alike G S (scan f y s) (scan g z t)
    takeWhileᵃ : ∀ {A B} {R : Rel A B} {p q s t} i → (∀ {a b} → R a b → p a ≡ q b)
               → Alike G R s t → Alike G R (takeWhile i p s) (takeWhile i q t)
    flatMapᵃ   : ∀ {A B X Y} {R : Rel A B} {S : Rel X Y} {f g s t} op → (∀ {a b} → R a b → Alike G S (f a) (g b))
               → Alike G R s t → Alike G S (flatMap op f s) (flatMap op g t)
    connectᵃ   : ∀ {A B X Y} {R : Rel A B} {S : Rel X Y} {s t b c} → Alike G R s t → Alike (R ∷ G) S b c
               → Alike G S (connect s b) (connect t c)
    connectedᵃ : ∀ {A B} {R : Rel A B} {i j} → Handle G R i j → Alike G R (connected i) (connected j)
    deferᵃ     : ∀ {A B} {R : Rel A B} {l m} → Alike∞ G R l m → Alike G R (defer l) (defer m)

  record Alike∞ {Γ Δ} (G : Handles Γ Δ) {A B} (R : Rel A B) (l : Later Timeline Γ A) (m : Later Timeline Δ B) : Set₁ where
    coinductive
    field force : Alike G R (Later.force l) (Later.force m)

-- Closed programs showing related values at the same positions, and
-- completing at the same one.
SameRows : ∀ {A B} → Rel A B → Obs Timeline [] A → Obs Timeline [] B → Set
SameRows R s t =
    (∀ {q a} → at s q (out a) → Σ _ λ b → at t q (out b) × R a b)
  × (∀ {q b} → at t q (out b) → Σ _ λ a → at s q (out a) × R a b)
  × (∀ {q} → at s q end → at t q end)
  × (∀ {q} → at t q end → at s q end)
