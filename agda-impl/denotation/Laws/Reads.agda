-- AN EVALUATOR, BY THE EQUATIONS ITS FORMERS SATISFY.  The meaning, its
-- approximants and their cuts read every former but `cold` and `defer`
-- alike.  A fact proved over any evaluator that `Reads` holds of each of
-- them, and a program under a variable evaluator cannot run.
module denotation.Laws.Reads where

open import Data.Bool using (Bool)
open import Data.List using (List; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup) renaming (_∷_ to _∷ᴬ_)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst)

open import Tree using (Obs; empty; of; map; scan; takeWhile; flatMap; connect; connected)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Den; DenEnv; enter; After; module Op; approx; ⟦_⟧)
open import denotation.Laws.Cut using (capprox)

Eval : Set₁
Eval = ∀ {Γ A} → Obs Timeline Γ A → DenEnv Γ → Den A

record Reads (𝓔 : Eval) : Set₁ where
  field
    empty-is : ∀ {Γ A} (ρ : DenEnv Γ) → 𝓔 (empty {A = A}) ρ ≡ Op.empty
    of-is    : ∀ {Γ A} (xs : List A) (ρ : DenEnv Γ) → 𝓔 (of xs) ρ ≡ Op.of xs
    map-is   : ∀ {Γ A B} (f : A → B) (s : Obs Timeline Γ A) (ρ : DenEnv Γ) → 𝓔 (map f s) ρ ≡ Op.map f (𝓔 s ρ)
    scan-is  : ∀ {Γ A B} (f : B → A → B) z (s : Obs Timeline Γ A) (ρ : DenEnv Γ) → 𝓔 (scan f z s) ρ ≡ Op.scan f z (𝓔 s ρ)
    take-is  : ∀ {Γ A} i (keep : A → Bool) (s : Obs Timeline Γ A) (ρ : DenEnv Γ) → 𝓔 (takeWhile i keep s) ρ ≡ Op.takeWhile i keep (𝓔 s ρ)
    flat-is  : ∀ {Γ A B} op (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : DenEnv Γ)
             → 𝓔 (flatMap op f s) ρ ≡ Op.flatMap op (λ a → 𝓔 (f a) ρ) (𝓔 s ρ)
    conn-is  : ∀ {Γ A B} (s : Obs Timeline Γ A) (b : Obs Timeline (A ∷ Γ) B) (ρ : DenEnv Γ)
             → 𝓔 (connect s b) ρ ≡ Op.connect (𝓔 s ρ) (λ h → 𝓔 b (h ∷ᴬ ρ))
    cd-is    : ∀ {Γ A} (i : A ∈ Γ) (ρ : DenEnv Γ) → 𝓔 (connected i) ρ ≡ lookup ρ i

  -- A flatMap over listed values reads its lanes there.
  pair-is : ∀ {Γ A B} op (f : A → Obs Timeline Γ B) (xs : List A) (ρ : DenEnv Γ)
          → 𝓔 (flatMap op f (of xs)) ρ ≡ Op.flatMap op (λ a → 𝓔 (f a) ρ) (Op.of xs)
  pair-is op f xs ρ = trans (flat-is op f (of xs) ρ) (cong (Op.flatMap op (λ a → 𝓔 (f a) ρ)) (of-is xs ρ))

-- A denotation's row, of an equal one's.
row-is : ∀ {X} {d d′ : Den X} {p k e} → d ≡ d′ → enter d p k e → enter d′ p k e
row-is {p = p} {k} {e} eq = subst (λ w → enter w p k e) eq

after-is : ∀ {X} {d d′ : Den X} {p k e} → d ≡ d′ → After d p k e → After d′ p k e
after-is {p = p} {k} {e} eq = subst (λ w → After w p k e) eq

approx-reads : ∀ n → Reads (approx n)
approx-reads n = record
  { empty-is = λ _ → refl ; of-is = λ _ _ → refl ; map-is = λ _ _ _ → refl ; scan-is = λ _ _ _ _ → refl
  ; take-is = λ _ _ _ _ → refl ; flat-is = λ _ _ _ _ → refl ; conn-is = λ _ _ _ → refl ; cd-is = λ _ _ → refl }

sem-reads : Reads ⟦_⟧
sem-reads = record
  { empty-is = λ _ → refl ; of-is = λ _ _ → refl ; map-is = λ _ _ _ → refl ; scan-is = λ _ _ _ _ → refl
  ; take-is = λ _ _ _ _ → refl ; flat-is = λ _ _ _ _ → refl ; conn-is = λ _ _ _ → refl ; cd-is = λ _ _ → refl }

opaque
  unfolding capprox
  capprox-reads : ∀ N n → Reads (capprox N n)
  capprox-reads N n = record
    { empty-is = λ _ → refl ; of-is = λ _ _ → refl ; map-is = λ _ _ _ → refl ; scan-is = λ _ _ _ _ → refl
    ; take-is = λ _ _ _ _ → refl ; flat-is = λ _ _ _ _ → refl ; conn-is = λ _ _ _ → refl ; cd-is = λ _ _ → refl }

-- A flatMap over a hot's rows, each listing its values, cut.
opaque
  unfolding capprox
  each-cut : ∀ {Γ X Y Z} K n op (g : Y → Obs Timeline Γ Z) o (gv : X → List Y) (i : X ∈ Γ) (ρ : DenEnv Γ)
           → capprox K n (flatMap op g (flatMap o (λ x → of (gv x)) (connected i))) ρ
           ≡ Op.flatMap op (λ a → capprox K n (g a) ρ) (Op.flatMap o (λ x → Op.of (gv x)) (lookup ρ i))
  each-cut K n op g o gv i ρ = refl

  listed-cut : ∀ {Γ X Y} K n o (gv : X → List Y) (i : X ∈ Γ) (ρ : DenEnv Γ)
             → capprox K n (flatMap o (λ x → of (gv x)) (connected i)) ρ ≡ Op.flatMap o (λ x → Op.of (gv x)) (lookup ρ i)
  listed-cut K n o gv i ρ = refl
