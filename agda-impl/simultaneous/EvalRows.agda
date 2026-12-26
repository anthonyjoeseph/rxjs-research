{-# OPTIONS --safe --guardedness #-}

-- AN EVALUATOR'S VALUE ROWS, READ BACK ONE LAYER: `simultaneous.DenRows`
-- on a program's meaning rather than on an operator's.  Each takes the
-- program apart by its former and hands back its parts' rows, so a proof
-- over a variable evaluator never writes a program out.
module simultaneous.EvalRows where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup) renaming (_∷_ to _∷ᴬ_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Maybe using (nothing; just)

open import Tree using (Obs; mergeᶠ; empty; of; map; scan; takeWhile; flatMap; connect; connected)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (out; hot; Proper; DenEnv; enter; _≺_)
open import denotation.Laws.Reads using (Eval; Reads; row-is)
open import simultaneous.DenRows using (conn-out; merge-out; map-out′; scan-out; take-row; of-mem; module Cat)

module EvalRows (𝓔 : Eval) (R : Reads 𝓔) where
  open Reads R

  of-r : ∀ {Δ X} (xs : List X) (env : DenEnv Δ) {p k y} → enter (𝓔 (of xs) env) p k (out y) → y ∈ xs
  of-r xs env r = of-mem _ 0 xs (proj₁ (row-is (of-is xs env) r))

  empty-r : ∀ {Δ X} (env : DenEnv Δ) {p k} {y : X} → enter (𝓔 empty env) p k (out y) → ⊥
  empty-r env r with row-is (empty-is env) r
  ... | () , _

  map-r : ∀ {Δ A B} (f : A → B) (s : Obs Timeline Δ A) (env : DenEnv Δ) p {k y} → enter (𝓔 (map f s) env) p k (out y)
        → Σ A λ x → enter (𝓔 s env) p k (out x) × y ≡ f x
  map-r f s env p r = map-out′ f (𝓔 s env) p (row-is (map-is f s env) r)

  scan-r : ∀ {Δ A B} (f : B → A → B) z (s : Obs Timeline Δ A) (env : DenEnv Δ) p {k y} → enter (𝓔 (scan f z s) env) p k (out y)
         → Σ B λ st → Σ A λ a → enter (𝓔 s env) p k (out a) × y ≡ f st a
  scan-r f z s env p r = scan-out f z (𝓔 s env) p (row-is (scan-is f z s env) r)

  take-r : ∀ {Δ A} i (keep : A → Bool) (s : Obs Timeline Δ A) (env : DenEnv Δ) p {k y} → enter (𝓔 (takeWhile i keep s) env) p k (out y)
         → Σ Pos λ q → enter (𝓔 s env) p q (out y)
  take-r i keep s env p r = take-row i keep (𝓔 s env) p (row-is (take-is i keep s env) r)

  merge-r : ∀ {Δ A B} (f : A → Obs Timeline Δ B) (s : Obs Timeline Δ A) (env : DenEnv Δ) p {k y}
          → enter (𝓔 (flatMap (mergeᶠ nothing) f s) env) p k (out y)
          → Σ Pos λ q → Σ A λ x → enter (𝓔 s env) p q (out x) × enter (𝓔 (f x) env) (q ⊕ [ ix 1 ]) k (out y) × (q ⊕ [ ix 1 ]) ≺ k
  merge-r f s env p r = merge-out (λ a → 𝓔 (f a) env) (𝓔 s env) p (row-is (flat-is (mergeᶠ nothing) f s env) r)

  -- A concat of two: the first's lane, or the second's.
  cat-r : ∀ {Δ B} (f : Bool → Obs Timeline Δ B) (env : DenEnv Δ) p {k y}
        → enter (𝓔 (flatMap (mergeᶠ (just 1)) f (of (true ∷ false ∷ []))) env) p k (out y)
        → enter (𝓔 (f true) env) ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) k (out y) ⊎ Σ Pos λ s → enter (𝓔 (f false) env) s k (out y)
  cat-r f env p r = Cat.cat-out (λ b → 𝓔 (f b) env) p (row-is (pair-is (mergeᶠ (just 1)) f (true ∷ false ∷ []) env) r)

  -- A connect's value: its body's, the source hot from the connect's
  -- first subscription.
  conn-r : ∀ {Δ A B} (s : Obs Timeline Δ A) (b : Obs Timeline (A ∷ Δ) B) (env : DenEnv Δ) p {k y} → enter (𝓔 (connect s b) env) p k (out y)
         → enter (𝓔 b (hot (Proper (enter (𝓔 s env) (p ⊕ [ ix 1 ]))) ∷ᴬ env)) (p ⊕ [ ix 0 ]) k (out y)
  conn-r s b env p r = conn-out (𝓔 s env) (λ h → 𝓔 b (h ∷ᴬ env)) p (row-is (conn-is s b env) r)

  cd-r : ∀ {Δ A} (i : A ∈ Δ) (env : DenEnv Δ) p {k y} → enter (𝓔 (connected i) env) p k (out y) → enter (lookup env i) p k (out y)
  cd-r i env p r = row-is {p = p} (cd-is i env) r
