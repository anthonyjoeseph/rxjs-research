{-# OPTIONS --guardedness #-}

-- THE COMPOSITE OPERATOR SPEC: what is true of the operators of
-- `composite.Operators` for every program.
--
-- "SO FAR" LAWS hold of every run.  "AT THE END" LAWS speak of a run that
-- completed.  Neither says a program completes unless it does so in as
-- many words (`Finishes`, `Ends`): a notifier that never yields hangs
-- `buffer` in rxjs too, and a program can complete and then hang inside
-- the call that subscribed it, so what follows it is never reached: those
-- laws ask that it be `Live`.
module composite.Laws where

open import Data.List using ([])
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≟_)
open import Data.Product using (_×_; Σ; proj₂)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (mergeᶠ; flatMap)
open import simultaneous.SObs using (SObs)
open import simultaneous.Relations using (events; batched; Met; values; Ends; ranked; stampedᴮ)
import simultaneous.Spec as Grouping
open Grouping _≟_ using (batchSimultaneousᴰ)
open import composite.Operators using (switchMap; exhaustMap; window; diamond; announced)
open import composite.Runs using (timed)
open import composite.Shapes using (Settled; AtMost; Latest; started)

------------------------------------------------------------------------
-- Nothing lost, nothing reordered

postulate
  window-merges : ∀ {A X} (c : SObs [] X) (s : SObs [] A) {rs} → Met (events (window (mergeᶠ nothing) id c s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (timed rs) (timed rs′)
                × (Ends rs → Ends rs′ × timed rs ≡ timed rs′)

------------------------------------------------------------------------
-- Glitch-freedom

postulate
  diamond-settles : ∀ {A B} (f : A → B) (s : SObs [] A) {rs} → Met (ranked (batched (diamond f s))) rs
    → All (λ g → Settled f (proj₂ g)) (stampedᴮ rs)

------------------------------------------------------------------------
-- Subscriptions

postulate
  merge-bounded : ∀ {A B} n (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs → AtMost n 0 (values rs)

  exhaust-bounded : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (exhaustMap (announced f) s)) rs → AtMost 1 0 (values rs)

  switch-latest : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (switchMap (announced f) s)) rs → Latest nothing (values rs)

  lanes-in-order : ∀ {A B} n (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (started (values rs)) (values rs′)
