{-# OPTIONS --guardedness #-}

-- THE COMPOSITE OPERATOR SPEC: what is true of the operators of
-- `composite.Operators` for every program.
--
-- "SO FAR" LAWS hold of every run.  "AT THE END" LAWS speak of a run that
-- completed.  Neither says a program completes unless it does so in as
-- many words (`Finishes`, `Ends`): a notifier that never yields hangs
-- `buffer` in rxjs too.
module composite.Laws where

open import Data.Bool using (Bool; T; _∧_)
open import Data.List using (List; []; [_]; concat; length; replicate; foldr)
import Data.List as L
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Linked using (Linked)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc; _≤_; _+_; _≟_)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Function using (id)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open import Tree using (Obs; mergeᶠ; empty; of; map; scan; takeWhile; flatMap; merge)
open import denotation.Events using (Timeline)
open import denotation.Position using (tick)
open import denotation.EmissionSet using (out; end; Unpinned; _≺_; _≼_)
open import simultaneous.SObs using (SObs)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Relations using (events; batched; Met; outs; values; Ends; ranked; stampedᴮ)
import simultaneous.Spec as Grouping
open Grouping _≟_ using (batchSimultaneousᴰ)
open import composite.Operators using (mergeMap; concatMap; switchMap; exhaustMap; filter; take; distinctUntilChanged; pairwise; concatᵒ; repeat; bufferCount; buffer; window; halves; diamond; delay; debounceTime; throttleTime; expand; expandOne; announced)
open import composite.Runs using (timed; _≈_; Finishes; Live; wait)
open import composite.Shapes using (Sized; Settled; AtMost; Latest; started; Sync; SameValues; Pipeline; piped; listed; Rose; kids; preorder; levelorder)
open import composite.Alike using (Alike; Itself; SameRows; [])

------------------------------------------------------------------------
-- Nothing lost, nothing reordered

postulate
  buffer-joins : ∀ {A X} (c : SObs [] X) (s : SObs [] A) {rs} → Met (events (buffer c s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′)
                × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)

  bufferCount-joins : ∀ {A} n (s : SObs [] A) {rs} → Met (events (bufferCount n s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (concat (values rs)) (values rs′)
                × (Ends rs → Ends rs′ × concat (values rs) ≡ values rs′)

  bufferCount-finishes : ∀ {A} n (s : SObs [] A) {vs} → Finishes s vs
    → Σ _ λ bs → Finishes (bufferCount n s) bs × concat bs ≡ vs

  bufferCount-sizes : ∀ {A} n (s : SObs [] A) {rs} → Met (events (bufferCount n s)) rs → Sized (suc n) (values rs)

  window-merges : ∀ {A X} (c : SObs [] X) (s : SObs [] A) {rs} → Met (events (window (mergeᶠ nothing) id c s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (timed rs) (timed rs′)
                × (Ends rs → Ends rs′ × timed rs ≡ timed rs′)

  partition-merges : ∀ {A} (p : A → Bool) (s : SObs [] A) → halves p s ≈ s

------------------------------------------------------------------------
-- Every output obeys a rule

postulate
  scan-linked : ∀ {A B} (R : B → B → Set) (f : B → A → B) z (s : SObs [] A) → (∀ b a → R b (f b a))
    → ∀ {rs} → Met (events (scan f z s)) rs → Linked R (values rs)

  distinct-neighbours : ∀ {A} (_≟ᴬ_ : DecidableEquality A) (s : SObs [] A) {rs}
    → Met (events (distinctUntilChanged _≟ᴬ_ s)) rs → Linked _≢_ (values rs)

  pairwise-chains : ∀ {A} (s : SObs [] A) {rs} → Met (events (pairwise s)) rs → Linked (λ p q → proj₂ p ≡ proj₁ q) (values rs)

  filter-holds : ∀ {A} (p : A → Bool) (s : SObs [] A) {rs} → Met (events (filter p s)) rs → All (λ a → T (p a)) (values rs)

  take-bounds : ∀ {A} n (s : SObs [] A) {rs} → Met (events (take n s)) rs → length (values rs) ≤ n

------------------------------------------------------------------------
-- Two programs are the same program

postulate
  mergeMap-of : ∀ {A B} (f : A → B) (s : SObs [] A) → mergeMap (λ a → of [ f a ]) s ≈ map f s

  concatMap-sync : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) → (∀ a → Sync (f a)) → concatMap f s ≈ mergeMap f s

  filter-filter : ∀ {A} (p q : A → Bool) (s : SObs [] A) → filter q (filter p s) ≈ filter (λ a → p a ∧ q a) s

  takeWhile-takeWhile : ∀ {A} i (p q : A → Bool) (s : SObs [] A) → takeWhile i q (takeWhile i p s) ≈ takeWhile i (λ a → p a ∧ q a) s

  merge-comm : ∀ {A} (s t : SObs [] A) → Live s → Live t
    → (∀ {q r a b} → events s q (out a) → events t r (out b) → tick q ≢ tick r) → merge s t ≈ merge t s

  pipeline-of : ∀ {A B} (p : Pipeline A B) (xs : List A) → piped p (of xs) ≈ of (listed p xs)

  flatMap-of-left : ∀ {A B} op (a : A) (f : A → SObs [] B) → op ≢ mergeᶠ (just 0) → flatMap op f (of [ a ]) ≈ f a

  flatMap-of-right : ∀ {A} op (s : SObs [] A) → op ≢ mergeᶠ (just 0) → flatMap op (λ a → of [ a ]) s ≈ s

  mergeMap-assoc : ∀ {A B C} (g : B → SObs [] C) (f : A → SObs [] B) (s : SObs [] A)
    → mergeMap g (mergeMap f s) ≈ mergeMap (λ a → mergeMap g (f a)) s

  concatMap-assoc : ∀ {A B C} (g : B → SObs [] C) (f : A → SObs [] B) (s : SObs [] A)
    → Live (concatMap g (concatMap f s)) → Live (concatMap (λ a → concatMap g (f a)) s)
    → SameValues (concatMap g (concatMap f s)) (concatMap (λ a → concatMap g (f a)) s)

------------------------------------------------------------------------
-- Glitch-freedom

postulate
  diamond-settles : ∀ {A B} (f : A → B) (s : SObs [] A) {rs} → Met (ranked (batched (diamond f s))) rs
    → All (λ g → Settled f (proj₂ g)) (stampedᴮ rs)

  -- No instant is batched twice, so a batched run grouped again only
  -- wraps each batch.  Stated of the grouping: the batcher itself reads
  -- marks, and what it sends carries none.
  batched-once : ∀ {A} (s : SObs [] A) {rs} → Met (ranked (batched s)) rs
    → batchSimultaneousᴰ (stampedᴮ rs) ≡ L.map (λ g → proj₁ g , [ proj₂ g ]) (stampedᴮ rs)

  map-instants : ∀ {A B} (f : A → B) (s : SObs [] A) {rs} → Met (events (map f s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × outs rs ≡ L.map (λ r → proj₁ r , f (proj₂ r)) (outs rs′)

  scan-instants : ∀ {A B} (f : B → A → B) z (s : SObs [] A) {rs} → Met (events (scan f z s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × L.map proj₁ (outs rs) ≡ L.map proj₁ (outs rs′)

  filter-instants : ∀ {A} (p : A → Bool) (s : SObs [] A) {rs} → Met (events (filter p s)) rs
    → Σ _ λ rs′ → Met (events s) rs′
        × L.map (λ r → instantOf (proj₁ r) , proj₂ r) (outs rs) ⊆ L.map (λ r → instantOf (proj₁ r) , proj₂ r) (outs rs′)

------------------------------------------------------------------------
-- Subscriptions

postulate
  merge-bounded : ∀ {A B} n (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs → AtMost n 0 (values rs)

  exhaust-bounded : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (exhaustMap (announced f) s)) rs → AtMost 1 0 (values rs)

  switch-latest : ∀ {A B} (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (switchMap (announced f) s)) rs → Latest nothing (values rs)

  end-stops : ∀ {A} (s : SObs [] A) {c k e} → events s c end → events s k e → Unpinned e → k ≼ c

  lanes-in-order : ∀ {A B} n (f : A → SObs [] B) (s : SObs [] A) {rs}
    → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (started (values rs)) (values rs′)

------------------------------------------------------------------------
-- Time

postulate
  -- Shown once the source is silent for the wait, or as it completes.
  debounce-silence : ∀ {A} d (s : SObs [] A) {T v} → events (debounceTime (wait d) s) T (out v)
    → Σ _ λ q → events s q (out v)
        × ((tick T ≡ tick q + suc d × (∀ {k b} → events s k (out b) → q ≺ k → tick T ≤ tick k))
          ⊎ (Σ _ λ c → events s c end × tick c ≡ tick T × (∀ {k b} → events s k (out b) → k ≼ q)))

  delay-shifts : ∀ {A} d (s : SObs [] A) {rs} → Met (events (delay (wait d) s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × timed rs ≡ L.map (λ r → proj₁ r + suc d , proj₂ r) (timed rs′)
                × (Ends rs → Ends rs′)

  delay-finishes : ∀ {A} d (s : SObs [] A) {vs} → Finishes s vs → Finishes (delay (wait d) s) vs

  throttle-spaced : ∀ {A} d (s : SObs [] A) {rs} → Met (events (throttleTime (wait d) s)) rs
    → Linked (λ x y → proj₁ x + suc d ≤ proj₁ y) (timed rs)

  throttle-selects : ∀ {A} d (s : SObs [] A) {rs} → Met (events (throttleTime (wait d) s)) rs
    → Σ _ λ rs′ → Met (events s) rs′ × timed rs ⊆ timed rs′

------------------------------------------------------------------------
-- Recursion

postulate
  expand-finishes : ∀ {A} (f : Rose A → SObs [] (Rose A)) → (∀ t → Σ _ λ us → Finishes (f t) us × us ↭ kids t)
    → ∀ t → Σ _ λ us → Finishes (expand f (of [ t ])) us × us ↭ preorder t

  expand-depth : ∀ {A} (t : Rose A) → expand (λ u → of (kids u)) (of [ t ]) ≈ of (preorder t)

  expandOne-breadth : ∀ {A} (t : Rose A) → expandOne (λ u → of (kids u)) [ t ] ≈ of (levelorder t)

  repeat-concats : ∀ {A} n (s : SObs [] A) → repeat n s ≈ foldr concatᵒ empty (replicate n s)

------------------------------------------------------------------------
-- All at once

postulate
  -- PARAMETRICITY.
  alike : ∀ {A B} {R : A → B → Set} {s : Obs Timeline [] A} {t : Obs Timeline [] B} → Alike Itself [] R s t → SameRows R s t
