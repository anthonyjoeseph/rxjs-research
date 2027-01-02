{-# OPTIONS --safe --guardedness #-}

-- WHICH INPUTS ARE RUNNING, AND WHEN, read off the program alone.  One
-- rule throughout: an input runs from where it is subscribed until
-- something that holds it ends.  So at the end of instant `i`, `x`
-- subscribed at `u` is running when no operator around it has ended by
-- `i`, and, inside a flatMap's lane, that lane has begun by `i` and, in a
-- switch, no later value has replaced it.
module denotation.Running where

open import Data.Bool using (T)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; LaterOf; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; cold; map; scan; takeWhile; flatMap; connect; defer)
open import denotation.Position using (Pos; Instant; instant; _<ⁱ_; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Den; hot; DenEnv; ⟦_⟧; enter; out; end; Proper; _≺_; module Bounded; module Exhaust)

-- Where a value's lane is subscribed: at the value, or, in a bounded
-- merge, where a slot frees; an exhaust drops a value while a lane runs.
Starts : ∀ {A B} → FlatOp → (A → Den B) → EmissionSet A → Pos → A → Pos → Set
Starts (mergeᶠ nothing)  F O q a r = r ≡ q ⊕ [ ix 1 ]
Starts (mergeᶠ (just n)) F O q a r = Σ ℕ λ j → Bounded.Sub n F O j q r a
Starts switchᶠ           F O q a r = r ≡ q ⊕ [ ix 1 ]
Starts exhaustᶠ          F O q a r = Exhaust.Run F O q × r ≡ q ⊕ [ ix 1 ]

module _ (i : Instant) where

  -- In instant `i` or before it.
  By : Pos → Set
  By q = ¬ T (i <ⁱ instant q)

  -- It has ended by then.
  Over : ∀ {A} → EmissionSet A → Set
  Over E = Σ Pos λ c → E c end × By c

  -- A later value has replaced the lane of the one at `q`.
  Replaced : ∀ {A} → FlatOp → EmissionSet A → Pos → Set
  Replaced switchᶠ O q = Σ Pos λ q′ → Σ _ λ a → O q′ (out a) × q ≺ q′ × By q′
  Replaced _       O q = ⊥

  -- `o`, subscribed at `p`, runs the input `x` subscribed at `u`.
  data Running {Γ} (ρ : DenEnv Γ) {A} (o : Obs Timeline Γ A) (p : Pos) {X} (x : Timeline X) (u : Pos) : Set₁

  -- … in one of its parts.
  data Part : ∀ {Γ} → DenEnv Γ → ∀ {A} → Obs Timeline Γ A → Pos → ∀ {X} → Timeline X → Pos → Set₁

  data Running ρ o p x u where
    runs : ¬ Over (enter (⟦ o ⟧ ρ) p) → Part ρ o p x u → Running ρ o p x u

  data Part where
    cold      : ∀ {Γ} {ρ : DenEnv Γ} {X p} {x : Timeline X} → Part ρ (cold x) p x p
    map       : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {f : A → B} {s} → Running ρ s p x u → Part ρ (map f s) p x u
    scan      : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {f : B → A → B} {z s} → Running ρ s p x u → Part ρ (scan f z s) p x u
    takeWhile : ∀ {Γ} {ρ : DenEnv Γ} {A X p u} {x : Timeline X} {j} {q : A → _} {s} → Running ρ s p x u → Part ρ (takeWhile j q s) p x u
    outer     : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {op} {f : A → Obs Timeline Γ B} {s} → Running ρ s p x u → Part ρ (flatMap op f s) p x u
    lane      : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {op} {f : A → Obs Timeline Γ B} {s q a r}
              → enter (⟦ s ⟧ ρ) p q (out a) → Starts op (λ b → ⟦ f b ⟧ ρ) (enter (⟦ s ⟧ ρ) p) q a r → By r → ¬ Replaced op (enter (⟦ s ⟧ ρ) p) q
              → Running ρ (f a) r x u → Part ρ (flatMap op f s) p x u
    body      : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {s : Obs Timeline Γ A} {b : Obs Timeline (A ∷ Γ) B}
              → Running (hot (Proper (enter (⟦ s ⟧ ρ) (p ⊕ [ ix 1 ]))) ∷ ρ) b (p ⊕ [ ix 0 ]) x u → Part ρ (connect s b) p x u
    source    : ∀ {Γ} {ρ : DenEnv Γ} {A B X p u} {x : Timeline X} {s : Obs Timeline Γ A} {b : Obs Timeline (A ∷ Γ) B}
              → Running ρ s (p ⊕ [ ix 1 ]) x u → Part ρ (connect s b) p x u
    defer     : ∀ {Γ} {ρ : DenEnv Γ} {A X p u} {x : Timeline X} {l : LaterOf _ Timeline Γ A} → Running ρ (LaterOf.force l) (p ⊕ [ ix 1 ]) x u → Part ρ (defer l) p x u
