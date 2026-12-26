{-# OPTIONS --safe --guardedness #-}

-- A CONNECT SENDS ROWS OF A SORT its body sends: its other rows are its
-- own pins and skips.
module simultaneous.ConnSends where

open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)

open import Tree using (Obs; connect)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Early)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.Sends using (Sort; shape)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)


-- A connect's row is its body's, or a pin or a skip of its own.
conn-row : ∀ {X B} {p} {σ : EmissionSet X} {β : EmissionSet (IE B)} (S : Sort) → (∀ {y e} → β y e → Sort.Fit S y (shape e))
         → ∀ {y e} → Connecting.ConnT p σ β y e → Sort.Fit S y (shape e)
conn-row S k (Connecting.body x)       = k x
conn-row S k (Connecting.burst _ _)    = Sort.fit-pin S
conn-row S k (Connecting.echo _ _ _ _) = Sort.fit-skip S
conn-row S k (Connecting.kept _ _ _ _) = Sort.fit-pin S

-- A CONNECT SENDS ROWS OF A SORT its body sends.
sends-conn : ∀ m {Δ X B} (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Early p → (S : Sort)
           → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
              → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
              → ∀ {y e} → enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ]) y e → Sort.Fit S y (shape e))
           → ∀ {y e} → enter (ev m (connect A′ B′) env) p y e → Sort.Fit S y (shape e)
sends-conn nothing A′ B′ env g p ok ep S k (r , _) = conn-row S (k L ok′ (early-inst [ ix 0 ] ep)) r
  where
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (⟦ B′ ⟧ (hot t ∷ env))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
sends-conn (just n) A′ B′ env g p ok ep S k (r , _) = conn-row S (k L ok′ (early-inst [ ix 0 ] ep)) r
  where
    Is = inv-approx n A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (approx n B′ (hot t ∷ env))
    IF L′ = inv-approx n B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok
