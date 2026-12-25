{-# OPTIONS --guardedness #-}

-- THE WATCH SHOWS NO PIN (`watch-np`): a reader shows a hot's pin as a
-- skip, and nothing else a flatMap watches with makes one.
module simultaneous.NoPins where

open import Data.Bool using (true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; mergeᶠ; of; merge)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh; ofᴱ)
open import denotation.EmissionSet using (out; pin; Den; DenEnv; InE; on-out; enter; map-pin; module Op; module Joining; module Bounded)
open import denotation.Laws.Cut using (capprox; capprox-is; listed-cut)
open import denotation.Laws.Reads using (row-is)
open import simultaneous.LaneEndSched using (pairs-is)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; concatˢ; each; past; trackers; drops; watch)

NoPin : ∀ {X : Set} → Den X → Set
NoPin d = ∀ q {k r} → enter d q k (pin r) → ⊥

private
  ofE-np : ∀ {X : Set} p i (xs : List X) {k r} → InE (ofᴱ p i xs) k (pin r) → ⊥
  ofE-np p i []       ()
  ofE-np p i (x ∷ xs) (on-out y) = ofE-np p (suc i) xs y

of-np : ∀ {X : Set} (xs : List X) → NoPin (Op.of xs)
of-np xs q (y , _) = ofE-np q 0 xs y

empty-np : ∀ {X : Set} → NoPin (Op.empty {X})
empty-np q (() , _)

map-np : ∀ {X Y : Set} (f : X → Y) (d : Den X) → NoPin d → NoPin (Op.map f d)
map-np f d h q (map-pin y , _) = h q y

merge-np : ∀ {X Y : Set} (f : X → Den Y) (d : Den X) → (∀ x → NoPin (f x)) → NoPin d → NoPin (Op.flatMap (mergeᶠ nothing) f d)
merge-np f d hf hd q (Joining.opin y , _)                   = hd q y
merge-np f d hf hd q (Joining.lane {a = a} _ _ (y , _) _ _ , _)   = hf a _ y
merge-np f d hf hd q (Joining.left {a = a} _ _ (y , _) _ _ , _) = hf a _ y

bounded-np : ∀ {X Y : Set} m (f : X → Den Y) (d : Den X) → (∀ x → NoPin (f x)) → NoPin d → NoPin (Op.flatMap (mergeᶠ (just m)) f d)
bounded-np m f d hf hd q (Joining.opin y , _)                                 = hd q y
bounded-np m f d hf hd q (Joining.lane {a = a} _ _ (_ , _ , _ , (y , _)) _ _ , _) = hf a _ y
bounded-np m f d hf hd q (Joining.left {a = a} _ _ (_ , _ , _ , (y , _)) _ _ , _) = hf a _ y

------------------------------------------------------------------------
-- The watch

module _ {Δ} K n (ρ : DenEnv Δ) (hot-at : ∀ {X} (i : X ∈ Δ) → NoPin (lookup ρ i)) where
  private
    if-np : ∀ {Γ X} (s t : Obs Timeline Γ X) (ρ : DenEnv Γ) → NoPin (capprox K n s ρ) → NoPin (capprox K n t ρ) → ∀ b → NoPin (capprox K n (if b then s else t) ρ)
    if-np s t ρ hs ht true  = hs
    if-np s t ρ hs ht false = ht

    two-np : ∀ {X} (s t : Obs Timeline Δ X) → NoPin (capprox K n s ρ) → NoPin (capprox K n t ρ) → NoPin (capprox K n (merge s t) ρ)
    two-np s t hs ht q y = merge-np (λ b → capprox K n (if b then s else t) ρ) (capprox K n (of (true ∷ false ∷ [])) ρ) (if-np s t ρ hs ht)
      (λ q z → of-np (true ∷ false ∷ []) q (row-is (capprox-is K n (of (true ∷ false ∷ [])) ρ) z)) q (row-is (capprox-is K n (merge s t) ρ) y)

    concat-np : ∀ {X} (s t : Obs Timeline Δ X) → NoPin (capprox K n s ρ) → NoPin (capprox K n t ρ) → NoPin (capprox K n (concatˢ s t) ρ)
    concat-np s t hs ht q y = bounded-np 1 (λ b → capprox K n (if b then s else t) ρ) (Op.of (true ∷ false ∷ [])) (if-np s t ρ hs ht)
      (of-np (true ∷ false ∷ [])) q (row-is (pairs-is K n (λ b → if b then s else t) (true ∷ false ∷ []) ρ) y)

    of-c : ∀ {X} (xs : List X) → NoPin (capprox K n (of xs) ρ)
    of-c xs q y = of-np xs q (row-is (capprox-is K n (of xs) ρ) y)

    empty-c : ∀ {X} → NoPin (capprox K n (Tree.empty {A = X}) ρ)
    empty-c q y = empty-np q (row-is (capprox-is K n Tree.empty ρ) y)

  trackers-np : ∀ Γ i (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → NoPin (capprox K n (trackers Γ i ρι) ρ)
  trackers-np []      i ρι = empty-c
  trackers-np (X ∷ Γ) i ρι = two-np _ _ told (trackers-np Γ (suc i) (λ j → ρι (there j)))
    where
      told : NoPin (capprox K n (Tree.map (λ a → i , past a) (Tree.connected (ρι (here refl)))) ρ)
      told q y = map-np (λ a → i , past a) (capprox K n (Tree.connected (ρι (here refl))) ρ)
        (λ q z → hot-at (ρι (here refl)) q (row-is (capprox-is K n (Tree.connected (ρι (here refl))) ρ) z))
        q (row-is (capprox-is K n (Tree.map (λ a → i , past a) (Tree.connected (ρι (here refl)))) ρ) y)

  drops-np : ∀ Γ i (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → NoPin (capprox K n (drops Γ i ρι) ρ)
  drops-np []      i ρι = empty-c
  drops-np (X ∷ Γ) i ρι = two-np _ _ (concat-np _ _ held (of-c _)) (drops-np Γ (suc i) (λ j → ρι (there j)))
    where
      held : ∀ {Y} → NoPin (capprox K n (each {Y = Y} (λ _ → []) (Tree.connected (ρι (here refl)))) ρ)
      held q y = merge-np (λ _ → Op.of []) (lookup ρ (ρι (here refl))) (λ _ → of-np []) (hot-at (ρι (here refl))) q
        (row-is (listed-cut K n (mergeᶠ nothing) (λ _ → []) (ρι (here refl)) ρ) y)

  watch-np : ∀ Γ (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → NoPin (capprox K n (watch Γ ρι) ρ)
  watch-np Γ ρι = two-np _ _ (trackers-np Γ 0 ρι) (drops-np Γ 0 ρι)
