{-# OPTIONS --guardedness #-}

-- WHERE THE WATCH'S AND THE CLOSER'S ROWS LIE IN TIME: in their
-- subscription's instant, or a row's of a hot they read.  And the closer
-- tells marks only.
module simultaneous.WatchInst where

open import Data.Bool using (true; false; if_then_else_; _∧_; _∨_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List as L
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊓_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_; does)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; of; merge)
open import denotation.Position using (Instant; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; DenEnv; enter; module Op)
open import denotation.Laws.Cut using (capprox; capprox-is; listed-cut)
open import denotation.Laws.Reads using (row-is)
open import simultaneous.SObs using (lone; Flat; isZero; module Elaborate)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; over; stop; outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed; valuesOf)
open import simultaneous.Readings using (instantOf)
open import simultaneous.LaneEndSched using (pairs-is)
open import simultaneous.DenRows using (each-one; of-mem; module Cat)
open import simultaneous.RowInst using (Within; under; of-in; empty-in; hot-in; map-in; merge-in; bounded-in)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; opening; closing; closer; concatˢ; each; past; trackers; drops; watch; Out; stops; anyHolds; setAt; cut; unpark; arrive; ended; burstOver; left; stopped; begun; overed; onMark; react; bump; share)

module _ (P : Instant → Set) where

  private
    -- A choice of two programs.
    if-in : ∀ {Γ X} K n (s t : Obs Timeline Γ X) (ρ : DenEnv Γ) {q}
          → Within P (enter (capprox K n s ρ) q) → Within P (enter (capprox K n t ρ) q)
          → ∀ b → Within P (enter (capprox K n (if b then s else t) ρ) q)
    if-in K n s t ρ hs ht true  = hs
    if-in K n s t ρ hs ht false = ht

  -- A merge of two, each subscribed in an instant kept.
  two-in : ∀ {Γ X} K n (s t : Obs Timeline Γ X) (ρ : DenEnv Γ)
         → (∀ q → P (instantOf q) → Within P (enter (capprox K n s ρ) q)) → (∀ q → P (instantOf q) → Within P (enter (capprox K n t ρ) q))
         → ∀ q → P (instantOf q) → Within P (enter (capprox K n (merge s t) ρ) q)
  two-in K n s t ρ hs ht q pq r =
    merge-in P (λ b → capprox K n (if b then s else t) ρ) (capprox K n (of (true ∷ false ∷ [])) ρ) q items
      (λ {q′} {b} y → let pc = under P q′ (ix 1) (items y) in if-in K n s t ρ (hs _ pc) (ht _ pc) b)
      (row-is (capprox-is K n (merge s t) ρ) r)
    where
      items : Within P (enter (capprox K n (of (true ∷ false ∷ [])) ρ) q)
      items y = of-in P (true ∷ false ∷ []) q pq (row-is (capprox-is K n (of (true ∷ false ∷ [])) ρ) y)

  -- A concat of two likewise.
  concat-in : ∀ {Γ X} K n (s t : Obs Timeline Γ X) (ρ : DenEnv Γ)
            → (∀ q → P (instantOf q) → Within P (enter (capprox K n s ρ) q)) → (∀ q → P (instantOf q) → Within P (enter (capprox K n t ρ) q))
            → ∀ q → P (instantOf q) → Within P (enter (capprox K n (concatˢ s t) ρ) q)
  concat-in K n s t ρ hs ht q pq r =
    bounded-in P 1 (λ b → capprox K n (if b then s else t) ρ) (Op.of (true ∷ false ∷ [])) q (of-in P (true ∷ false ∷ []) q pq)
      (λ {_} {b} _ ps → if-in K n s t ρ (hs _ ps) (ht _ ps) b)
      (row-is (pairs-is K n (λ b → if b then s else t) (true ∷ false ∷ []) ρ) r)

  -- What `of` tells of a hot's rows lies where they do.
  each-in : ∀ {Γ X Y} K n (g : X → List Y) (i : X ∈ Γ) (ρ : DenEnv Γ)
          → (∀ q → P (instantOf q) → Within P (enter (lookup ρ i) q))
          → ∀ q → P (instantOf q) → Within P (enter (capprox K n (each g (Tree.connected i)) ρ) q)
  each-in K n g i ρ h q pq r =
    merge-in P (λ x → Op.of (g x)) (lookup ρ i) q (h q pq) (λ {q′} {a} y → of-in P (g a) (q′ ⊕ [ ix 1 ]) (under P q′ (ix 1) (h q pq y)))
      (row-is (listed-cut K n (mergeᶠ nothing) g i ρ) r)

  of-at : ∀ {Γ X} K n (xs : List X) (ρ : DenEnv Γ) q → P (instantOf q) → Within P (enter (capprox K n (of xs) ρ) q)
  of-at K n xs ρ q pq r = of-in P xs q pq (row-is (capprox-is K n (of xs) ρ) r)

  empty-at : ∀ {Γ X} K n (ρ : DenEnv Γ) q → P (instantOf q) → Within P (enter (capprox K n (Tree.empty {A = X}) ρ) q)
  empty-at K n ρ q pq r = empty-in P q pq (row-is (capprox-is K n Tree.empty ρ) r)

  -- THE WATCH, subscribed in an instant kept, each hot it reads kept.
  module _ {Δ} K n (ρ : DenEnv Δ) where
    Hears : (Γ : List Set) → (∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Set₁
    Hears Γ ρι = ∀ {X} (i : X ∈ L.map AIE Γ) q → P (instantOf q) → Within P (enter (lookup ρ (ρι i)) q)

    trackers-in : ∀ Γ i (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Hears Γ ρι
                → ∀ q → P (instantOf q) → Within P (enter (capprox K n (trackers Γ i ρι) ρ) q)
    trackers-in []      i ρι h = empty-at K n ρ
    trackers-in (X ∷ Γ) i ρι h = two-in K n _ _ ρ told (trackers-in Γ (suc i) (λ j → ρι (there j)) (λ j → h (there j)))
      where
        told : ∀ q → P (instantOf q) → Within P (enter (capprox K n (Tree.map (λ a → i , past a) (Tree.connected (ρι (here refl)))) ρ) q)
        told q pq r = map-in P (λ a → i , past a) (capprox K n (Tree.connected (ρι (here refl))) ρ) q
          (λ y → h (here refl) q pq (row-is (capprox-is K n (Tree.connected (ρι (here refl))) ρ) y))
          (row-is (capprox-is K n (Tree.map (λ a → i , past a) (Tree.connected (ρι (here refl)))) ρ) r)

    drops-in : ∀ Γ i (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Hears Γ ρι
             → ∀ q → P (instantOf q) → Within P (enter (capprox K n (drops Γ i ρι) ρ) q)
    drops-in []      i ρι h = empty-at K n ρ
    drops-in (X ∷ Γ) i ρι h = two-in K n _ _ ρ
      (concat-in K n _ _ ρ (each-in K n (λ _ → []) (ρι (here refl)) ρ (h (here refl))) (of-at K n _ ρ))
      (drops-in Γ (suc i) (λ j → ρι (there j)) (λ j → h (there j)))

    watch-in : ∀ Γ (ρι : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → Hears Γ ρι
             → ∀ q → P (instantOf q) → Within P (enter (capprox K n (watch Γ ρι) ρ) q)
    watch-in Γ ρι h = two-in K n _ _ ρ (trackers-in Γ 0 ρι h) (drops-in Γ 0 ρι h)

  -- THE CLOSER, the outer it reads kept.
  closer-in : ∀ {Δ A B} K n (ρ : DenEnv (IE A ∷ Δ)) → (∀ q → P (instantOf q) → Within P (enter (lookup ρ (here refl)) q))
            → ∀ q → P (instantOf q) → Within P (enter (capprox K n (closer {A = A} {B}) ρ) q)
  closer-in K n ρ h = concat-in K n _ _ ρ (each-in K n closing (here refl) ρ h) (of-at K n _ ρ)

------------------------------------------------------------------------
-- Marks only

-- An emit that is no value.
IsMark : ∀ {B : Set} → IE B → Set
IsMark x = Σ _ λ m → Σ _ λ i → x ≡ instEmit (mark m) i

opening-mark : ∀ {A B} (x : IE A) → IsMark (opening {B = B} x)
opening-mark (instEmit (value _) n) = _ , _ , refl
opening-mark (instEmit (mark m) n)  = _ , _ , refl

-- The closer tells marks only: a value's close, and the outer's end.
closer-mark : ∀ {Δ A B} K n (ρ : DenEnv (IE A ∷ Δ)) q {k x} → enter (capprox K n (closer {A = A} {B}) ρ) q k (out x) → IsMark x
closer-mark {A = A} {B} K n ρ q r with Cat.cat-out _ q (row-is (pairs-is K n _ (true ∷ false ∷ []) ρ) r)
... | inj₁ y with each-one closing (lookup ρ (here refl)) _ (row-is (listed-cut K n (mergeᶠ nothing) closing (here refl) ρ) y)
...   | _ , instEmit (value _) _ , _ , here refl = _ , _ , refl
closer-mark K n ρ q r | inj₂ (s , y) with of-mem s 0 _ (proj₁ (row-is (capprox-is K n _ ρ) y))
... | here refl = _ , _ , refl

-- What the scan sends for a mark, or for a hot it watches, is marks.
module _ {B : Set} where
  Marks : Out B → Set
  Marks o = All IsMark (proj₂ o)

  private
    stops-m : ∀ k n → All (IsMark {B}) (stops k n)
    stops-m zero    n = []
    stops-m (suc k) n = (_ , _ , refl) ∷ stops-m k n

    cut-m : ∀ k n s → Marks (cut k n s)
    cut-m k n s with Flat.spent s | anyHolds (Flat.at s) (Flat.live s)
    ... | true  | _     = []
    ... | false | true  = []
    ... | false | false = stops-m k n

    unpark-m : ∀ n s → Marks (unpark n s)
    unpark-m n s with anyHolds (Flat.at s) (Flat.live s)
    ... | true  = []
    ... | false = stops-m (Flat.parked s) n

    arrive-m : ∀ op n s → Marks (arrive op n s)
    arrive-m (mergeᶠ (just _)) n s = []
    arrive-m (mergeᶠ nothing)  n s = []
    arrive-m switchᶠ           n s = cut-m (Flat.lanes s) n (record s { active = 0 ; lanes = 0 })
    arrive-m exhaustᶠ          n s = []

    ended-m : ∀ k n s → Marks (ended k n s)
    ended-m k n s with isZero (Flat.queue s)
    ... | false = []
    ... | true with Flat.finished s ∧ isZero (Flat.active s)
    ...   | true  = []
    ...   | false = cut-m (k + Flat.held s) n (record s { held = 0 })

    burst-m : ∀ b n s → Marks (burstOver b n s)
    burst-m true  n s = []
    burst-m false n s = cut-m (Flat.held s) n (record s { held = 0 })

    left-m : ∀ n s → Marks (left n s)
    left-m n s with isZero (Flat.active s) ∧ isZero (Flat.queue s)
    ... | true  = []
    ... | false = cut-m (Flat.outer s) n (record s { outer = 0 })

    stopped-m : ∀ b n s k → Marks (stopped b n s k)
    stopped-m b n s zero    = []
    stopped-m b n s (suc _) = cut-m 1 n (bump b (_∸ 1) s)

    begun-m : ∀ b n s → Marks (begun b n s)
    begun-m b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
    ... | true  = []
    ... | false = (_ , _ , refl) ∷ []

    overed-m : ∀ n s → Marks (overed n s)
    overed-m n s with Flat.spent s
    ... | true  = []
    ... | false = (_ , _ , refl) ∷ []

    on-m : ∀ op b s m n → Marks (onMark op b s m n)
    on-m op b s begin        n = begun-m b n s
    on-m op b s stop         n = stopped-m b n s (if Flat.spent s then 0 else share b s)
    on-m op b s over         n = overed-m n s
    on-m op b s outerOpen    n = arrive-m op n s
    on-m op b s outerClose   n = []
    on-m op b s laneStart    n = []
    on-m op b s (laneDone k) n = ended-m (k ⊓ Flat.lanes s) n (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ k ; dead = true })
    on-m op b s burstEnd     n = burst-m (isZero (Flat.held s) ∨ Flat.dead s) n s
    on-m op b s outerDone    n = left-m n (record s { finished = true })
    on-m op b s subscribed   n = (_ , _ , refl) ∷ []
    on-m op b s completed    n = (_ , _ , refl) ∷ []

  react-mark : ∀ op st b x → IsMark x → Marks (react op st (just (inj₁ (b , x))))
  react-mark op st b _ (m , i , refl) = on-m op b (proj₁ st) m i

  react-watch : ∀ op st y → Marks (react op st (just (inj₂ y)))
  react-watch op st (i , r) = unpark-m root (record (proj₁ st) { live = setAt i r (Flat.live (proj₁ st)) })

  -- A value goes through as it came.
  react-val : ∀ op st b {x : IE B} → ¬ IsMark x → proj₂ (react op st (just (inj₁ (b , x)))) ≡ x ∷ []
  react-val op st b {instEmit (value _) _} _ = refl
  react-val op st b {instEmit (mark _) _}  n = ⊥-elim (n (_ , _ , refl))

  -- A mark tells no value.
  mark-hid : ∀ {x : IE B} {a} → IsMark x → ¬ valuesOf x ≡ a ∷ []
  mark-hid (_ , _ , refl) ()
