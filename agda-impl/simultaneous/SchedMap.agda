{-# OPTIONS --guardedness #-}

-- TWO BOUNDED SCHEDULES AGREE LEVEL BY LEVEL, where the second's values
-- are the first's moved in order, and each lane started alike ends alike.
-- A level's start asks only how the ends of the lanes below it lie: how
-- many lie before the value, and which one frees it.  So the levels
-- agree by induction: the ends below lie alike, the level starts alike,
-- and its lane ends alike.
module simultaneous.SchedMap where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc; _∸_; _<_)
open import Data.Nat.Properties using (≤-refl; m<n⇒m<1+n; m<1+n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; After; out; end; _≺_; _≼_; module Values; module Bounded)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-irrefl; ≺-absurd; ≼-antisym; ≼-split)
open import denotation.Laws.Worlds using (⊕-injˡ)
open import denotation.Laws.Nth using (module Nths)

module _ {A B B* : Set} (n : ℕ) (f : A → Den B) (o : EmissionSet A) (f* : A → Den B*) (o* : EmissionSet A) where
  private
    module P = Bounded n f o
    module Q = Bounded n f* o*
    module VP = Values o
    module VQ = Values o*

  -- What the correspondence rests on: the values' images, each lane's end
  -- with its image, and their order.
  record Points : Set₁ where
    no-eta-equality
    field
      vm   : Pos → Pos
      End  : ℕ → Pos → Pos → Set
      o→   : ∀ {q a} → o q (out a) → o* (vm q) (out a)
      o←   : ∀ {q* a} → o* q* (out a) → Σ Pos λ q → o q (out a) × q* ≡ vm q
      vv   : ∀ {q a q′ a′} → o q (out a) → o q′ (out a′) → (q ≺ q′ ⇔ vm q ≺ vm q′)
      ve   : ∀ {q a i c c*} → o q (out a) → End i c c* → (q ≺ c ⇔ vm q ≺ c*)
      ev   : ∀ {q a i c c*} → o q (out a) → End i c c* → (c ≺ q ⇔ c* ≺ vm q)
      ee   : ∀ {i j c c* d d*} → End i c c* → End j d d* → (c ≺ d ⇔ c* ≺ d*)
      ends : ∀ {i c c*} → End i c c* → P.Ends i (P.Sched i) c

    -- Where level i's lane is subscribed, plain and elaborated: at its
    -- value, or at an end below and its image.
    data Seat (i : ℕ) (q : Pos) : Pos → Pos → Set where
      own    : Seat i q (q ⊕ [ ix 1 ]) (vm q ⊕ [ ix 1 ])
      queued : ∀ {j c c*} → j < i → End j c c* → Seat i q (c ⊕ [ ix 1 ]) (c* ⊕ [ ix 1 ])

  -- And each lane ending as its image does.
  record LanesEnd (Pt : Points) : Set where
    no-eta-equality
    open Points Pt
    field
      lane→ : ∀ {i q s s* a c} → P.Sub i q s a → Seat i q s s* → After (f a) s c end → Σ Pos λ c* → End i c c* × After (f* a) s* c* end
      lane← : ∀ {i q s s* a c*} → P.Sub i q s a → Seat i q s s* → After (f* a) s* c* end → Σ Pos λ c → End i c c*

  module Agree (Pt : Points) (Le : LanesEnd Pt) where
    open Points Pt
    open LanesEnd Le
    module NP = Nths o

    -- Order alike is equality alike.
    order-eq : ∀ {x x* y y*} → (x ≺ y ⇔ x* ≺ y*) → (y ≺ x ⇔ y* ≺ x*) → (x ≡ y ⇔ x* ≡ y*)
    order-eq {x} {x*} {y} {y*} l r = mk⇔
      (λ e → by (λ h → ≺-irrefl {y} (subst (_≺ y) e (Equivalence.from l h))) (λ h → ≺-irrefl {x} (subst (_≺ x) (sym e) (Equivalence.from r h))))
      (λ e → by (λ h → ≺-irrefl {y*} (subst (_≺ y*) e (Equivalence.to l h))) (λ h → ≺-irrefl {x*} (subst (_≺ x*) (sym e) (Equivalence.to r h))))
      where
        by : ∀ {u v} → ¬ u ≺ v → ¬ v ≺ u → u ≡ v
        by {u} {v} nl nr with ≼-or-≻ u v | ≼-or-≻ v u
        ... | inj₂ h | _      = ⊥-elim (nr h)
        ... | _      | inj₂ h = ⊥-elim (nl h)
        ... | inj₁ h | inj₁ g = ≼-antisym {u} {v} h g

    order-≼ : ∀ {x x* y y*} → (y ≺ x ⇔ y* ≺ x*) → (x ≼ y ⇔ x* ≼ y*)
    order-≼ {x} {x*} {y} {y*} r = mk⇔ (λ h → le {x*} {y*} (λ k → no {x} {y} h (Equivalence.from r k))) (λ h → le {x} {y} (λ k → no {x*} {y*} h (Equivalence.to r k)))
      where
        le : ∀ {u v} → ¬ v ≺ u → u ≼ v
        le {u} {v} nr with ≼-or-≻ u v
        ... | inj₁ h = h
        ... | inj₂ h = ⊥-elim (nr h)
        no : ∀ {u v} → u ≼ v → ¬ v ≺ u
        no {u} {v} h g with ≼-split {u} {v} h
        ... | inj₁ l    = ≺-absurd {u} {v} l g
        ... | inj₂ refl = ≺-irrefl {u} g

    vv-≼ : ∀ {q a q′ a′} → o q (out a) → o q′ (out a′) → (q ≼ q′ ⇔ vm q ≼ vm q′)
    vv-≼ {q} {_} {q′} x y = order-≼ {q} {vm q} {q′} {vm q′} (vv y x)

    ee-eq : ∀ {i j c c* d d*} → End i c c* → End j d d* → (c ≡ d ⇔ c* ≡ d*)
    ee-eq {c = c} {c*} {d} {d*} x y = order-eq {c} {c*} {d} {d*} (ee x y) (ee y x)

    ee-≼ : ∀ {i j c c* d d*} → End i c c* → End j d d* → (c ≼ d ⇔ c* ≼ d*)
    ee-≼ {c = c} {c*} {d} {d*} x y = order-≼ {c} {c*} {d} {d*} (ee y x)

    ------------------------------------------------------------------------
    -- Values

    nth→ : ∀ {i q a} → VP.Nth i q a → VQ.Nth i (vm q) a
    nth→ (VP.first x h) = VQ.first (o→ x) (λ y → first← x h (o← y))
      where
        first← : ∀ {q a k b} → o q (out a) → (∀ {k b} → o k (out b) → q ≼ k) → (Σ Pos λ k₀ → o k₀ (out b) × k ≡ vm k₀) → vm q ≼ k
        first← x h (k₀ , y , refl) = Equivalence.to (vv-≼ x y) (h y)
    nth→ (VP.next {q = q} {q′ = q′} m x lt nx) = VQ.next (nth→ m) (o→ x) (Equivalence.to (vv x₀ x) lt) (λ y → next← (o← y))
      where
        x₀ = NP.nth-val m
        next← : ∀ {k b} → (Σ Pos λ k₀ → o k₀ (out b) × k ≡ vm k₀) → vm q ≺ k → vm q′ ≼ k
        next← (k₀ , y , refl) l = Equivalence.to (vv-≼ x y) (nx y (Equivalence.from (vv x₀ y) l))

    nth← : ∀ {i q* a} → VQ.Nth i q* a → Σ Pos λ q → VP.Nth i q a × q* ≡ vm q
    nth← (VQ.first x* h) with o← x*
    ... | q , x , refl = q , VP.first x (λ y → Equivalence.from (vv-≼ x y) (h (o→ y))) , refl
    nth← (VQ.next m* x* lt nx) with nth← m* | o← x*
    ... | q , m , refl | q′ , x , refl =
      q′ , VP.next m x (Equivalence.from (vv x₀ x) lt) (λ y l → Equivalence.from (vv-≼ x y) (nx (o→ y) (Equivalence.to (vv x₀ y) l))) , refl
      where x₀ = NP.nth-val m

    ------------------------------------------------------------------------
    -- Levels

    -- Level i's lane ends alike.
    Lev : ℕ → Set
    Lev i = (∀ {c} → P.Ends i (P.Sched i) c → Σ Pos λ c* → End i c c* × Q.Ends i (Q.Sched i) c*)
          × (∀ {c*} → Q.Ends i (Q.Sched i) c* → Σ Pos λ c → End i c c*)

    Below : ℕ → Set
    Below i = ∀ {j} → j < i → Lev j

    kth→ : ∀ i → Below i → ∀ {X X* : Pos → Set} → (∀ {j c c*} → End j c c* → X c → X* c*) → ∀ {k} → P.Kth X (P.Sched i) k → Q.Kth X* (Q.Sched i) k
    kth→ zero    _ _ ()
    kth→ (suc i) L to {zero} (inj₁ (c , l , x)) = let (c* , e , l*) = proj₁ (L ≤-refl) l in inj₁ (c* , l* , to e x)
    kth→ (suc i) L to {zero} (inj₂ K) = inj₂ (kth→ i (λ lt → L (m<n⇒m<1+n lt)) to K)
    kth→ (suc i) L to {suc k} (inj₁ ((c , l , x) , K)) = let (c* , e , l*) = proj₁ (L ≤-refl) l in inj₁ ((c* , l* , to e x) , kth→ i (λ lt → L (m<n⇒m<1+n lt)) to K)
    kth→ (suc i) L to {suc k} (inj₂ K) = inj₂ (kth→ i (λ lt → L (m<n⇒m<1+n lt)) to K)

    kth← : ∀ i → Below i → ∀ {X X* : Pos → Set} → (∀ {j c c*} → End j c c* → X* c* → X c) → ∀ {k} → Q.Kth X* (Q.Sched i) k → P.Kth X (P.Sched i) k
    kth← zero    _ _ ()
    kth← (suc i) L fr {zero} (inj₁ (c* , l , x)) = let (c , e) = proj₂ (L ≤-refl) l in inj₁ (c , ends e , fr e x)
    kth← (suc i) L fr {zero} (inj₂ K) = inj₂ (kth← i (λ lt → L (m<n⇒m<1+n lt)) fr K)
    kth← (suc i) L fr {suc k} (inj₁ ((c* , l , x) , K)) = let (c , e) = proj₂ (L ≤-refl) l in inj₁ ((c , ends e , fr e x) , kth← i (λ lt → L (m<n⇒m<1+n lt)) fr K)
    kth← (suc i) L fr {suc k} (inj₂ K) = inj₂ (kth← i (λ lt → L (m<n⇒m<1+n lt)) fr K)

    -- An end among the levels', with its image; and an image's end.
    at→ : ∀ i → Below i → ∀ {c} → P.Kth (_≡ c) (P.Sched i) 0 → Σ ℕ λ j → j < i × Σ Pos λ c* → End j c c*
    at→ zero    _ ()
    at→ (suc i) L (inj₁ (c , l , refl)) = let (c* , e , _) = proj₁ (L ≤-refl) l in i , ≤-refl , c* , e
    at→ (suc i) L (inj₂ K) = let (j , lt , r) = at→ i (λ lt → L (m<n⇒m<1+n lt)) K in j , m<n⇒m<1+n lt , r

    at← : ∀ i → Below i → ∀ {c*} → Q.Kth (_≡ c*) (Q.Sched i) 0 → Σ ℕ λ j → j < i × Σ Pos λ c → End j c c*
    at← zero    _ ()
    at← (suc i) L (inj₁ (c* , l , refl)) = let (c , e) = proj₂ (L ≤-refl) l in i , ≤-refl , c , e
    at← (suc i) L (inj₂ K) = let (j , lt , r) = at← i (λ lt → L (m<n⇒m<1+n lt)) K in j , m<n⇒m<1+n lt , r

    -- A level's lane starts alike, those below ending alike.
    starts→ : ∀ i → Below i → ∀ {q s a} → o q (out a) → P.Starts i q (P.Sched i) s → Σ Pos λ s* → Q.Starts i (vm q) (Q.Sched i) s* × Seat i q s s*
    starts→ i L x (P.room lt)     = _ , Q.room lt , own
    starts→ i L x (P.freed le K)  = _ , Q.freed le (kth→ i L (λ e → Equivalence.to (ev x e)) K) , own
    starts→ i L {q} x (P.queued {c = c} le lt K₀ K nK) = go (at→ i L K₀)
      where
        go : (Σ ℕ λ j → j < i × Σ Pos λ c* → End j c c*) → Σ Pos λ s* → Q.Starts i (vm q) (Q.Sched i) s* × Seat i q (c ⊕ [ ix 1 ]) s*
        go (j , j<i , c* , e) =
          c* ⊕ [ ix 1 ]
          , Q.queued le (Equivalence.to (ve x e) lt) (kth→ i L (λ e′ → Equivalence.to (ee-eq e′ e)) K₀) (kth→ i L (λ e′ → Equivalence.to (ee-≼ e′ e)) K)
              (λ K* → nK (kth← i L (λ e′ → Equivalence.from (ee e′ e)) K*))
          , queued j<i e

    starts← : ∀ i → Below i → ∀ {q s* a} → o q (out a) → Q.Starts i (vm q) (Q.Sched i) s* → Σ Pos λ s → P.Starts i q (P.Sched i) s × Seat i q s s*
    starts← i L x (Q.room lt)     = _ , P.room lt , own
    starts← i L x (Q.freed le K)  = _ , P.freed le (kth← i L (λ e → Equivalence.from (ev x e)) K) , own
    starts← i L {q} x (Q.queued {c = c*} le lt K₀ K nK) = go (at← i L K₀)
      where
        go : (Σ ℕ λ j → j < i × Σ Pos λ c → End j c c*) → Σ Pos λ s → P.Starts i q (P.Sched i) s × Seat i q s (c* ⊕ [ ix 1 ])
        go (j , j<i , c , e) =
          c ⊕ [ ix 1 ]
          , P.queued le (Equivalence.from (ve x e) lt) (kth← i L (λ e′ → Equivalence.from (ee-eq e′ e)) K₀) (kth← i L (λ e′ → Equivalence.from (ee-≼ e′ e)) K)
              (λ K′ → nK (kth→ i L (λ e′ → Equivalence.to (ee e′ e)) K′))
          , queued j<i e

    level : ∀ i → Below i → Lev i
    level i L = to , from
      where
        to : ∀ {c} → P.Ends i (P.Sched i) c → Σ Pos λ c* → End i c c* × Q.Ends i (Q.Sched i) c*
        to (q , a , s , m , st , af) =
          let (s* , st* , se) = starts→ i L (NP.nth-val m) st
              (c* , e , af*)  = lane→ (m , st) se af
          in c* , e , (vm q , a , s* , nth→ m , st* , af*)
        from : ∀ {c*} → Q.Ends i (Q.Sched i) c* → Σ Pos λ c → End i c c*
        from {c*} (q* , a , s* , m* , st* , af*) = go (nth← m*)
          where
            go : (Σ Pos λ q → VP.Nth i q a × q* ≡ vm q) → Σ Pos λ c → End i c c*
            go (q , m , refl) = let (s , st , se) = starts← i L (NP.nth-val m) st* in lane← (m , st) se af*

    below : ∀ i → Below i
    below zero    ()
    below (suc i) {j} lt = [ below i , (λ { refl → level i (below i) }) ]′ (m<1+n⇒m<n∨m≡n lt)

    ------------------------------------------------------------------------
    -- Lanes

    sub→ : ∀ {i q s a} → P.Sub i q s a → Σ Pos λ s* → Q.Sub i (vm q) s* a × Seat i q s s*
    sub→ {i} (m , st) = let (s* , st* , se) = starts→ i (below i) (NP.nth-val m) st in s* , (nth→ m , st*) , se

    sub← : ∀ {i q* s* a} → Q.Sub i q* s* a → Σ Pos λ q → Σ Pos λ s → P.Sub i q s a × q* ≡ vm q × Seat i q s s*
    sub← {i} {s* = s*} {a} (m* , st*) = go (nth← m*) st*
      where
        go : ∀ {q*} → (Σ Pos λ q → VP.Nth i q a × q* ≡ vm q) → Q.Starts i q* (Q.Sched i) s* → Σ Pos λ q → Σ Pos λ s → P.Sub i q s a × q* ≡ vm q × Seat i q s s*
        go (q , m , refl) st = let (s , st₀ , se) = starts← i (below i) (NP.nth-val m) st in q , s , (m , st₀) , refl , se

    -- A lane queued at an end is, at its image; and back.
    queued→ : ∀ {i c c*} → End i c c* → (∀ {q a} → o q (out a) → ¬ c ≡ q) → P.Queued c → Q.Queued c*
    queued→ {c = c} {c*} e nq (j , q , a , sb) = go refl (sub→ sb)
      where
        go : ∀ {s} → s ≡ c ⊕ [ ix 1 ] → (Σ Pos λ s* → Q.Sub j (vm q) s* a × Seat j q s s*) → Q.Queued c*
        go eq (_ , sb* , own)           = ⊥-elim (nq (NP.nth-val (proj₁ sb)) (sym (⊕-injˡ q c eq)))
        go eq (_ , sb* , queued {c = d} {d*} _ e′) =
          j , vm q , a , subst (λ z → Q.Sub j (vm q) (z ⊕ [ ix 1 ]) a) (Equivalence.to (ee-eq e′ e) (⊕-injˡ d c eq)) sb*

    -- Where an elaborated lane is queued is a value's image or an end's.
    queued← : ∀ {c*} → Q.Queued c* → (Σ Pos λ q → Σ A λ a → o q (out a) × c* ≡ vm q)
                                   ⊎ (Σ ℕ λ j → Σ Pos λ c → End j c c* × P.Queued c)
    queued← {c*} (i , _ , a , sb*) = go refl (sub← sb*)
      where
        go : ∀ {q* s*} → s* ≡ c* ⊕ [ ix 1 ] → (Σ Pos λ q → Σ Pos λ s → P.Sub i q s a × q* ≡ vm q × Seat i q s s*)
           → (Σ Pos λ q → Σ A λ a → o q (out a) × c* ≡ vm q) ⊎ (Σ ℕ λ j → Σ Pos λ c → End j c c* × P.Queued c)
        go eq (q , _ , sb , _ , own) = inj₁ (q , a , NP.nth-val (proj₁ sb) , sym (⊕-injˡ (vm q) c* eq))
        go eq (q , _ , sb , _ , queued {j} {c} {d*} _ e) = inj₂ (j , c , subst (End j c) (⊕-injˡ d* c* eq) e , (i , q , a , sb))
