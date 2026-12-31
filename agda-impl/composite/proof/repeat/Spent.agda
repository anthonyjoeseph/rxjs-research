{-# OPTIONS --safe --guardedness #-}

-- WHAT A COMPLETED LANE LEAVES BEHIND.  A program may complete and still
-- have work: the pins of a source it left, for ever if that source hangs.
-- A `concatMap` over values that all come at once shows a row of a lane
-- only where the lanes before it hide nothing: each has few rows in all,
-- or it completed in a later tick and the row falls in that same tick,
-- where the queue hands over before what is left is run.
module composite.proof.repeat.Spent where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _∸_; s≤s; _<?_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; <-≤-trans; ≤-<-trans; <-irrefl; n<1+n; m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; <-cmp; n≤0⇒n≡0; ≮⇒≥; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (of)
open import denotation.Position using (Pos; ix; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; end; pin; enter; _≺_; _≼_; Few; ⟦_⟧; module Joining; module Bounded; module Values) renaming (After to Past)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd; ≺-trans; ≺-≼-≺; ≺-ext; ≼-or-≻; ≼-split; entered-few)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (InvAt; _⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; inside-⊑; ⊕-identityʳ; world-after; PinBy)
open import denotation.Laws.Worlds.Leaves using (of-in; of-rows; ine-pin)
open import composite.proof.common.Ticks using (tick-≺)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import library.TablePos using (under-past)
open import composite.proof.common.Chain using (module Chain)
open import composite.proof.flatMap.Flatten using (live-at)
open import composite.proof.common.Under using (here-or-later)
open import composite.proof.common.Merged using (few-part; few-visible; val-end)
open import composite.proof.common.Now using (now-of; module Now)
open import composite.proof.common.Onto using (lane-row)
open import composite.implementation.Operators using (concatMap)
open import composite.proof.merge.Pair using (tick-≼; ≺-tick)
open import composite.proof.common.Reading using (⊑-tick; at-root)
open import composite.proof.common.Shifted using (Moved; elsewhere; turned; under; module Image)
open import composite.proof.common.Transfer using (EvR; forth)

-- Finitely many rows in all.
Spent : ∀ {A} → Unbatched [] A → Set
Spent s = Σ (List Pos) λ ks → ∀ {k e} → events s k e → k ∈ ks

-- A program completed at tick `T` hides nothing at tick `K`.
Clear : ∀ {A} → Unbatched [] A → ℕ → ℕ → Set
Clear s T K = Spent s ⊎ (0 < T × K ≡ T)

module Lanes {A B : Set} (f : A → Unbatched [] B) (xs : List A) where
  open Chain f (of xs)
  open Bounded 1 F o using (Kth; Starts; room; freed; queued; Sched; Sub; Lane; JoinT; Done)
  open Values o using (Nth)
  open Nths o using (nth-val; nth-lt; nth-inj)
  open BoundedI at-root 1 F fi io using (kth-lane; ending; sub-fun; okS; LI)

  still : ∀ {k e} → o k e → tick k ≡ 0
  still = Now.still (now-of xs)

  -- Below a row of the source there is no other.
  apart : ∀ {q q′ e e′} → o q e → o q′ e′ → q ≺ q′ → ¬ q ⊑ q′
  apart {q} x x′ lt ([] , refl)     = ≺-irrefl {q} (subst (q ≺_) (⊕-identityʳ q) lt)
  apart     x x′ lt (_ ∷ _ , refl) = InvAt.flat io x x′

  same-burst : ∀ {i q s₁ a k e} → Sub i q s₁ a → Past (F a) s₁ k e → tick k ≡ tick s₁ → s₁ ⊑ k
  same-burst {s₁ = s₁} {a = a} {k = k} sb (y , _) eq = go (here-or-later (f a) y)
    where
      go : s₁ ⊑ k ⊎ tick s₁ < tick k → s₁ ⊑ k
      go (inj₁ u)  = u
      go (inj₂ lt) = ⊥-elim (<-irrefl (sym eq) lt)

  -- A lane that starts at tick 0 starts where its value came.
  at-once : ∀ n {i q s₁ a} → i < n → Sub i q s₁ a → tick s₁ ≡ 0 → s₁ ≡ q ⊕ [ ix 1 ]
  at-once _       lt (_ , room _)    _ = refl
  at-once _       lt (_ , freed _ _) _ = refl
  at-once (suc n) {i} {q} (s≤s lt) (N , queued {c} _ qc kc _ _) z = ⊥-elim (go (kth-lane i {zero} kc))
    where
      go : BoundedI.Ending at-root 1 F fi io (_≡ c) i → ⊥
      go (ending {j} j<i (q′ , a′ , s′ , N′ , St , y) refl) = ≺-absurd {q} {c} qc (under-past (apart (nth-val N′) (nth-val N) qq′) qq′ (⊑-trans (⊑-snoc⁺ q′) (subst (_⊑ c) start (same-burst (N′ , St) y (trans zc (sym zs))))))
        where
          qq′ : q′ ≺ q
          qq′ = nth-lt j<i N′ N
          zc : tick c ≡ 0
          zc = trans (sym (effect-tick c [ ix 1 ])) z
          zs : tick s′ ≡ 0
          zs = n≤0⇒n≡0 (≤-trans (tick-≺ {s′} {c} (proj₂ y)) (≤-reflexive zc))
          start : s′ ≡ q′ ⊕ [ ix 1 ]
          start = at-once n (<-≤-trans j<i lt) (N′ , St) zs

  -- So its rows there come before anything after its value.
  first-tick : ∀ {i q s₁ a k e q′ e′} → Sub i q s₁ a → Past (F a) s₁ k e → tick k ≡ 0 → o q′ e′ → q ≺ q′ → k ≺ q′
  first-tick {i} {q} {s₁} {k = k} {q′ = q′} sb y zk x lt =
    under-past (apart (nth-val (proj₁ sb)) x lt) lt (⊑-trans (⊑-snoc⁺ q) (subst (_⊑ k) (at-once (suc i) (n<1+n i) sb zs) (same-burst sb y (trans zk (sym zs)))))
    where
      zs : tick s₁ ≡ 0
      zs = n≤0⇒n≡0 (≤-trans (tick-≺ {s₁} {k} (proj₂ y)) (≤-reflexive zk))

  -- A lane handed on to has every one before it over.
  handed : ∀ j {i c c₁} → Kth (_≼ c₁) (Sched j) (j ∸ 1) → i < j → LaneEnd i c → c ≼ c₁
  handed (suc m) {i} {c} {c₁} K lt ec = go (every m K lt)
    where
      go : (Σ Pos λ c′ → LaneEnd i c′ × c′ ≼ c₁) → c ≼ c₁
      go (c′ , e′ , le) = subst (_≼ c₁) (ends-fun e′ ec) le

  -- A lane started in the later tick an earlier one ended in lies below
  -- that end.
  below-end : ∀ n {i j c k e} → j < n → LaneEnd i c → 0 < tick c → LaneAt j k e → i < j → tick k ≡ tick c → c ⊑ k
  below-end (suc n) {i} {j} {c} {k} (s≤s j≤n) ec 0<c (q , a , s₁ , sb@(N , St) , y) i<j kc = start St refl
    where
      cs : c ≺ s₁
      cs = go (ended-before sb i<j)
        where
          go : (Σ Pos λ c′ → LaneEnd i c′ × c′ ≺ s₁) → c ≺ s₁
          go (c′ , e′ , lt) = subst (_≺ s₁) (ends-fun e′ ec) lt

      sc : tick s₁ ≡ tick c
      sc = ≤-antisym (≤-trans (tick-≺ {s₁} {k} (proj₂ y)) (≤-reflexive kc)) (tick-≺ {c} {s₁} cs)

      not-now : ∀ {s} → s₁ ≡ s → s ≡ q ⊕ [ ix 1 ] → ⊥
      not-now refl refl = <-irrefl (sym (trans (sym sc) (trans (effect-tick q [ ix 1 ]) (still (nth-val N))))) 0<c

      start : ∀ {s} → Starts j q (Sched j) s → s₁ ≡ s → c ⊑ k
      start (room _)    eq = ⊥-elim (not-now eq refl)
      start (freed _ _) eq = ⊥-elim (not-now eq refl)
      start (queued {c₁} _ _ kc₁ kc₂ _) refl = at (kth-lane j {zero} kc₁)
        where
          down : c ⊑ c₁ → c ⊑ k
          down u = ⊑-trans (⊑-trans u (⊑-snoc⁺ c₁)) (same-burst sb y (trans kc (sym sc)))

          at : BoundedI.Ending at-root 1 F fi io (_≡ c₁) j → c ⊑ k
          at (ending {i₂} i₂<j e₂@(q₂ , a₂ , s₂ , N₂ , St₂ , y₂) refl) = side (<-cmp i i₂)
            where
              c₁c : tick c₁ ≡ tick c
              c₁c = trans (sym (effect-tick c₁ [ ix 1 ])) sc

              side : _ → c ⊑ k
              side (tri< lt _ _)    = down (below-end n (<-≤-trans i₂<j j≤n) ec 0<c (q₂ , a₂ , s₂ , (N₂ , St₂) , y₂) lt c₁c)
              side (tri≈ _ refl _)  = down (subst (c ⊑_) (ends-fun ec e₂) (⊑-refl c))
              side (tri> _ _ i₂<i)  = ⊥-elim (handed j {i} {c} {c₁} kc₂ i<j ec (over ec))
                where
                  over : LaneEnd i c → c₁ ≺ c
                  over (_ , _ , s , N₀ , S₀ , y₀) = go (ended-before (N₀ , S₀) i₂<i)
                    where
                      go : (Σ Pos λ c′ → LaneEnd i₂ c′ × c′ ≺ s) → c₁ ≺ c
                      go (c′ , e′ , lt) = ≺-trans {c₁} {s} {c} (subst (_≺ s) (ends-fun e′ e₂) lt) (proj₂ y₀)

  ------------------------------------------------------------------------
  -- A lane's rows about its end

  module Ended {i q s₁ a c} (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) where

    -- What is left is run in the tick it ended in.
    left-tick : ∀ {k e} → Past (F a) s₁ k e → c ≺ k → tick k ≡ tick c
    left-tick {k} (y , _) lt = go (InvAt.burst (LI sb) (proj₁ z) y lt)
      where
        go : (Σ Pos λ w → _ × _ × _) → tick k ≡ tick c
        go (w , _ , wc , wk) = trans (⊑-tick (inside-⊑ w k wk)) (sym (⊑-tick (inside-⊑ w c wc)))

    by-tick : ∀ {k e} → Past (F a) s₁ k e → tick k ≤ tick c
    by-tick {k} y = go (≼-or-≻ k c)
      where
        go : k ≼ c ⊎ c ≺ k → tick k ≤ tick c
        go (inj₁ le) = tick-≼ {k} {c} le
        go (inj₂ lt) = ≤-reflexive (left-tick y lt)

    few-end : Few (Past (F a) s₁) c
    few-end = let (ks , h) = entered-few (F a) s₁ {c} {end} tt (proj₁ z) in ks , λ y lt → h (proj₁ y) lt

    -- Below its end nothing it left is met.
    few-below : ∀ {v} → c ⊑ v → Few (Past (F a) s₁) v
    few-below {v} u = c ∷ proj₁ few-end , λ {k} y lt → go y lt (≼-or-≻ k c)
      where
        go : ∀ {k e} → Past (F a) s₁ k e → k ≺ v → k ≼ c ⊎ c ≺ k → k ∈ c ∷ proj₁ few-end
        go {k} y lt (inj₂ ck) = ⊥-elim (≺-absurd {k} {v} lt (under-past off ck u))
          where
            off : ¬ c ⊑ k
            off ([] , refl)    = ≺-irrefl {c} (subst (c ≺_) (⊕-identityʳ c) ck)
            off (_ ∷ _ , refl) = InvAt.flat (LI sb) (proj₁ z) (proj₁ y)
        go {k} y lt (inj₁ le) = side (≼-split {k} {c} le)
          where
            side : k ≺ c ⊎ k ≡ c → k ∈ c ∷ proj₁ few-end
            side (inj₁ kc)   = there (proj₂ few-end y kc)
            side (inj₂ refl) = here refl

  -- A spent lane has few rows, wherever it is run.
  spent-there : ∀ {i q s₁ a} → Sub i q s₁ a → Spent (f a) → ∀ v → Few (Past (F a) s₁) v
  spent-there {a = a} sb (ks , h) v = proj₁ (at-tick 0) , λ {k} y _ → proj₂ (at-tick (tick k)) (proj₁ y) ≤-refl
    where at-tick = live-at (f a) (λ _ → ks , λ x _ → h x) (okS sb)

  spent-back : ∀ {i q s₁ a} → Sub i q s₁ a → (Σ (List Pos) λ ks → ∀ {k e} → Past (F a) s₁ k e → k ∈ ks) → Spent (f a)
  spent-back {s₁ = s₁} {a} sb (ks , h) = L.map (Image.image s₁ root) ks , λ x → go (forth (elsewhere (f a) at-root (okS sb)) x)
    where
      go : ∀ {k e} → (Σ Pos λ k′ → Σ _ λ e′ → Moved root s₁ k k′ × EvR (under root s₁) _≡_ e e′ × enter (F a) s₁ k′ e′) → k ∈ L.map (Image.image s₁ root) ks
      go (k′ , _ , m , _ , y) = subst (_∈ L.map (Image.image s₁ root) ks) (Image.image-of s₁ root (turned m)) (∈-map⁺ (Image.image s₁ root)
        (h (y , world-after (InvAt.world (LI sb) y) (InvAt.real (LI sb) y))))

  -- Few rows of the lane before `v`, so nothing hidden there.
  clear-of : ∀ {i q s₁ a c v} → (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) → Few (Past (F a) s₁) v → tick c ≤ tick v
           → (tick v ≡ 0 → ∀ {k e} → Past (F a) s₁ k e → tick k ≡ 0 → k ≺ v) → Clear (f a) (tick c) (tick v)
  clear-of {s₁ = s₁} {a} {c} {v} sb z (ks , h) le early = go (m≤n⇒m<n∨m≡n le)
    where
      open Ended sb z

      spent : (∀ {k e} → Past (F a) s₁ k e → k ≺ v) → Clear (f a) (tick c) (tick v)
      spent before-v = inj₁ (spent-back sb (ks , λ y → h y (before-v y)))

      go : tick c < tick v ⊎ tick c ≡ tick v → Clear (f a) (tick c) (tick v)
      go (inj₁ lt) = spent (λ {k} y → ≺-tick {k} {v} (≤-<-trans (by-tick y) lt))
      go (inj₂ eq) = side (0 <? tick c)
        where
          side : Dec (0 < tick c) → Clear (f a) (tick c) (tick v)
          side (yes lt) = inj₂ (lt , sym eq)
          side (no ge)  = spent (λ y → early (trans (sym eq) zc) y (n≤0⇒n≡0 (≤-trans (by-tick y) (≤-reflexive zc))))
            where zc = n≤0⇒n≡0 (≮⇒≥ ge)

  -- Nothing hidden there, so few rows of the lane before `v`.
  few-of : ∀ {i q s₁ a c v} → (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) → Clear (f a) (tick c) (tick v)
         → (0 < tick c → tick v ≡ tick c → c ⊑ v) → Few (Past (F a) s₁) v
  few-of {v = v} sb z (inj₁ sp)        _     = spent-there sb sp v
  few-of         sb z (inj₂ (lt , eq)) below = Ended.few-below sb z (below lt eq)

  ------------------------------------------------------------------------
  -- The whole's rows before a point

  -- Few of the whole, few of each lane.
  few-lane : ∀ {i q s₁ a v} → Sub i q s₁ a → Few JoinT v → Few (Past (F a) s₁) v
  few-lane sb = few-part (lane-row f (of xs) sb)

  -- Few of each of the first lanes, the rest starting later: few of the
  -- whole.
  FewIn : Pos → ℕ → Set
  FewIn v j = Σ Pos λ q → Σ Pos λ s₁ → Σ A λ a → Sub j q s₁ a × Few (Past (F a) s₁) v

  few-whole : ∀ {v} n → (∀ {j} → j < n → FewIn v j) → (∀ {j q s₁ a k e} → Sub j q s₁ a → Past (F a) s₁ k e → k ≺ v → j < n) → Few JoinT v
  few-whole {v} n h only = os ++ up os ++ ls ++ up ls , row
    where
      os = of-rows root 0 xs

      up : List Pos → List Pos
      up = L.map (_⊕ [ ix 0 ])

      laid : ∀ n → (∀ {j} → j < n → FewIn v j) → List Pos
      laid zero    h = []
      laid (suc n) h = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (h (n<1+n n)))))) ++ laid n (λ lt → h (m<n⇒m<1+n lt))

      ls = laid n h

      among : ∀ n (h : ∀ {j} → j < n → FewIn v j) {j q s₁ a k e} → j < n → Sub j q s₁ a → Past (F a) s₁ k e → k ≺ v → k ∈ laid n h
      among (suc n) h {j} {q} {s₁} {a} {k} {e} lt sb y kv = side (m<1+n⇒m<n∨m≡n lt)
        where
          here-in : (z : FewIn v n) → j ≡ n → k ∈ proj₁ (proj₂ (proj₂ (proj₂ (proj₂ z))))
          here-in (q′ , s′ , a′ , sb′ , fw) refl = as (sub-fun sb sb′) fw
            where
              as : ∀ {q′ s′ a′} → q ≡ q′ × a ≡ a′ × s₁ ≡ s′ → (fw : Few (Past (F a′) s′) v) → k ∈ proj₁ fw
              as (refl , refl , refl) fw = proj₂ fw y kv

          side : j < n ⊎ j ≡ n → k ∈ laid (suc n) h
          side (inj₁ lt′) = ∈-++⁺ʳ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (h (n<1+n n))))))) (among n (λ l → h (m<n⇒m<1+n l)) lt′ sb y kv)
          side (inj₂ eq)  = ∈-++⁺ˡ (here-in (h (n<1+n n)) eq)

      src : ∀ {k e} → o k e → k ∈ os
      src (x , _) = of-in root 0 xs x

      in-lane : ∀ {q a k e} → Lane q a k e → k ≺ v → k ∈ ls
      in-lane (j , s₁ , sb , y) kv = among n h (only sb y kv) sb y kv

      last-part : ∀ {k} → k ∈ ls ++ up ls → k ∈ os ++ up os ++ ls ++ up ls
      last-part i = ∈-++⁺ʳ os (∈-++⁺ʳ (up os) i)

      row : ∀ {k e} → JoinT k e → k ≺ v → k ∈ os ++ up os ++ ls ++ up ls
      row (Joining.val x) _             = ∈-++⁺ʳ os (∈-++⁺ˡ (∈-map⁺ (_⊕ [ ix 0 ]) (src x)))
      row (Joining.step x) _            = ∈-++⁺ˡ (src x)
      row (Joining.opin x) _            = ∈-++⁺ˡ (src x)
      row (Joining.oend x _) _          = ∈-++⁺ˡ (src x)
      row (Joining.opass x _) _         = ∈-++⁺ˡ (src x)
      row (Joining.lane _ _ l _ _) kv    = last-part (∈-++⁺ˡ (in-lane l kv))
      row (Joining.lend _ _ l _ _ _) kv  = last-part (∈-++⁺ˡ (in-lane l kv))
      row (Joining.lpass _ _ l _ _ _) kv = last-part (∈-++⁺ˡ (in-lane l kv))
      row (Joining.left _ _ l _ _) kv    = last-part (∈-++⁺ˡ (in-lane l kv))
      row (Joining.hand {c = c} _ _ l _ _) kv = last-part (∈-++⁺ʳ ls (∈-map⁺ (_⊕ [ ix 0 ]) (in-lane l (≺-trans {c} {c ⊕ [ ix 0 ]} {v} (≺-ext c []) kv))))
      row (Joining.run () _) _
      row (Joining.rend () _ _) _
      row (Joining.rpass () _ _) _
      row (Joining.rhand () _) _

  ------------------------------------------------------------------------
  -- Where a value stands

  -- A lane starts past its value.
  value-seat : ∀ {j q s₁ a} → Sub j q s₁ a → q ≺ s₁
  value-seat {q = q} (_ , room _)               = ≺-ext q []
  value-seat {q = q} (_ , freed _ _)            = ≺-ext q []
  value-seat {q = q} (_ , queued {c} _ qc _ _ _) = ≺-trans {q} {c} {c ⊕ [ ix 1 ]} qc (≺-ext c [])

  -- A lane's row is met, so the lanes before it hide nothing there.
  value-clear : ∀ {i j q s₁ a c k e} → Few JoinT k → LaneAt j k e → i < j → (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) → Clear (f a) (tick c) (tick k)
  value-clear {i} {q = q} {s₁} {c = c} {k} fw (q′ , _ , s′ , sb′ , _ , sk) lt sb z = clear-of sb z (few-lane sb fw) (tick-≺ {c} {k} (≺-trans {c} {s′} {k} over sk)) early
    where
      over : c ≺ s′
      over = go (ended-before sb′ lt)
        where
          go : (Σ Pos λ c′ → LaneEnd i c′ × c′ ≺ s′) → c ≺ s′
          go (c′ , e′ , l) = subst (_≺ s′) (ends-fun e′ (_ , _ , _ , proj₁ sb , proj₂ sb , z)) l

      early : tick k ≡ 0 → ∀ {y e} → Past (F _) s₁ y e → tick y ≡ 0 → y ≺ k
      early _ {y} py zy = ≺-trans {y} {q′} {k} (first-tick sb py zy (nth-val (proj₁ sb′)) (nth-lt lt (proj₁ sb) (proj₁ sb′))) (≺-trans {q′} {s′} {k} (value-seat sb′) sk)

  -- And back: nothing hidden there, so few rows before it.
  value-few : ∀ {j k b} → LaneAt j k (out b) → (∀ {i} → i < j → Σ Pos (LaneEnd i))
            → (∀ {i} → i < j → ∀ {q s₁ a c} → Sub i q s₁ a → Past (F a) s₁ c end → Clear (f a) (tick c) (tick k)) → Few JoinT k
  value-few {j} {k} {b} l@(q′ , a′ , s′ , sb′ , y) ends clear = few-whole (suc j) (λ lt → here-in (m<1+n⇒m<n∨m≡n lt)) only
    where
      here-in : ∀ {i} → i < j ⊎ i ≡ j → FewIn k i
      here-in {i} (inj₁ lt) = go (ends lt)
        where
          go : Σ Pos (LaneEnd i) → FewIn k i
          go (c , e@(q , a , s₁ , N , St , z)) = q , s₁ , a , (N , St) , few-of {v = k} (N , St) z (clear lt (N , St) z) (λ pos eq → below-end (suc j) (n<1+n j) e pos l lt eq)
      here-in (inj₂ refl) = q′ , s′ , a′ , sb′ , (let (ks , h) = entered-few (F a′) s′ {k} {out b} tt (proj₁ y) in ks , λ x lt → h (proj₁ x) lt)

      only : ∀ {i q s₁ a k′ e} → Sub i q s₁ a → Past (F a) s₁ k′ e → k′ ≺ k → i < suc j
      only {i} {s₁ = s₁} {k′ = k′} sb x lt = side (i <? suc j)
        where
          side : Dec (i < suc j) → i < suc j
          side (yes h) = h
          side (no ge) = ⊥-elim (≺-absurd {k′} {k} lt (≺-trans {k} {s₁} {k′} (before l tt (≮⇒≥ ge) sb) (proj₂ x)))

  ------------------------------------------------------------------------
  -- Where the whole ends

  -- Every lane there is has ended by then.
  lane-over : ∀ {k i q s₁ a c} → JoinT k end → Sub i q s₁ a → Past (F a) s₁ c end → c ≼ k
  lane-over {k} {i} {q} {s₁} {a} {c} jk sb z = go (all-done jk)
    where
      go : Done k → c ≼ k
      go ((e₀ , y₀ , e₀k) , h) = same (h (nth-val (proj₁ sb)) (i , a , proj₁ sb) (≺-≼-≺ {q} {e₀} {k} (val-end io (nth-val (proj₁ sb)) y₀) e₀k) (λ ()))
        where
          same : (Σ Pos λ c′ → Lane q a c′ end × c′ ≼ k) → c ≼ k
          same (c′ , (i′ , s′ , sb′ , z′) , le) = as (nth-inj (proj₁ sb′) (proj₁ sb)) sb′ z′
            where
              as : ∀ {i′} → i′ ≡ i → Sub i′ q s′ a → Past (F a) s′ c′ end → c ≼ k
              as refl sb′ z′ = subst (_≼ k) (lane-end₁ sb (_ , _ , _ , proj₁ sb′ , proj₂ sb′ , z′) z) le

  end-clear : ∀ {i q s₁ a c k} → Few JoinT k → JoinT k end → (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) → Clear (f a) (tick c) (tick k)
  end-clear {q = q} {s₁} {c = c} {k} fw jk sb z = clear-of sb z (few-lane sb fw) (tick-≼ {c} {k} (lane-over jk sb z)) (λ _ → early (all-done jk))
    where
      early : Done k → ∀ {y e} → Past (F _) s₁ y e → tick y ≡ 0 → y ≺ k
      early ((e₀ , y₀ , e₀k) , _) {y} py zy = ≺-≼-≺ {y} {e₀} {k} (first-tick sb py zy y₀ (val-end io (nth-val (proj₁ sb)) y₀)) e₀k

  end-few : ∀ {k n} → JoinT k end → (∀ {j q a} → Nth j q a → j < n) → (∀ {i} → i < n → Σ Pos (LaneEnd i))
          → (∀ {i} → i < n → ∀ {q s₁ a c} → Sub i q s₁ a → Past (F a) s₁ c end → Clear (f a) (tick c) (tick k)) → Few JoinT k
  end-few {k} {n} jk most ends clear = few-whole n (λ lt → go lt (ends lt)) (λ sb _ _ → most (proj₁ sb))
    where
      go : ∀ {i} → i < n → Σ Pos (LaneEnd i) → FewIn k i
      go {i} lt (c , e@(q , a , s₁ , N , St , z)) = q , s₁ , a , (N , St) , few-of {v = k} (N , St) z (clear lt (N , St) z) (λ pos eq → below pos eq jk)
        where
          below : 0 < tick c → tick k ≡ tick c → JoinT k end → c ⊑ k
          below pos eq (Joining.oend x _) = ⊥-elim (<-irrefl (sym (trans (sym eq) (still x))) pos)
          below pos eq (Joining.lend _ _ (j , s′ , sb′ , z′) _ _ _) = side (<-cmp i j)
            where
              e′ : LaneEnd j k
              e′ = _ , _ , s′ , proj₁ sb′ , proj₂ sb′ , z′

              side : _ → c ⊑ k
              side (tri< l _ _)    = below-end (suc j) (n<1+n j) e pos (_ , _ , s′ , sb′ , z′) l eq
              side (tri≈ _ refl _) = subst (c ⊑_) (ends-fun e e′) (⊑-refl c)
              side (tri> _ _ l)    = ⊥-elim (lane-over jk (N , St) z (past (ended-before (N , St) l)))
                where
                  past : (Σ Pos λ c′ → LaneEnd j c′ × c′ ≺ s₁) → k ≺ c
                  past (c′ , e″ , l′) = ≺-trans {k} {s₁} {c} (subst (_≺ s₁) (ends-fun e″ e′) l′) (proj₂ z)
          below _ _ (Joining.lane _ _ _ _ ())
          below _ _ (Joining.run _ ())
          below _ _ (Joining.rend () _ _)

  -- A whole over at once has nothing left.
  now-spent : ∀ {k} → events (concatMap f (of xs)) k end → tick k ≡ 0 → Spent (concatMap f (of xs))
  now-spent {k} x zk = k ∷ proj₁ fw , λ {y} m → go m (≼-or-≻ y k)
    where
      fw : Few JoinT k
      fw = few-visible x tt

      go : ∀ {y e} → events (concatMap f (of xs)) y e → y ≼ k ⊎ k ≺ y → y ∈ k ∷ proj₁ fw
      go {y} (m , _) (inj₁ le) = side (≼-split {y} {k} le)
        where
          side : y ≺ k ⊎ y ≡ k → y ∈ k ∷ proj₁ fw
          side (inj₁ lt)   = there (proj₂ fw m lt)
          side (inj₂ refl) = here refl
      go {y} m (inj₂ ky) = ⊥-elim (pinned (InvAt.quiet inv x m ky) m)
        where
          inv = inv-⟦⟧ (plain (concatMap f (of xs))) [] (λ ()) root at-root

          zy : tick y ≡ 0
          zy = at (InvAt.burst inv x m ky)
            where
              at : (Σ Pos λ w → _ × _ × _) → tick y ≡ 0
              at (w , _ , wk , wy) = trans (⊑-tick (inside-⊑ w y wy)) (trans (sym (⊑-tick (inside-⊑ w k wk))) zk)

          in-lane : ∀ {q a e} → Lane q a y e → ⊥
          in-lane {q} (_ , s₁ , sb , py) = ≺-absurd {k} {y} ky (early (all-done (proj₁ x)))
            where
              early : Done k → y ≺ k
              early ((e₀ , y₀ , e₀k) , _) = ≺-≼-≺ {y} {e₀} {k} (first-tick sb py zy y₀ (val-end io (nth-val (proj₁ sb)) y₀)) e₀k

          pinned : ∀ {e} → PinBy k e → events (concatMap f (of xs)) y e → ⊥
          pinned (_ , refl , _) (Joining.opin x , _)         = ine-pin (proj₁ x)
          pinned (_ , refl , _) (Joining.lane _ _ l _ _ , _) = in-lane l
          pinned (_ , refl , _) (Joining.left _ _ l _ _ , _) = in-lane l
          pinned (_ , refl , _) (Joining.run () _ , _)
