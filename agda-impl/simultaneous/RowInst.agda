{-# OPTIONS --safe --guardedness #-}

-- WHERE AN OPERATOR'S ROWS LIE IN TIME: in instants its inputs' rows
-- lie in.  `Within P t` holds when every row of `t` lies in an instant
-- `P` keeps; each former keeps it, read one layer back.  A row a former
-- adds lies under one of its input's rows or its subscription, so in
-- that row's instant.
module simultaneous.RowInst where

open import Data.List using (List; []; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Maybe using (nothing; just)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; Instant; ix; last; _⊕_)
open import denotation.Events using (ofᴱ)
open import denotation.EmissionSet using (out; EmissionSet; Den; hot; enter; Truncate; shown; heard; ended; late; InE; at-out; at-end;
  on-out; map-out; map-skip; map-pin; map-end; Proper; LaneOf; Ended; module Op;
  module Bounded; module Scan; module TakeWhile; module Joining; module Values)
open import simultaneous.DenRows using (nth-row)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)

-- Every row of `t` lies in an instant `P` keeps.
Within : ∀ {A : Set} → (Instant → Set) → EmissionSet A → Set
Within P t = ∀ {k e} → t k e → P (instantOf k)

module _ (P : Instant → Set) where
  -- One label down, the same instant.
  under : ∀ q l → P (instantOf q) → P (instantOf (q ⊕ [ l ]))
  under q l pq = subst P (sym (inst-⊕ q [ l ])) pq

  -- What a reader reaches, of what it reads.
  trunc-in : ∀ {A} {t : EmissionSet A} → Within P t → Within P (Truncate t)
  trunc-in h (r , _) = h r

  -- An `of`'s rows lie in its subscription's instant.
  ofE-in : ∀ {A} p i (xs : List A) → P (instantOf p) → Within P (InE (ofᴱ p i xs))
  ofE-in p i []       pp at-end     = under p last pp
  ofE-in p i (x ∷ xs) pp at-out     = under p (ix i) pp
  ofE-in p i (x ∷ xs) pp (on-out r) = ofE-in p (suc i) xs pp r

  of-in : ∀ {A} (xs : List A) p → P (instantOf p) → Within P (enter (Op.of xs) p)
  of-in xs p pp = trunc-in (ofE-in p 0 xs pp)

  empty-in : ∀ {A} p → P (instantOf p) → Within P (enter (Op.empty {A}) p)
  empty-in p pp (at-end , _) = under p last pp

  -- A hot read: each row under one of the hot's, or the subscription's
  -- last.
  hot-in : ∀ {A} {t : EmissionSet A} p → Within P t → P (instantOf p) → Within P (enter (hot t) p)
  hot-in p h pp (shown {q} r _ _ , _) = under q _ (h r)
  hot-in p h pp (heard {q} r _ , _)   = under q _ (h r)
  hot-in p h pp (ended {c} r _ , _)   = under c _ (h r)
  hot-in p h pp (late _ _ , _)        = under p last pp

  proper-in : ∀ {A} {t : EmissionSet A} → Within P t → Within P (Proper t)
  proper-in h (r , _) = h r

  map-in : ∀ {A B} (f : A → B) (d : Den A) p → Within P (enter d p) → Within P (enter (Op.map f d) p)
  map-in f d p h (map-out r , _)  = h r
  map-in f d p h (map-skip r , _) = h r
  map-in f d p h (map-pin r , _)  = h r
  map-in f d p h (map-end r , _)  = h r

  scan-in : ∀ {A B} (f : B → A → B) z (d : Den A) p → Within P (enter d p) → Within P (enter (Op.scan f z d) p)
  scan-in f z d p h (Scan.sval (Scan.acc₀ r _) , _)   = h r
  scan-in f z d p h (Scan.sval (Scan.acc _ r _ _) , _) = h r
  scan-in f z d p h (Scan.sstep r , _)                 = h r
  scan-in f z d p h (Scan.spin r , _)                  = h r
  scan-in f z d p h (Scan.send r , _)                  = h r

  take-in : ∀ {A} i keep (d : Den A) p → Within P (enter d p) → Within P (enter (Op.takeWhile i keep d) p)
  take-in i keep d p h (TakeWhile.pass r _ _ , _)         = h r
  take-in i keep d p h (TakeWhile.fail {q} r _ _ _ , _)   = under q (ix 0) (h r)
  take-in i keep d p h (TakeWhile.stop {q} r _ _ , _)     = under q last (h r)
  take-in i keep d p h (TakeWhile.step r _ , _)           = h r
  take-in i keep d p h (TakeWhile.tend r _ , _)           = h r
  take-in i keep d p h (TakeWhile.left r _ _ , _)         = h r

  -- A joiner: its outer's rows, its lanes', its begun rows', and a
  -- hand-off one label under a lane's end.
  module _ {A B : Set} (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) (Bg : EmissionSet B) (Over : Pos → Set)
           (Runs : Pos → Set) (Cut : Pos → Pos → Set) (Hand : Pos → Set) where
    open Joining Lane o Bg Over Runs Cut Hand

    join-in : Within P o → (∀ {q a} → o q (out a) → Within P (Lane q a)) → Within P Bg → Within P JoinT
    join-in ho hl hb (val {q} oq)              = under q (ix 0) (ho oq)
    join-in ho hl hb (step oq)                 = ho oq
    join-in ho hl hb (opin oq)                 = ho oq
    join-in ho hl hb (oend oc _)               = ho oc
    join-in ho hl hb (opass oc _)              = ho oc
    join-in ho hl hb (lane oq _ l _ _)         = hl oq l
    join-in ho hl hb (lend oq _ l _ _ _)       = hl oq l
    join-in ho hl hb (lpass oq _ l _ _ _)      = hl oq l
    join-in ho hl hb (hand {c = c} oq _ l _ _) = under c (ix 0) (hl oq l)
    join-in ho hl hb (left oq _ l _ _)         = hl oq l
    join-in ho hl hb (run r _)                 = hb r
    join-in ho hl hb (rend r _ _)              = hb r
    join-in ho hl hb (rpass r _ _)             = hb r
    join-in ho hl hb (rhand {c} r _)           = under c (ix 0) (hb r)

  -- A merge: each lane subscribed one label under its value.
  merge-in : ∀ {A B} (f : A → Den B) (d : Den A) p → Within P (enter d p)
           → (∀ {q a} → enter d p q (out a) → Within P (enter (f a) (q ⊕ [ ix 1 ])))
           → Within P (enter (Op.flatMap (mergeᶠ nothing) f d) p)
  merge-in f d p ho hl (r , _) =
    join-in (LaneOf f) (enter d p) (λ _ _ → ⊥) (Ended (enter d p)) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) ho (λ oq (l , _) → hl oq l) (λ ()) r

  -- A bounded merge: each lane subscribed one label under its value, or
  -- under the end that frees it, itself a lane's.
  module _ {A B : Set} (m : ℕ) (f : A → Den B) (d : Den A) (p : Pos) where
    open Bounded m f (enter d p) using (Kth; Starts; room; freed; queued; Ends; Sched; Lane; Indexed; Queued)

    module _ (ho : Within P (enter d p)) (hl : ∀ {q a s} → enter d p q (out a) → P (instantOf s) → Within P (enter (f a) s)) where
      mutual
        ends-P : ∀ i {c} → Ends i (Sched i) c → P (instantOf c)
        ends-P i (q , a , s , nth , st , (r , _)) = hl (nth-row nth) (start-P i nth st) r

        start-P : ∀ i {q a s} → Values.Nth (enter d p) i q a → Starts i q (Sched i) s → P (instantOf s)
        start-P i {q} nth (room _)              = under q (ix 1) (ho (nth-row nth))
        start-P i {q} nth (freed _ _)           = under q (ix 1) (ho (nth-row nth))
        start-P i nth (queued {c} _ _ k0 _ _)   = under c (ix 1) (kth0 i k0)

        kth0 : ∀ i {c} → Kth (_≡ c) (Sched i) 0 → P (instantOf c)
        kth0 zero    ()
        kth0 (suc i) (inj₁ (_ , e , refl)) = ends-P i e
        kth0 (suc i) (inj₂ k)              = kth0 i k

      lane-in : ∀ {q a} → enter d p q (out a) → Within P (Lane q a)
      lane-in oq (i , s , (nth , st) , (l , _)) = hl oq (start-P i nth st) l

      bounded-in : Within P (enter (Op.flatMap (mergeᶠ (just m)) f d) p)
      bounded-in (r , _) = join-in Lane (enter d p) (λ _ _ → ⊥) (Ended (enter d p)) Indexed (λ _ _ → ⊥) Queued ho lane-in (λ ()) r
