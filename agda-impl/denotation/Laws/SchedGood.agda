{-# OPTIONS --safe --guardedness #-}

-- A BOUNDED MERGE'S LANES START WHERE A PROPERTY HOLDS when it holds at
-- each value, passes to a child, and passes from a lane's start to its
-- end: a lane starts under its value, or under the end that frees it.
module denotation.Laws.SchedGood where

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using ([_])
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (Den; EmissionSet; After; end; module Values; module Bounded)

module SchedGood {A B : Set} (m : ℕ) (f : A → Den B) (o : EmissionSet A) (Good : Pos → Set)
                 (kid : ∀ {q} → Good q → Good (q ⊕ [ ix 1 ]))
                 (val-good : ∀ i {q a} → Values.Nth o i q a → Good q)
                 (lane-good : ∀ i {q a s c} → Values.Nth o i q a → Bounded.Starts m f o i q (Bounded.Sched m f o i) s → Good s
                            → After (f a) s c end → Good c) where
  private
    module Bd = Bounded m f o

  mutual
    starts : ∀ i {q a s} → Values.Nth o i q a → Bd.Starts i q (Bd.Sched i) s → Good s
    starts i n (Bd.room _)           = kid (val-good i n)
    starts i n (Bd.freed _ _)        = kid (val-good i n)
    starts i n (Bd.queued _ _ k _ _) = kid (sched i k)

    sched : ∀ i {c} → Bd.Kth (_≡ c) (Bd.Sched i) 0 → Good c
    sched zero    ()
    sched (suc i) (inj₁ (_ , (_ , _ , _ , n , st , aft) , refl)) = lane-good i n st (starts i n st) aft
    sched (suc i) (inj₂ k)                                        = sched i k
