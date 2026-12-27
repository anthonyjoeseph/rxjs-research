{-# OPTIONS --safe --guardedness #-}

-- EVERYTHING AT OR BEFORE A POSITION, as an observation of an emission
-- set (`Upto`).
--
-- OF A CLOSED PROGRAM IT IS WHAT THE CUTS ALREADY GIVE (`prefix`): where
-- finitely many rows precede a position, every late enough cut has
-- exactly the run's rows up to it, and they are listed (`listed`).  No
-- boundary is named; the budget is how the list is found.
--
-- OF A SUBTERM IT IS NOT WHAT ITS PARENT READS (`past`): a take keeps a
-- pin past its failing value, wherever the connect was subscribed before
-- it.  So a take's rows up to a position are not a function of its
-- child's rows up to any one position.
module scratch.Upto where

open import Data.Bool using (Bool; T; not)
open import Data.List using ([])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; inside)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Ev; out; pin; Few; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Limit using (Eventually)
open import denotation.Laws.Modulus using (upto; ≺-trans)
open import simultaneous.Listing using (Listed)
open import simultaneous.Settled using (module Run)
open import simultaneous.TableDen using (Admits; none)

Upto : ∀ {A} → EmissionSet A → Pos → EmissionSet A
Upto t q k e = t k e × k ≼ q

-- A later position's holds an earlier's.
wider : ∀ {A} {t : EmissionSet A} {q q′ k e} → (∀ {k} → k ≼ q → k ≼ q′) → Upto t q k e → Upto t q′ k e
wider le (x , kq) = x , le kq

module Closed (m : Bool) (n : ℕ) {X : Set} (R : Obs Timeline [] X) (p : Pos) (ok : Admits none p) where
  open Run m n R p ok

  prefix : ∀ {q} → Few run q → Eventually λ N → ∀ {k e} → (Upto run q k e → Upto (cut N) q k e) × (Upto (cut N) q k e → Upto run q k e)
  prefix fw = proj₁ (settle fw) , λ N le {k} →
    let ag = agree (proj₂ (settle fw) N le) in
    (λ (x , kq) → proj₁ (upto ag kq) x , kq) , (λ (x , kq) → proj₂ (upto ag kq) x , kq)

  listed : ∀ {q} → Few run q → Listed run q
  listed = listing

module Take {A : Set} (incl : Bool) (keep : A → Bool) (t : EmissionSet A) where
  open TakeWhile incl keep t

  -- The first failing value at `f`; a connect at `r` before it; a pin of
  -- it at `q`, past `f`.
  past : ∀ {f a r q} → t f (out a) → T (not (keep a)) → ¬ Failed f → r ≺ f → t q (pin r) → T (inside r q) → f ≺ q
       → TakeT q (pin r) × Failed q
  past {f} {a} {r} x bad first rf y ins fq =
    left y (λ (q′ , a′ , x′ , bad′ , lt) → first (q′ , a′ , x′ , bad′ , ≺-trans {q′} {r} {f} lt rf)) ins , (f , a , x , bad , fq)
