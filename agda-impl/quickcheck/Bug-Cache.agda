{-# OPTIONS --safe --guardedness #-}

-- THE BUG CACHE: every program that ever made the semantics disagree,
-- as one list the compiled runner walks.
--
-- APPEND-ONLY.  A counterexample becomes a row; once its bug is fixed it
-- stays as a regression guard.  Nothing is deleted or rewritten, so
-- `make bug-cache` is green exactly when no known counterexample remains.
--
-- A ROW IS A PROGRAM, NOT A SEED.  A seed names a program only until the
-- generator changes, so a row holds the `Prog` itself; the label says
-- where it came from and means nothing more.
module quickcheck.Bug-Cache where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (mergeᶠ; exhaustᶠ; switchᶠ)
open import quickcheck.Ty using (natᵗ)
open import quickcheck.Code using (Prog; script; cold; empty; of; map; scan; takeWhile; flatMap; concat; connect; connected; μ; defer)
open import quickcheck.Tm using (var; nat; plus; bool; less)

cases : List (String × Prog natᵗ)
cases =
  -- a looping source its body never joins: the meaning was silent
  ("connect, unjoined looping source" , connect (cold (script ((1 , 1 ∷ []) ∷ []) false true)) (cold (script [] false false)))
  ∷ -- a body done later beside a looping source, in a lane of an outer gone quiet
  ("connect, body done beside its looping source" , flatMap (mergeᶠ nothing) (connect (cold (script ((1 , 1 ∷ []) ∷ []) false true)) (cold (script ((2 , []) ∷ []) true false))) (cold (script ((0 , 0 ∷ []) ∷ []) false false)))
  ∷ -- three lanes joined to a source whose burst follows a timer: the meaning showed them lane by lane
  ("connect, lanes joined across a timer's burst" ,
    defer (connect
      (connect (μ (cold (script ((1 , 1 ∷ []) ∷ (2 , 3 ∷ 3 ∷ []) ∷ []) false false)))
               (map (plus (plus (var (here refl)) (var (here refl))) (plus (var (here refl)) (nat 5)))
                    (cold (script ((1 , []) ∷ (0 , 0 ∷ 4 ∷ 3 ∷ []) ∷ (1 , 2 ∷ 3 ∷ 4 ∷ []) ∷ []) false false))))
      (flatMap (mergeᶠ (just 3)) (defer (connected (here refl)))
               (flatMap exhaustᶠ (of (plus (nat 3) (nat 4) ∷ plus (nat 3) (nat 4) ∷ [])) (of (nat 2 ∷ nat 1 ∷ []))))))
  ∷ -- a switch over a looping outer, a lane per tick: the engine never finished the placing check
  ("switch, a lane per tick of a looping outer" ,
    connect (defer (μ (connect (empty {t = natᵗ}) (of (nat 4 ∷ nat 1 ∷ [])))))
            (connect (scan (var (there (here refl))) (nat 5) (μ (empty {t = natᵗ})))
                     (flatMap switchᶠ (μ (connected (here refl))) (cold (script ((0 , 3 ∷ []) ∷ []) false true)))))
  ∷ -- a source torn down by its body's end with its own end owed that tick: the pure engine still completed it
  ("connect, torn source's end owed" ,
    connect (cold (script ((1 , 7 ∷ []) ∷ []) true false)) (cold (script ((1 , []) ∷ []) true false)))
  ∷ -- a queued lane joining its source at the source's end, after the tracker dropped the instant: the engine split one instant in two
  ("concat, queued lane joining a source at its end" ,
    connect (takeWhile true (bool false) (cold (script ((1 , 5 ∷ []) ∷ []) false false)))
            (flatMap (mergeᶠ (just 1))
                     (concat (takeWhile true (less (nat 0) (var (there (here refl)))) (connected (here refl)))
                             (takeWhile false (less (nat 0) (var (there (here refl)))) (of (nat 7 ∷ []))))
                     (of (nat 0 ∷ nat 1 ∷ []))))
  ∷ -- a connect whose body completes: the source was torn down before the
    -- body's input.  The oracle, which compares teardowns, is what shows it
  ("connect, completed by its body, tears the body down first" ,
    connect {s = natᵗ} (cold (script [] false false)) (takeWhile true (less (nat 1) (nat 0)) (cold (script ((1 , 4 ∷ []) ∷ []) false false))))
  ∷ -- and one unsubscribed as a body completes around it
  ("connect, unsubscribed, tears the body down first" ,
    connect {s = natᵗ} (connect {s = natᵗ} (cold (script [] false false)) (cold (script [] false false))) empty)
  ∷ []
