{-# OPTIONS --safe --guardedness #-}

-- A BATCHER'S CLAIMS ASK ONLY FOR ROWS: what groups one run, and ends with
-- it, groups and ends with any run of the same rows.
module sobs.proof.batchSimultaneous.Carried where

open import Data.List using (List)
open import Data.Product using (_,_)

open import denotation.EmissionSet using (EmissionSet)
open import denotation.Laws.Alike using (_≐_; ≐-sym)
open import sobs.implementation.InstEmit using (InstEmit)
open import sobs.proof.Relations using (Batches; EndsWith)
open import library.RankRuns using (run-alike; settles-alike; closes-alike; ranked-alike)

module _ {A : Set} {b : EmissionSet (InstEmit (List A))} {x x′ : EmissionSet (InstEmit A)} (a : x ≐ x′) where

  batches-alike : Batches b x → Batches b x′
  batches-alike (sound , complete) =
      (λ m → let (rx , ov , mx , st , p) = sound m in rx , ov , run-alike (ranked-alike a) mx , settles-alike a rx ov st , p)
    , λ {rx} {ov} mx cl → complete (run-alike (ranked-alike (≐-sym a)) mx) (closes-alike (≐-sym a) rx ov cl)

  ends-alike : EndsWith b x → EndsWith b x′
  ends-alike (outs , into) =
      (λ m en → let (rx , mx , r) = outs m en in rx , run-alike a mx , r)
    , λ mx en → into (run-alike (≐-sym a) mx) en
