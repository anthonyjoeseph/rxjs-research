{-# OPTIONS --safe --guardedness #-}

-- A JOINER AT THE PLAIN SEATING, each value's lane one plain label under
-- its row: its core with its order facts (`JoinGenJoin`), from its hangs
-- and how its rows settle across cuts (`JoinSettle`).
module sobs.proof.flatMap.JoinPlain where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Aligned; Admits)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.TableEnv using (EnvR; maps; lw; lw*)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeSeats using (module MergeSeats)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.JoinMerge using (module JoinMerge)
open import sobs.proof.flatMap.JoinGenCut using (module JoinGenCut)
open import sobs.proof.flatMap.JoinGenJoin using (module JoinGenJoin)

module JoinPlain {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module PlainBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk)
                 (H : JoinMerge.Base.Hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk J)
                 (St : JoinGenCut.GenCut.Settles n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk (MergeCorr.Joiners.mergeSeat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk) J) where

    -- No type stated: under one, the result is compared before the
    -- arguments are read (`docs/agda-traps.md`).
    joined = JoinGenJoin.GenJoin.joined n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      (MergeCorr.Joiners.mergeSeat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk) J
      (MergeSeats.MergeSeat.mergeOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk J)
      (JoinMerge.Base.hold n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk J) H
      St
      (JoinMerge.Base.rests n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk J H)
