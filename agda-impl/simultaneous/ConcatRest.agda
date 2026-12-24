{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE'S ORDER FACTS (`Rest.rests`): what the bounded
-- merge's seating owes the generic seated joiner's order
-- (`JoinGenRest.GenRest.Rests`), over its seating, order and pair.
-- Every name is applied in full: a module application here copies the
-- seated joiner's modules and exhausts the heap.
module simultaneous.ConcatRest where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatPair using (module ConcatPair)
open import simultaneous.JoinGenRest using (module JoinGenRest)

module ConcatRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh)

  module Rest {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    rests : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
    rests = record
      { seat-fair = λ N ⦃ ok ⦄ {q} {a} xo {b} {u} {u*} → ConcatSeat.Seat.cc-seat-fair n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k N ⦃ ok ⦄ {q} {a} xo {b} {u} {u*}
      ; seat-seen = λ N ⦃ ok ⦄ {q} {q*} al′ ct qp {qv} {a} xo → ConcatSeat.Seat.cc-seat-seen n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k N ⦃ ok ⦄ {q} {q*} al′ ct qp {qv} {a} xo }
