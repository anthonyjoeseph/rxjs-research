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
open import simultaneous.TableEnv using (LinkedOn; Ren; Aligned; EnvR; maps; lw; lw*; Admits)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatPair using (module ConcatPair)
open import simultaneous.JoinGenRest using (module JoinGenRest)

module ConcatRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh)

  module Rest {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
              (k : ℕ) where
    postulate
      -- a pair fair to the bounded merge is fair to each lane
      cc-seat-fair : JoinGenRest.GenRest.SeatFair n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      -- a pair cut before the bounded merge is cut before each lane alike
      cc-seat-seen : JoinGenRest.GenRest.SeatSeen n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      -- a put before a hand-off lies apart from the hand-off's image, or on it
      cc-put-hand-apart : JoinGenRest.GenRest.PutHandApart n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      -- a lane queued under another's end sees the other's pairs fair
      cc-under-bd : JoinGenRest.GenRest.UnderBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)

    rests : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
    rests = record { seat-fair = cc-seat-fair ; seat-seen = cc-seat-seen ; put-hand-apart = cc-put-hand-apart ; under-bd = cc-under-bd }
