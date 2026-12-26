{-# OPTIONS --safe --guardedness #-}

-- THE JOINERS' CORES (`flat-core`): each joiner's lanes' flatMap related
-- to the plain flatMap along `simultaneous.TableFlat`'s shared map, with
-- its order facts (`flat-order`), by the seated joiner's one assembly
-- (`JoinGenJoin.GenJoin.joined`).
module simultaneous.TableJoin where

open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; RestAt; Heard; module Out)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.TableSwitch using (module Switching)
open import simultaneous.TableExhaust using (module Exhausting)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatOrd using (module ConcatOrd)
open import simultaneous.ConcatPair using (module ConcatPair)
open import simultaneous.ConcatRest using (module ConcatRest)

module Joiners {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  Joined : FlatOp → ∀ {Sp} → Src Sp → Set₁
  Joined = JoinGenJoin.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- THE BOUNDED MERGE: a value's lane subscribed under its row when
  -- fewer than `k` lanes are live there, else queued under the end of
  -- the lane whose end frees its slot.  The queue's state is a run's,
  -- so the lanes are enumerated level by level as the listing
  -- subscribes them; a queued lane's record is had from the lane it
  -- waited on, at its end.  Each piece is named in full: a module
  -- application here exhausts the heap.
  bounded-joined : ∀ k {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 → Joined (mergeᶠ (just k)) Os
  bounded-joined k Os Ls Lc al lk =
    JoinGenJoin.GenJoin.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      (ConcatJoin.Join.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatJoin.Join.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatOrd.Ord.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatPair.Pair.settles n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)

  -- EACH JOINER'S CORE WITH ITS ORDER FACTS.
  flat-joined : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → Joined op Os
  flat-joined (mergeᶠ nothing)  = MergeTab.merge-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  flat-joined (mergeᶠ (just k)) = bounded-joined k
  flat-joined switchᶠ           = Switching.switch-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  flat-joined exhaustᶠ          = Exhausting.exhaust-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  flat-core : ∀ op → Core op
  flat-core op Os Ls Lc al lk = JoinGenJoin.Joined.rel (flat-joined op Os Ls Lc al lk)

  flat-order : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → RestAt (maps env) ρ p p* (flat-core op Os Ls Lc al lk)
  flat-order op Os Ls Lc al lk = JoinGenJoin.Joined.rest (flat-joined op Os Ls Lc al lk)

  -- What it tells of its source's end and pins.
  flat-src : ∀ op {Sp} (Os : Src Sp) Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → SrcSeen (maps env) ρ p* (flat-core op Os Ls Lc al lk) (Out.rel Os)
  flat-src op Os Ls Lc al lk = JoinGenJoin.Joined.src (flat-joined op Os Ls Lc al lk)

  -- Every joiner's core hangs as its tree does.
  flat-core-pin : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → SameBd (Rel.Bd (flat-core op Os Ls Lc al lk)) (jbd op)
  flat-core-pin op Os Ls Lc al lk = JoinGenJoin.Joined.bd-same (flat-joined op Os Ls Lc al lk)

  flat-core-pin* : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → SameBd (Rel.Bd* (flat-core op Os Ls Lc al lk)) (jbd* op)
  flat-core-pin* op Os Ls Lc al lk = JoinGenJoin.Joined.bd-same* (flat-joined op Os Ls Lc al lk)

  -- What it calls heard, a hot in scope emits then.
  flat-core-hears : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk {N m} → Rel.Hd (flat-core op Os Ls Lc al lk) N m → Heard ρι ρ* N m
  flat-core-hears op Os Ls Lc al lk = JoinGenJoin.Joined.hears (flat-joined op Os Ls Lc al lk)
