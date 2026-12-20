{-# OPTIONS --guardedness #-}

-- THE JOINERS' CORES (`flat-core`): each joiner's lanes' flatMap related
-- to the plain flatMap along `simultaneous.TableFlat`'s shared map.
--
-- A JOINER'S CUTS BACK ARE ITS DENOTATION'S (`mg-back`, `sw-back`).  A
-- table is its cut program's, so two cuts of the plain joiner agree up
-- to a row once their outers do and every lane the joiner reads there
-- does (`denotation.Laws.Join`, one policy over all four joiners).  The
-- policy carries the switch's negative condition: a lane is read only
-- uncut, and past its cut only the pins of its uncut connects.  So the
-- switch owes what the merge owes, its lanes up to their cuts, and a pin
-- leaf besides; what each owes is the elaborated side, the core agreeing
-- up to a row's image putting the outer and the lanes read in agreement.
module simultaneous.TableJoin where

open import Data.Bool using (T)
open import Data.List using (List)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.Maybe using (just; nothing)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_×_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; skip)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.LaneCorr using (module LaneCorr)
open JoinBd using (outerB; laneB; laneH)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Stable; across-of; steady-of)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.TableEnv using (Ren; got-ok; pin-ok; after-ok; pin-after-ok; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*;
  den; Admits; SameBd; same-bd; RestAt)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_)
open import denotation.EmissionSet using (DenEnv; Den)
import denotation.EmissionSet as ES
open import denotation.Laws.Cut using (capprox)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.TableSwitch using (module Switching)
open import simultaneous.TableExhaust using (module Exhausting)
open import simultaneous.JoinRest using (module JoinRest)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatPair using (module ConcatPair)
open import simultaneous.ConcatRest using (module ConcatRest)
open import simultaneous.JoinGenRest using (module JoinGenRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

module Joiners {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- The cut programs

  ρD : ℕ → DenEnv Γ
  ρD N = den (lw env) N

  sD : ℕ → Den A
  sD N = capprox (3 + N) n s (ρD N)

  fD : ℕ → A → Den B
  fD N a = capprox (3 + N) n (f a) (ρD N)

  ----------------------------------------------------------------------
  -- The joiners

  module Joins {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE: a value's lane subscribed under its row when
    -- fewer than `k` lanes are live there, else queued under the end of
    -- the lane whose end frees its slot.  The queue's state is a run's,
    -- so the lanes are enumerated level by level as the listing
    -- subscribes them; a queued lane's record is had from the lane it
    -- waited on, at its end.
    module ConcatTab (k : ℕ) where
      P′ Q′ : ℕ → _
      P′ = Pd (mergeᶠ (just k))
      Q′ = λ N → listC (3 + N) n (core (mergeᶠ (just k))) (ρ*c N) c₁

      one = ConcatSeat.Seat.one n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      recs = ConcatSeat.Seat.recs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      entriesAt : ∀ N → List (ℕ × Pos × A × List (Pos × Tb.Listed B))
      entriesAt = ConcatSeat.entriesAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* k

      φ′ = ConcatSeat.Seat.CJ.φ′ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      Put′ = ConcatSeat.Seat.CJ.Put′ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      Late′ = ConcatSeat.Seat.CJ.Late′ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      bk′ = ConcatSeat.Seat.CJ.bk′ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      pb-few′ = ConcatSeat.Seat.CJ.pb-few′ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      -- The bounded merge's correspondence and parts, by its seating.
      cc-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₁ (φ′ N) (Put′ N) (Late′ N) (TR (P′ N)) (TR (Q′ N))
      cc-corr = ConcatSeat.Seat.cc-corr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      cc-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
      cc-in-bk = ConcatSeat.Seat.SP.mg-in-bk n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      cc-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₁ ≼ φ′ N k
      cc-after-φ = ConcatSeat.Seat.SP.mg-after-φ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      cc-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (jbd (mergeᶠ (just k)) N) (jbd* (mergeᶠ (just k)) N)
      cc-bcorr = ConcatPair.Pair.cc-bcorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      cc-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd (mergeᶠ (just k))) (jbd* (mergeᶠ (just k)))
      cc-stable = ConcatPair.Pair.cc-stable n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      -- A put skip's image lies over no elaborated boundary.
      cc-put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) y skip → ¬ Late′ N y → Put′ N y l → jbd* (mergeᶠ (just k)) N b g → ¬ φ′ N y ⊑ b
      cc-put-off* = ConcatPair.Pair.cc-put-off* n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

      cc-got : ∀ N → Got (P′ N)
      cc-got N = pd-got (mergeᶠ (just k)) N

      cc-pin-in : ∀ {N l r} → TR (P′ N) l (pin r) → T (inside r l)
      cc-pin-in {N} = pd-pin-in {mergeᶠ (just k)} {N}

      cc-after : ∀ {N k e} → TR (P′ N) k e → p ≼ k
      cc-after {N} = pd-after {mergeᶠ (just k)} {N}

      cc-got* : ∀ N → Got (Q′ N)
      cc-got* N = got-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} (uρ*c N) c₁

      cc-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
      cc-pin-in* {N} = pin-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
      cc-after* {N} = after-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
      cc-pin-after* {N} = pin-after-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-rel : Rel Sp (Pd (mergeᶠ (just k))) Q′ p c₁
      cc-rel = record
        { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = cc-corr ; bk = bk′ ; in-bk = cc-in-bk ; pb-few = pb-few′
        ; func = pd-func {(mergeᶠ (just k))} ; func* = core-func {(mergeᶠ (just k))} ; flat = pd-flat {(mergeᶠ (just k))} ; flat* = core-flat {(mergeᶠ (just k))}
        ; pin-in = cc-pin-in ; pin-in* = cc-pin-in* ; got = cc-got ; got* = cc-got*
        ; after = cc-after ; after* = cc-after* ; after-φ = cc-after-φ ; pin-after* = cc-pin-after*
        ; Bd = jbd (mergeᶠ (just k)) ; Bd* = jbd* (mergeᶠ (just k)) ; bounded = jbounded (mergeᶠ (just k)) ; bounded* = jbounded* (mergeᶠ (just k)) ; bcorr = cc-bcorr ; across = across-of (λ N → cc-bcorr N) cc-stable ; steady = steady-of cc-stable ; skip-off* = cc-put-off* }

      -- THE BOUNDED MERGE'S ORDER FACTS: the generic seated joiner's,
      -- each named in full (a module application here exhausts the heap).
      cc-order : RestAt (maps env) ρ p p* cc-rel
      cc-order = record
        { linked = JoinGenRest.GenRest.Ordered.j-linked n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; cuts = JoinGenRest.GenRest.Ordered.j-cuts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; seen = JoinGenRest.GenRest.Ordered.j-seen n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; bcorr-env = JoinGenRest.GenRest.Ordered.j-bcorr-env n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; apart = JoinGenRest.GenRest.Ordered.j-apart n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; put-apart = JoinGenRest.GenRest.Ordered.j-put-apart n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; twin = JoinGenRest.GenRest.Ordered.j-twin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; put-ahead = JoinGenRest.GenRest.Ordered.j-put-ahead n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; pin-fair = JoinGenRest.GenRest.Ordered.j-pin-fair n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; fair-below = JoinGenRest.GenRest.Ordered.j-fair-below n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; fair-apart = JoinGenRest.GenRest.Ordered.j-fair-apart n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        ; fair-mark = JoinGenRest.GenRest.Ordered.j-fair-mark n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ConcatSeat.Seat.ccSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatSeat.Seat.ccOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatRest.Rest.rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
        }

  -- EACH JOINER'S CORE WITH ITS ORDER FACTS: the three whose lanes run
  -- as the merge's by the joiner's assembly (`JoinRest.RestBy`), each in
  -- its own module; the bounded merge's by its own.
  Joined : FlatOp → (ℕ → Set) → Set₁
  Joined = JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  flat-joined : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) → Joined op Sp
  flat-joined (mergeᶠ nothing)  = MergeTab.merge-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  flat-joined (mergeᶠ (just k)) Os Ls Lc al lk = record { rel = Joins.ConcatTab.cc-rel Os Ls Lc al lk k ; rest = Joins.ConcatTab.cc-order Os Ls Lc al lk k ; bd-same = same-bd }
  flat-joined switchᶠ           = Switching.switch-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  flat-joined exhaustᶠ          = Exhausting.exhaust-joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  flat-core : ∀ op → Core op
  flat-core op Os Ls Lc al lk = JoinRest.Joined.rel (flat-joined op Os Ls Lc al lk)

  flat-order : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → RestAt (maps env) ρ p p* (flat-core op Os Ls Lc al lk)
  flat-order op Os Ls Lc al lk = JoinRest.Joined.rest (flat-joined op Os Ls Lc al lk)

  -- Every joiner's core hangs as its tree does.
  flat-core-pin : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → SameBd (Rel.Bd (flat-core op Os Ls Lc al lk)) (jbd op)
  flat-core-pin op Os Ls Lc al lk = JoinRest.Joined.bd-same (flat-joined op Os Ls Lc al lk)
