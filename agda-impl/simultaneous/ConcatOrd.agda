{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE'S SEAT ORDER (`ccOrd`), read down its lanes' chains
-- (`ConcatChain`).
module simultaneous.ConcatOrd where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Function using (_⇔_)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (_≺_; out; end)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatChain using (module ConcatChain)
open import simultaneous.SeatChain using (module SeatChain)

module ConcatOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Ord {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; LaneRec; lφ; srcφ)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (RCc; RTc)
    open ConcatJoin.Join n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (ccSeat; ccJ)
    open ConcatChain.Chains n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (cc-chain; cc-hand-one)
    open MergeCorr.Joiners.Seated n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat using (RS)
    module CJ = MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    open CJ using (module MJ; module MJ*)

    ccOrd : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    ccOrd = SeatChain.Ord.ord n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
              cc-chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    ----------------------------------------------------------------------
    -- ITS END, decided as its image's.
    postulate
      cc-done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
      cc-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RTc N xo c end → RS N xo ≺ c
                   → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RCc N xo) c)
