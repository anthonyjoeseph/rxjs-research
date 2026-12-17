{-# OPTIONS --guardedness #-}

-- A LANE THROUGH `laneˢ`: a flatMap's lane, related to its elaborated
-- lane at the record's subscriptions, corresponds to the lane `laneˢ`
-- shows there.  Its rows are its record's (`Rel.corr`), read by `laneˢ`'s
-- reader under the reader's subscription and taken by the take; its end
-- at its `laneDone`'s (`simultaneous.LaneEnd`).  Every joiner's lanes
-- are these, so the merge, the switch, the exhaust and the concat each
-- read their lanes' correspondence here.
module simultaneous.LaneCorr where

open import Data.Nat using (ℕ)
open import Data.List.Relation.Unary.All using (All)

open import Tree using (Obs)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (Pos; root; _≟ᵖ_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; Corr)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableEnv using (Ren; Tab; EnvR; Admits; lw; lw*; Out; Fair; maps)
open import denotation.EmissionSet using (pin; _≺_)
open import simultaneous.LaneEndSched using (laneX)
open import Data.Bool using (true)
open import simultaneous.TableFlat using (module Flat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module LaneCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) where
    open Parts Os Ls Lc

    postulate
      lane-corr : ∀ {N} (R : LaneRec N)
                → Corr {B} (LaneRec.st R) (LaneRec.stE R) (lφ R) (lPut R) (Rel.Late (Out.rel (LaneRec.lane R)) N) (TR (LaneRec.tab R))
                       (TR (Tab n (laneˢ (λ k c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k c′)) ρ*c (LaneRec.stE R) N))

      -- A LANE'S PIN BOUNDS WHAT IS FAIR TO THE LANE: a pair cutting the
      -- lane alike, its image before the elaborated pin's connect, lies
      -- before the plain pin's.  `laneˢ`'s share shows the elaborated
      -- lane's row at a put either as its own pin, kept (the lane's
      -- record orders the pins' connects as it orders the puts), or as
      -- the share's burst pin, whose connect is the elaborated lane's
      -- subscription (the pair's own order at the lane's subscription).
      lane-pin-fair : ∀ {N} (R : LaneRec N) {k r l p′ u u*} → TR (LaneRec.tab R) k (pin r) → lPut R k l
                    → TR (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k′ c′)) ρ*c (LaneRec.stE R) N) l (pin p′)
                    → Fair (maps env) ρ N (LaneRec.st R) (laneX (LaneRec.stE R)) true u u* → u* ≺ p′ → u ≺ r
