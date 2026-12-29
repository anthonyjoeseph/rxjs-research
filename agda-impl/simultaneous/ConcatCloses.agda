{-# OPTIONS --safe --guardedness #-}

-- HOW THE BOUNDED MERGE CLOSES (`closes`, for `JoinGenJoin`): its ends
-- are done where their images are (`ConcatOrd`), and where the core's
-- queue subscribes a lane, the flatMap's subscribes the same value's, the
-- core's at its record's elaborated subscription (`ConcatSched`).
module simultaneous.ConcatCloses where

open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst₂)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; module Values)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.ListTR using (laneD)
open import simultaneous.Overrun using (Seat)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatOrd using (module ConcatOrd)
open import simultaneous.ConcatSched using (module ConcatSched)
open import simultaneous.Budget using (defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module ConcatCloses {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module Closed (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                (k : ℕ) where
    open Parts Os Ls using (module LaneRec)
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk using (oM; oM*; val*; each-func; each-row; mg-val←)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (module CB; module CB*; RCc; cc-rc-sub)
    open ConcatJoin.Join n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (ccSeat; ccJ)
    open ConcatOrd.Ord n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (cc-done-src; cc-done-lane)
    open ConcatSched.Sched n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (cc-sub*-started; cc-rc-sub*)

    private
      nth-val : ∀ {X : Set} {o : EmissionSet X} {i q a} → Values.Nth o i q a → o q (out a)
      nth-val (Values.first r _)    = r
      nth-val (Values.next _ r _ _) = r

    -- A core's subscription, at the image of the value it subscribes.
    seat-of : ∀ {i q a s*} (xo : oM q (out a)) → CB*.BN.Sub i (val* q) s* a
            → LaneRec.a (RCc xo) ≡ a × LaneRec.stE (RCc xo) ≡ s*
                × Seat (mergeᶠ (just k)) (laneD (3 + leaves n) (defers n) f ρ) oM q (LaneRec.a (RCc xo)) (LaneRec.st (RCc xo))
    seat-of {q = q} xo sb* =
      let (j , w , sb , eq) = cc-sub*-started xo sb*
          a≡ = proj₂ (cc-rc-sub xo sb)
      in a≡ , cc-rc-sub* xo sb* , (j , subst₂ (λ v c → CB.BN.Sub j q v c) eq (sym a≡) sb)

    -- Its row's value is that value.
    row-of : ∀ {q* a* q a} → oM* q* (out a*) → oM q (out a) → q* ≡ val* q → a ≡ a*
    row-of y xo refl = each-func (each-row xo) y

    cc-seats : ∀ {q* a* s*} → Seat (mergeᶠ (just k)) (laneD (3 + leaves n) (defers n) (λ a → laneˢ (λ k′ c → laneSrc ρι⁴ (f a) k′ c)) ρ*c) oM* q* a* s*
             → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → LaneRec.a (RCc xo) ≡ a* × LaneRec.stE (RCc xo) ≡ s*
                 × Seat (mergeᶠ (just k)) (laneD (3 + leaves n) (defers n) f ρ) oM q (LaneRec.a (RCc xo)) (LaneRec.st (RCc xo))
    cc-seats {q*} {a*} {s*} (i , sb*) = at (mg-val← row)
      where
        row : oM* q* (out a*)
        row = nth-val (proj₁ sb*)

        at : (Σ Pos λ q → Σ A λ a → oM q (out a) × q* ≡ val* q)
           → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → LaneRec.a (RCc xo) ≡ a* × LaneRec.stE (RCc xo) ≡ s*
               × Seat (mergeᶠ (just k)) (laneD (3 + leaves n) (defers n) f ρ) oM q (LaneRec.a (RCc xo)) (LaneRec.st (RCc xo))
        at (q , a , xo , e) = let (ea , es , st) = seat-of xo (subst₂ (λ z b → CB*.BN.Sub i z s* b) e (sym (row-of row xo e)) sb*)
                              in q , a , xo , trans ea (row-of row xo e) , es , st

    closes : JoinGenJoin.Closing.Closes n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat ccJ
    closes = record { done-src = cc-done-src ; done-lane = cc-done-lane ; seats = cc-seats }
