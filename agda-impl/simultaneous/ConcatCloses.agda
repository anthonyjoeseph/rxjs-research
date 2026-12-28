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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; module Values)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (laneD)
open import simultaneous.Overrun using (Seat)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatOrd using (module ConcatOrd)
open import simultaneous.ConcatSched using (module ConcatSched)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module ConcatCloses {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Closed {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (k : ℕ) where
    open Parts Os Ls (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (module LaneRec)
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk using (oM; oM*; val*; each-func; each-row; mg-val←)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk k using (module CB; module CB*; RCc; cc-rc-sub)
    open ConcatJoin.Join n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk k using (ccSeat; ccJ)
    open ConcatOrd.Ord n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk k using (cc-done-src; cc-done-lane)
    open ConcatSched.Sched n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk k using (cc-sub*-started; cc-rc-sub*)

    private
      nth-val : ∀ {X : Set} {o : EmissionSet X} {i q a} → Values.Nth o i q a → o q (out a)
      nth-val (Values.first r _)    = r
      nth-val (Values.next _ r _ _) = r

    -- A core's subscription, at the image of the value it subscribes.
    seat-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} (xo : oM N q (out a)) → CB*.BN.Sub N i (val* N q) s* a
            → LaneRec.a (RCc N xo) ≡ a × LaneRec.stE (RCc N xo) ≡ s*
                × Seat (mergeᶠ (just k)) (laneD (3 + N) n f (ρ N)) (oM N) q (LaneRec.a (RCc N xo)) (LaneRec.st (RCc N xo))
    seat-of N {q = q} xo sb* =
      let (j , w , sb , eq) = cc-sub*-started N xo sb*
          a≡ = proj₂ (cc-rc-sub N xo sb)
      in a≡ , cc-rc-sub* N xo sb* , (j , subst₂ (λ v c → CB.BN.Sub N j q v c) eq (sym a≡) sb)

    -- Its row's value is that value.
    row-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* q a} → oM* N q* (out a*) → oM N q (out a) → q* ≡ val* N q → a ≡ a*
    row-of N y xo refl = each-func (each-row xo) y

    cc-seats : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* s*} → Seat (mergeᶠ (just k)) (laneD (3 + N) n (λ a → laneˢ (λ k′ c → laneSrc ρι⁴ (f a) k′ c)) (ρ*c N)) (oM* N) q* a* s*
             → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → LaneRec.a (RCc N xo) ≡ a* × LaneRec.stE (RCc N xo) ≡ s*
                 × Seat (mergeᶠ (just k)) (laneD (3 + N) n f (ρ N)) (oM N) q (LaneRec.a (RCc N xo)) (LaneRec.st (RCc N xo))
    cc-seats N {q*} {a*} {s*} (i , sb*) = at (mg-val← N row)
      where
        row : oM* N q* (out a*)
        row = nth-val (proj₁ sb*)

        at : (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q)
           → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → LaneRec.a (RCc N xo) ≡ a* × LaneRec.stE (RCc N xo) ≡ s*
               × Seat (mergeᶠ (just k)) (laneD (3 + N) n f (ρ N)) (oM N) q (LaneRec.a (RCc N xo)) (LaneRec.st (RCc N xo))
        at (q , a , xo , e) = let (ea , es , st) = seat-of N xo (subst₂ (λ z b → CB*.BN.Sub N i z s* b) e (sym (row-of N row xo e)) sb*)
                              in q , a , xo , trans ea (row-of N row xo e) , es , st

    closes : JoinGenJoin.Closing.Closes n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk ccSeat ccJ
    closes = record { done-src = cc-done-src ; done-lane = cc-done-lane ; seats = cc-seats }
