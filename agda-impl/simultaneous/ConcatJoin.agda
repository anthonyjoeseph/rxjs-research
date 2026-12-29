{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE AS A JOINER (`MergeCorr.Joiners.Seated.Joiner`):
-- its seating's elaborated half (`ccSeat`), and what runs, ends and is
-- handed on (`ccJ`).
module simultaneous.ConcatJoin where

import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Empty using (⊥)
open import Relation.Nullary using (Dec)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; Ended)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.JoinLanes using (module JoinS)
open import simultaneous.CutParts using (cc-tr→; cc-tr←; module JoinCong)
open import simultaneous.ListTR using (ent)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeCorr using (module MergeCorr)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatSched using (module ConcatSched)
open import simultaneous.BoundedDone using (bounded-done?)
open import simultaneous.Budget using (defers; leaves)

module ConcatJoin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad*

  module Join (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
    open ConcatSched.Sched n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
      using (cc-lane-at*; cc-lane-of*; cc-hand→*; cc-hand*←; cc-put-unhanded; cc-runs→; cc-runs←)

    -- THE BOUNDED MERGE'S SEATING.
    ccSeat : Seating
    Seating.plain ccSeat = ccPlain
    Seating.RT* ccSeat = RTc*
    Seating.Lane* ccSeat = LaneC*
    Seating.Hand* ccSeat = CB*.BN.Queued
    Seating.rt*-tab ccSeat = λ xo y → proj₂ y
    Seating.rt*-of ccSeat = λ xo y y′ → proj₁ y , y′
    Seating.rt-of* ccSeat = λ xo y y₀ → proj₁ y , y₀
    Seating.lane-at* ccSeat = λ xo y → cc-lane-at* xo (proj₁ y) (proj₂ y)
    Seating.lane-of* ccSeat = cc-lane-of*
    Seating.hand→* ccSeat = λ xo y h → cc-hand→* xo (proj₁ y) (proj₂ y) h
    Seating.hand*← ccSeat = λ xo y h → cc-hand*← xo (proj₁ y) (proj₂ y) h
    Seating.put-unhanded ccSeat = λ xo y y* pu → cc-put-unhanded xo (proj₁ y) (proj₂ y) (proj₂ y*) pu

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S JOINER: a value with an index runs, none is
    -- cut off, a queued lane hands its place on; its rows its listing's,
    -- each lane's read as is.
    module Cv = JoinCong {L = CB.BN.Lane} {L′ = LaneC} {o = oM} {o′ = oM} {Over = Ended oM} {Over′ = Ended oM}
      (λ _ _ → ⊥) CB.BN.Indexed CB.BN.Indexed (λ _ _ → ⊥) CB.BN.Queued
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    module Cv* = JoinCong {L = CB*.BN.Lane} {L′ = LaneC*} {o = oM*} {o′ = oM*} {Over = Ended oM*} {Over′ = Ended oM*}
      (λ _ _ → ⊥) CB*.BN.Indexed CB*.BN.Indexed (λ _ _ → ⊥) CB*.BN.Queued
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    -- Its end decided, plain and elaborated.
    cc-done? : ∀ c → Dec (JoinS.J.Done oM LaneC CB.BN.Indexed (λ _ _ → ⊥) CB.BN.Queued c)
    cc-done? c = bounded-done? (3 + leaves n) (defers n) k f s {ρ} p o-func c

    cc-done*? : ∀ c → Dec (JoinS.J.Done oM* LaneC* CB*.BN.Indexed (λ _ _ → ⊥) CB*.BN.Queued c)
    cc-done*? c = bounded-done? (3 + leaves n) (defers n) k (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ each-func c

    -- The lane a queued one waited on ran.
    cc-seat-runs : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → CB.BN.Indexed q
                 → RTc xo′ (LaneRec.seat (RCc xo)) end → CB.BN.Queued (LaneRec.seat (RCc xo)) → CB.BN.Indexed q′
    cc-seat-runs xo xo′ _ ((i , _ , (nth , _) , _) , _) _ = i , _ , nth

    ccJ : Seated.Joiner ccSeat
    ccJ = record
      { op = mergeᶠ (just k) ; Runs = CB.BN.Indexed ; Off = λ _ _ → ⊥ ; Runs* = CB*.BN.Indexed ; Off* = λ _ _ → ⊥
      ; tr→ = λ x → Cv.to (cc-tr→ n f s {ρ} p k x)
      ; tr← = λ j → cc-tr← n f s {ρ} p k (Cv.from j)
      ; tr*→ = λ y → Cv*.to (cc-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ k y)
      ; tr*← = λ j → cc-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ k (Cv*.from j)
      ; done? = cc-done? ; done*? = cc-done*?
      ; runs→ = cc-runs→ ; runs← = cc-runs←
      ; off-up = λ { () } ; left-on = λ _ _ _ _ → inj₁ (λ ())
      ; left-on* = λ _ _ _ _ → inj₁ (λ ()) ; left-pin* = λ { _ _ _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ _ () }
      ; seat-runs = λ xo xo′ r y h → cc-seat-runs xo xo′ r y h , (λ ())
      ; lead-on = λ _ _ _ _ _ _ _ _ _ → inj₁ (λ ()) }
