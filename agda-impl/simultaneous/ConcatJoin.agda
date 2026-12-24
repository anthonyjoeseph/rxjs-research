{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE AS A JOINER (`MergeCorr.Joiners.Seated.Joiner`):
-- its seating's elaborated half (`ccSeat`), and what runs, ends and is
-- handed on (`ccJ`).
module simultaneous.ConcatJoin where

import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_; Dec)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; Ended)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.HorizonJoin using (module JoinS)
open import simultaneous.CutParts using (cc-tr→; cc-tr←; module JoinCong)
open import simultaneous.ListTR using (ent)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeCorr using (module MergeCorr)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatSched using (module ConcatSched)
open import simultaneous.BoundedDone using (bounded-done?)

module ConcatJoin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Join {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
    open ConcatSched.Sched n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (cc-lane-at*; cc-lane-of*; cc-hand→*; cc-hand*←; cc-put-unhanded; cc-runs→; cc-runs←)

    -- THE BOUNDED MERGE'S SEATING.
    ccSeat : Seating
    Seating.plain ccSeat = ccPlain
    Seating.RT* ccSeat = RTc*
    Seating.Lane* ccSeat = LaneC*
    Seating.Hand* ccSeat = λ N → CB*.BN.Queued N
    Seating.rt*-tab ccSeat = λ N xo y → proj₂ y
    Seating.rt*-of ccSeat = λ N xo y y′ → proj₁ y , y′
    Seating.rt-of* ccSeat = λ N xo y y₀ → proj₁ y , y₀
    Seating.lane-at* ccSeat = λ N xo y → cc-lane-at* N xo (proj₁ y) (proj₂ y)
    Seating.lane-of* ccSeat = cc-lane-of*
    Seating.hand→* ccSeat = λ N xo y h → cc-hand→* N xo (proj₁ y) (proj₂ y) h
    Seating.hand*← ccSeat = λ N xo y h → cc-hand*← N xo (proj₁ y) (proj₂ y) h
    Seating.put-unhanded ccSeat = λ N xo y y* pu → cc-put-unhanded N xo (proj₁ y) (proj₂ y) (proj₂ y*) pu

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S JOINER: a value with an index runs, none is
    -- cut off, a queued lane hands its place on; its rows its listing's,
    -- each lane's read as is.
    module Cv (N : ℕ) = JoinCong {L = CB.BN.Lane N} {L′ = LaneC N} {o = oM N} {o′ = oM N} {Over = Ended (oM N)} {Over′ = Ended (oM N)}
      (λ _ _ → ⊥) (CB.BN.Indexed N) (CB.BN.Indexed N) (λ _ _ → ⊥) (CB.BN.Queued N)
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent (3 + N) n (f a) (uρ N) s′ ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    module Cv* (N : ℕ) = JoinCong {L = CB*.BN.Lane N} {L′ = LaneC* N} {o = oM* N} {o′ = oM* N} {Over = Ended (oM* N)} {Over′ = Ended (oM* N)}
      (λ _ _ → ⊥) (CB*.BN.Indexed N) (CB*.BN.Indexed N) (λ _ _ → ⊥) (CB*.BN.Queued N)
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (uρ*c N) s′ ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    -- Its end decided, plain and elaborated.
    cc-done? : ∀ N c → Dec (JoinS.J.Done oM LaneC (λ N → CB.BN.Indexed N) (λ _ _ _ → ⊥) (λ N → CB.BN.Queued N) N c)
    cc-done? N c = bounded-done? (3 + N) n k f s (uρ N) p o-func c

    cc-done*? : ∀ N c → Dec (JoinS.J.Done oM* LaneC* (λ N → CB*.BN.Indexed N) (λ _ _ _ → ⊥) (λ N → CB*.BN.Queued N) N c)
    cc-done*? N c = bounded-done? (3 + N) n k (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c N} (uρ*c N) c₁ each-func c

    -- The lane a queued one waited on ran.
    cc-seat-runs : ∀ N {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → CB.BN.Indexed N q
                 → RTc N xo′ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo)) → CB.BN.Indexed N q′
    cc-seat-runs N xo xo′ _ ((i , _ , (nth , _) , _) , _) _ = i , _ , nth

    ccJ : Seated.Joiner ccSeat
    ccJ = record
      { op = mergeᶠ (just k) ; Runs = λ N → CB.BN.Indexed N ; Off = λ _ _ _ → ⊥ ; Runs* = λ N → CB*.BN.Indexed N ; Off* = λ _ _ _ → ⊥
      ; tr→ = λ {N} x → Cv.to N (cc-tr→ n f s uρ p {N} k x)
      ; tr← = λ {N} j → cc-tr← n f s uρ p {N} k (Cv.from N j)
      ; tr*→ = λ {N} y → Cv*.to N (cc-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} k y)
      ; tr*← = λ {N} j → cc-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} k (Cv*.from N j)
      ; done? = cc-done? ; done*? = cc-done*?
      ; runs→ = cc-runs→ ; runs← = cc-runs←
      ; off-up = λ { _ () } ; left-on = λ _ _ _ _ _ → inj₁ (λ ())
      ; left-on* = λ _ _ _ _ _ → inj₁ (λ ()) ; left-pin* = λ { _ _ _ _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ _ _ () }
      ; seat-runs = λ N xo xo′ r y h → cc-seat-runs N xo xo′ r y h , (λ ())
      ; lead-on = λ _ _ _ _ _ _ _ _ _ _ → inj₁ (λ ()) }
