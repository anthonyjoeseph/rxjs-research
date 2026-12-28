{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN MERGE (`merge-joined`): every value's lane subscribed under
-- its row, every lane row shown.  A joiner at the plain seating (`JoinPlain`), every
-- lane runs and none is cut off.
module simultaneous.TableMerge where

open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (no)

open import Relation.Binary.PropositionalEquality using (refl)
open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinMerge using (module JoinMerge)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.JoinPlain using (module JoinPlain)

module MergeTab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
      open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk using (mergeJ)
      open MergeSeats.PartsOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk using (done-src)

      -- Every value's lane is seated, and none cut off.
      mergeCl : JoinGenJoin.Closing.Closes n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk) mergeJ
      mergeCl = record
        { done-src = λ N {c} → done-src N {c}
        ; done-lane = λ N {q} {a} {c} → MergeSeats.PartsOrd.done-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk N {q} {a} {c}
        ; seats = λ { N (xo* , refl) → let (q , a , xo , ea , es , eq) = JoinMerge.Base.plain-seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk mergeJ N xo* in q , a , xo , ea , es , (xo , refl) } }

      -- Over an abstract record: the concrete one exhausts the heap.
      merge-by = λ (Cl : JoinGenJoin.Closing.Closes n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk) mergeJ) → JoinPlain.PlainBy.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls al lk mergeJ Cl

  merge-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinGenJoin.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* (mergeᶠ nothing) Os
  merge-joined Os Ls al lk = Over.merge-by Os Ls al lk (Over.mergeCl Os Ls al lk)
