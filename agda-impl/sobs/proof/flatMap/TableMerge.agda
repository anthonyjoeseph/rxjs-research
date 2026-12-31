{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN MERGE (`merge-joined`): every value's lane subscribed under
-- its row, every lane row shown; `sobs.proof.flatMap.TableJoin` hangs its core
-- by it.  A joiner at the plain seating (`JoinPlain`), owing nothing a
-- lane's cut would: every lane runs and none is cut.
module sobs.proof.flatMap.TableMerge where

open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (no)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Aligned; Admits)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.TableEnv using (EnvR; maps; lw; lw*)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeSeats using (module MergeSeats)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.JoinMerge using (module JoinMerge)
open import sobs.proof.flatMap.JoinSettle using (module JoinSettle)
open import sobs.proof.flatMap.JoinGenJoin using (module JoinGenJoin)
open import sobs.proof.flatMap.JoinPlain using (module JoinPlain)

module MergeTab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
      open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (mergeJ)
      open MergeSeats.PartsOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (done-src)

      mergeH : JoinMerge.Base.Hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeJ
      mergeH = record
        { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
        ; off*-up = λ N ()
        ; cut→ = λ N _ _ _ _ _ () ; cut← = λ N _ _ _ _ _ ()
        ; done-src = λ N {c} → done-src N {c}
        ; done-lane = λ N {q} {a} {c} → MergeSeats.PartsOrd.done-lane n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk N {q} {a} {c} }

      -- Every lane runs and none is cut.
      owes : JoinSettle.Plain.Owes n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeJ
      owes = record
        { runs-agree* = λ _ _ _ → (λ _ → tt) , (λ _ → tt)
        ; cuts-agree* = λ _ _ → (λ c → c) , (λ c → c)
        ; cuts-agree = λ _ _ c → c
        ; off? = λ _ _ _ → no (λ ())
        ; kept-pull = λ { _ _ _ _ _ _ _ () _ _ } }

      -- Over abstract hangs: the concrete ones exhaust the heap.
      merge-by = λ (H : JoinMerge.Base.Hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeJ) → JoinPlain.PlainBy.joined n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeJ H
        (JoinSettle.Plain.On.Settle.settles n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeJ H owes (λ _ _ _ _ _ _ ()))

  merge-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinGenJoin.Joined n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* (mergeᶠ nothing) Os
  merge-joined Os Ls Lc al lk = Over.merge-by Os Ls Lc al lk (Over.mergeH Os Ls Lc al lk)
