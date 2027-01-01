{-# OPTIONS --safe --guardedness #-}

-- AN OUTER BOUNDARY AGAINST A LANE'S ROWS.  A value's lane subscribes
-- under the value's row, so the boundary, seen as a creator, is fair to
-- the lane wherever it lies (`bd-lane`); and nothing the lane reaches is
-- a mark of the boundary's (`mark-out`).
module sobs.proof.flatMap.LaneOver where

open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc⁺)
import quickcheck.Tabled as Tb
open import library.Horizon using (Tag)
open import library.HorizonConn using (Mark)
open import library.HorizonTree using (bd)
open import library.Listing using (UncutEnv)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableDen using (Admits; Aligned; dbd)
open import library.HotWorld using (World)
open import sobs.proof.common.TableEnv using (EnvR; Out; lw; lw*; maps)
open import library.TableFair using (BdFair; Fair; LinkedOn)
open import library.TablePos using (asRoot)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.RowOut using (row-out)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeHeld using (module MergeHeld)
open import sobs.proof.flatMap.MergeSeats using (module MergeSeats)
open import sobs.proof.flatMap.TableFlat using (module Flat)

module LaneOver {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; LM; RC; RL; rc-ok; mergeSeat; module LaneRec; st*; val*; st*-val)
    open MergeSeats.MergeSeat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (LFair; LS; lx-eq)
    private module RO = Rel (Out.rel Os)

    -- A value's elaborated lane subscribes under its elaborated value.
    lane-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
    lane-val N xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* N xo))

    val*-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → val* N q ⊑ st* N q
    val*-⊑-lane N {q} xo = subst (val* N q ⊑_) (sym (lane-val N xo)) (⊑-snoc⁺ (val* N q))

    -- THE SOURCE'S BOUNDARY'S PAIR, as the source's record has it.
    OBd : ℕ → Pos → Pos → Set₁
    OBd N = BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N)

    BdO : ℕ → Pos → Tag → Set
    BdO N = bd n s ρ uρ (dbd (lw env)) p N

    -- Fair to a value's lane, over the value's row or not.
    bd-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} → OBd N z z* → oM N q (out a) → LFair N q asRoot z z*
    bd-lane N {z} {z*} {q} bf xo =
      subst (λ w → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) w asRoot z z*) (lx-eq N xo)
        (BdFair.below bf (_ , xo , tt , nl-ev (RO.corr N) xo (λ ())) (ix 1) [] (sub c₁) LS)

    -- NO MARK OF THE SOURCE'S LIES IN A LANE'S WORLD.
    mark-out : ∀ {N z q a} → Mark (BdO N) z → oM N q (out a) → ¬ World ρ N (q ⊕ [ ix 1 ]) z
    mark-out {N} mk xo = row-out n s uρ (lw env) ad {N} mk xo
