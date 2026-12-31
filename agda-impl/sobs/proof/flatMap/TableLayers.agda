{-# OPTIONS --safe --guardedness #-}

-- WHAT THE FLATMAP'S OUTER LAYERS CARRY OUT, through the share's body and
-- the share: the lanes' flatMap's record, sealed, with its order facts.
module sobs.proof.flatMap.TableLayers where

open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.RelRecord using (Rel)
open import library.Horizon using (Tag)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Aligned; Admits; DenOf; dbd)
open import library.TableFair using (EnvCut; LinkedOn; linked-on; BdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import sobs.proof.common.TableEnv using (Heard; RestAt; Out; EnvR; maps; lw; lw*)
open import library.HorizonTree using (bd)

open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.TableJoin using (module Joiners)
open import sobs.proof.flatMap.SrcSeen using (SrcSeen)

-- A tree's hangs under a scope whose environment is a `DenOf`.  A table
-- states its hangs through this, so the environment is a variable
-- substituted at a use: spelled, `dbd` of a definition is η-expanded, and
-- two hangs that differ only so are compared by unfolding the whole tree.
tbd : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) → ℕ → Pos → Tag → Set
tbd n o {ρ} uρ D q = bd n o ρ uρ (dbd D) q

module Layers {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*
  open Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (flat-core; flat-order; flat-src; flat-core-hears)

  -- THE LANES' FLATMAP'S RECORD, sealed: the layers read it through its
  -- facts alone, so no conversion ever unfolds the joiners' bodies.
  opaque
    core-rel : ∀ op → Core op
    core-rel = flat-core

  -- THE LANES' FLATMAP'S ORDER FACTS, anchored at the flatMap's
  -- subscription.
  opaque
    unfolding core-rel

    core-order : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → RestAt (maps env) ρ p p* (core-rel op Os Ls Lc al lk)
    core-order op = flat-order op

    core-src : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             → SrcSeen (maps env) ρ p* (core-rel op Os Ls Lc al lk) (Out.rel Os)
    core-src op = flat-src op

    core-hears : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) {N m}
               → Rel.Hd (core-rel op Os Ls Lc al lk) N m → Heard ρι ρ* N m
    core-hears op = flat-core-hears op

    core-rel-≡ : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → core-rel op Os Ls Lc al lk ≡ flat-core op Os Ls Lc al lk
    core-rel-≡ op Os Ls Lc al lk = refl
