{-# OPTIONS --safe --guardedness #-}

-- WHAT THE FLATMAP'S OUTER LAYERS CARRY OUT: the lanes' flatMap's record
-- (through the combined scan, the closer and the share) to the flatMap's
-- elaboration: that record sealed, the closer as listed, and the
-- flatMap's parts, its source's and lanes' records.
module simultaneous.TableLayers where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Sum using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TablePos using (Ren; wk; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; aligned-r*; Admits)
open import simultaneous.TableFair using (LinkedOn; linked-on)
open import simultaneous.TableEnv using (Heard; RestAt; Out; EnvR; maps; lw; lw*; env-wk; Full)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TableJoin using (module Joiners)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.Budget using (Run; Tab)

module Layers {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*
  open Joiners n f s ρ ρι ρ* env p p* ad ad* using (flat-core; flat-order; flat-src; flat-core-hears)

  -- THE LANES' FLATMAP'S RECORD, sealed: the layers read it through its
  -- facts alone, so no conversion ever unfolds the joiners' bodies.
  opaque
    core-rel : ∀ op → Core op
    core-rel = flat-core

  -- THE LANES' FLATMAP'S ORDER FACTS, anchored at the flatMap's
  -- subscription.
  opaque
    unfolding core-rel

    core-order : ∀ op (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) → RestAt (maps env) ρ p p* (core-rel op Os Ls al lk)
    core-order op = flat-order op

    core-src : ∀ op (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
             → SrcSeen (maps env) ρ p* (core-rel op Os Ls al lk) (Out.rel Os)
    core-src op = flat-src op

    core-hears : ∀ op (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) {m}
               → Rel.Hd (core-rel op Os Ls al lk) m → Heard ρι ρ* m
    core-hears op = flat-core-hears op

  -- The closer, listed: the combined run reads it as its hot.
  opaque
    unfolding cl-tab
    cl-σ : cl-tab ≡ proper (Tab n (closer {B = B}) ρ*h (c₃ ⊕ [ ix 1 ]))
    cl-σ = refl

-- THE FLATMAP'S PARTS: its source's record, under the trigger's hot, and
-- each lane's, under the hots the lane's elaboration subscribes.
module FlatRel {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s) (Ff : ∀ a → Full n (f a))
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
  module F = Flat n f s ρ ρι ρ* env p p* ad ad*
  module G = Layers n f s ρ ρι ρ* env p p* ad ad*

  path : List Label
  path = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  Os : F.Src
  Os = Fs ρ (wk ρι) F.ρ*s (env-wk env F.ttD) p F.sp* ad F.adS
         (aligned-r* {Ψ = maps env} {ρ = ρ} al path) (linked-on {Ψ = maps env} {y = p} {y* = p*} [] path lk)

  Ls : F.Lanes
  Ls a t₁ t₂ t₃ t₄ h₄ h₃ h₂ h₁ = Ff a ρ F.ρι⁴ (t₁ ∷ t₂ ∷ t₃ ∷ t₄ ∷ ρ*) (env-wk (env-wk (env-wk (env-wk env h₄) h₃) h₂) h₁)

  -- The lanes' flatMap's record.
  Rc : Rel (F.Pd op) (Tab n (F.core op) F.ρ*c F.c₁) (Run n (flatMap op f s) ρ p) (Run n (F.core op) F.ρ*c F.c₁) p F.c₁
  Rc = G.core-rel op Os Ls al lk
