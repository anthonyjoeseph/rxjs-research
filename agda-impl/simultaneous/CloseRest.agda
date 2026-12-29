{-# OPTIONS --safe --guardedness #-}

-- THE CLOSER'S LAYER: the combined run's order facts read against the
-- closer's elaborated table.
module simultaneous.CloseRest where

open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Alike; alike; cut; cut-put)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.CombRest using (Layer; module CombRest)
open import simultaneous.TableClose using (module Closer)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.Budget using (Run; Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module CloseRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* using (Pd; Src; Lanes; inner; body; ρ*c; ρ*h; c₂; c₃)
  open Closer n f s ρ ρι ρ* env p p* ad ad* using (module CloseTab)

  ----------------------------------------------------------------------
  -- THE CLOSER keeps the combined run's map, puts and late rows; only its
  -- elaborated table differs, the run's rows where they were.
  module Of (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    module CZ = CloseTab op Os Ls al lk
    R = CZ.R
    Rs = Layer.rest (CombRest.Of.layer n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk)
    R′ = CZ.rel′

    -- A put landing on a row of the closer's body lands on the combined
    -- run's row there, alike.
    cz-row← : ∀ {k l e′} → Rel.Put R k l → TR (Tab n (body op) ρ*h c₃) l e′ → TR (Tab n (inner op) ρ*c c₂) l e′
    cz-row← (_ , _ , refl , _ , y) z = ShareRows.cz-row n f s ρ ρι ρ* env p p* ad ad* op y z

    close-order : RestAt (maps env) ρ p p* R′
    close-order = record
      { linked = RestAt.linked Rs
      ; cuts = RestAt.cuts Rs
      ; seen = λ al′ ct qp → let A = RestAt.seen Rs al′ ct qp in
          alike (Alike.cut A) (λ x (pu , e′ , y) → Alike.cut-put A x (pu , e′ , cz-row← pu y)) (λ {k} {e} {v} {ys} → Alike.lane A {k} {e} {v} {ys})
      ; apart = RestAt.apart Rs
      ; put-apart = RestAt.put-apart Rs
      ; put-past = λ x sh nl x′ (pu , e′ , y) lt → RestAt.put-past Rs x sh nl x′ (pu , e′ , cz-row← pu y) lt
      ; twin = RestAt.twin Rs
      ; put-ahead = RestAt.put-ahead Rs
      ; put-twin = RestAt.put-twin Rs
      ; pin-fair = λ F x pu y lt → RestAt.pin-fair Rs F x pu (cz-row← pu y) lt
      ; fair-below = RestAt.fair-below Rs
      ; fair-apart = RestAt.fair-apart Rs
      ; pin-own = λ xy un nl x pu y lt → RestAt.pin-own Rs xy un nl x pu (cz-row← pu y) lt
      ; own-seat = RestAt.own-seat Rs
      ; put-roots = RestAt.put-roots Rs }

    layer : Layer (maps env) ρ (Pd op) (Tab n (body op) ρ*h c₃) (Run n (flatMap op f s) ρ p) (Run n (body op) ρ*h c₃) p p* c₃
    layer = record { rel = R′ ; rest = close-order }
