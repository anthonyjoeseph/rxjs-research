{-# OPTIONS --safe --guardedness #-}

-- THE CLOSER'S LAYER: the combined run's order facts read against the
-- closer's elaborated table, and its boundaries' pairs as the share needs
-- them, ordering the source's pins too (`carried`).
module simultaneous.CloseRest where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import simultaneous.SObs using (lone; module Elaborate)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (module SubX)
open import simultaneous.TablePos using (Ren; Alike; alike; cut; cut-put)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.CombRest using (Layer; module CombRest)
open import simultaneous.SrcSeen using (Carried; fewer)
open import simultaneous.ShareHangs using (module ShareHangs)
open import simultaneous.TableClose using (module Closer)
open import simultaneous.ShareRows using (module ShareRows)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module CloseRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd; Src; Lanes; LanesCoh; inner; body; ρ*c; ρ*h; c₂; c₃)
  open Closer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CloseTab)

  ----------------------------------------------------------------------
  -- THE CLOSER keeps the combined run's map, puts and late rows; only its
  -- elaborated table differs, the run's rows and hangs where they were.
  module Of {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CZ = CloseTab op Os Ls Lc al lk
    R = CZ.R
    Rs = Layer.rest (CombRest.Of.layer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk)
    R′ = CZ.rel′
    open ShareHangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (close-keeps; close-only)

    -- A put landing on a row of the closer's body lands on the combined
    -- run's row there, alike.
    cz-row← : ∀ N {k l e′} → Rel.Put R N k l → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′ → TR (listC (3 + N) n (inner op) (ρ*c N) c₂) l e′
    cz-row← N (_ , _ , refl , _ , y) z = ShareRows.cz-row n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op y z

    -- The combined run's pairs cut alike, its elaborated hangs the
    -- closer's (`ShareHangs`).
    carried : ∀ N ⦃ _ : OkAt Sp N ⦄ → Carried (maps env) ρ p p* R′ (Out.rel Os) N
    carried N = SubX.restrict (λ r → r) (λ x → x) (λ b → b) (λ b → b) close-keeps close-only (CombRest.Of.bcorrX n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk N)

    close-order : RestAt (maps env) ρ p p* R′
    close-order = record
      { linked = RestAt.linked Rs
      ; cuts = RestAt.cuts Rs
      ; seen = λ N ⦃ ok ⦄ al′ ct qp → let A = RestAt.seen Rs N ⦃ ok ⦄ al′ ct qp in
          alike (Alike.cut A) (λ x (pu , e′ , y) → Alike.cut-put A x (pu , e′ , cz-row← N pu y)) (λ {k} {e} {v} {ys} → Alike.lane A {k} {e} {v} {ys})
      ; bcorr-env = λ N ⦃ ok ⦄ → fewer (carried N ⦃ ok ⦄)
      ; apart = RestAt.apart Rs
      ; put-apart = RestAt.put-apart Rs
      ; put-past = λ N ⦃ ok ⦄ x sh nl x′ (pu , e′ , y) lt → RestAt.put-past Rs N ⦃ ok ⦄ x sh nl x′ (pu , e′ , cz-row← N pu y) lt
      ; twin = RestAt.twin Rs
      ; put-ahead = RestAt.put-ahead Rs
      ; put-twin = RestAt.put-twin Rs
      ; put-to = RestAt.put-to Rs
      ; put-from = RestAt.put-from Rs
      ; pin-fair = λ N ⦃ ok ⦄ F x pu y lt → RestAt.pin-fair Rs N ⦃ ok ⦄ F x pu (cz-row← N pu y) lt
      ; fair-below = RestAt.fair-below Rs
      ; fair-apart = RestAt.fair-apart Rs
      ; pin-own = λ N ⦃ ok ⦄ xy un nl x pu y lt → RestAt.pin-own Rs N ⦃ ok ⦄ xy un nl x pu (cz-row← N pu y) lt
      ; own-seat = RestAt.own-seat Rs
      ; put-roots = RestAt.put-roots Rs }

    layer : Layer (maps env) ρ Sp (Pd op) (λ N → listC (3 + N) n (body op) (ρ*h N) c₃) CZ.cb-bd CZ.cz-bd* p p* c₃
    layer = record { rel = R′ ; rest = close-order }
