{-# OPTIONS --safe --guardedness #-}

-- RESEARCH SCRATCH (question 4): `Rel` INDEXED BY THE PROGRAM (`Core`).
-- Not wired to Main.
--
-- `simultaneous.TableCorr.Rel` is stated over any two tables, so each
-- former's builder restates what is true of every program's table.
-- `Core` is stated at a program's two tables and holds only what
-- relates them; `full` rebuilds the whole `Rel` from it, so a builder
-- can make a `Core` while every reader still takes a `Rel`.
--
-- The boundaries are the program's own (`bdP`, `bd`), which is what
-- `simultaneous.TableEnv.Out` asks of a `Rel` beside it (`bd-pin`,
-- `bd-pin*`): those two fields go as well.
module scratch.RelCore where

open import Data.Bool using (true; false)
open import Data.List.Relation.Unary.All using (All)
open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≼_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Across; Steady; keys; in-keys)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.TablePos using (Ren; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok)
open import simultaneous.TableDen using (Admits; DenOf; dbd; tab-func; tab-flat)
open import simultaneous.TreeBounded using (tree-bounded)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab)

module _ {Γ Δ A} (Sp : ℕ → Set) (n : ℕ) (o : Obs Timeline Γ A)
         (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (ρι : Ren Γ Δ)
         (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
         (D : DenOf ρ) (D* : DenOf ρ*) (p p* : Pos) where

  private
    P   = λ N → TR (Tab n o ρ p N)
    Q   = λ N → TR (Tab* n ρι o ρ* p* N)
    Bd  = bdP n o ρ uρ (dbd D) p
    Bd* = bd n (elab ρι o) ρ* uρ* (dbd D*) p*

  -- What relates a program's cuts to its elaboration's.
  record Core : Set₁ where
    field
      φ       : ℕ → Pos → Pos
      Put     : ℕ → Pos → Pos → Set
      Late    : ℕ → Pos → Set
      Hd      : ℕ → Pos → Set
      corr    : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ N) (Put N) (Late N) (Hd N) (P N) (Q N)
      bcorr   : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (P N) (Late N)) (φ N) (OwnPut (P N) (Put N)) (Bd N) (Bd* N)
      across  : Across Sp P Q φ Put Late Bd Bd*
      steady  : Steady Sp P Q φ Put Late Bd Bd*
      after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → P N k e → Unpinned e → ¬ Late N k → p* ≼ φ N k
      -- Goes once `Rel.pb-few` is asked only of a placed ROW, as its one
      -- reader has (`scratch.RelLean`, `pb-rows`).
      pb-few  : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put N k l → k ∈ ks

  -- The whole record, the rest read off the two programs.
  full : Admits D p → Admits D* p* → Core → Rel Sp (Tab n o ρ p) (Tab* n ρι o ρ* p*) p p*
  full a a* C = record
    { φ = Core.φ C ; Put = Core.Put C ; Late = Core.Late C ; Hd = Core.Hd C ; corr = Core.corr C
    ; bk = λ N _ → keys (Tab n o ρ p N) ; in-bk = λ x _ _ → in-keys x
    ; pb-few = Core.pb-few C
    ; Bd = Bd ; Bd* = Bd*
    ; bounded = tree-bounded true n o ρ uρ D p a
    ; bounded* = tree-bounded false n (elab ρι o) ρ* uρ* D* p* a*
    ; bcorr = Core.bcorr C ; across = Core.across C ; steady = Core.steady C
    ; func = tab-func n o uρ D a ; func* = tab-func n (elab ρι o) uρ* D* a*
    ; flat = tab-flat n o uρ D a ; flat* = tab-flat n (elab ρι o) uρ* D* a*
    ; pin-in = λ {N} → pin-ok (3 + N) n o p ; pin-in* = λ {N} → pin-ok (3 + N) n (elab ρι o) p*
    ; got = λ N → got-ok (3 + N) n o (uρ N) p ; got* = λ N → got-ok (3 + N) n (elab ρι o) (uρ* N) p*
    ; after = λ {N} → after-ok (3 + N) n o p ; after* = λ {N} → after-ok (3 + N) n (elab ρι o) p*
    ; after-φ = Core.after-φ C
    ; pin-after* = λ {N} → pin-after-ok (3 + N) n (elab ρι o) p*
    }
