{-# OPTIONS --safe --guardedness #-}

-- A HOT'S READER HANGS WHERE ITS HOT DOES (`Reads.reader-bcorr`): the
-- reader's boundaries are the hot's, partnered as the hot's are; each
-- pair, a held one too, is a hang of the hot's, so what sees the hot's
-- hangs, the reader's subscription and whatever subscribes under its
-- rows, sees the pair.
module simultaneous.HotHangs where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List using (_∷_)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)

open import Tree using (connected)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.EmissionSet using (EmissionSet)
open import denotation.Laws.Worlds using (⊑-refl)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; PA; PB)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (BdEnv; bd)
open import simultaneous.Hung using (mark-lead)
open import simultaneous.PosDown using (bh-btw)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (Admits; DenOf; Maps; dbd; drow)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableEnv using (HangFrom; HangTo; World; both-held; elab-free; hot-at; plain-free)
open import simultaneous.TableFair using (BdFair; EnvCut; Fair; Seated; bdFair; beyond; hangs; watch; wcut)
open import simultaneous.TablePos using (Order; _⊕ˡ_; asRoot; hang)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; reader)

-- No subscription reaches a mark of a hot's.
mark-far : ∀ {Γ} {ρ : ℕ → All Tb.Listed Γ} (D : DenOf ρ) {q} → Admits D q → ∀ {X : Set} (i : X ∈ Γ) {N z} → Mark (dbd D i N) z → ¬ World ρ N q z
mark-far {ρ = ρ} D a i {z = z} m w = mark-lead D a i m (w-mono⁼ (hot-at ρ (λ j r → drow D j r)) w) (⊑-refl z)

module Reads {Γ A} {X : Set} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {q q*} (i : X ∈ Γ) (seat : Seated Ψ ρ N q q*)
  (L : EmissionSet A) (φ : Pos → Pos) (Late : Pos → Set) (Puts : Pos → Pos → Set)
  (twin : ∀ {z z*} → Fair Ψ ρ N q q* asRoot z z* → ∀ {k} → Own L Late k → Order asRoot z z* k (φ k))
  (put-to   : ∀ {z z*} → hang (Ψ i N) z z* → PB (OwnPut L Puts) z z*)
  (put-from : ∀ {z z*} → hang (Ψ i N) z z* → PA (OwnPut L Puts) z z*)
  (own-seat : ∀ {y} → Own L Late y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)))
  (Bd Bd* : Pos → Tag → Set) where

  private
    module I = Inter (Own L Late) φ (OwnPut L Puts) Bd Bd*

    Cut : Pos → Pos → Set₁
    Cut z z* = EnvCut Ψ ρ N z z* × BdFair Ψ ρ N q q* L φ Late z z*

    btw : ∀ {z z*} → hang (Ψ i N) z z* → I.Between z z*
    btw {z} {z*} h {k} o = bh-btw {z} {z*} {k} {φ k} (twin (watch seat i h) o)

    pw : ∀ {z z*} → hang (Ψ i N) z z* → I.Placed z z*
    pw h = put-to h , put-from h

    cut : ∀ {z z*} → hang (Ψ i N) z z* → Cut z z*
    cut h = wcut seat i h , bdFair (λ o l ls l* ls* → watch (own-seat o l ls l* ls*) i h) (λ _ H → H i h) (λ G → hangs (beyond G) i h)

    tag→ : ∀ {g g*} → HangTo (hang (Ψ i N)) g g* → I.TagToX Cut g g*
    tag→ plain-free    = I.plain-free
    tag→ (both-held h) = I.both-held (btw h) (pw h) (cut h)

    tag← : ∀ {g g*} → HangFrom (hang (Ψ i N)) g g* → I.TagFromX Cut g g*
    tag← elab-free     = I.elab-free
    tag← (both-held h) = I.both-held (btw h) (pw h) (cut h)

  reader-bcorr : (∀ {b g} → Bd b g → Σ Pos λ b* → Σ Tag λ g* → Bd* b* g* × hang (Ψ i N) b b* × HangTo (hang (Ψ i N)) g g*)
               → (∀ {b* g*} → Bd* b* g* → Σ Pos λ b → Σ Tag λ g → Bd b g × hang (Ψ i N) b b* × HangFrom (hang (Ψ i N)) g g*)
               → I.BCorrX Cut
  reader-bcorr to from = record
    { to   = λ bd → let (b* , g* , bd* , h , tg) = to bd in b* , g* , bd* , btw h , pw h , cut h , tag→ tg
    ; from = λ bd* → let (b , g , bd , h , tg) = from bd* in b , g , bd , btw h , pw h , cut h , tag← tg }

-- AN ELABORATED READER'S BOUNDARIES ARE ITS HOT'S: its emits' lanes hang
-- nothing.
read-bd→ : ∀ {Δ} {X : Set} n (i : AIE X ∈ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (β : BdEnv Δ) p {N b g}
         → bd n (reader (connected i)) ρ* uρ* β p N b g → β i N b g
read-bd→ n i ρ* uρ* β p (JoinBd.outerB x) = x
read-bd→ n i ρ* uρ* β p (JoinBd.laneB _ _ (JoinBd.outerB ()) _)
read-bd→ n i ρ* uρ* β p (JoinBd.laneB _ _ (JoinBd.laneB _ _ () _) _)
read-bd→ n i ρ* uρ* β p (JoinBd.laneH _ _ (JoinBd.outerB ()) _)
read-bd→ n i ρ* uρ* β p (JoinBd.laneH _ _ (JoinBd.laneH _ _ () _) _)

read-bd← : ∀ {Δ} {X : Set} n (i : AIE X ∈ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N)) (β : BdEnv Δ) p {N b g}
         → β i N b g → bd n (reader (connected i)) ρ* uρ* β p N b g
read-bd← n i ρ* uρ* β p x = JoinBd.outerB x
