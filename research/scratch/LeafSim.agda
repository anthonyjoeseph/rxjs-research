{-# OPTIONS --safe --guardedness #-}

-- THE TERMINATION ARGUMENT, APART FROM THE ELABORATION.  Where the plain
-- cut has settled a row, the elaborated cut has settled its image
-- (`terminates`), of any two families of cuts whose rows correspond: it
-- reads the rows' order (`Corr.mono`), what holds across cuts
-- (`Stable.pull`) and the plain side's own boundedness, and one fact of
-- the pair (`Link`): wherever the elaborated cut stops, a deeper cut has
-- a plain row the shallower lacks, imaged at or before the stop.
--
-- No hang of the one is matched to a hang of the other, and no plain hang
-- is named: `Link` is over rows.  A leaf's partner, its lifetime and its
-- order against other streams are how an elaboration proves `Link`, not
-- what the argument reads.
module scratch.LeafSim where

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Function.Bundles using (Equivalence)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _≟ᵖ_; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (upto; ≼-refl; ≼-or-≻; ≼-split; ≺→≼; ≺-≼-≺)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.TableCorr using (Rel; OkAt; Corr; Stable; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.Attribution using (Live)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HeldSrc using (between-inst)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module Terminates {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (le : N ≤ N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ where
  open Rel R
  module HP = Cuts (λ M → TR (P M)) H
  module HQ = Cuts (λ M → TR (Q M)) H*

  -- WHAT THE ARGUMENT READS of an elaborated hang at `b*`: every row the
  -- plain cut has settled is imaged, at the deeper cut, before it.
  Ahead : Pos → Set
  Ahead b* = ∀ {k e} → TR (P N) k e → TR (P N′) k e → Unpinned e → ¬ Late N′ k → HP.Clear N k → φ N′ k ≺ b*

  module _ (ahead : ∀ {b* g*} → H* N b* g* → Ahead b*) {k : Pos} {e : Ev A} (x : TR (P N) k e) (un : Unpinned e) (cl : HP.Clear N k) where
    -- The row is the deeper cut's.
    deeper : TR (P N′) k e
    deeper = proj₁ (upto (Cuts.Bounded.fwd bounded {N} {k} cl le) (≼-refl {k})) x

    -- Its deeper image is the shallower one, so that is before every hang.
    terminates′ : ¬ Late N′ k → HQ.Clear N (φ N k)
    terminates′ nl′ {b*} bd* =
      let (_ , _ , eq) = Stable.pull stable le deeper un nl′ (λ bd → ahead bd x deeper un nl′ cl)
      in subst (_≺ b*) (sym eq) (ahead bd* x deeper un nl′ cl)

    -- A value's or an end's is.
    terminates : ¬ e ≡ skip → HQ.Clear N (φ N k)
    terminates ns = terminates′ (nl-ev (corr N′) deeper ns)

  -- A row the deeper cut has and a settled row lies at or past is the
  -- shallower cut's.
  older : ∀ {k y e} → HP.Clear N k → y ≼ k → TR (P N′) y e → TR (P N) y e
  older {k} cl yk xy = proj₂ (upto (Cuts.Bounded.fwd bounded {N} {k} cl le) yk) xy

  -- ONE WAY TO HAVE IT (`Link`): a plain row the deeper cut adds, imaged
  -- at or before the hang.  The rows' order does the rest.
  Link : Pos → Set
  Link b* = Σ Pos λ y → Σ (Ev A) λ e → TR (P N′) y e × (∀ {e′} → ¬ TR (P N) y e′) × Unpinned e × ¬ Late N′ y × φ N′ y ≼ b*

  by-link : ∀ {b*} → Link b* → Ahead b*
  by-link {b*} (y , e′ , xy , new , un′ , nly , yb) {k} x x′ un nl′ cl with ≼-or-≻ y k
  ... | inj₁ yk = ⊥-elim (new (older {k} {y} cl yk xy))
  ... | inj₂ ky = ≺-≼-≺ {φ N′ k} {φ N′ y} {b*} (Corr.mono (corr N′) x′ xy un un′ nl′ nly ky) yb

  -- ANOTHER, WITH NO ORDER AGAINST THE HANG (`Fresh`): the hang lies in an
  -- instant the shallower cut has not entered.  Some plain row of the
  -- deeper cut is imaged in the hang's instant, and no row the shallower
  -- cut has is.  A settled row's image is then in an earlier instant, and
  -- an instant is an interval.
  Quiet : Pos → Set
  Quiet b* = ∀ {k e} → TR (P N) k e → TR (P N′) k e → Unpinned e → ¬ Late N′ k → ¬ instantOf (φ N′ k) ≡ instantOf b*

  Fresh : Pos → Set
  Fresh b* = (Σ Pos λ y → Σ (Ev A) λ e → TR (P N′) y e × Unpinned e × ¬ Late N′ y × instantOf (φ N′ y) ≡ instantOf b*) × Quiet b*

  by-instant : ∀ {b*} → Fresh b* → Ahead b*
  by-instant {b*} ((y , e′ , xy , un′ , nly , iy) , quiet) {k} x x′ un nl′ cl with ≼-or-≻ y k
  ... | inj₁ yk = ⊥-elim (quiet (older {k} {y} cl yk xy) xy un′ nly iy)
  ... | inj₂ ky with ≼-or-≻ b* (φ N′ k)
  ...   | inj₂ kb = kb
  ...   | inj₁ bk with ≼-split {b*} {φ N′ k} bk
  ...     | inj₂ eq = ⊥-elim (quiet x x′ un nl′ (sym (subst (λ w → instantOf w ≡ instantOf (φ N′ k)) (sym eq) refl)))
  ...     | inj₁ lt = ⊥-elim (quiet x x′ un nl′ (sym (between-inst {b*} {φ N′ k} {φ N′ y} lt
                        (≺→≼ {φ N′ k} {φ N′ y} (Corr.mono (corr N′) x′ xy un un′ nl′ nly ky)) iy)))

  -- `Quiet` FROM THE PLAIN SIDE ALONE: the shallower plain cut has no row
  -- in that row's instant.  Instants correspond (`Corr.inst`).
  New : Pos → Set
  New y = ∀ {k e} → TR (P N) k e → Unpinned e → ¬ instantOf k ≡ instantOf y

  by-new : ∀ {b*} → (Σ Pos λ y → Σ (Ev A) λ e → TR (P N′) y e × Unpinned e × ¬ Late N′ y × instantOf (φ N′ y) ≡ instantOf b* × New y) → Fresh b*
  by-new {b*} (y , e′ , xy , un′ , nly , iy , new) = (y , e′ , xy , un′ , nly , iy) ,
    λ x x′ un nl′ eq → new x un (Equivalence.to (Corr.inst (corr N′) x′ xy un un′ nl′ nly) (trans eq (sym iy)))

  -- THE ROW THE HANG'S INSTANT HOLDS IS THE CORRESPONDENCE'S: an
  -- elaborated row of the deeper cut there, past the subscription's
  -- instant and not heard from the scope, lies in a plain row's image's
  -- instant (`Corr.place`).
  placed : ∀ {b* l e′} → TR (Q N′) l e′ → Live (TR (Q N′)) l → instantOf l ≡ instantOf b* → ¬ instantOf l ≡ instantOf s* → ¬ Hd N′ l
         → Σ Pos λ y → Σ (Ev A) λ e → TR (P N′) y e × Unpinned e × ¬ Late N′ y × instantOf (φ N′ y) ≡ instantOf b*
  placed yl lv il ns nh with Corr.place (corr N′) yl lv
  ... | inj₂ hd = ⊥-elim (nh hd)
  ... | inj₁ (inj₁ at-s) = ⊥-elim (ns at-s)
  ... | inj₁ (inj₂ (y , e , xy , un , nl , _ , _ , iy)) = y , e , xy , un , nl , trans iy il
