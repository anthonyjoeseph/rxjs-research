{-# OPTIONS --safe --guardedness #-}

-- AN ELABORATED HANG A SETTLED ROW'S IMAGE IS NOT BEFORE IS A SYNCHRONOUS
-- ONE.  Where a deeper cut lists a new row at a hang (`NextRow.Next`),
-- and that row is live, not heard from the scope, outside the
-- subscription's instant and outside the instant of every settled plain
-- row's image (`Async`), every settled plain row is imaged before the hang
-- (`bridge`): the rows' correspondence says so (`Confined.confined`).
--
-- So what a pair of programs owes beside its rows is that fact at the
-- other hangs only (`all-ahead`), and the settled row's image settles
-- (`settles`).  No plain hang is named.
module scratch.Bridge where

open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _<_)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _≟ᵖ_; root; _⊕_)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.Attribution using (Live)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HeldSrc using (between-inst)
open import scratch.NextRow using (New; At)
open import scratch.Confined using (confined)
open import scratch.LeafSim using (module Terminates)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module Bridge {A : Set} {Sp : ℕ → Set} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (lt : N < N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ where

  open Rel R
  open Terminates R (<⇒≤ lt) using (module HP; module HQ; Ahead; older; terminates)

  -- A row in an instant the shallower plain cut has settled nothing of.
  Async : Pos → Set
  Async l = Live (TR (Q N′)) l × ¬ Hd N′ l × ¬ instantOf l ≡ instantOf s*
          × (∀ {k e} → TR (P N) k e → TR (P N′) k e → HP.Clear N k → ¬ instantOf (φ N′ k) ≡ instantOf l)

  under-inst : ∀ {b l} → b ⊑ l → instantOf l ≡ instantOf b
  under-inst {b} (zs , refl) = instant-⊕ b zs

  bridge : ∀ {b* l e₁} → New (λ M → TR (Q M)) N N′ l e₁ → At b* l → Async l → Ahead b*
  bridge {b*} {l} (yl , _) at (lv , nh , ns , fr) {k} x x′ un nl′ cl with ≼-or-≻ b* (φ N′ k)
  ... | inj₂ ok = ok
  ... | inj₁ le with ≼-or-≻ (φ N′ k) l
  ...   | inj₂ lk with confined (corr N′) x′ un nl′ yl lv nh lk
  ...     | inj₁ at-s = ⊥-elim (ns at-s)
  ...     | inj₂ (k′ , e′ , x″ , k′k , iq) =
    ⊥-elim (fr (older {k} {k′} cl k′k x″) x″ (λ {b} bd → ≼-≺-≺ {k′} {k} {b} k′k (cl bd)) iq)
  bridge {b*} {l} (yl , _) (inj₂ (lb , _)) _ {k} x x′ un nl′ cl | inj₁ le | inj₁ kl = ⊥-elim (kl (≺-≼-≺ {l} {b*} {φ N′ k} lb le))
  bridge {b*} {l} (yl , _) (inj₁ u) (lv , nh , ns , fr) {k} x x′ un nl′ cl | inj₁ le | inj₁ kl with ≼-split {b*} {φ N′ k} le
  ...   | inj₂ eq = ⊥-elim (fr x x′ cl (trans (cong instantOf (sym eq)) (sym (under-inst u))))
  ...   | inj₁ bk = ⊥-elim (fr x x′ cl (trans (sym (between-inst {b*} {φ N′ k} {l} bk kl (under-inst u))) (sym (under-inst u))))

  -- WHAT IS OWED: the fact at a hang whose new row is not such a one.
  Owed : Set
  Owed = ∀ {b* g* l e₁} → H* N b* g* → New (λ M → TR (Q M)) N N′ l e₁ → At b* l → ¬ Async l → Ahead b*

  module _ (next* : ∀ {b* g*} → H* N b* g* → Σ Pos λ l → Σ (Ev (IE A)) λ e₁ → New (λ M → TR (Q M)) N N′ l e₁ × At b* l) (owed : Owed) where

    all-ahead : ∀ {b* g*} → H* N b* g* → Ahead b*
    all-ahead {b*} bd {k} x x′ un nl′ cl with ≼-or-≻ b* (φ N′ k) | next* bd
    ... | inj₂ ok | _ = ok
    ... | inj₁ le | l , e₁ , nw , at = ⊥-elim (le (owed bd nw at (λ as → le (bridge nw at as x x′ un nl′ cl)) x x′ un nl′ cl))

    settles : ∀ {k e} → TR (P N) k e → Unpinned e → HP.Clear N k → ¬ e ≡ skip → HQ.Clear N (φ N k)
    settles = terminates all-ahead
