{-# OPTIONS --safe --guardedness #-}

-- A HOT'S ROWS SETTLE WHERE ITS SOURCE'S ARE (`hot-rows-settle`).  A hot
-- lists its source's proper rows (`quickcheck.Tabled.hotOf`), and cutting
-- a bounded source at its end keeps its gaps, its held boundaries and its
-- settling (`ProperCuts`): an end past the settled prefix lies past every
-- row of it.
--
-- Not its pins: a connect's body hangs in its burst, free, and ends one
-- cut deeper, before the source's burst pins it (a cold emitting without
-- end under a `takeWhile`).  Every boundary lies past the connect and
-- none is held, yet the deeper hot drops the pins the end now precedes.
-- A reader shows a hot's pin as a skip (`Rejoin`), so asks nothing of
-- them (`Cuts.Settles`).
module simultaneous.HotRows where

open import Data.List using (List; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Path; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; EmissionSet; Rejoin; shown; heard; ended; late; end; Proper; _≼_)
open import denotation.Laws.Modulus using (⟨_⟩; upto; ≺→≼; ≼-≺-≺; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact using (proper-exact; rejoin-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import simultaneous.Listing using (listC; listC-ok; connected-is; Uncut; UncutEnv)
open import simultaneous.TableKit using (TR; Rows; ag-≃)
open import simultaneous.ListTR using (self-exact; tr-at; at-tr)
open import simultaneous.TablePos using (after-ok)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonTree using (Cut; srcL)

------------------------------------------------------------------------
-- Cuts cut at their ends

module ProperCuts {A : Set} (c : ℕ → EmissionSet A) (Bd : ℕ → Pos → Tag → Set) (B : Cuts.Bounded c Bd) where

  open Cuts c Bd
  module B = Bounded B
  module P = Cuts (λ N → Proper (c N)) Bd

  -- An end in the other cut lies past `k`, or is one here.
  move : ∀ {k} {t t′ : EmissionSet A} → (∀ {z e′} → z ≼ k → t z e′ → t′ z e′) → (∀ {z e′} → z ≼ k → t′ z e′ → t z e′)
       → ∀ {y e} → y ≼ k → Proper t y e → Proper t′ y e
  move {k} {t} {t′} to from {y} {e} yk (x , pe) = to {y} {e} yk x , λ {c₀} x′ → help c₀ x′
    where
      help : ∀ c₀ → t′ c₀ end → y ≼ c₀
      help c₀ x′ with ≼-or-≻ c₀ k
      ... | inj₁ ck = pe (from {c₀} {end} ck x′)
      ... | inj₂ kc = ≺→≼ {y} {c₀} (≼-≺-≺ {y} {k} {c₀} yk kc)

  fwd : ∀ {N k} → Clear N k → P.Settled N k
  fwd {N} {k} cl {N′} le = ⟨ (λ {y} {e} yk → move {k} {c N} {c N′} (λ {z} {e′} zk → proj₁ (upto ag {z} {e′} zk)) (λ {z} {e′} zk → proj₂ (upto ag {z} {e′} zk)) {y} {e} yk
                                         , move {k} {c N′} {c N} (λ {z} {e′} zk → proj₂ (upto ag {z} {e′} zk)) (λ {z} {e′} zk → proj₁ (upto ag {z} {e′} zk)) {y} {e} yk) ⟩
    where
      ag = B.fwd {N} {k} cl le

  proper-settles : P.Settles
  proper-settles = record { gap = λ bd x → B.gap bd (proj₁ x) ; held-in = B.held-in ; held-under = B.held-under ; fwd = λ {N} {k} → fwd {N} {k} }

------------------------------------------------------------------------
-- A hot

-- A hot's rows are its source's proper rows.
hot-ex : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p N
       → Exact (hotOf (srcL n s uρ p N)) (Proper (Cut n s ρ (p ⊕ [ ix 1 ]) N))
hot-ex n s uρ p N = proper-exact (self-exact (proj₁ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ])))))
                                 (proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))))

-- Its ends are its source's.
hot-rows-ends : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p {Bd : ℕ → Pos → Tag → Set}
              → Cuts.Ends (Cut n s ρ (p ⊕ [ ix 1 ])) Bd → Cuts.Ends (λ N → Rows (hotOf (srcL n s uρ p N))) Bd
hot-rows-ends n s uρ p E {N} bd x = E bd (proj₁ (sound (hot-ex n s uρ p N) x))

-- Each lies past its source's subscription.
hot-after : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p {N y e}
          → Rows (hotOf (srcL n s uρ p N)) y e → (p ⊕ [ ix 1 ]) ≼ y
hot-after n s {ρ} uρ p {N} x = after-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]) (proj₁ (sound (hot-ex n s uρ p N) x))

-- A HOT'S ROWS settle where its source's are.
hot-rows-settle : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p {Bd : ℕ → Pos → Tag → Set}
                → Cuts.Bounded (Cut n s ρ (p ⊕ [ ix 1 ])) Bd → Cuts.Settles (λ N → Rows (hotOf (srcL n s uρ p N))) Bd
hot-rows-settle n s {ρ} uρ p {Bd} B = record
  { gap = λ bd x → S.gap bd (sound (ex _) x) ; held-in = S.held-in ; held-under = S.held-under
  ; fwd = λ {N} {k} cl {N′} le → ag-≃ (complete (ex N)) (sound (ex N)) (complete (ex N′)) (sound (ex N′)) (S.fwd {N} {k} cl le) }
  where
    ex : ∀ N → Exact (hotOf (srcL n s uρ p N)) (Proper (Cut n s ρ (p ⊕ [ ix 1 ]) N))
    ex = hot-ex n s uρ p

    module S = Cuts.Settles (ProperCuts.proper-settles (Cut n s ρ (p ⊕ [ ix 1 ])) Bd B)

------------------------------------------------------------------------
-- A reader

-- A reader's rows are its hot's, rejoined.
cd-tr : ∀ {Γ} {X : Set} K n (i : X ∈ Γ) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
  → TR (listC K n (connected i) ρ p) k e ⇔ Rejoin p (Rows (lookup ρ i)) k e
cd-tr {X = X} K n i {ρ} uρ p = go (listC-ok K n (connected i) uρ p)
  where
    go : Σ (Tb.Listed X) (λ x → listC K n (connected i) ρ p ≡ just x × Uncut x) → ∀ {k e} → TR (listC K n (connected i) ρ p) k e ⇔ Rejoin p (Rows (lookup ρ i)) k e
    go (_ , eq , u) with trans (sym (connected-is K n i p)) eq
    ... | refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
      where ex = rejoin-exact {l = lookup ρ i} {t = Rows (lookup ρ i)} (λ _ → record { sound = λ m → m ; complete = λ m → m }) p u

-- What leads a reader's row leads the reader, or the hot row it shows, or
-- is it.
reader-under : ∀ {X : Set} {t : EmissionSet X} {q y e k} → Rejoin q t y e → k ⊑ y
             → k ≡ y ⊎ (k ⊑ q × Σ Path λ zs → y ≡ q ⊕ zs) ⊎ (Σ Pos λ h → Σ (Ev X) λ e₀ → t h e₀ × k ⊑ h)
reader-under (shown {h} x _ _) le with ⊑-snoc h le
... | inj₁ kh = inj₂ (inj₂ (h , _ , x , kh))
... | inj₂ e  = inj₁ e
reader-under (heard {h} x _) le with ⊑-snoc h le
... | inj₁ kh = inj₂ (inj₂ (h , _ , x , kh))
... | inj₂ e  = inj₁ e
reader-under (ended {h} x _) le with ⊑-snoc h le
... | inj₁ kh = inj₂ (inj₂ (h , _ , x , kh))
... | inj₂ e  = inj₁ e
reader-under {q = q} (late _ _) le with ⊑-snoc q le
... | inj₁ kq = inj₂ (inj₁ (kq , _ , refl))
... | inj₂ e  = inj₁ e
