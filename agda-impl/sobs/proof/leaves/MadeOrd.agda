{-# OPTIONS --safe --guardedness #-}

-- A LEAF'S ROWS, ORDERED BY WHAT MADE EACH.  A leaf subscribed at `p`
-- lists steps of its own burst, one label down, and steps of timers it
-- created: the first created at its burst's close, each later one at the
-- close of the frame before (`Mk`).  Position order compares two steps
-- of one tick by what created each, so a pair another part's from the
-- leaf, its creators seen, is ordered against every step as its image is
-- (`rw-twin`): at two ticks by the ticks, at one by its creator against
-- the leaf's, down to the subscription's own close.  The leaf's rows are
-- seen alike from anywhere, and whatever subscribes under one is seated,
-- a hot row's creator known to the subscription (`Seated.hots`).
module sobs.proof.leaves.MadeOrd where

open import Data.Bool using (T)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label)
open import denotation.EmissionSet using (_≺_; Unpinned)
import quickcheck.Tabled as Tb
open import library.HorizonCorr using (module Inter; Own; OwnPut)
open import library.CutAlike using (env-cut)
open import library.PosDown using (before-lane)
open import sobs.implementation.InstEmit using (IE)
open import library.Horizon using (Tag)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableDen using (Maps; Aligned)
open import sobs.proof.common.TableEnv using (Rest; shown-un)
open import library.TableFair using (puts; clears; LinkedOn; seat-of; there′; back)
open import sobs.proof.common.RelParts using (Parts)
open import library.TableKit using (TR)
open import library.TablePos using (asRow; asRoot; alike; _⊕ˡ_; shownᵇ; ord-down; twin-sym)
open import library.MadeBy using (module Made)

------------------------------------------------------------------------
-- THE ORDER FACTS OF A LEAF: a record all of whose rows are such, none
-- put, no row at what made another, and each boundary such a row past
-- them.

leaf-rest : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {p p*} (cs : List Label) (R : Rel Sp P Q H H* p p*)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Rel.Late R N k → Made.Rw p p* cs k (Rel.φ R N k))
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → ¬ Rel.Put R N k l)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ {k y e e′ c c*} → TR (P N) k e → TR (P N) y e′ → Made.Mk p p* cs c c* → c ≺ k → ¬ y ≡ c)
  → (∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (P N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
                               (λ z z* → Made.Rw p p* cs z z* × (∀ {y} → Own (TR (P N)) (Rel.Late R N) y → Made.Past p p* cs z y)))
  → Aligned Ψ ρ Sp p p* → LinkedOn Ψ ρ Sp p p* → Rest Ψ ρ R
leaf-rest {Γ} Ψ ρ {Sp} {P} {p = p} {p*} cs R rw np top bc al lk = record
  { linked = λ N x un nl → rw-link (proj₁ (lk N)) (rw N x un nl)
  ; cuts = λ N x sh → S.rw-cut N (λ i → al i N) (rw N x (shown-un sh) (shown-nl N x sh))
  ; seen = λ N _ lv qp → alike (λ x un nl → S.rw-lvl N lv qp (rw N x un nl)) (λ _ pl → ⊥-elim (np N (proj₁ pl)))
      (λ {k} {_} {v} {ys} x q → ⊥-elim (before-lane {_} {p} {k} {v} {ys} qp (Rel.after R x) q))
  ; bcorr-env = λ N → Inter.weakenX _ _ _ _ _ (λ { (rz , pa) → env-cut Ψ ρ N (S.rw-cut N (λ i → al i N) rz) (puts (clears (S.rw-seat N rz [] [])) refl) , S.rw-bd N rz (λ { o@(_ , x , un , nl) → rw N x un nl , pa o }) }) (bc N)
  ; apart = λ N x x′ un un′ nl nl′ ne → let (_ , _ , _ , _ , f , _) = rw-rw (rw N x un nl) (rw N x′ un′ nl′) ne in f
  ; put-apart = λ N _ pl → ⊥-elim (np N pl)
  ; put-past = λ N _ _ _ _ pl → ⊥-elim (np N (proj₁ pl))
  ; twin = λ N F x un nl → S.rw-twin N F (rw N x un nl)
  ; put-ahead = λ N _ _ pl → ⊥-elim (np N pl)
  ; put-twin = λ N _ _ pl → ⊥-elim (np N pl)
  ; put-to = λ N _ _ _ pl → ⊥-elim (np N pl)
  ; put-from = λ N _ _ _ _ pl → ⊥-elim (np N pl)
  ; pin-fair = λ N _ _ pl → ⊥-elim (np N pl)
  ; pin-own = λ N _ _ _ _ pl → ⊥-elim (np N pl)
  ; fair-below = λ N x un nl → below N x un nl
  ; fair-apart = λ N G →
      (λ zs zs* x un nl _ → S.rw-fair N (S.view-of N (back G)) (rw N x un nl) (λ mk _ → S.mk-twin N (there′ G) mk) (twin-sym (S.rw-twin N (there′ G) (rw N x un nl))) zs zs*)
      , λ _ _ _ pl → ⊥-elim (np N pl)
  ; own-seat = λ N x un nl l ls l* ls* → S.rw-seat N (rw N x un nl) (l ∷ ls) (l* ∷ ls*)
  ; put-roots = λ N _ _ _ _ pl → ⊥-elim (np N pl) }
  where
    open Made p p* cs

    shown-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → ¬ Rel.Late R N k
    shown-nl N x sh = nl-ev (Rel.corr R N) x (λ { refl → sh })

    module S N ⦃ _ : OkAt Sp N ⦄ = Seen Ψ ρ N (proj₁ (lk N)) (seat-of lk N)

    -- A row seen from what subscribes under another.
    below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls*
          → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    below N {y} xy uy ny l ls l* ls* =
      (λ {k} zs zs* x un nl ne → S.rw-fair N (S.view-at N (λ {m} {u} {u*} F → ord-down {m} {u} {u*} (l ∷ ls) (l* ∷ ls*) (S.rw-twin N F ry))) (rw N x un nl)
        (λ {c} {c*} mk w → ord-down {asRoot} {c} {c*} (l ∷ ls) (l* ∷ ls*) (mk-row mk ry (top N x xy mk w)))
        (ord-down {asRow} {k} {Rel.φ R N k} (l ∷ ls) (l* ∷ ls*)
          (rw-rw (rw N x un nl) ry ne)) zs zs*)
      , λ _ _ _ pl → ⊥-elim (np N pl)
      where ry = rw N xy uy ny
