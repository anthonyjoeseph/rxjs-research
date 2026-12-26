{-# OPTIONS --safe --guardedness #-}

-- A MARK PLACED BY ITS INSTANT (`near`): a live position of the elaborated
-- run's is placed, or heard, where the run shows any row in its instant,
-- before it or after, or ends by one: a row past the run's end leaves the
-- end between the two, in the same instant, and the end is shown.  The
-- placement is the instant's least plain row's (`CorrPlace.PlaceBy`), so
-- nothing is asked of the order.
module simultaneous.PlaceNear where

open import Data.Maybe using (Maybe)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)

open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; end; pin; _≼_)
open import denotation.Laws.Modulus using (≼-split; ≼-or-≻; ≺→≼)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import simultaneous.InsideInst using (sw-inst-in)
open import simultaneous.CorrPlace using (endedP?; module PlaceBy)
open import simultaneous.LayerGrow using (PlacedRow)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.TableKit using (TR)

pin-inj : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
pin-inj refl = refl

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- An end of a table by a position, or the position live in it.
ended? : ∀ {X : Set} (t : Maybe (Tb.Listed X)) l → (Σ Pos λ c → TR t c end × c ≼ l) ⊎ Live (TR t) l
ended? t l with endedP? t (λ _ → ⊤) (λ _ → yes tt) l
... | yes (c , (x , _) , le) = inj₁ (c , x , le)
... | no ne = inj₂ λ {c} x → at c x (≼-or-≻ l c)
  where
    at : ∀ c → TR t c end → _ → l ≼ c
    at c x (inj₁ le) = le
    at c x (inj₂ cl) = ⊥-elim (ne (c , (x , tt) , ≺→≼ {c} {l} cl))

-- What a run shows near a position: an end by it, or a row in its instant.
Near : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Set
Near {X} t l = (Σ Pos λ c → TR t c end × c ≼ l) ⊎ Σ Pos λ l′ → Σ (Ev X) λ e′ → TR t l′ e′ × instantOf l′ ≡ instantOf l

near : ∀ {A s s* φ Put Late Hd} {t : Maybe (Tb.Listed A)} {t* : Maybe (Tb.Listed (IE A))} → Corr s s* φ Put Late Hd (TR t) (TR t*)
     → (∀ m m′ → instantOf m ≡ instantOf m′ → Hd m → Hd m′)
     → ∀ {m l} → Live (TR t*) m → instantOf l ≡ instantOf m → Near t* l → PlacedRow s* φ Late (TR t) (TR t*) m ⊎ Hd m
near {A} {s} {s*} {φ} {Put} {Late} {Hd} {t} {t*} C hd {m} {l} lv lm (inj₁ (c , y , cl)) = by (C.shown← y tt)
  where
    module C = Corr C

    mid : c ≼ l → instantOf c ≡ instantOf m
    mid cl with ≼-split {c} {l} cl
    ... | inj₁ lt = sw-inst-in {m} {c} {l} (sym lm) (lv y) lt
    ... | inj₂ eq = trans (cong instantOf eq) lm

    by : _ → PlacedRow s* φ Late (TR t) (TR t*) m ⊎ Hd m
    by (k , e , eq , x , un , nl , _) = inj₁ (PlaceBy.place-by s s* φ Put Late t (TR t*) C.row→ C.inst C.home {m = m} x un nl (trans (sym (cong instantOf eq)) (mid cl)))
near {A} {s} {s*} {φ} {Put} {Late} {Hd} {t} {t*} C hd {m} {l} lv lm (inj₂ (l′ , e′ , y , il)) with ended? t* l′
... | inj₁ ey = near C hd {m} {l′} lv (trans il lm) (inj₁ ey)
... | inj₂ lv′ with Corr.place C {m = l′} y lv′
...   | inj₂ h = inj₂ (hd l′ m (trans il lm) h)
...   | inj₁ (inj₁ eq) = inj₁ (inj₁ (trans (sym (trans il lm)) eq))
...   | inj₁ (inj₂ (_ , _ , x , un , nl , _ , _ , eq)) =
        inj₁ (PlaceBy.place-by s s* φ Put Late t (TR t*) (Corr.row→ C) (Corr.inst C) (Corr.home C) {m = m} x un nl (trans eq (trans il lm)))
