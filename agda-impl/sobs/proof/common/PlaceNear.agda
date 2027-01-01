{-# OPTIONS --safe --guardedness #-}

-- A MARK PLACED BY ITS INSTANT (`near`): a live position of the elaborated
-- run's is placed, or heard, where the run shows any row in its instant,
-- before it or after, or ends by one: a row past the run's end leaves the
-- end between the two, in the same instant, and the end is shown.  The
-- placement is the instant's least plain row's (`CorrPlace.PlaceBy`), so
-- nothing is asked of the order.
module sobs.proof.common.PlaceNear where

open import Data.Maybe using (Maybe)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)

open import denotation.EmissionSet using (_≼_)
open import denotation.Laws.Modulus using (≼-split)
import quickcheck.Tabled as Tb
open import sobs.implementation.InstEmit using (IE)
open import library.Readings using (instantOf)
open import library.Attribution using (Live)
open import library.InsideInst using (sw-inst-in)
open import sobs.proof.common.CorrPlace using (module PlaceBy)
open import sobs.proof.common.LayerGrow using (PlacedRow)
open import sobs.proof.common.TableCorr using (Corr)
open import library.TableKit using (TR)
open import library.ReadRows using (ended?; Near)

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
