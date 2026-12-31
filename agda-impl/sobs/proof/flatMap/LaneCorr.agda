{-# OPTIONS --safe --guardedness #-}

-- A FLATMAP'S LANE'S CORRESPONDENCE, its record's (`Rel.corr`), its puts
-- the ones the joiners read (`Parts.lPut`): a put lands on a row of the
-- elaborated lane, an elaborated pin where it puts a pin, and puts no
-- end.
module sobs.proof.flatMap.LaneCorr where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Events using (Timeline)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; skip; end; pin; _≺_)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableKit using (TR)
open import library.TablePos using (asRow)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (HotsLive; Admits)
open import library.TableFair using (Fair)
open import sobs.proof.common.TableEnv using (EnvR; Heard; lw; lw*; Out; RestAt; maps)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.MergeHeld using (false-if)

module LaneCorr {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (lv : ∀ N ⦃ _ : OkAt Sp N ⦄ → HotsLive (maps env) N) where
    open Parts Os Ls Lc lv

    module _ {N} (R : LaneRec N) ⦃ o : OkAt (LaneRec.Sl R) N ⦄ where
      private
        module RL = Rel (Out.rel (LaneRec.lane R))
        module C = Corr (RL.corr N)

      -- A skip's put, and a pin's, as the joiners read them.
      skip-put : ∀ {k l e*} → TR (LaneRec.tab R) k skip → RL.Put N k l → TR (LaneRec.tab* R) l e* → lPut R k l
      skip-put x pu y =
        pu , (_ , y , λ x′ → ⊥-elim (sp (RL.func x x′)))
           , false-if (λ h → en (RL.func x (endAt-E (LaneRec.tab R) h))) , λ x₁ → inj₁ (RL.func x₁ x)
        where
          sp : ∀ {r} → _≡_ {A = Ev B} skip (pin r) → ⊥
          sp ()
          en : _≡_ {A = Ev B} skip end → ⊥
          en ()

      pin-put : ∀ {k r l p′} → TR (LaneRec.tab R) k (pin r) → RL.Put N k l → TR (LaneRec.tab* R) l (pin p′) → lPut R k l
      pin-put x pu y =
        pu , (_ , y , λ _ → _ , refl)
           , false-if (λ h → en (RL.func x (endAt-E (LaneRec.tab R) h))) , λ x₁ → inj₂ (_ , RL.func x₁ x)
        where
          en : ∀ {r} → _≡_ {A = Ev B} (pin r) end → ⊥
          en ()

      put-at : ∀ {k e} → TR (LaneRec.tab R) k e → e ≡ skip → C.PutAt k
             → (Σ Pos λ l → Σ _ λ e′ → TR (LaneRec.tab* R) l e′ × lPut R k l) × C.Homed k
      put-at x refl ((l , e* , y , pu) , hm) = (l , e* , y , skip-put x pu y) , hm

      row-at : ∀ {k e} → TR (LaneRec.tab R) k e → (C.Imaged k e × ¬ RL.Late N k) ⊎ (e ≡ skip × RL.Late N k × C.PutAt k)
             → (C.Imaged k e × ¬ RL.Late N k) ⊎ (e ≡ skip × RL.Late N k × (Σ Pos λ l → Σ _ λ e′ → TR (LaneRec.tab* R) l e′ × lPut R k l) × C.Homed k)
      row-at x (inj₁ im)              = inj₁ im
      row-at x (inj₂ (eq , lt , pa)) = inj₂ (eq , lt , put-at x eq pa)

      place-at : ∀ {m} {Z : Set} → Z ⊎ RL.Hd N m → Z ⊎ Heard ρι ρ* N m
      place-at (inj₁ z) = inj₁ z
      place-at (inj₂ h) = inj₂ (Out.hears (LaneRec.lane R) h)

      lane-corr : Corr {B} (LaneRec.st R) (LaneRec.stE R) (lφ R) (lPut R) (RL.Late N) (Heard ρι ρ* N) (TR (LaneRec.tab R)) (TR (LaneRec.tab* R))
      lane-corr = record
        { row→ = λ x un → row-at x (C.row→ x un)
        ; late-put = λ lt x → let (eq , pa) = C.late-put lt x in eq , put-at x eq pa
        ; pin→ = λ x → let ((l , p′ , y , pu , cd) , hm) = C.pin→ x in (l , p′ , y , pin-put x pu y , cd) , hm
        ; put-before = λ x pu → C.put-before x (proj₁ pu)
        ; put-mute = λ x pu → C.put-mute x (proj₁ pu)
        ; pin-before = λ x pu → C.pin-before x (proj₁ pu)
        ; shown← = C.shown← ; place = λ {m} y lv → place-at {m} (C.place y lv)
        ; mono = C.mono ; inst = C.inst ; home = C.home }

      -- What is fair to the lane, its pin's connect bounds.
      lane-pin-fair : ∀ {k r} (x : TR (LaneRec.tab R) k (pin r)) {u u*}
                    → Fair (maps env) ρ N (LaneRec.st R) (LaneRec.stE R) asRow u u*
                    → u* ≺ proj₁ (proj₂ (proj₁ (Corr.pin→ lane-corr x))) → u ≺ r
      lane-pin-fair x F lt = RestAt.pin-fair (Out.rest (LaneRec.lane R)) N F x (proj₁ (proj₂ (proj₂ (proj₂ pl)))) (proj₁ (proj₂ (proj₂ pl))) lt
        where pl = proj₁ (C.pin→ x)
