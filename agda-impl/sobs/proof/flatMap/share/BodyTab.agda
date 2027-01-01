{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S BODY'S LAYER: the lanes' flatMap's record read against the
-- body, which shows the same rows where they are and adds only hidden
-- ones, each beside a row the lanes' flatMap shows (`sobs.proof.flatMap.share.BodyRows`).
-- The map, the puts and the late rows are the lanes' flatMap's, a put
-- carrying the row it is on; the body hangs where the lanes' flatMap does
-- (`body-keeps`, `body-only`).
module sobs.proof.flatMap.share.BodyTab where

open import Data.Bool using (true; false)
open import Data.List using (_∷_; [])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂) renaming (map₁ to ⊎-map₁)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Unpinned; out; pin; _≼_)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; upto)
import quickcheck.Tabled as Tb
open import library.Attribution using (Live; One; Shown)
open import sobs.proof.flatMap.share.BodyRows using (module BodyRows)
open import library.Horizon using (Tag; free; held; module Cuts)
open import library.HorizonCorr using (module Inter; module Wrap; module SubX; Own; OwnPut; pw-sub)
open import library.HorizonTree using (bd)
open import library.HorizonJoin using (module JoinBd)
open import sobs.implementation.InstEmit using (valuesOf)
open import library.MarkRows using (OnRow)
open import sobs.proof.common.LayerGrow using (corr-grow; corr-rows; PlacedRow; re-anchor)
open import library.Listing using (UncutEnv)
open import library.ListTR using (of2; o₀; o₁)
open import sobs.proof.common.PlaceNear using (near)
open import library.Readings using (instantOf)
open import sobs.proof.flatMap.SrcSeen using (SrcSeen; Carried; fewer)
open import sobs.proof.common.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel; Stable)
open import library.TableDen using (Admits; Aligned; dbd)
open import sobs.proof.common.TableEnv using (Heard; heard-in; EnvR; maps; lw; lw*; Out; RestAt)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.RelParts using (Parts)
open import sobs.proof.flatMap.TableFlat using (module Flat; ≼-ˡ)
open import library.TableKit using (TR)
open import sobs.proof.flatMap.TableLayers using (module Layers; tbd)
open import library.TablePos using (Alike; alike; cut-put; inst-ˡ)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import sobs.proof.common.TableSide using (tab-side)

------------------------------------------------------------------------
-- A join's hangs, its outer's or a value's lane's

j-view : ∀ {A : Set} {o : EmissionSet A} {Runs Cut′ Bdo BdL b g} → JoinBd.JBd o Runs Cut′ Bdo BdL b g
       → Bdo b g ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × Runs q × BdL q a b g
j-view (JoinBd.outerB x)      = inj₁ x
j-view (JoinBd.laneB x r y _) = inj₂ (_ , _ , x , r , y)
j-view (JoinBd.laneH x r y _) = inj₂ (_ , _ , x , r , y)

j-mk : ∀ {A : Set} {o : EmissionSet A} {Runs : Pos → Set} {Cut′ : Pos → Pos → Set} {Bdo BdL q a b g} → o q (out a) → Runs q → BdL q a b g → (∀ z → ¬ Cut′ q z)
     → JoinBd.JBd o Runs Cut′ Bdo BdL b g
j-mk {g = free}   x r y nc = JoinBd.laneB x r y (nc _)
j-mk {g = held _} x r y nc = JoinBd.laneH x r y (nc _)

module BodyTab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*
  open Layers n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (core-rel; core-order; core-src; core-hears)
  open BodyRows n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* op using (CoreQ; BodQ; core-body; body-view; body-core; core-near)

  ----------------------------------------------------------------------
  -- WHERE THE BODY HANGS: where the lanes' flatMap does, the begins
  -- hanging where the shared hot does, which that flatMap reads too.

  bod-bd* : ℕ → Pos → Tag → Set
  bod-bd* = tbd n (body op) {ρ*h} uρ*h Dh c₃

  -- The shared hot's hangs are the lanes' flatMap's.
  outer-core : ∀ op′ {N b g} → dbd Dh (here refl) N b g → jbd* op′ N b g
  outer-core (mergeᶠ nothing)  x = JoinBd.outerB (JoinBd.outerB x)
  outer-core (mergeᶠ (just _)) x = JoinBd.outerB (JoinBd.outerB x)
  outer-core switchᶠ           x = JoinBd.outerB (JoinBd.outerB x)
  outer-core exhaustᶠ          x = JoinBd.outerB (JoinBd.outerB x)

  body-keeps : ∀ {N b g} → jbd* op N b g → bod-bd* N b g
  body-keeps {N} {b} {g} y = j-mk (Equivalence.from (of2 (3 + N) n true false c₃) o₁) tt
    (subst (λ o → bd n o ρ*h uρ*h (dbd Dh) c₁ N b g) (sym (out-flat op)) y) (λ _ ())

  body-only : ∀ {N b g} → bod-bd* N b g → jbd* op N b g
  body-only {N} {b} {g} x with j-view x
  ... | inj₁ ()
  ... | inj₂ (_ , _ , v , _ , y) with Equivalence.to (of2 (3 + N) n true false c₃) v
  ...   | o₁ = subst (λ o → bd n o ρ*h uρ*h (dbd Dh) c₁ N b g) (out-flat op) y
  ...   | o₀ with j-view (subst (λ o → bd n o ρ*h uρ*h (dbd Dh) c₂ N b g) (out-begins op) y)
  ...     | inj₁ h = outer-core op h
  ...     | inj₂ (_ , _ , _ , _ , ())

  ----------------------------------------------------------------------
  -- The record

  module Of {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) CoreQ (jbd op) (jbd* op) p c₁
    R = core-rel op Os Ls Lc al lk

    Put′ : ℕ → Pos → Pos → Set
    Put′ N = OnRow (Rel.Put R N) (TR (CoreQ N))

    Late′ : ℕ → Pos → Set
    Late′ = Rel.Late R

    -- The lanes' flatMap's correspondence, grown by the body's hidden
    -- rows.
    bod-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₃ (Rel.φ R N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (Pd op N)) (TR (BodQ N))
    bod-corr N = corr-grow ins core-body grow C
      where
        C = corr-rows (core-hears op Os Ls Lc al lk) (Rel.corr R N)

        ins : instantOf c₃ ≡ instantOf c₁
        ins = sym (inst-ˡ c₃ (ix 1 ∷ ix 1 ∷ []))

        grow : ∀ {m e′} → TR (BodQ N) m e′
             → TR (CoreQ N) m e′ ⊎ (¬ Shown (One valuesOf) e′ × (Live (TR (CoreQ N)) m → PlacedRow c₃ (Rel.φ R N) (Late′ N) (TR (Pd op N)) (TR (CoreQ N)) m ⊎ Heard ρι ρ* N m))
        grow {m} y with body-view y
        ... | inj₁ y′             = inj₁ y′
        ... | inj₂ (hd , inj₁ eq) = inj₂ (hd , λ _ → inj₁ (inj₁ eq))
        ... | inj₂ (hd , inj₂ b)  = inj₂ (hd , λ lv → let (l , i , nr) = core-near N {m} b in
                ⊎-map₁ (re-anchor {s* = c₁} {s*′ = c₃} {φ = Rel.φ R N} {Late = Late′ N} {L = TR (Pd op N)} {L* = TR (CoreQ N)} ins {m = m})
                  (near C (heard-in ρι ρ*) {m} {l} lv i nr))

    -- What the lanes' flatMap's boundaries clear, the body's do.
    core-cl : ∀ {N z} → Cuts.Clear (λ M → TR (BodQ M)) bod-bd* N z → Cuts.Clear (λ M → TR (CoreQ M)) (jbd* op) N z
    core-cl cl b = cl (body-keeps b)

    bod-stable : Stable Sp (λ N → TR (Pd op N)) (λ N → TR (BodQ N)) (Rel.φ R) Put′ Late′ (jbd op) bod-bd*
    bod-stable = record
      { pull = λ {N} {N′} {k} le x un nl cl → Stable.pull St le x un nl (core-cl {N} {Rel.φ R N′ k} cl)
      ; put-pull = λ {N} {N′} {k} {e} {l} le x (pu , e* , y) cl →
          let (x₀ , pu₀ , lt) = Stable.put-pull St {l = l} le x pu (core-cl {N} {l} cl)
          in x₀ , (pu₀ , e* , proj₂ (upto (Cuts.Bounded.fwd Bb {N} {l} (core-cl {N} {l} cl) le) (≼-refl {l})) y) , lt
      ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} le x (pu , _ , y) z cl cl* hc* →
          let z′ = body-core y z
              cl₀ = core-cl {N} {r*} cl*
              (x₀ , pu₀) = Stable.pin-pull St le x pu z′ cl cl₀ (λ b → hc* (body-keeps b))
          in x₀ , (pu₀ , pin r* , proj₂ (Cuts.Bounded.fwd-pin Bb {N} {r*} {l} cl₀ (λ b → hc* (body-keeps b)) le (≼-refl {l})) z′) }
      where
        St = Rel.stable R
        Bb = Rel.bounded* R

    bod-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (bod-bd* N)
    bod-bcorr N = Wrap.corr (Own (TR (Pd op N)) (Late′ N)) (Rel.φ R N) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (OwnPut (TR (Pd op N)) (Put′ N))
      (jbd op N) (jbd* op N) (bod-bd* N) (Rel.bcorr R N)
      (λ _ bd* _ → body-keeps bd*) (λ {b} {g} y → g , body-only y , inj₁ refl) (λ _ _ → (λ x → x) , (λ x → x)) (λ _ _ → (λ x → x) , (λ x → x))
      (λ _ pw → pw-sub (λ (x , pu , _) → x , pu) pw)

    bod-after : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → c₃ ≼ Rel.φ R N k
    bod-after {N} {k} x u nl = ≼-trans {c₃} {c₁} {Rel.φ R N k} (≼-ˡ c₃ (ix 1 ∷ ix 1 ∷ [])) (Rel.after-φ R x u nl)

    rel′ : Rel Sp (Pd op) BodQ (jbd op) bod-bd* p c₃
    rel′ = record
      { φ = Rel.φ R ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = bod-corr ; side = Rel.side R ; side* = tab-side n (body op) ρ*h uρ*h Dh c₃ ad₃
      ; bcorr = bod-bcorr ; after-φ = bod-after ; stable = bod-stable }

    --------------------------------------------------------------------
    -- Its order facts, the lanes' flatMap's

    private
      Rs : RestAt (maps env) ρ p p* R
      Rs = core-order op Os Ls Lc al lk

    -- The pairs cut alike, ordering the source's pins too.
    carried : ∀ N ⦃ _ : OkAt Sp N ⦄ → Carried (maps env) ρ p p* rel′ (Out.rel Os) N
    carried N = SubX.restrict (λ r → r) (λ { (inj₁ (x , pu , _)) → inj₁ (x , pu) ; (inj₂ x) → inj₂ x }) (λ b → b) (λ b → b) body-keeps body-only
      (Inter.weakenX _ _ _ _ _ proj₁ (SrcSeen.bcorr-end (core-src op Os Ls Lc al lk) N))

    on-rows : ∀ N {w w* Keep} → Parts (maps env) ρ R N w w* Keep → Parts (maps env) ρ rel′ N w w* Keep
    on-rows N (rs , ps) = rs , λ zs zs* x (pu , _) → ps zs zs* x pu

    order : RestAt (maps env) ρ p p* rel′
    order = record
      { linked = RestAt.linked Rs
      ; cuts = RestAt.cuts Rs
      ; seen = λ N ⦃ ok ⦄ al′ ct qp → let A = RestAt.seen Rs N ⦃ ok ⦄ al′ ct qp in
          alike (Alike.cut A) (λ x ((pu , _ , z) , e′ , y) → Alike.cut-put A x (pu , e′ , body-core z y)) (λ {k} {e} {v} {ys} → Alike.lane A {k} {e} {v} {ys})
      ; bcorr-env = λ N ⦃ ok ⦄ → fewer (carried N ⦃ ok ⦄)
      ; apart = RestAt.apart Rs
      ; put-apart = λ N ⦃ ok ⦄ x (pu , _) → RestAt.put-apart Rs N ⦃ ok ⦄ x pu
      ; put-past = λ N ⦃ ok ⦄ x sh nl x′ ((pu , _ , z) , e′ , y) lt → RestAt.put-past Rs N ⦃ ok ⦄ x sh nl x′ (pu , e′ , body-core z y) lt
      ; twin = RestAt.twin Rs
      ; put-ahead = λ N ⦃ ok ⦄ F x (pu , _) → RestAt.put-ahead Rs N ⦃ ok ⦄ F x pu
      ; put-twin = λ N ⦃ ok ⦄ x nw (pu , _) → RestAt.put-twin Rs N ⦃ ok ⦄ x nw pu
      ; put-to = λ N ⦃ ok ⦄ ec F x (pu , _) → RestAt.put-to Rs N ⦃ ok ⦄ ec F x pu
      ; put-from = λ N ⦃ ok ⦄ w ec F x (pu , _) → RestAt.put-from Rs N ⦃ ok ⦄ w ec F x pu
      ; pin-fair = λ N ⦃ ok ⦄ F x (pu , _ , z) y lt → RestAt.pin-fair Rs N ⦃ ok ⦄ F x pu (body-core z y) lt
      ; fair-below = λ N ⦃ ok ⦄ x un nl l ls l* ls* → on-rows N (RestAt.fair-below Rs N ⦃ ok ⦄ x un nl l ls l* ls*)
      ; fair-apart = λ N ⦃ ok ⦄ gd → on-rows N (RestAt.fair-apart Rs N ⦃ ok ⦄ gd)
      ; pin-own = λ N ⦃ ok ⦄ xy un nl x (pu , _ , z) y lt → RestAt.pin-own Rs N ⦃ ok ⦄ xy un nl x pu (body-core z y) lt
      ; own-seat = RestAt.own-seat Rs
      ; put-roots = λ N ⦃ ok ⦄ x un nl x′ (pu , _) → RestAt.put-roots Rs N ⦃ ok ⦄ x un nl x′ pu }
