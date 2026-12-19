{-# OPTIONS --guardedness #-}

-- THE SWITCH'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableSwitch where

open import Data.Bool using (T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.Maybe using (just; nothing; maybe)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (does; Dec)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; skip; out; end; At; Superseded; module ExhaustOn)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (module Cuts; free; held)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.CutParts using (ex-tr→; ex-tr←; sw-tr→; sw-tr←)
open import simultaneous.CorrPlace using (module PlaceBy)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-trans)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.Attribution using (Shown; One)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Readings using (instantOf)
open JoinBd using (outerB; laneB; laneH)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; values; afterL; module BoundedL; module Order)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Stable; across-of; steady-of)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import denotation.Up using (up)
open import simultaneous.TableEnv using (Ren; got-ok; pin-ok; after-ok; pin-after-ok; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; den;
  Admits; SameBd; same-bd; Out; RestAt)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_)
open import denotation.EmissionSet using (DenEnv; Den)
import denotation.EmissionSet as ES
open import denotation.Laws.Cut using (capprox)
open import simultaneous.TableFlat using (module Flat; module Vals)
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- What the plain joiners run, the same in every environment.

module Switching {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JR = JoinRest n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open JR using (module JH)
  open JH using () renaming (module MCo to MO)

  ----------------------------------------------------------------------
  -- THE SWITCH: every value's lane subscribed under its row, its rows
  -- shown only before the next value's row; its correspondence is the
  -- merge's assembly over every lane, a lane cut off where the next
  -- value arrives (`MergeCorr.Joiners.Joiner`).
  module SwitchTab {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    module B = MO.Joiners Os Ls Lc al lk

    SOff SOff* : ℕ → Pos → Pos → Set
    SOff  N = Superseded (B.oM N)
    SOff* N = Superseded (B.oM* N)

    module SJ  = JoinJ B.oM B.LM (λ _ _ → ⊤) SOff
    module SJ* = JoinJ B.oM* B.LM* (λ _ _ → ⊤) SOff*

    -- WHAT THE SWITCH OWES ITS JOINER: its end decided on both sides, a
    -- pin's lane uncut where the pin's row is, and a lane cut off at a
    -- row exactly where its elaboration is at the row's image.
    postulate
      sw-done?  : ∀ N c → Dec (SJ.J.Done N c)
      sw-done*? : ∀ N c → Dec (SJ*.J.Done N c)
      sw-off-inside  : ∀ N {q a k r} → B.oM N q (out a) → B.LM a (q ⊕ [ ix 1 ]) N k (pin r) → T (inside r k) → ¬ SOff N q r → ¬ SOff N q k
      sw-off*-inside : ∀ N {q* a* m r} → B.oM* N q* (out a*) → B.LM* a* (q* ⊕ [ ix 1 ]) N m (pin r) → T (inside r m) → ¬ SOff* N q* r → ¬ SOff* N q* m
      sw-img-on  : ∀ N {q a k e} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
                 → ¬ SOff N q k → ¬ SOff* N (B.val* N q) (B.lφ (B.RC N xo) k)
      sw-put-on  : ∀ N {q a k e l} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
                 → ¬ SOff N q k → B.lPut (B.RC N xo) k l → ¬ SOff* N (B.val* N q) l
      sw-on←     : ∀ N {q a k e m} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
                 → B.lφ (B.RC N xo) k ≼ m → ¬ SOff* N (B.val* N q) m → ¬ SOff N q k
      sw-lead-on : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
                 → Corr.Leads (lane-corr (B.RC N xo) ⦃ LaneRec.ok (B.RC N xo) ⦄) k → instantOf (B.lφ (B.RC N xo) k) ≡ instantOf m → ¬ SOff* N (B.val* N q) m → ¬ SOff N q k

    -- THE SWITCH'S END, at its outer's end and at a lane's, the image's.
    postulate
      sw-done-src  : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → B.oM N c end → SJ.J.Done N c ⇔ SJ*.J.Done N (B.srcφ N c)
      sw-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                   → SJ.J.Done N c ⇔ SJ*.J.Done N (B.lφ (B.RC N xo) c)

    swJ : B.Joiner
    swJ = record
      { op = switchᶠ ; Runs = λ _ _ → ⊤ ; Off = SOff ; Runs* = λ _ _ → ⊤ ; Off* = SOff*
      ; tr→ = λ {N} x → sw-tr→ n f s uρ p {N} x
      ; tr← = λ {N} j → sw-tr← n f s uρ p {N} j
      ; tr*→ = λ {N} y → sw-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y
      ; tr*← = λ {N} j → sw-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j
      ; done? = sw-done? ; done*? = sw-done*? ; runs→ = λ _ _ _ → tt ; runs← = λ _ _ _ → tt
      ; off-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) le → q′ , a′ , x , l₁ , ≺-≼-≺ {q′} {k} {k′} l₂ le }
      ; off-inside = sw-off-inside ; off*-inside = sw-off*-inside
      ; img-on = λ N xo _ → sw-img-on N xo ; put-on = λ N xo _ → sw-put-on N xo
      ; on← = λ N xo _ → sw-on← N xo ; lead-on = λ N xo _ → sw-lead-on N xo }

    module HS = JH.Base Os Ls Lc al lk swJ

    -- WHAT THE SWITCH OWES ITS HANGS: a lane cut alike at a pair of
    -- boundaries no join row lies over; its end alike in two cuts
    -- agreeing up to it; and a lane's row uncut, and its lane clear, in a
    -- shallower cut before which its image or placement lies.
    postulate
      sw-cut→ : ∀ N {q a z z*} → B.oM N q (out a) → HS.JP.IJ.Between N z z* → (∀ {y e} → HS.JP.J.JoinT N y e → ¬ y ⊑ z)
              → (∀ {y e} → HS.JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ SOff N q z → ¬ SOff* N (HS.φo N q) z*
      sw-cut← : ∀ N {q a z z*} → B.oM N q (out a) → HS.JP.IJ.Between N z z* → (∀ {y e} → HS.JP.J.JoinT N y e → ¬ y ⊑ z)
              → (∀ {y e} → HS.JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ SOff* N (HS.φo N q) z* → ¬ SOff N q z
      sw-done*-agree : ∀ {N N′ z} → N ≤ N′ → HS.CQ N z → (HS.MJ*.J.Done N z → HS.MJ*.J.Done N′ z) × (HS.MJ*.J.Done N′ z → HS.MJ*.J.Done N z)
      sw-lane-clear : ∀ {N N′ q a k e m z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : B.oM N q (out a)) (xo′ : B.oM N′ q (out a)) → HS.st* N q ≡ HS.st* N′ q
                    → B.LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → ¬ SOff N′ q m → m ≼ k
                    → (z ≡ Rel.φ (Out.rel (HS.LaneRec.lane (B.RC N′ xo′))) N′ k ⊎ Rel.Put (Out.rel (HS.LaneRec.lane (B.RC N′ xo′))) N′ k z) → HS.CQ N z
                    → ¬ SOff N q m × HS.LaneClear N N′ xo′ z

    swH : HS.Hangs
    swH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ { _ {_} {k} {k′} (q′ , a′ , x , l₁ , l₂) lt → q′ , a′ , x , l₁ , ≺-trans {q′} {k} {k′} l₂ lt }
      ; cut→ = λ N {q} {a} {z} {z*} → sw-cut→ N {q} {a} {z} {z*} ; cut← = λ N {q} {a} {z} {z*} → sw-cut← N {q} {a} {z} {z*}
      ; done-src = λ N {c} → sw-done-src N {c} ; done-lane = λ N {q} {a} {c} → sw-done-lane N {q} {a} {c}
      ; done*-agree = λ {N} {N′} {z} → sw-done*-agree {N} {N′} {z}
      ; lane-clear = λ le xo xo′ st≡ y ly _ nc mk zz cl → tt , sw-lane-clear le xo xo′ st≡ y ly nc mk zz cl }

  -- The switch's core with its order facts, by the joiner's assembly.
  switch-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
               → JR.Joined switchᶠ Sp
  switch-joined Os Ls Lc al lk = JR.RestBy.joined Os Ls Lc al lk (SwitchTab.swJ Os Ls Lc al lk) (SwitchTab.swH Os Ls Lc al lk)
