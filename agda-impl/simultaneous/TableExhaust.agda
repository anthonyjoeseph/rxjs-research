{-# OPTIONS --guardedness #-}

-- THE EXHAUST'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableExhaust where

open import Data.List using ([_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; [_,_]′)
open import Data.Empty using (⊥)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec)

open import Tree using (Obs; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; out; end; At; module ExhaustOn)
open import simultaneous.Horizon using (free; held)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.CutParts using (ex-tr→; ex-tr←)
open JoinBd using (outerB; laneB; laneH)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.TableEnv using (Ren; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; Admits; Out)
open JoinBd using (outerB; laneB; laneH)


import denotation.EmissionSet as ES
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- What the plain joiners run, the same in every environment.

module Exhausting {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JR = JoinRest n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open JR using (module JH)
  open JH using () renaming (module MCo to MO)

  ----------------------------------------------------------------------
  -- THE EXHAUST: every value's lane subscribed under its row, run only
  -- when the last run has ended; its correspondence is the merge's
  -- assembly over every lane, a lane running as its run says.
  module ExhaustTab {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

    module B = MO.Joiners Os Ls Lc al lk

    XRun XRun* : ℕ → Pos → Set
    XRun  N = ExhaustOn.Run (At (λ a q → B.LM a q N)) (B.oM N)
    XRun* N = ExhaustOn.Run (At (λ a q → B.LM* a q N)) (B.oM* N)

    module XJ  = JoinJ B.oM B.LM XRun (λ _ _ _ → ⊥)
    module XJ* = JoinJ B.oM* B.LM* XRun* (λ _ _ _ → ⊥)

    -- WHAT THE EXHAUST OWES ITS JOINER: its end decided on both sides,
    -- and a value's lane run exactly where its elaboration's is.
    postulate
      ex-done?  : ∀ N c → Dec (XJ.J.Done N c)
      ex-done*? : ∀ N c → Dec (XJ*.J.Done N c)
      ex-runs→ : ∀ N {q a} → B.oM N q (out a) → XRun N q → XRun* N (B.val* N q)
      ex-runs← : ∀ N {q a} → B.oM N q (out a) → XRun* N (B.val* N q) → XRun N q

    -- THE EXHAUST'S END, at its outer's end and at a lane's, the image's.
    postulate
      ex-done-src  : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → B.oM N c end → XJ.J.Done N c ⇔ XJ*.J.Done N (B.srcφ N c)
      ex-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                   → XJ.J.Done N c ⇔ XJ*.J.Done N (B.lφ (B.RC N xo) c)

    exJ : B.Joiner
    exJ = record
      { op = exhaustᶠ ; Runs = XRun ; Off = λ _ _ _ → ⊥ ; Runs* = XRun* ; Off* = λ _ _ _ → ⊥
      ; tr→ = λ {N} x → ex-tr→ n f s uρ p {N} x
      ; tr← = λ {N} j → ex-tr← n f s uρ p {N} j
      ; tr*→ = λ {N} y → ex-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y
      ; tr*← = λ {N} j → ex-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j
      ; done? = ex-done? ; done*? = ex-done*? ; runs→ = ex-runs→ ; runs← = ex-runs←
      ; off-up = λ { _ () } ; off-inside = λ { _ _ _ _ _ () }
      ; off*-inside = λ { _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ () }
      ; lead-on = λ { _ _ _ _ _ _ _ _ () } }

    module HX = JH.Base Os Ls Lc al lk exJ

    -- WHAT THE EXHAUST OWES ITS HANGS: its end alike in two cuts
    -- agreeing up to it, and a lane's row run in a shallower cut before
    -- which its image or placement lies.
    postulate
      ex-done*-agree : ∀ {N N′ z} → N ≤ N′ → HX.CQ N z → (HX.MJ*.J.Done N z → HX.MJ*.J.Done N′ z) × (HX.MJ*.J.Done N′ z → HX.MJ*.J.Done N z)
      ex-runs-pull : ∀ {N N′ q a k e z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : B.oM N q (out a)) (xo′ : B.oM N′ q (out a)) → HX.st* N q ≡ HX.st* N′ q
                   → B.LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → XRun N′ q
                   → (z ≡ Rel.φ (Out.rel (HX.LaneRec.lane (B.RC N′ xo′))) N′ k ⊎ Rel.Put (Out.rel (HX.LaneRec.lane (B.RC N′ xo′))) N′ k z) → HX.CQ N z
                   → XRun N q

    -- A running lane's elaborated boundaries are the exhaust's.
    ex-lb : ∀ {N q* a b g} → B.oM* N q* (out a) → XRun* N q* → HX.BdLM* N q* a b g → jbd* exhaustᶠ N b g
    ex-lb {g = free}   x r y = laneB x r y (λ ())
    ex-lb {g = held _} x r y = laneH x r y (λ ())

    exH : HX.Hangs
    exH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ _ ()
      ; cut→ = λ N _ _ _ _ _ () ; cut← = λ N _ _ _ _ _ ()
      ; done-src = λ N {c} → ex-done-src N {c} ; done-lane = λ N {q} {a} {c} → ex-done-lane N {q} {a} {c}
      ; done*-agree = λ {N} {N′} {z} → ex-done*-agree {N} {N′} {z}
      ; lane-clear = λ {N} {N′} {q} {a} {k} {e} {m} {z} le xo xo′ st≡ y ly rn′ _ _ zz cl →
          let rn = ex-runs-pull le xo xo′ st≡ y ly rn′ zz cl
          in rn , (λ ()) , HX.lane-clear-by {N} {N′} {q} {a} {z} xo xo′ st≡ (λ {b} {g} y* → ex-lb (HX.each-row xo) (ex-runs→ N xo rn) y*) cl }

  -- The exhaust's core with its order facts, by the joiner's assembly.
  exhaust-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
               → JR.Joined exhaustᶠ Sp
  exhaust-joined Os Ls Lc al lk = JR.RestBy.joined Os Ls Lc al lk (ExhaustTab.exJ Os Ls Lc al lk) (ExhaustTab.exH Os Ls Lc al lk)
