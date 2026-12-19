{-# OPTIONS --guardedness #-}

-- THE EXHAUST'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableExhaust where

open import Data.List using ([_]; [])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)
open import Relation.Nullary using (Dec; ¬_)

open import Tree using (Obs; exhaustᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; _≼_; Ev; out; end; Unpinned; At; module ExhaustOn)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-refl; ≺→≼; ≼-≺-≺)
open import simultaneous.Horizon using (free; held)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.CutParts using (ex-tr→; ex-tr←)
open JoinBd using (outerB; laneB; laneH)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.TableEnv using (Ren; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; Admits; Out; RestAt; Twin; twin-sym; twin-ext; rel-twin)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec)

import denotation.EmissionSet as ES
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- A run's facts, whatever its lanes: its current value and its last run
-- value are values, the last at or before the current.
module CurFacts {A B : Set} (Lane : Pos → A → ES.EmissionSet B) (o : ES.EmissionSet A) where
  open ExhaustOn Lane o

  cur-val : ∀ {q₁ q} → Cur q₁ q → Σ A λ a → o q₁ (out a)
  cur-val (cur₀ x _)           = _ , x
  cur-val (run _ _ _ _ x₂ _ _) = _ , x₂
  cur-val (drop _ _ _ x₂ _ _)  = _ , x₂

  cur-last : ∀ {q₁ q} → Cur q₁ q → Σ A λ a → o q (out a)
  cur-last (cur₀ x _)           = _ , x
  cur-last (run _ _ _ _ x₂ _ _) = _ , x₂
  cur-last (drop _ x _ _ _ _)   = _ , x

  cur-le : ∀ {q₁ q} → Cur q₁ q → q ≼ q₁
  cur-le {q₁} (cur₀ _ _)                          = ≼-refl {q₁}
  cur-le {q₁} (run _ _ _ _ _ _ _)                 = ≼-refl {q₁}
  cur-le (drop {q₁} {q} {_} {q₂} cr _ _ _ lt _) = ≺→≼ {q} {q₂} (≼-≺-≺ {q} {q₁} {q₂} (cur-le cr) lt)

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
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr; lZs; lφ-ˡ)

    module B = MO.Joiners Os Ls Lc al lk

    module XO  (N : ℕ) = ExhaustOn (At (λ a q → B.LM a q N)) (B.oM N)
    module XO* (N : ℕ) = ExhaustOn (At (λ a q → B.LM* a q N)) (B.oM* N)

    XRun XRun* : ℕ → Pos → Set
    XRun  N = ExhaustOn.Run (At (λ a q → B.LM a q N)) (B.oM N)
    XRun* N = ExhaustOn.Run (At (λ a q → B.LM* a q N)) (B.oM* N)

    module XJ  = JoinJ B.oM B.LM XRun (λ _ _ _ → ⊥)
    module XJ* = JoinJ B.oM* B.LM* XRun* (λ _ _ _ → ⊥)

    -- WHAT THE EXHAUST OWES ITS JOINER: its end decided on both sides.
    postulate
      ex-done?  : ∀ N c → Dec (XJ.J.Done N c)
      ex-done*? : ∀ N c → Dec (XJ*.J.Done N c)

    ----------------------------------------------------------------------
    -- A VALUE'S LANE RUNS EXACTLY WHERE ITS ELABORATION'S DOES.  The
    -- exhaust's run is decided value by value, by where the last run
    -- lane ended against the next value; the elaboration's values are
    -- the plain ones' images (`each-row`, `mg-val←`) ordered as they are
    -- (`rel-twin`), a lane's end and its image are each other's
    -- (`lane-end*`, `Corr.shown←`), and a lane's end orders against
    -- another value as its image does (`below`, `RestAt.twin`): the
    -- merge's facts, which no joiner field enters.
    module PB = MO.PartsBy Os Ls Lc al lk B.mergeJ
    module PO = MO.PartsOrd Os Ls Lc al lk
    module CF  (N : ℕ) = CurFacts (At (λ a q → B.LM a q N)) (B.oM N)
    module CF* (N : ℕ) = CurFacts (At (λ a q → B.LM* a q N)) (B.oM* N)

    vz : L.List Label
    vz = sub c₁ L.∷ ix 1 L.∷ ix 0 L.∷ L.[]

    -- Two values order as their images.
    val-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → B.oM N q (out a) → B.oM N q′ (out a′) → ¬ q ≡ q′ → Twin q (B.val* N q) q′ (B.val* N q′)
    val-twin N xo xo′ ne =
      twin-ext [] vz [] vz (rel-twin (Out.rest Os) N xo xo′ tt tt (nl-ev (B.RO.corr N) xo (λ ())) (nl-ev (B.RO.corr N) xo′ (λ ())) ne)

    val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → B.oM N q (out a) → B.oM N q′ (out a′) → (q ≺ q′ ⇔ B.val* N q ≺ B.val* N q′)
    val≺ N {q} {q′ = q′} xo xo′ = dec (q ≟ᵖ q′) same-v (λ ne → proj₁ (val-twin N xo xo′ ne))
      where
        same-v : q ≡ q′ → (q ≺ q′ ⇔ B.val* N q ≺ B.val* N q′)
        same-v refl = mk⇔ (λ lt → ⊥-elim (≺-irrefl {q} lt)) (λ lt → ⊥-elim (≺-irrefl {B.val* N q} lt))

    val-inj : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → B.oM N q (out a) → B.oM N q′ (out a′) → B.val* N q ≡ B.val* N q′ → q ≡ q′
    val-inj N {q} {q′ = q′} xo xo′ eq = dec (q ≟ᵖ q′) (λ e → e) (λ ne → ⊥-elim (apart (val-twin N xo xo′ ne)))
      where
        apart : Twin q (B.val* N q) q′ (B.val* N q′) → ⊥
        apart (_ , _ , _ , _ , na , _) = na (subst (B.val* N q ⊑_) eq (⊑-refl (B.val* N q)))

    -- A run's last value lies before the next value.
    ne-last : ∀ N {q₁ q q₂} → XO.Cur N q₁ q → q₁ ≺ q₂ → ¬ q₂ ≡ q
    ne-last N {q₁} {q} {q₂} cr lt eq = ≺-irrefl {q} (subst (q ≺_) eq (≼-≺-≺ {q} {q₁} {q₂} (CF.cur-le N cr) lt))

    next→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q₂ a₂} → B.oM N q₁ (out a₁) → B.oM N q₂ (out a₂)
          → ES.Values.Next (B.oM N) q₁ q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂)
    next→ N xo₁ xo₂ nx x* lt* lt₂ with B.mg-val← N x*
    ... | _ , _ , xk , refl = nx xk (Equivalence.from (val≺ N xo₁ xk) lt*) (Equivalence.from (val≺ N xk xo₂) lt₂)

    next← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q₂ a₂} → B.oM N q₁ (out a₁) → B.oM N q₂ (out a₂)
          → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → ES.Values.Next (B.oM N) q₁ q₂
    next← N xo₁ xo₂ nx* xk lt lt₂ = nx* (B.each-row xk) (Equivalence.to (val≺ N xo₁ xk) lt) (Equivalence.to (val≺ N xk xo₂) lt₂)

    -- A lane's end, another value, and their images.
    end-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c q₂ a₂} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N c end → B.oM N q₂ (out a₂) → ¬ q₂ ≡ q
             → Twin c (B.lφ (B.RC N xo) c) q₂ (B.val* N q₂)
    end-twin N {q} {c = c} {q₂} xo y xo₂ ne =
      twin-sym (subst (Twin q₂ (B.val* N q₂) c) (sym (lφ-ˡ (B.RC N xo) c)) (twin-ext [] [] [] (lZs (B.RC N xo) c) tw))
      where
        tw : Twin q₂ (B.val* N q₂) c (Rel.φ (Out.rel (LaneRec.lane (B.RC N xo))) N c)
        tw = RestAt.twin (Out.rest (LaneRec.lane (B.RC N xo))) N ⦃ B.rc-ok N xo ⦄
               (proj₁ (PB.below N xo) [] vz xo₂ tt (nl-ev (B.RO.corr N) xo₂ (λ ())) ne)
               y tt (nl-ev (lane-corr (B.RC N xo) ⦃ B.rc-ok N xo ⦄) y (λ ()))

    end< : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c q₂ a₂} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N c end → B.oM N q₂ (out a₂) → ¬ q₂ ≡ q
         → (c ≺ q₂ ⇔ B.lφ (B.RC N xo) c ≺ B.val* N q₂)
    end< N xo y xo₂ ne = proj₁ (end-twin N xo y xo₂ ne)

    -- A lane's end is its image's.
    end→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : B.oM N q (out a)) → At (λ a′ q′ → B.LM a′ q′ N) q a c end
         → At (λ a′ q′ → B.LM* a′ q′ N) (B.val* N q) a (B.lφ (B.RC N xo) c) end
    end→ N {q} {a} {c} xo (y , _) =
      subst (λ z → B.LM* a z N (B.lφ (B.RC N xo) c) end) sv y* , subst (_≺ B.lφ (B.RC N xo) c) sv (B.Joins.lane-past* B.mergeJ N xo y*)
      where
        sv = B.st*-val xo
        y* = B.Joins.lane-end* B.mergeJ N xo y

    end← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c*} (xo : B.oM N q (out a)) → At (λ a′ q′ → B.LM* a′ q′ N) (B.val* N q) a c* end
         → Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′ N) q a c end × c* ≡ B.lφ (B.RC N xo) c
    end← N {q} {a} xo (y* , _) = go (Corr.shown← (lane-corr (B.RC N xo) ⦃ B.rc-ok N xo ⦄) (PO.lane-of-val* N xo y*) tt)
      where
        go : ∀ {c*} → Σ Pos (λ k → Σ (Ev B) λ e → c* ≡ B.lφ (B.RC N xo) k × B.LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ B.RL (B.RC N xo) k × Matches e end)
           → Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′ N) q a c end × c* ≡ B.lφ (B.RC N xo) c
        go (k , e , eq , yk , un , _ , m) = k , (yk′ , B.Joins.lane-past B.mergeJ N xo yk′) , eq
          where yk′ = subst (B.LM a (q ⊕ [ ix 1 ]) N k) (ends un m) yk

    -- The plain run carried to the elaboration's, arm by arm.
    c0 : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → (∀ {k b} → B.oM N k (out b) → q ≼ k) → XO*.Cur N (B.val* N q) (B.val* N q)
    c0 N {q} {a} xo mn = XO*.cur₀ {N} {B.val* N q} {a} (B.each-row xo) first*
      where
        first* : ∀ {k* b} → B.oM* N k* (out b) → B.val* N q ≼ k*
        first* x* lt* with B.mg-val← N x*
        ... | k , _ , xk , refl = mn xk (Equivalence.from (val≺ N xk xo) lt*)

    crun : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q a c q₂ a₂} → XO*.Cur N (B.val* N q₁) (B.val* N q) → B.oM N q₁ (out a₁)
         → (xo : B.oM N q (out a)) → At (λ a′ q′ → B.LM a′ q′ N) q a c end → c ≺ q₂ → B.oM N q₂ (out a₂) → q₁ ≺ q₂
         → ES.Values.Next (B.oM N) q₁ q₂ → ¬ q₂ ≡ q → XO*.Cur N (B.val* N q₂) (B.val* N q₂)
    crun N {q₁} {a₁} {q} {a} {c} {q₂} {a₂} cr* xo₁ xo l lt xo₂ lt₁₂ nx ne =
      XO*.run {N} {B.val* N q₁} {B.val* N q} {a} {B.lφ (B.RC N xo) c} {B.val* N q₂} {a₂} cr* x1 r1 r2 x2 r3 r4
      where
        x1 : B.oM* N (B.val* N q) (out a)
        x1 = B.each-row xo
        x2 : B.oM* N (B.val* N q₂) (out a₂)
        x2 = B.each-row xo₂
        r1 : At (λ a′ q′ → B.LM* a′ q′ N) (B.val* N q) a (B.lφ (B.RC N xo) c) end
        r1 = end→ N xo l
        r2 : B.lφ (B.RC N xo) c ≺ B.val* N q₂
        r2 = Equivalence.to (end< N xo (proj₁ l) xo₂ ne) lt
        r3 : B.val* N q₁ ≺ B.val* N q₂
        r3 = Equivalence.to (val≺ N xo₁ xo₂) lt₁₂
        r4 : ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂)
        r4 = next→ N xo₁ xo₂ nx

    cdrop : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q a q₂ a₂} → XO*.Cur N (B.val* N q₁) (B.val* N q) → B.oM N q₁ (out a₁)
          → (xo : B.oM N q (out a)) → (∀ {c} → At (λ a′ q′ → B.LM a′ q′ N) q a c end → q₂ ≼ c) → B.oM N q₂ (out a₂) → q₁ ≺ q₂
          → ES.Values.Next (B.oM N) q₁ q₂ → ¬ q₂ ≡ q → XO*.Cur N (B.val* N q₂) (B.val* N q)
    cdrop N {q₁} {a₁} {q} {a} {q₂} {a₂} cr* xo₁ xo all xo₂ lt₁₂ nx ne =
      XO*.drop {N} {B.val* N q₁} {B.val* N q} {a} {B.val* N q₂} {a₂} cr* x1 all* x2 r3 r4
      where
        x1 : B.oM* N (B.val* N q) (out a)
        x1 = B.each-row xo
        x2 : B.oM* N (B.val* N q₂) (out a₂)
        x2 = B.each-row xo₂
        r3 : B.val* N q₁ ≺ B.val* N q₂
        r3 = Equivalence.to (val≺ N xo₁ xo₂) lt₁₂
        r4 : ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂)
        r4 = next→ N xo₁ xo₂ nx
        back : ∀ {c} → At (λ a′ q′ → B.LM a′ q′ N) q a c end → B.lφ (B.RC N xo) c ≺ B.val* N q₂ → c ≺ q₂
        back l lt* = Equivalence.from (end< N xo (proj₁ l) xo₂ ne) lt*
        from-end : ∀ {c*} → (Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′ N) q a c end × c* ≡ B.lφ (B.RC N xo) c) → B.val* N q₂ ≼ c*
        from-end (c , l , eq) lt* = all l (back l (subst (_≺ B.val* N q₂) eq lt*))
        all* : ∀ {c*} → At (λ a′ q′ → B.LM* a′ q′ N) (B.val* N q) a c* end → B.val* N q₂ ≼ c*
        all* l* = from-end (end← N xo l*)

    cur→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q} → XO.Cur N q₁ q → XO*.Cur N (B.val* N q₁) (B.val* N q)
    cur→ N (ExhaustOn.cur₀ xo mn) = c0 N xo mn
    cur→ N (ExhaustOn.run cr xo l lt xo₂ lt₁₂ nx) =
      crun N (cur→ N cr) (proj₂ (CF.cur-val N cr)) xo l lt xo₂ lt₁₂ nx (ne-last N cr lt₁₂)
    cur→ N (ExhaustOn.drop cr xo all xo₂ lt₁₂ nx) =
      cdrop N (cur→ N cr) (proj₂ (CF.cur-val N cr)) xo all xo₂ lt₁₂ nx (ne-last N cr lt₁₂)

    ex-runs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → XRun N q → XRun* N (B.val* N q)
    ex-runs→ N _ r = cur→ N r

    -- The elaboration's run carried back, arm by arm: a plain run whose
    -- two values' images are the elaboration's.
    Back : ℕ → Pos → Pos → Set
    Back N q₁* q* = Σ Pos λ q₁ → Σ Pos λ q → XO.Cur N q₁ q × q₁* ≡ B.val* N q₁ × q* ≡ B.val* N q

    b0 : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁*} → (∀ {k b} → B.oM* N k (out b) → q₁* ≼ k)
       → (Σ Pos λ q → Σ A λ a → B.oM N q (out a) × q₁* ≡ B.val* N q) → Back N q₁* q₁*
    b0 N mn* (q , a , xo , refl) = q , q , XO.cur₀ {N} {q} {a} xo first , refl , refl
      where
        first : ∀ {k b} → B.oM N k (out b) → q ≼ k
        first xk lt = mn* (B.each-row xk) (Equivalence.to (val≺ N xk xo) lt)

    brun‴ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q a c* q₂ a₂} → XO.Cur N q₁ q → (xo : B.oM N q (out a))
          → (Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′ N) q a c end × c* ≡ B.lφ (B.RC N xo) c) → c* ≺ B.val* N q₂ → B.oM N q₂ (out a₂)
          → B.val* N q₁ ≺ B.val* N q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → Back N (B.val* N q₂) (B.val* N q₂)
    brun‴ N {q₁} {q} {a} {_} {q₂} {a₂} cr xo (c , l , refl) lt* xo₂ lt₁₂* nx* =
      q₂ , q₂ , XO.run {N} {q₁} {q} {a} {c} {q₂} {a₂} cr xo l lt xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM N q₁ (out (proj₁ (CF.cur-val N cr)))
        xo₁ = proj₂ (CF.cur-val N cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (val≺ N xo₁ xo₂) lt₁₂*
        lt : c ≺ q₂
        lt = Equivalence.from (end< N xo (proj₁ l) xo₂ (ne-last N cr lt₁₂)) lt*
        nx : ES.Values.Next (B.oM N) q₁ q₂
        nx = next← N xo₁ xo₂ nx*

    brun″ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q a a′ c* q₂ a₂} → XO.Cur N q₁ q → B.oM N q (out a′) → a ≡ a′
          → At (λ a″ q′ → B.LM* a″ q′ N) (B.val* N q) a c* end → c* ≺ B.val* N q₂ → B.oM N q₂ (out a₂)
          → B.val* N q₁ ≺ B.val* N q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → Back N (B.val* N q₂) (B.val* N q₂)
    brun″ N cr xo refl l* lt* xo₂ lt₁₂* nx* = brun‴ N cr xo (end← N xo l*) lt* xo₂ lt₁₂* nx*

    brun : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁* q* a c* q₂*} → Back N q₁* q* → B.oM* N q* (out a)
         → At (λ a′ q′ → B.LM* a′ q′ N) q* a c* end → c* ≺ q₂* → (Σ Pos λ q₂ → Σ A λ a₂ → B.oM N q₂ (out a₂) × q₂* ≡ B.val* N q₂)
         → q₁* ≺ q₂* → ES.Values.Next (B.oM* N) q₁* q₂* → Back N q₂* q₂*
    brun N (_ , _ , cr , refl , refl) x* l* lt* (_ , _ , xo₂ , refl) lt₁₂* nx* =
      brun″ N cr (proj₂ (CF.cur-last N cr)) (B.each-func x* (B.each-row (proj₂ (CF.cur-last N cr)))) l* lt* xo₂ lt₁₂* nx*

    bdrop″ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q a a′ q₂ a₂} → XO.Cur N q₁ q → B.oM N q (out a′) → a ≡ a′
           → (∀ {c*} → At (λ a″ q′ → B.LM* a″ q′ N) (B.val* N q) a c* end → B.val* N q₂ ≼ c*) → B.oM N q₂ (out a₂)
           → B.val* N q₁ ≺ B.val* N q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → Back N (B.val* N q₂) (B.val* N q)
    bdrop″ N {q₁} {q} {a} {_} {q₂} {a₂} cr xo refl all* xo₂ lt₁₂* nx* =
      q₂ , q , XO.drop {N} {q₁} {q} {a} {q₂} {a₂} cr xo all xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM N q₁ (out (proj₁ (CF.cur-val N cr)))
        xo₁ = proj₂ (CF.cur-val N cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (val≺ N xo₁ xo₂) lt₁₂*
        nx : ES.Values.Next (B.oM N) q₁ q₂
        nx = next← N xo₁ xo₂ nx*
        all : ∀ {c} → At (λ a′ q′ → B.LM a′ q′ N) q a c end → q₂ ≼ c
        all l lt = all* (end→ N xo l) (Equivalence.to (end< N xo (proj₁ l) xo₂ (ne-last N cr lt₁₂)) lt)

    bdrop : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁* q* a q₂*} → Back N q₁* q* → B.oM* N q* (out a)
          → (∀ {c*} → At (λ a′ q′ → B.LM* a′ q′ N) q* a c* end → q₂* ≼ c*) → (Σ Pos λ q₂ → Σ A λ a₂ → B.oM N q₂ (out a₂) × q₂* ≡ B.val* N q₂)
          → q₁* ≺ q₂* → ES.Values.Next (B.oM* N) q₁* q₂* → Back N q₂* q*
    bdrop N (_ , _ , cr , refl , refl) x* all* (_ , _ , xo₂ , refl) lt₁₂* nx* =
      bdrop″ N cr (proj₂ (CF.cur-last N cr)) (B.each-func x* (B.each-row (proj₂ (CF.cur-last N cr)))) all* xo₂ lt₁₂* nx*

    cur← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁* q*} → XO*.Cur N q₁* q* → Back N q₁* q*
    cur← N (ExhaustOn.cur₀ x* mn*) = b0 N mn* (B.mg-val← N x*)
    cur← N (ExhaustOn.run cr* x* l* lt* x₂* lt₁₂* nx*) = brun N (cur← N cr*) x* l* lt* (B.mg-val← N x₂*) lt₁₂* nx*
    cur← N (ExhaustOn.drop cr* x* all* x₂* lt₁₂* nx*) = bdrop N (cur← N cr*) x* all* (B.mg-val← N x₂*) lt₁₂* nx*

    runs-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → Back N (B.val* N q) (B.val* N q) → XRun N q
    runs-back N xo (_ , _ , cr , e₁ , e′) =
      subst₂ (XO.Cur N) (sym (val-inj N xo (proj₂ (CF.cur-val N cr)) e₁)) (sym (val-inj N xo (proj₂ (CF.cur-last N cr)) e′)) cr

    ex-runs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → XRun* N (B.val* N q) → XRun N q
    ex-runs← N xo r* = runs-back N xo (cur← N r*)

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
      ; seat-runs = λ { _ _ _ _ _ _ () }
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
