{-# OPTIONS --safe --guardedness #-}

-- THE EXHAUST'S CORE: its joiner and how it closes, for `simultaneous.TableJoin`.
module simultaneous.TableExhaust where

open import simultaneous.ListTR using (self-exact)
open import Data.List using ([_]; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.Bool using (true; false)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; [_,_]′)
open import Data.Empty using (⊥)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; _<ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_; _≼_; Ev; out; end; Unpinned; At; module ExhaustOn)
open import denotation.Laws.JoinInv using (cur-val; cur-last; cur-le)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-≺-≺)
open import simultaneous.JoinLanes using (module JoinJ)
open import simultaneous.CutParts using (ex-tr→; ex-tr←; ex-run→; ex-run←)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; nl-ev)
open import simultaneous.TableKit using (TR; ends) renaming (M to Matches)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (done-dec)
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact.Base using (Exact; values⁻; values⁺)
open import quickcheck.Tabled.Exact.Exhaust using (module ExhaustRunX)

import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinMerge using (module JoinMerge)
open import simultaneous.JoinGenJoin using (module JoinGenJoin)
open import simultaneous.JoinPlain using (module JoinPlain)
open import simultaneous.Budget using (Run; Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- AN EXHAUST'S RUN OVER LISTED TABLES IS DECIDED: each value's lane
-- listed past its subscription, the run read off the listing
-- (`ExhaustRunX`).
module RunOn {X Y : Set} (O : Table X) (L : X → Pos → Table Y) where
  Lane : X → Pos → ES.EmissionSet Y
  Lane a s = TR (L a s)

  Past : Pos → Tb.Row Y → Set
  Past s r = s ≺ proj₁ r

  lst : Pos → Table Y → Table Y
  lst s = filter (λ r → T? (s <ᵖ proj₁ r))

  lst-exact : ∀ s (mm : Table Y) → Exact (lst s mm) (λ k e → TR mm k e × s ≺ k)
  lst-exact s l = record { sound = snd ; complete = cmp }
    where
      snd : ∀ {k e} → (k , e) ∈ lst s l → TR l k e × s ≺ k
      snd r = proj₁ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = l} r) , proj₂ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = l} r)
      cmp : ∀ {k e} → TR l k e × s ≺ k → (k , e) ∈ lst s l
      cmp (r , lt) = ∈-filter⁺ (λ r′ → T? (s <ᵖ proj₁ r′)) r lt

  ls : L.List (Pos × X × Table Y)
  ls = L.map (λ v → proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))) (Tb.values O)

  from-ls : ∀ {q a l} → (q , a , l) ∈ ls → (q , a) ∈ Tb.values O × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
  from-ls m = go (∈-map⁻ _ m)
    where
      go : ∀ {q a l} → (Σ (Pos × X) λ v → v ∈ Tb.values O × (q , a , l) ≡ (proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))))
         → (q , a) ∈ Tb.values O × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
      go (_ , vm , refl) = vm , refl

  exo : Exact O (TR O)
  exo = self-exact

  exl : ∀ {q a l} → (q , a , l) ∈ ls → Exact l (At Lane q a)
  exl {q} {a} m = go (proj₂ (from-ls m))
    where
      go : ∀ {l} → l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ])) → Exact l (At Lane q a)
      go refl = lst-exact (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))

  out-of : ∀ {q a l} → (q , a , l) ∈ ls → TR O q (out a)
  out-of m = values⁻ (proj₁ (from-ls m))

  lane-of : ∀ {q a} → TR O q (out a) → Σ (Table Y) λ l → (q , a , l) ∈ ls
  lane-of r = _ , ∈-map⁺ _ (values⁺ r)

  open ExhaustRunX Lane (TR O) O ls exo exl out-of lane-of using (ran→; →ran)
  open Tb.ExhaustL.Ran O ls (Tb.ExhaustL.runs O ls) using (ranᵇ)

  run? : ∀ q → Dec (ExhaustOn.Run (At Lane) (TR O) q)
  run? q = go (ranᵇ q) refl
    where
      go : ∀ b → ranᵇ q ≡ b → Dec (ExhaustOn.Run (At Lane) (TR O) q)
      go true  e = yes (ran→ q e)
      go false e = no (λ R → no-tf (trans (sym (→ran q (proj₂ (cur-val R)) R)) e))
        where
          no-tf : true ≡ false → ⊥
          no-tf ()

run-dec : ∀ {X Y : Set} (m : Table X) (L : X → Pos → Table Y) q
        → Dec (ExhaustOn.Run (At (λ a s → TR (L a s))) (TR m) q)
run-dec O L q = RunOn.run? O L q

module Exhausting {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- THE EXHAUST: every value's lane subscribed under its row, run only
  -- when the last run has ended; its correspondence is the merge's
  -- assembly over every lane, a lane running as its run says.
  module ExhaustTab (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open Parts Os Ls
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr; lZs; lφ-ˡ)

    module B = MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk

    module XO = ExhaustOn (At (λ a q → B.LM a q)) B.oM
    module XO* = ExhaustOn (At (λ a q → B.LM* a q)) B.oM*

    XRun XRun* : Pos → Set
    XRun = ExhaustOn.Run (At (λ a q → B.LM a q)) B.oM
    XRun* = ExhaustOn.Run (At (λ a q → B.LM* a q)) B.oM*

    module XJ  = JoinJ B.oM B.LM XRun (λ _ _ → ⊥)
    module XJ* = JoinJ B.oM* B.LM* XRun* (λ _ _ → ⊥)

    -- The exhaust's end decided on both sides: its run is.
    ex-done? : ∀ c → Dec (XJ.J.Done c)
    ex-done? c = done-dec XRun (λ _ → ⊥) (run-dec (Tab n s ρ p) (λ a q → Tab n (f a) ρ q)) (λ _ → no (λ ()))
                     (Tab n s ρ p) (λ a q → Tab n (f a) ρ q) c

    ex-done*? : ∀ c → Dec (XJ*.J.Done c)
    ex-done*? c = done-dec XRun* (λ _ → ⊥) (run-dec (Tab n eachS ρ*c c₁) (λ a q → Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q)) (λ _ → no (λ ()))
                      (Tab n eachS ρ*c c₁) (λ a q → Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c q) c

    ----------------------------------------------------------------------
    -- A VALUE'S LANE RUNS EXACTLY WHERE ITS ELABORATION'S DOES.  The
    -- exhaust's run is decided value by value, by where the last run
    -- lane ended against the next value; the elaboration's values are
    -- the plain ones' images (`each-row`, `mg-val←`) ordered as they are
    -- (`rel-twin`), a lane's end and its image are each other's
    -- (`lane-end*`, `Corr.shown←`), and a lane's end orders against
    -- another value as its image does (`below`, `RestAt.twin`): the
    -- merge's facts, which no joiner field enters.
    module PB = MergeSeats.PartsBy n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk B.mergeJ
    module PO = MergeSeats.PartsOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk

    -- A run's last value lies before the next value.
    ne-last : ∀ {q₁ q q₂} → XO.Cur q₁ q → q₁ ≺ q₂ → ¬ q₂ ≡ q
    ne-last {q₁} {q} {q₂} cr lt eq = ≺-irrefl {q} (subst (q ≺_) eq (≼-≺-≺ {q} {q₁} {q₂} (cur-le cr) lt))

    next→ : ∀ {q₁ a₁ q₂ a₂} → B.oM q₁ (out a₁) → B.oM q₂ (out a₂)
          → ES.Values.Next B.oM q₁ q₂ → ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂)
    next→ xo₁ xo₂ nx x* lt* lt₂ with B.mg-val← x*
    ... | _ , _ , xk , refl = nx xk (Equivalence.from (PO.val≺ xo₁ xk) lt*) (Equivalence.from (PO.val≺ xk xo₂) lt₂)

    next← : ∀ {q₁ a₁ q₂ a₂} → B.oM q₁ (out a₁) → B.oM q₂ (out a₂)
          → ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂) → ES.Values.Next B.oM q₁ q₂
    next← xo₁ xo₂ nx* xk lt lt₂ = nx* (B.each-row xk) (Equivalence.to (PO.val≺ xo₁ xk) lt) (Equivalence.to (PO.val≺ xk xo₂) lt₂)

    -- A lane's end against another value, as their images.
    end< : ∀ {q a c q₂ a₂} (xo : B.oM q (out a)) → B.LM a (q ⊕ [ ix 1 ]) c end → B.oM q₂ (out a₂) → ¬ q₂ ≡ q
         → (c ≺ q₂ ⇔ B.lφ (B.RC xo) c ≺ B.val* q₂)
    end< xo y xo₂ ne = PO.row< xo y tt (nl-ev (lane-corr (B.RC xo)) y (λ ())) xo₂ ne

    -- A lane's end is its image's.
    end→ : ∀ {q a c} (xo : B.oM q (out a)) → At (λ a′ q′ → B.LM a′ q′) q a c end
         → At (λ a′ q′ → B.LM* a′ q′) (B.val* q) a (B.lφ (B.RC xo) c) end
    end→ {q} {a} {c} xo (y , _) =
      subst (λ z → B.LM* a z (B.lφ (B.RC xo) c) end) sv y* , subst (_≺ B.lφ (B.RC xo) c) sv (B.Joins.lane-past* B.mergeJ xo y*)
      where
        sv = B.st*-val xo
        y* = B.Joins.lane-end* B.mergeJ xo y

    end← : ∀ {q a c*} (xo : B.oM q (out a)) → At (λ a′ q′ → B.LM* a′ q′) (B.val* q) a c* end
         → Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′) q a c end × c* ≡ B.lφ (B.RC xo) c
    end← {q} {a} xo (y* , _) = go (Corr.shown← (lane-corr (B.RC xo)) (PO.lane-of-val* xo y*) tt)
      where
        go : ∀ {c*} → Σ Pos (λ k → Σ (Ev B) λ e → c* ≡ B.lφ (B.RC xo) k × B.LM a (q ⊕ [ ix 1 ]) k e × Unpinned e × ¬ B.RL (B.RC xo) k × Matches e end)
           → Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′) q a c end × c* ≡ B.lφ (B.RC xo) c
        go (k , e , eq , yk , un , _ , m) = k , (yk′ , B.Joins.lane-past B.mergeJ xo yk′) , eq
          where yk′ = subst (B.LM a (q ⊕ [ ix 1 ]) k) (ends un m) yk

    -- The plain run carried to the elaboration's, arm by arm.
    c0 : ∀ {q a} → B.oM q (out a) → (∀ {k b} → B.oM k (out b) → q ≼ k) → XO*.Cur (B.val* q) (B.val* q)
    c0 {q} {a} xo mn = XO*.cur₀ {B.val* q} {a} (B.each-row xo) first*
      where
        first* : ∀ {k* b} → B.oM* k* (out b) → B.val* q ≼ k*
        first* x* lt* with B.mg-val← x*
        ... | k , _ , xk , refl = mn xk (Equivalence.from (PO.val≺ xk xo) lt*)

    crun : ∀ {q₁ a₁ q a c q₂ a₂} → XO*.Cur (B.val* q₁) (B.val* q) → B.oM q₁ (out a₁)
         → (xo : B.oM q (out a)) → At (λ a′ q′ → B.LM a′ q′) q a c end → c ≺ q₂ → B.oM q₂ (out a₂) → q₁ ≺ q₂
         → ES.Values.Next B.oM q₁ q₂ → ¬ q₂ ≡ q → XO*.Cur (B.val* q₂) (B.val* q₂)
    crun {q₁} {a₁} {q} {a} {c} {q₂} {a₂} cr* xo₁ xo l lt xo₂ lt₁₂ nx ne =
      XO*.run {B.val* q₁} {B.val* q} {a} {B.lφ (B.RC xo) c} {B.val* q₂} {a₂} cr* x1 r1 r2 x2 r3 r4
      where
        x1 : B.oM* (B.val* q) (out a)
        x1 = B.each-row xo
        x2 : B.oM* (B.val* q₂) (out a₂)
        x2 = B.each-row xo₂
        r1 : At (λ a′ q′ → B.LM* a′ q′) (B.val* q) a (B.lφ (B.RC xo) c) end
        r1 = end→ xo l
        r2 : B.lφ (B.RC xo) c ≺ B.val* q₂
        r2 = Equivalence.to (end< xo (proj₁ l) xo₂ ne) lt
        r3 : B.val* q₁ ≺ B.val* q₂
        r3 = Equivalence.to (PO.val≺ xo₁ xo₂) lt₁₂
        r4 : ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂)
        r4 = next→ xo₁ xo₂ nx

    cdrop : ∀ {q₁ a₁ q a q₂ a₂} → XO*.Cur (B.val* q₁) (B.val* q) → B.oM q₁ (out a₁)
          → (xo : B.oM q (out a)) → (∀ {c} → At (λ a′ q′ → B.LM a′ q′) q a c end → q₂ ≼ c) → B.oM q₂ (out a₂) → q₁ ≺ q₂
          → ES.Values.Next B.oM q₁ q₂ → ¬ q₂ ≡ q → XO*.Cur (B.val* q₂) (B.val* q)
    cdrop {q₁} {a₁} {q} {a} {q₂} {a₂} cr* xo₁ xo all xo₂ lt₁₂ nx ne =
      XO*.drop {B.val* q₁} {B.val* q} {a} {B.val* q₂} {a₂} cr* x1 all* x2 r3 r4
      where
        x1 : B.oM* (B.val* q) (out a)
        x1 = B.each-row xo
        x2 : B.oM* (B.val* q₂) (out a₂)
        x2 = B.each-row xo₂
        r3 : B.val* q₁ ≺ B.val* q₂
        r3 = Equivalence.to (PO.val≺ xo₁ xo₂) lt₁₂
        r4 : ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂)
        r4 = next→ xo₁ xo₂ nx
        back : ∀ {c} → At (λ a′ q′ → B.LM a′ q′) q a c end → B.lφ (B.RC xo) c ≺ B.val* q₂ → c ≺ q₂
        back l lt* = Equivalence.from (end< xo (proj₁ l) xo₂ ne) lt*
        from-end : ∀ {c*} → (Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′) q a c end × c* ≡ B.lφ (B.RC xo) c) → B.val* q₂ ≼ c*
        from-end (c , l , eq) lt* = all l (back l (subst (_≺ B.val* q₂) eq lt*))
        all* : ∀ {c*} → At (λ a′ q′ → B.LM* a′ q′) (B.val* q) a c* end → B.val* q₂ ≼ c*
        all* l* = from-end (end← xo l*)

    cur→ : ∀ {q₁ q} → XO.Cur q₁ q → XO*.Cur (B.val* q₁) (B.val* q)
    cur→ (ExhaustOn.cur₀ xo mn) = c0 xo mn
    cur→ (ExhaustOn.run cr xo l lt xo₂ lt₁₂ nx) =
      crun (cur→ cr) (proj₂ (cur-val cr)) xo l lt xo₂ lt₁₂ nx (ne-last cr lt₁₂)
    cur→ (ExhaustOn.drop cr xo all xo₂ lt₁₂ nx) =
      cdrop (cur→ cr) (proj₂ (cur-val cr)) xo all xo₂ lt₁₂ nx (ne-last cr lt₁₂)

    ex-runs→ : ∀ {q a} → B.oM q (out a) → XRun q → XRun* (B.val* q)
    ex-runs→ _ r = cur→ r

    -- The elaboration's run carried back, arm by arm: a plain run whose
    -- two values' images are the elaboration's.
    Back : Pos → Pos → Set
    Back q₁* q* = Σ Pos λ q₁ → Σ Pos λ q → XO.Cur q₁ q × q₁* ≡ B.val* q₁ × q* ≡ B.val* q

    b0 : ∀ {q₁*} → (∀ {k b} → B.oM* k (out b) → q₁* ≼ k)
       → (Σ Pos λ q → Σ A λ a → B.oM q (out a) × q₁* ≡ B.val* q) → Back q₁* q₁*
    b0 mn* (q , a , xo , refl) = q , q , XO.cur₀ {q} {a} xo first , refl , refl
      where
        first : ∀ {k b} → B.oM k (out b) → q ≼ k
        first xk lt = mn* (B.each-row xk) (Equivalence.to (PO.val≺ xk xo) lt)

    brun‴ : ∀ {q₁ q a c* q₂ a₂} → XO.Cur q₁ q → (xo : B.oM q (out a))
          → (Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′) q a c end × c* ≡ B.lφ (B.RC xo) c) → c* ≺ B.val* q₂ → B.oM q₂ (out a₂)
          → B.val* q₁ ≺ B.val* q₂ → ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂) → Back (B.val* q₂) (B.val* q₂)
    brun‴ {q₁} {q} {a} {_} {q₂} {a₂} cr xo (c , l , refl) lt* xo₂ lt₁₂* nx* =
      q₂ , q₂ , XO.run {q₁} {q} {a} {c} {q₂} {a₂} cr xo l lt xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM q₁ (out (proj₁ (cur-val cr)))
        xo₁ = proj₂ (cur-val cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (PO.val≺ xo₁ xo₂) lt₁₂*
        lt : c ≺ q₂
        lt = Equivalence.from (end< xo (proj₁ l) xo₂ (ne-last cr lt₁₂)) lt*
        nx : ES.Values.Next B.oM q₁ q₂
        nx = next← xo₁ xo₂ nx*

    brun″ : ∀ {q₁ q a a′ c* q₂ a₂} → XO.Cur q₁ q → B.oM q (out a′) → a ≡ a′
          → At (λ a″ q′ → B.LM* a″ q′) (B.val* q) a c* end → c* ≺ B.val* q₂ → B.oM q₂ (out a₂)
          → B.val* q₁ ≺ B.val* q₂ → ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂) → Back (B.val* q₂) (B.val* q₂)
    brun″ cr xo refl l* lt* xo₂ lt₁₂* nx* = brun‴ cr xo (end← xo l*) lt* xo₂ lt₁₂* nx*

    brun : ∀ {q₁* q* a c* q₂*} → Back q₁* q* → B.oM* q* (out a)
         → At (λ a′ q′ → B.LM* a′ q′) q* a c* end → c* ≺ q₂* → (Σ Pos λ q₂ → Σ A λ a₂ → B.oM q₂ (out a₂) × q₂* ≡ B.val* q₂)
         → q₁* ≺ q₂* → ES.Values.Next B.oM* q₁* q₂* → Back q₂* q₂*
    brun (_ , _ , cr , refl , refl) x* l* lt* (_ , _ , xo₂ , refl) lt₁₂* nx* =
      brun″ cr (proj₂ (cur-last cr)) (B.each-func x* (B.each-row (proj₂ (cur-last cr)))) l* lt* xo₂ lt₁₂* nx*

    bdrop″ : ∀ {q₁ q a a′ q₂ a₂} → XO.Cur q₁ q → B.oM q (out a′) → a ≡ a′
           → (∀ {c*} → At (λ a″ q′ → B.LM* a″ q′) (B.val* q) a c* end → B.val* q₂ ≼ c*) → B.oM q₂ (out a₂)
           → B.val* q₁ ≺ B.val* q₂ → ES.Values.Next B.oM* (B.val* q₁) (B.val* q₂) → Back (B.val* q₂) (B.val* q)
    bdrop″ {q₁} {q} {a} {_} {q₂} {a₂} cr xo refl all* xo₂ lt₁₂* nx* =
      q₂ , q , XO.drop {q₁} {q} {a} {q₂} {a₂} cr xo all xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM q₁ (out (proj₁ (cur-val cr)))
        xo₁ = proj₂ (cur-val cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (PO.val≺ xo₁ xo₂) lt₁₂*
        nx : ES.Values.Next B.oM q₁ q₂
        nx = next← xo₁ xo₂ nx*
        all : ∀ {c} → At (λ a′ q′ → B.LM a′ q′) q a c end → q₂ ≼ c
        all l lt = all* (end→ xo l) (Equivalence.to (end< xo (proj₁ l) xo₂ (ne-last cr lt₁₂)) lt)

    bdrop : ∀ {q₁* q* a q₂*} → Back q₁* q* → B.oM* q* (out a)
          → (∀ {c*} → At (λ a′ q′ → B.LM* a′ q′) q* a c* end → q₂* ≼ c*) → (Σ Pos λ q₂ → Σ A λ a₂ → B.oM q₂ (out a₂) × q₂* ≡ B.val* q₂)
          → q₁* ≺ q₂* → ES.Values.Next B.oM* q₁* q₂* → Back q₂* q*
    bdrop (_ , _ , cr , refl , refl) x* all* (_ , _ , xo₂ , refl) lt₁₂* nx* =
      bdrop″ cr (proj₂ (cur-last cr)) (B.each-func x* (B.each-row (proj₂ (cur-last cr)))) all* xo₂ lt₁₂* nx*

    cur← : ∀ {q₁* q*} → XO*.Cur q₁* q* → Back q₁* q*
    cur← (ExhaustOn.cur₀ x* mn*) = b0 mn* (B.mg-val← x*)
    cur← (ExhaustOn.run cr* x* l* lt* x₂* lt₁₂* nx*) = brun (cur← cr*) x* l* lt* (B.mg-val← x₂*) lt₁₂* nx*
    cur← (ExhaustOn.drop cr* x* all* x₂* lt₁₂* nx*) = bdrop (cur← cr*) x* all* (B.mg-val← x₂*) lt₁₂* nx*

    runs-back : ∀ {q a} → B.oM q (out a) → Back (B.val* q) (B.val* q) → XRun q
    runs-back xo (_ , _ , cr , e₁ , e′) =
      subst₂ XO.Cur (sym (PO.val-inj xo (proj₂ (cur-val cr)) e₁)) (sym (PO.val-inj xo (proj₂ (cur-last cr)) e′)) cr

    ex-runs← : ∀ {q a} → B.oM q (out a) → XRun* (B.val* q) → XRun q
    ex-runs← xo r* = runs-back xo (cur← r*)

    exJ : B.Joiner
    exJ = record
      { op = exhaustᶠ ; Runs = XRun ; Off = λ _ _ → ⊥ ; Runs* = XRun* ; Off* = λ _ _ → ⊥
      ; tr→ = λ x → ex-tr→ n f s {ρ} p x
      ; tr← = λ j → ex-tr← n f s {ρ} p j
      ; tr*→ = λ y → ex-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ y
      ; tr*← = λ j → ex-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ j
      ; done? = ex-done? ; done*? = ex-done*? ; runs→ = ex-runs→ ; runs← = ex-runs←
      ; off-up = λ { () } ; left-on = λ _ _ _ _ → inj₁ (λ ())
      ; left-on* = λ _ _ _ _ → inj₁ (λ ()) ; left-pin* = λ { _ _ _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ _ () }
      ; seat-runs = λ { _ _ _ _ () }
      ; lead-on = λ _ _ _ _ _ _ _ _ _ → inj₁ (λ ()) }

    -- The exhaust's end, at its outer's end and at a lane's, the image's:
    -- no lane is cut off on either side.
    module XD = MergeSeats.PartsOrd.DoneBy n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk exJ (λ _ _ ()) (λ _ _ ())

    exCl : JoinGenJoin.Closing.Closes n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) exJ
    exCl = record
      { done-src = λ {c} → XD.done-src {c}
      ; done-lane = λ {q} {a} {c} → MergeSeats.PartsOrd.DoneBy.done-lane n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk exJ (λ _ _ ()) (λ _ _ ()) {q} {a} {c}
      ; seats = λ { (xo* , r* , refl) → let (q , a , xo , ea , es , eq) = JoinMerge.Base.plain-seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk exJ xo* in q , a , xo , ea , es , (xo ,
                  ex-run← n f s {ρ} p (ex-runs← xo (subst XRun* eq (ex-run→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} c₁ r*))) , refl)} }

    -- Over an abstract record: the concrete one exhausts the heap.
    exhaust-by = λ (Cl : JoinGenJoin.Closing.Closes n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk (MergeCorr.Joiners.mergeSeat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) exJ) → JoinPlain.PlainBy.joined n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk exJ Cl

  exhaust-joined : ∀ (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
               → JoinGenJoin.Joined n f s ρ ρι ρ* env p p* ad ad* exhaustᶠ Os
  exhaust-joined Os Ls al lk = ExhaustTab.exhaust-by Os Ls al lk (ExhaustTab.exCl Os Ls al lk)
