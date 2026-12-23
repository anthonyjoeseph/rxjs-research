{-# OPTIONS --guardedness #-}

-- THE EXHAUST'S CORE: its joiner and hangs, for `simultaneous.TableJoin`.
module simultaneous.TableExhaust where

open import Data.List using ([_]; []; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.Bool using (true; false)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; _≤_; _+_)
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
open import denotation.Laws.Worlds using (⊑-≼; ⊕-injˡ)
open import denotation.Laws.JoinInv using (cur-val; cur-last; cur-le)
open import denotation.Laws.Modulus using (≺-irrefl; ≼-refl; ≼-≺-≺; ≼-trans; upto)
open import simultaneous.Horizon using (free; held)
open import simultaneous.HorizonJoin using (module JoinBd; module JoinJ)
open import simultaneous.CutParts using (ex-tr→; ex-tr←)
open import simultaneous.LaneEndSched using (laneX)
open JoinBd using (outerB; laneB; laneH)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Corr; nl-ev)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.TableEnv using (Ren; LinkedOn; lv-of; Aligned; EnvR; maps; lw; lw*; Admits)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (done-dec)
open import quickcheck.Tabled.Exact.Base using (Exact; values⁻; values⁺)
open import quickcheck.Tabled.Exact.Exhaust using (module ExhaustRunX)

import denotation.EmissionSet as ES
open import simultaneous.JoinHang using (module JoinHang)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)
open import simultaneous.TableMerge using (module MergeTab)
open import simultaneous.JoinPolicy using (module ExhaustRuns)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- AN EXHAUST'S RUN OVER LISTED TABLES IS DECIDED: each value's lane
-- listed past its subscription, the run read off the listing
-- (`ExhaustRunX`).
module RunOn {X Y : Set} (O : Tb.Listed X) (L : X → Pos → Maybe (Tb.Listed Y)) where
  Lane : X → Pos → ES.EmissionSet Y
  Lane a s = TR (L a s)

  Past : Pos → Tb.Row Y → Set
  Past s r = s ≺ proj₁ r

  lst : Pos → Maybe (Tb.Listed Y) → Tb.Listed Y
  lst s nothing  = [] Tb.⊣ false
  lst s (just l) = filter (λ r → T? (s <ᵖ proj₁ r)) (Tb.rows l) Tb.⊣ false

  lst-exact : ∀ s (mm : Maybe (Tb.Listed Y)) → Exact (lst s mm) (λ k e → TR mm k e × s ≺ k)
  lst-exact s nothing  = record { sound = λ () ; complete = λ { ((_ , () , _) , _) } }
  lst-exact s (just l) = record { sound = snd ; complete = cmp }
    where
      snd : ∀ {k e} → (k , e) ∈ Tb.rows (lst s (just l)) → TR (just l) k e × s ≺ k
      snd r = (l , refl , proj₁ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = Tb.rows l} r)) , proj₂ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = Tb.rows l} r)
      cmp : ∀ {k e} → TR (just l) k e × s ≺ k → (k , e) ∈ Tb.rows (lst s (just l))
      cmp ((_ , refl , r) , lt) = ∈-filter⁺ (λ r′ → T? (s <ᵖ proj₁ r′)) r lt

  ls : L.List (Pos × X × Tb.Listed Y)
  ls = L.map (λ v → proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))) (Tb.values (Tb.rows O))

  from-ls : ∀ {q a l} → (q , a , l) ∈ ls → (q , a) ∈ Tb.values (Tb.rows O) × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
  from-ls m = go (∈-map⁻ _ m)
    where
      go : ∀ {q a l} → (Σ (Pos × X) λ v → v ∈ Tb.values (Tb.rows O) × (q , a , l) ≡ (proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))))
         → (q , a) ∈ Tb.values (Tb.rows O) × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
      go (_ , vm , refl) = vm , refl

  exo : Exact O (TR (just O))
  exo = record { sound = λ r → O , refl , r ; complete = λ { (_ , refl , r) → r } }

  exl : ∀ {q a l} → (q , a , l) ∈ ls → Exact l (At Lane q a)
  exl {q} {a} m = go (proj₂ (from-ls m))
    where
      go : ∀ {l} → l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ])) → Exact l (At Lane q a)
      go refl = lst-exact (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))

  out-of : ∀ {q a l} → (q , a , l) ∈ ls → TR (just O) q (out a)
  out-of m = O , refl , values⁻ (proj₁ (from-ls m))

  lane-of : ∀ {q a} → TR (just O) q (out a) → Σ (Tb.Listed Y) λ l → (q , a , l) ∈ ls
  lane-of (_ , refl , r) = _ , ∈-map⁺ _ (values⁺ r)

  open ExhaustRunX Lane (TR (just O)) O ls exo exl out-of lane-of using (ran→; →ran)
  open Tb.ExhaustL.Ran O ls (Tb.ExhaustL.runs O ls) using (ranᵇ)

  run? : ∀ q → Dec (ExhaustOn.Run (At Lane) (TR (just O)) q)
  run? q = go (ranᵇ q) refl
    where
      go : ∀ b → ranᵇ q ≡ b → Dec (ExhaustOn.Run (At Lane) (TR (just O)) q)
      go true  e = yes (ran→ q e)
      go false e = no (λ R → no-tf (trans (sym (→ran q (proj₂ (cur-val R)) R)) e))
        where
          no-tf : true ≡ false → ⊥
          no-tf ()

run-dec : ∀ {X Y : Set} (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) q
        → Dec (ExhaustOn.Run (At (λ a s → TR (L a s))) (TR m) q)
run-dec nothing  L q = no (λ R → none (proj₂ (cur-val R)))
  where
    none : ∀ {X : Set} {k e} → TR {X} nothing k e → ⊥
    none (_ , () , _)
run-dec (just O) L q = RunOn.run? O L q

module Exhausting {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- THE EXHAUST: every value's lane subscribed under its row, run only
  -- when the last run has ended; its correspondence is the merge's
  -- assembly over every lane, a lane running as its run says.
  module ExhaustTab {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr; lZs; lφ-ˡ)

    module B = MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    module XO  (N : ℕ) = ExhaustOn (At (λ a q → B.LM a q N)) (B.oM N)
    module XO* (N : ℕ) = ExhaustOn (At (λ a q → B.LM* a q N)) (B.oM* N)

    XRun XRun* : ℕ → Pos → Set
    XRun  N = ExhaustOn.Run (At (λ a q → B.LM a q N)) (B.oM N)
    XRun* N = ExhaustOn.Run (At (λ a q → B.LM* a q N)) (B.oM* N)

    module XJ  = JoinJ B.oM B.LM XRun (λ _ _ _ → ⊥)
    module XJ* = JoinJ B.oM* B.LM* XRun* (λ _ _ _ → ⊥)

    -- The exhaust's end decided on both sides: its run is.
    ex-done? : ∀ N c → Dec (XJ.J.Done N c)
    ex-done? N c = done-dec (XRun N) (λ _ → ⊥) (run-dec (listC (3 + N) n s (ρ N) p) (λ a q → listC (3 + N) n (f a) (ρ N) q)) (λ _ → no (λ ()))
                     (listC (3 + N) n s (ρ N) p) (λ a q → listC (3 + N) n (f a) (ρ N) q) c

    ex-done*? : ∀ N c → Dec (XJ*.J.Done N c)
    ex-done*? N c = done-dec (XRun* N) (λ _ → ⊥) (run-dec (listC (3 + N) n eachS (ρ*c N) c₁) (λ a q → listC (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (ρ*c N) q)) (λ _ → no (λ ()))
                      (listC (3 + N) n eachS (ρ*c N) c₁) (λ a q → listC (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (ρ*c N) q) c

    ----------------------------------------------------------------------
    -- A VALUE'S LANE RUNS EXACTLY WHERE ITS ELABORATION'S DOES.  The
    -- exhaust's run is decided value by value, by where the last run
    -- lane ended against the next value; the elaboration's values are
    -- the plain ones' images (`each-row`, `mg-val←`) ordered as they are
    -- (`rel-twin`), a lane's end and its image are each other's
    -- (`lane-end*`, `Corr.shown←`), and a lane's end orders against
    -- another value as its image does (`below`, `RestAt.twin`): the
    -- merge's facts, which no joiner field enters.
    module PB = MergeParts.PartsBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk B.mergeJ
    module PO = MergeParts.PartsOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    -- A run's last value lies before the next value.
    ne-last : ∀ N {q₁ q q₂} → XO.Cur N q₁ q → q₁ ≺ q₂ → ¬ q₂ ≡ q
    ne-last N {q₁} {q} {q₂} cr lt eq = ≺-irrefl {q} (subst (q ≺_) eq (≼-≺-≺ {q} {q₁} {q₂} (cur-le cr) lt))

    next→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q₂ a₂} → B.oM N q₁ (out a₁) → B.oM N q₂ (out a₂)
          → ES.Values.Next (B.oM N) q₁ q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂)
    next→ N xo₁ xo₂ nx x* lt* lt₂ with B.mg-val← N x*
    ... | _ , _ , xk , refl = nx xk (Equivalence.from (PO.val≺ N xo₁ xk) lt*) (Equivalence.from (PO.val≺ N xk xo₂) lt₂)

    next← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ q₂ a₂} → B.oM N q₁ (out a₁) → B.oM N q₂ (out a₂)
          → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → ES.Values.Next (B.oM N) q₁ q₂
    next← N xo₁ xo₂ nx* xk lt lt₂ = nx* (B.each-row xk) (Equivalence.to (PO.val≺ N xo₁ xk) lt) (Equivalence.to (PO.val≺ N xk xo₂) lt₂)

    -- A lane's end against another value, as their images.
    end< : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c q₂ a₂} (xo : B.oM N q (out a)) → B.LM a (q ⊕ [ ix 1 ]) N c end → B.oM N q₂ (out a₂) → ¬ q₂ ≡ q
         → (c ≺ q₂ ⇔ B.lφ (B.RC N xo) c ≺ B.val* N q₂)
    end< N xo y xo₂ ne = PO.row< N xo y tt (nl-ev (lane-corr (B.RC N xo) ⦃ B.rc-ok N xo ⦄) y (λ ())) xo₂ ne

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
        ... | k , _ , xk , refl = mn xk (Equivalence.from (PO.val≺ N xk xo) lt*)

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
        r3 = Equivalence.to (PO.val≺ N xo₁ xo₂) lt₁₂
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
        r3 = Equivalence.to (PO.val≺ N xo₁ xo₂) lt₁₂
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
      crun N (cur→ N cr) (proj₂ (cur-val cr)) xo l lt xo₂ lt₁₂ nx (ne-last N cr lt₁₂)
    cur→ N (ExhaustOn.drop cr xo all xo₂ lt₁₂ nx) =
      cdrop N (cur→ N cr) (proj₂ (cur-val cr)) xo all xo₂ lt₁₂ nx (ne-last N cr lt₁₂)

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
        first xk lt = mn* (B.each-row xk) (Equivalence.to (PO.val≺ N xk xo) lt)

    brun‴ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q a c* q₂ a₂} → XO.Cur N q₁ q → (xo : B.oM N q (out a))
          → (Σ Pos λ c → At (λ a′ q′ → B.LM a′ q′ N) q a c end × c* ≡ B.lφ (B.RC N xo) c) → c* ≺ B.val* N q₂ → B.oM N q₂ (out a₂)
          → B.val* N q₁ ≺ B.val* N q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → Back N (B.val* N q₂) (B.val* N q₂)
    brun‴ N {q₁} {q} {a} {_} {q₂} {a₂} cr xo (c , l , refl) lt* xo₂ lt₁₂* nx* =
      q₂ , q₂ , XO.run {N} {q₁} {q} {a} {c} {q₂} {a₂} cr xo l lt xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM N q₁ (out (proj₁ (cur-val cr)))
        xo₁ = proj₂ (cur-val cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (PO.val≺ N xo₁ xo₂) lt₁₂*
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
      brun″ N cr (proj₂ (cur-last cr)) (B.each-func x* (B.each-row (proj₂ (cur-last cr)))) l* lt* xo₂ lt₁₂* nx*

    bdrop″ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ q a a′ q₂ a₂} → XO.Cur N q₁ q → B.oM N q (out a′) → a ≡ a′
           → (∀ {c*} → At (λ a″ q′ → B.LM* a″ q′ N) (B.val* N q) a c* end → B.val* N q₂ ≼ c*) → B.oM N q₂ (out a₂)
           → B.val* N q₁ ≺ B.val* N q₂ → ES.Values.Next (B.oM* N) (B.val* N q₁) (B.val* N q₂) → Back N (B.val* N q₂) (B.val* N q)
    bdrop″ N {q₁} {q} {a} {_} {q₂} {a₂} cr xo refl all* xo₂ lt₁₂* nx* =
      q₂ , q , XO.drop {N} {q₁} {q} {a} {q₂} {a₂} cr xo all xo₂ lt₁₂ nx , refl , refl
      where
        xo₁ : B.oM N q₁ (out (proj₁ (cur-val cr)))
        xo₁ = proj₂ (cur-val cr)
        lt₁₂ : q₁ ≺ q₂
        lt₁₂ = Equivalence.from (PO.val≺ N xo₁ xo₂) lt₁₂*
        nx : ES.Values.Next (B.oM N) q₁ q₂
        nx = next← N xo₁ xo₂ nx*
        all : ∀ {c} → At (λ a′ q′ → B.LM a′ q′ N) q a c end → q₂ ≼ c
        all l lt = all* (end→ N xo l) (Equivalence.to (end< N xo (proj₁ l) xo₂ (ne-last N cr lt₁₂)) lt)

    bdrop : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁* q* a q₂*} → Back N q₁* q* → B.oM* N q* (out a)
          → (∀ {c*} → At (λ a′ q′ → B.LM* a′ q′ N) q* a c* end → q₂* ≼ c*) → (Σ Pos λ q₂ → Σ A λ a₂ → B.oM N q₂ (out a₂) × q₂* ≡ B.val* N q₂)
          → q₁* ≺ q₂* → ES.Values.Next (B.oM* N) q₁* q₂* → Back N q₂* q*
    bdrop N (_ , _ , cr , refl , refl) x* all* (_ , _ , xo₂ , refl) lt₁₂* nx* =
      bdrop″ N cr (proj₂ (cur-last cr)) (B.each-func x* (B.each-row (proj₂ (cur-last cr)))) all* xo₂ lt₁₂* nx*

    cur← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁* q*} → XO*.Cur N q₁* q* → Back N q₁* q*
    cur← N (ExhaustOn.cur₀ x* mn*) = b0 N mn* (B.mg-val← N x*)
    cur← N (ExhaustOn.run cr* x* l* lt* x₂* lt₁₂* nx*) = brun N (cur← N cr*) x* l* lt* (B.mg-val← N x₂*) lt₁₂* nx*
    cur← N (ExhaustOn.drop cr* x* all* x₂* lt₁₂* nx*) = bdrop N (cur← N cr*) x* all* (B.mg-val← N x₂*) lt₁₂* nx*

    runs-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → Back N (B.val* N q) (B.val* N q) → XRun N q
    runs-back N xo (_ , _ , cr , e₁ , e′) =
      subst₂ (XO.Cur N) (sym (PO.val-inj N xo (proj₂ (cur-val cr)) e₁)) (sym (PO.val-inj N xo (proj₂ (cur-last cr)) e′)) cr

    ex-runs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → B.oM N q (out a) → XRun* N (B.val* N q) → XRun N q
    ex-runs← N xo r* = runs-back N xo (cur← N r*)

    exJ : B.Joiner
    exJ = record
      { op = exhaustᶠ ; Runs = XRun ; Off = λ _ _ _ → ⊥ ; Runs* = XRun* ; Off* = λ _ _ _ → ⊥
      ; tr→ = λ {N} x → ex-tr→ n f s uρ p {N} x
      ; tr← = λ {N} j → ex-tr← n f s uρ p {N} j
      ; tr*→ = λ {N} y → ex-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y
      ; tr*← = λ {N} j → ex-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} j
      ; done? = ex-done? ; done*? = ex-done*? ; runs→ = ex-runs→ ; runs← = ex-runs←
      ; off-up = λ { _ () } ; left-on = λ _ _ _ _ _ → inj₁ (λ ())
      ; left-on* = λ _ _ _ _ _ → inj₁ (λ ()) ; left-pin* = λ { _ _ _ _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ _ _ () }
      ; seat-runs = λ { _ _ _ _ _ () }
      ; lead-on = λ _ _ _ _ _ _ _ _ _ _ → inj₁ (λ ()) }

    module HX = JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk exJ

    -- The exhaust's end, at its outer's end and at a lane's, the image's:
    -- no lane is cut off on either side.
    module XD = MergeParts.PartsOrd.DoneBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk exJ (λ _ _ _ ()) (λ _ _ _ ())

    -- WHAT THE EXHAUST OWES ITS HANGS: its end alike in two cuts
    -- agreeing up to it, and a lane's row run in a shallower cut before
    -- which its image or placement lies.
    module XA = MergeTab.AgreeBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk exJ
    module XV = MergeTab.AgreeBy.AgreeVia n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk exJ (λ N b → b)

    -- A running lane's elaborated boundaries are the exhaust's.
    ex-lb : ∀ {N q* a b g} → B.oM* N q* (out a) → XRun* N q* → HX.BdLM* N q* a b g → jbd* exhaustᶠ N b g
    ex-lb {g = free}   x r y = laneB x r y (λ ())
    ex-lb {g = held _} x r y = laneH x r y (λ ())

    ex-lc : XA.LaneCl
    ex-lc {N} {z} {q*} {a*} cl x r _ {b} {g} y = cl {b} {g} (ex-lb {N} {q*} {a*} {b} {g} x r y)
    module ER = ExhaustRuns B.oM* B.LM*

    -- Two cuts agreeing up to a row on the outer and on every lane run
    -- the same lanes there (`ExhaustRuns`).
    ex-ra : XA.RunsAgree
    ex-ra oa la qz = ER.runs→ oa (λ x r yz _ → upto (la x r (λ ())) yz) qz , ER.runs← oa (λ x r yz _ → upto (la x r (λ ())) yz) qz

    ex-done*-agree : ∀ {N N′ z} → N ≤ N′ → HX.CQ N z → (HX.MJ*.J.Done N z → HX.MJ*.J.Done N′ z) × (HX.MJ*.J.Done N′ z → HX.MJ*.J.Done N z)
    ex-done*-agree {N} {N′} {z} = XV.done*-agree (λ {N₀} {z₀} {q₀} {a₀} → ex-lc {N₀} {z₀} {q₀} {a₀}) ex-ra (λ _ _ → (λ c → c) , (λ c → c)) {N} {N′} {z}

    -- A lane's row run in a deeper cut, whose elaborated value lies at
    -- or before the hang point, runs in the shallower one: the two
    -- agree up to that value on the outer and on every lane.
    ex-runs-pull : ∀ {N N′ q a z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : B.oM N q (out a)) (xo′ : B.oM N′ q (out a))
                 → HX.st* N q ≡ HX.st* N′ q → XRun N′ q → laneX (HX.st* N′ q) ≼ z → HX.CQ N z → XRun N q
    ex-runs-pull {N} {N′} {q} {a} {z} le xo xo′ st≡ rn′ bd cl = ex-runs← N xo (subst (XRun* N) (sym v≡) r*)
      where
        v≡ : B.val* N q ≡ B.val* N′ q
        v≡ = ⊕-injˡ (B.val* N q) (B.val* N′ q) (trans (sym (HX.bdl*-sv N xo)) (trans st≡ (HX.bdl*-sv N′ xo′)))

        hv : B.val* N′ q ≼ z
        hv = ≼-trans {B.val* N′ q} {laneX (HX.st* N′ q)} {z} (⊑-≼ (HX.val*-⊑-lane N′ xo′)) bd

        clv : HX.CQ N (B.val* N′ q)
        clv = HX.clear-≼ (B.val* N′ q) z hv cl

        r* : XRun* N (B.val* N′ q)
        r* = ER.runs← {N} {N′} {B.val* N′ q} {B.val* N′ q} (XV.outer-agree {N} {N′} {B.val* N′ q} le clv) (λ {q₀} {a₀} {y₀} {e₀} x r yz _ → upto (XV.lanes-agree (λ {N₀} {z₀} {q₁} {a₁} → ex-lc {N₀} {z₀} {q₁} {a₁}) {N} {N′} {B.val* N′ q} {q₀} {a₀} le clv x r (λ ())) {y₀} {e₀} yz) (≼-refl {B.val* N′ q}) (ex-runs→ N′ xo′ rn′)

    exH : HX.Hangs
    exH = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ _ ()
      ; cut→ = λ N _ _ _ _ _ () ; cut← = λ N _ _ _ _ _ ()
      ; done-src = λ N {c} → XD.done-src N {c} ; done-lane = λ N {q} {a} {c} → XD.done-lane N {q} {a} {c}
      ; done*-agree = λ {N} {N′} {z} → ex-done*-agree {N} {N′} {z}
      ; lane-clear = λ {N} {N′} {q} {a} {k} {e} {m} {z} le xo xo′ st≡ _ _ rn′ _ _ _ _ bd cl →
          let rn = ex-runs-pull {N} {N′} {q} {a} {z} le xo xo′ st≡ rn′ bd cl
          in rn , (λ ()) , HX.lane-clear-by {N} {N′} {q} {a} {z} xo xo′ st≡ (λ {b} {g} y* → ex-lb (HX.each-row xo) (ex-runs→ N xo rn) y*) cl
      ; off? = λ _ _ _ → no (λ ())
      ; left-cut = λ { _ _ _ _ _ _ _ () _ _ } }

  -- The exhaust's core with its order facts, by the joiner's assembly.
  -- Over abstract hangs, then applied: the concrete hangs passed straight
  -- to `RestBy` exhaust the heap (`docs/agda-traps.md`).
  exhaust-by : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
            → JoinHang.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ExhaustTab.exJ Os Ls Lc al lk) → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* exhaustᶠ Sp
  exhaust-by Os Ls Lc al lk H = JoinRest.RestBy.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (ExhaustTab.exJ Os Ls Lc al lk) H

  exhaust-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* exhaustᶠ Sp
  exhaust-joined Os Ls Lc al lk = exhaust-by Os Ls Lc al lk (ExhaustTab.exH Os Ls Lc al lk)
