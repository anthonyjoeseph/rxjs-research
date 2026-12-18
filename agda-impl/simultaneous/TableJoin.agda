{-# OPTIONS --guardedness #-}

-- THE JOINERS' CORES (`flat-core`): each joiner's lanes' flatMap related
-- to the plain flatMap along `simultaneous.TableFlat`'s shared map.
--
-- A JOINER'S CUTS BACK ARE ITS DENOTATION'S (`mg-back`, `sw-back`).  A
-- table is its cut program's, so two cuts of the plain joiner agree up
-- to a row once their outers do and every lane the joiner reads there
-- does (`denotation.Laws.Join`, one policy over all four joiners).  The
-- policy carries the switch's negative condition: a lane is read only
-- uncut, and past its cut only the pins of its uncut connects.  So the
-- switch owes what the merge owes, its lanes up to their cuts, and a pin
-- leaf besides; what each owes is the elaborated side, the core agreeing
-- up to a row's image putting the outer and the lanes read in agreement.
module simultaneous.TableJoin where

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
open import simultaneous.MergeOrd using (module MergeOrd)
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
open import simultaneous.JoinHang using (module JoinHang)
open import simultaneous.JoinRest using (module JoinRest)
open import simultaneous.TableSwitch using (module Switching)
open import simultaneous.TableExhaust using (module Exhausting)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- What the plain joiners run, the same in every environment.
module Runs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) (p : Pos) where
  open Vals n s ρ p using (S)

  -- The bounded merge's entries at a cut: each value with its
  -- subscriptions.
  entriesAt : ℕ → ∀ N → List (ℕ × Pos × A × List (Pos × Tb.Listed B))
  entriesAt k N with S N
  ... | nothing = []
  ... | just o with BoundedL.levels k (afterL (λ a → listC (3 + N) n (f a) (ρ N))) o
                      (L.length (values (rows o))) 0 [] (Order.nths (values (rows o)) 0)
  ...   | nothing = []
  ...   | just gs = gs


module Joiners {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module MO = MergeOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JH = JoinHang n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JR = JoinRest n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module TS = Switching n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module TX = Exhausting n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- The cut programs

  ρD : ℕ → DenEnv Γ
  ρD N = den (lw env) N

  sD : ℕ → Den A
  sD N = capprox (3 + N) n s (ρD N)

  fD : ℕ → A → Den B
  fD N a = capprox (3 + N) n (f a) (ρD N)

  ----------------------------------------------------------------------
  -- The joiners

  module Joins {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE: a value's lane subscribed under its row when
    -- fewer than `k` lanes are live there, else queued under the end of
    -- the lane whose end frees its slot.  The queue's state is a run's,
    -- so the lanes are enumerated level by level as the listing
    -- subscribes them; a queued lane's record is had from the lane it
    -- waited on, at its end.
    module ConcatTab (k : ℕ) where
      P′ Q′ : ℕ → _
      P′ = Pd (mergeᶠ (just k))
      Q′ = λ N → listC (3 + N) n (core (mergeᶠ (just k))) (ρ*c N) c₁

      entriesAt : ∀ N → List (ℕ × Pos × A × List (Pos × Tb.Listed B))
      entriesAt = Runs.entriesAt n f s ρ p k

      -- A subscription's lane: its value's, under the value's row, or a
      -- queued one, under the end of the lane it waited on.
      one : ∀ N → Pos → A → List (LaneRec N) → Pos × Tb.Listed B → List (LaneRec N)
      one N q a acc (st , _) = if does (st ≟ᵖ (q ⊕ [ ix 1 ]))
                               then maybe (λ v → [ valRec N v ]) [] (valAtPos N q)
                               else maybe (λ { (R , cx) → [ queuedRec N R cx a ] }) [] (waitedOn acc (up st))

      -- Each entry's lanes, after those of the levels before.
      recs : ∀ N → List (ℕ × Pos × A × List (Pos × Tb.Listed B)) → List (LaneRec N) → List (LaneRec N)
      recs N []                       acc = acc
      recs N ((_ , q , a , ss) ∷ es) acc = recs N es (acc ++ L.concatMap (one N q a acc) ss)

      open Tabs (mergeᶠ (just k)) (λ N → recs N (entriesAt N) [])

      module CCP (N : ℕ) = PlaceBy p c₁ (φ′ N) (Put′ N) (Late′ N) (P′ N) (TR (Q′ N))

      -- A row's image, or its put, as its correspondence owes.
      cc-out : ℕ → Pos → Ev B → Set
      cc-out N k e = (CCP.Imaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × CCP.PutAt N k)

      -- WHAT THE BOUNDED MERGE OWES BEYOND ITS ROWS: the fields its correspondence
      -- shares with the merge's, its place from where its image rows lie.
      postulate
        cc-late-put   : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → TR (P′ N) k e → e ≡ skip × CCP.PutAt N k
        cc-pin→       : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (P′ N) k (pin r) → CCP.PinAt N k r
        cc-put-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (P′ N) k skip → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
        cc-pin-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (P′ N) k (pin r) → Put′ N k l → TR (P′ N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
        cc-shown←     : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′
                       → Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (P′ N) k e × Unpinned e × ¬ Late′ N k × Matches e e′
        cc-reach      : ∀ N ⦃ _ : OkAt Sp N ⦄ → CCP.Reach N
        cc-mono       : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P′ N) k e → TR (P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
        cc-inst       : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P′ N) k e → TR (P′ N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
                       → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
        cc-home       : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)

      postulate
        -- each row of the bounded merge, imaged or put
        cc-row→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P′ N) k e → Unpinned e → cc-out N k e


      cc-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₁ (φ′ N) (Put′ N) (Late′ N) (TR (P′ N)) (TR (Q′ N))
      cc-corr N = CCP.corr-by N (cc-row→ N) (cc-late-put N) (cc-pin→ N) (cc-put-before N) (cc-pin-before N) (cc-shown← N)
                     (cc-reach N) (cc-mono N) (cc-inst N) (cc-home N)

      postulate
        cc-in-bk       : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
        cc-after-φ     : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₁ ≼ φ′ N k

      -- THE BOUNDED MERGE'S HANGS: its outer's boundaries, and each running
      -- lane's before the lane's cut; each partnered with its image's.
      postulate
        cc-bcorr    : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (jbd (mergeᶠ (just k)) N) (jbd* (mergeᶠ (just k)) N)
        cc-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd (mergeᶠ (just k))) (jbd* (mergeᶠ (just k)))
        -- every row not late imaged at a row of the elaborated join
        cc-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {y} → Own (TR (P′ N)) (Late′ N) y → Σ (Ev (IE B)) (TR (Q′ N) (φ′ N y))

      -- A put skip is imaged as any row is, so over no boundary.
      cc-put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) y skip → ¬ Late′ N y → Put′ N y l → jbd* (mergeᶠ (just k)) N b g → ¬ φ′ N y ⊑ b
      cc-put-off* x nl _ b₀ = Cuts.Bounded.gap (jbounded* (mergeᶠ (just k))) b₀ (proj₂ (cc-img _ (skip , x , tt , nl)))

      cc-got : ∀ N → Got (P′ N)
      cc-got N = pd-got (mergeᶠ (just k)) N

      cc-pin-in : ∀ {N l r} → TR (P′ N) l (pin r) → T (inside r l)
      cc-pin-in {N} = pd-pin-in {mergeᶠ (just k)} {N}

      cc-after : ∀ {N k e} → TR (P′ N) k e → p ≼ k
      cc-after {N} = pd-after {mergeᶠ (just k)} {N}

      cc-got* : ∀ N → Got (Q′ N)
      cc-got* N = got-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} (uρ*c N) c₁

      cc-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
      cc-pin-in* {N} = pin-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
      cc-after* {N} = after-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
      cc-pin-after* {N} = pin-after-ok (3 + N) n (core (mergeᶠ (just k))) {ρ*c N} c₁

      cc-rel : Rel Sp (Pd (mergeᶠ (just k))) Q′ p c₁
      cc-rel = record
        { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = cc-corr ; bk = bk′ ; in-bk = cc-in-bk ; pb-few = pb-few′
        ; func = pd-func {(mergeᶠ (just k))} ; func* = core-func {(mergeᶠ (just k))} ; flat = pd-flat {(mergeᶠ (just k))} ; flat* = core-flat {(mergeᶠ (just k))}
        ; pin-in = cc-pin-in ; pin-in* = cc-pin-in* ; got = cc-got ; got* = cc-got*
        ; after = cc-after ; after* = cc-after* ; after-φ = cc-after-φ ; pin-after* = cc-pin-after*
        ; Bd = jbd (mergeᶠ (just k)) ; Bd* = jbd* (mergeᶠ (just k)) ; bounded = jbounded (mergeᶠ (just k)) ; bounded* = jbounded* (mergeᶠ (just k)) ; bcorr = cc-bcorr ; across = across-of cc-bcorr cc-stable ; steady = steady-of cc-stable ; skip-off* = cc-put-off* }

      -- THE BOUNDED MERGE'S ORDER FACTS: a queued lane's rows are its
      -- own lane's, imaged under its value's image as a running lane's.
      postulate
        cc-order : RestAt (maps env) ρ p p* cc-rel

  -- Each joiner's core.  The three hung as a joiner's are named as
  -- `JoinRest.RestBy` names the Rel its order facts are about, joiner and
  -- hangs spelled as their order facts spell them.
  mergeJ′ : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
          → MergeTab.MCo.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
  mergeJ′ Os Ls Lc al lk = MergeTab.MCo.Joiners.mergeJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

  merge-core : Core (mergeᶠ nothing)
  merge-core Os Ls Lc al lk = JR.RestBy.R Os Ls Lc al lk (mergeJ′ Os Ls Lc al lk) (MergeTab.Over.mergeH n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk)

  merge-order : ∀ {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → RestAt (maps env) ρ p p* (JR.RestBy.R Os Ls Lc al lk (mergeJ′ Os Ls Lc al lk) (MergeTab.Over.mergeH n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk))
  merge-order Os Ls Lc al lk = JR.RestBy.rest Os Ls Lc al lk (mergeJ′ Os Ls Lc al lk) (MergeTab.Over.mergeH n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk)

  concat-core : ∀ k → Core (mergeᶠ (just k))
  concat-core k Os Ls Lc al lk = Joins.ConcatTab.cc-rel Os Ls Lc al lk k

  switch-core : Core switchᶠ
  switch-core Os Ls Lc al lk = JR.RestBy.R Os Ls Lc al lk (TS.SwitchTab.swJ Os Ls Lc al lk) (TS.SwitchTab.swH Os Ls Lc al lk)

  exhaust-core : Core exhaustᶠ
  exhaust-core Os Ls Lc al lk = JR.RestBy.R Os Ls Lc al lk (TX.ExhaustTab.exJ Os Ls Lc al lk) (TX.ExhaustTab.exH Os Ls Lc al lk)

  flat-core : ∀ op → Core op
  flat-core (mergeᶠ nothing)  = merge-core
  flat-core (mergeᶠ (just k)) = concat-core k
  flat-core switchᶠ           = switch-core
  flat-core exhaustᶠ          = exhaust-core

  -- EVERY JOINER'S ORDER FACTS: the three whose lanes run as the
  -- merge's by the joiner's assembly (`JoinRest.RestBy`), the bounded
  -- merge's by its own.
  flat-order : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → RestAt (maps env) ρ p p* (flat-core op Os Ls Lc al lk)
  flat-order (mergeᶠ nothing)  = merge-order
  flat-order (mergeᶠ (just k)) Os Ls Lc al lk = Joins.ConcatTab.cc-order Os Ls Lc al lk k
  flat-order switchᶠ           Os Ls Lc al lk = JR.RestBy.rest Os Ls Lc al lk (TS.SwitchTab.swJ Os Ls Lc al lk) (TS.SwitchTab.swH Os Ls Lc al lk)
  flat-order exhaustᶠ          Os Ls Lc al lk = JR.RestBy.rest Os Ls Lc al lk (TX.ExhaustTab.exJ Os Ls Lc al lk) (TX.ExhaustTab.exH Os Ls Lc al lk)

  -- Every joiner's core hangs as its tree does.
  flat-core-pin : ∀ op {Sp} Os Ls Lc (al : Aligned (maps env) ρ Sp p p*) lk → SameBd (Rel.Bd (flat-core op Os Ls Lc al lk)) (jbd op)
  flat-core-pin (mergeᶠ nothing)  _ _ _ _ _ = same-bd
  flat-core-pin (mergeᶠ (just k)) _ _ _ _ _ = same-bd
  flat-core-pin switchᶠ           _ _ _ _ _ = same-bd
  flat-core-pin exhaustᶠ          _ _ _ _ _ = same-bd
