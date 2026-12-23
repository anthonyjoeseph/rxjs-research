{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE AS A SEATING (`MergeCorr.Joiners.Seating`): its
-- lanes are the merge's, each seated where the listing subscribes it,
-- at its value's row or, queued, at the end of the lane whose end frees
-- its slot.  A queued lane hands its place on at that end
-- (`Bounded.Queued`); no lane is cut off.  Its correspondence is then
-- the shared assembly's (`MergeOrd.SeatOrdBy.Fields.j-corr`), over the
-- seating's order facts.
--
-- A value's lane record is the listing's: the entries list each value
-- with its lane at the one start `Bounded.Starts` allows
-- (`quickcheck.Tabled.Exact.Bounded`), and the records are built level by
-- level from them (`recs`), a queued lane's from the lane it waited on.
-- A value whose lane the listing never starts has no row, so its
-- record is its value's and its rows (`RT`) are none.
--
-- DEAD ROUTE: every lane's subscription under its chain's root value's
--   second child, and two lanes on one root one behind the other, fail
--   past a lane ending at a timer row: the row opens a new instant, so
--   the lane queued behind it lies under no source row.
module simultaneous.ConcatSeat where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_; length)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Maybe.Properties using (just-injective)
import Data.Maybe as M
open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≮0; <-cmp)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there; any?)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import denotation.Laws.Worlds using (Ok; InvD; _⊑_; ⊑-≼; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊕-injˡ; ⊕-injʳ; InvAt; W; W⁼; here; inW; step; plain-ix; w-up; Hots; nest; nest⁼; not-up; world-after)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Cut using (inv-sub)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import denotation.Laws.JoinInv using (ix10; ix01)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import simultaneous.Sends using (w-in)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; does; yes; no)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; pin; _≺_; _≼_; out; end; skip; EmissionSet; Ended; After; module Values)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Up using (up; up-⊕)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; values; afterL; module BoundedL; module Order)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Same; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableEnv using (LinkedOn; tab-at; tab-inv; admits-at; den-ex; den-ok; DenOf; Ren; Tab; Admits; EnvR; lw; lw*; Aligned; maps; Out; Parts; Fair; Twin; Order; ord-down; fair-to; fair-dn; BdFair; LaneAt; lane-of; LaneFair; LaneFree; fair-ord; AlignedAt; Lvl; cut; _⊕ˡ_; ⊑-⊕ˡ; Linked; lv-of; linked-l; linked-r; linked-l*; linked-r*; twin-ext; twin-sym; inst-ˡ;
  ⊑-cmp; rel-pre; under-past; module RestAt)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-ext; ≺-trans; ≼-trans; ticks; ≺-irrefl; ≼-split; ≺-absurd)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.HorizonJoin using (module CcJ; module JoinS)
open import simultaneous.CutParts using (cc-tr→; cc-tr←; module JoinCong)
open import simultaneous.ListTR using (ent; bounded-entries; laneD)
open import quickcheck.Tabled.Exact.Bounded using (LevelsFine)
open import quickcheck.Tabled.Exact.Base using (≟-true; ≟-refl)
open import simultaneous.SeatRecs using (Rising; rising-before; split; maybe-∈; no-just; endsAt-some; module LevelsRise; module StartsOne; module Recs)
open import simultaneous.MergeHeld using (module MergeHeld; lastWith-h; lastWith-some; lastWith-none; lastWith-map; lastWith-cong; false-if; rowAt-I; rowAt-E; up-⊑)
open import simultaneous.TableFlat using (lastWith; lastWith-∈)
open import simultaneous.LaneEndSched using (laneX; laneL; laneXt)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.Instants using (btw)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.MergeCorr using (module MergeCorr; skip-out; flip⇔; ⇔-subst; dec)
open import simultaneous.MergeParts using (module MergeParts; ⊕ˡ-++)
open import simultaneous.JoinRest using (lvl-sub*; down)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.JoinHang using (sib-twin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module ConcatSeat {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ic₁ = MergeCorr.ic₁ n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- A listing's levels rise, read off its package with the listing a
  -- variable: never the listing itself, which runs the program.
  rising-pkg : ∀ K (ln : A → Pos → Maybe (Tb.Listed B)) {X : Tb.Listed A → Set} {Y : Tb.Listed A → List (ℕ × Pos × A × List (Pos × Tb.Listed B)) → Set}
    (P : Σ (Tb.Listed A) λ o → Σ (List (ℕ × Pos × A × List (Pos × Tb.Listed B))) λ G
           → X o × BoundedL.levels K ln o (length (values (rows o))) 0 [] (Order.nths (values (rows o)) 0) ≡ just G × Y o G)
    → Rising (proj₁ (proj₂ P))
  rising-pkg K ln (o , G , _ , eG , _) = proj₂ (LevelsRise.levels-rising K ln o (length (values (rows o))) 0 [] (Order.nths (values (rows o)) 0) eG)

  -- The bounded merge's entries at a cut: each value with its
  -- subscriptions, as the schedule starts them, level by level.
  opaque
    entriesAt : ℕ → ℕ → List (ℕ × Pos × A × List (Pos × Tb.Listed B))
    entriesAt k N = proj₁ (proj₂ (bounded-entries (3 + N) n k f s {ρ N} (uρ N) p))

    ent-fine : ∀ k N → LevelsFine k (laneD (3 + N) n f (ρ N)) (TR (S N)) (afterL (λ a → listC (3 + N) n (f a) (ρ N))) (entriesAt k N)
    ent-fine k N = proj₂ (proj₂ (proj₂ (proj₂ (bounded-entries (3 + N) n k f s {ρ N} (uρ N) p))))

    ent-rising : ∀ k N → Rising (entriesAt k N)
    ent-rising k N = rising-pkg k (afterL (λ a → listC (3 + N) n (f a) (ρ N))) (bounded-entries (3 + N) n k f s {ρ N} (uρ N) p)

  module Seat {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)

    module LCo = LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

    -- The bounded joins at a cut, plain and elaborated.
    module CB  = CcJ k oM (λ a q → LM a q)
    module CB* = CcJ k oM* (λ a q → LM* a q)

    -- A subscription's lane: its value's, under the value's row, or a
    -- queued one, under the end of the lane it waited on.
    oneBy : ∀ N → Pos → A → List (LaneRec N) → Pos → Bool → List (LaneRec N)
    oneBy N q a acc st true  = maybe′ (λ v → [ valRec N v ]) [] (valAtPos N q)
    oneBy N q a acc st false = maybe′ (λ w → [ queuedRec N (proj₁ w) (proj₂ w) a ]) [] (waitedOn acc (up st))

    one : ∀ N → Pos → A → List (LaneRec N) → Pos × Tb.Listed B → List (LaneRec N)
    one N q a acc (st , _) = oneBy N q a acc st (does (st ≟ᵖ (q ⊕ [ ix 1 ])))

    -- Each entry's lanes, after those of the levels before, each tagged
    -- with its value's row.
    module SR (N : ℕ) = Recs (one N)

    Seats : ∀ N → List (LaneRec N)
    Seats N = SR.recs N (entriesAt k N) []

    -- A value's lane record: the listing's, or its value's where the
    -- listing starts none.
    RCc : ∀ N {q a} → oM N q (out a) → LaneRec N
    RCc N {q} {a} xo =
      maybe′ proj₂ (valRec N (valAt q a (proj₁ (mg-valAt N xo))))
        (lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT N (entriesAt k N) []))

    -- A value's lane started where its record is subscribed.
    Started : ∀ N {q a} → oM N q (out a) → Set
    Started N {q} {a} xo = Σ ℕ λ i → Σ Pos λ s′ → CB.BN.Sub N i q s′ a × s′ ≡ LaneRec.st (RCc N xo)

    -- The value at `q`'s lane, wherever the schedule subscribes it, read
    -- off its listing as is.
    LaneC : ℕ → Pos → A → EmissionSet B
    LaneC N q a y e = Σ ℕ λ i → Σ Pos λ s′ → CB.BN.Sub N i q s′ a × LM a s′ N y e × s′ ≺ y

    LaneC* : ℕ → Pos → A → EmissionSet (IE B)
    LaneC* N q a y e = Σ ℕ λ i → Σ Pos λ s′ → CB*.BN.Sub N i q s′ a × LM* a s′ N y e × s′ ≺ y

    ----------------------------------------------------------------------
    -- THE RECORDS AGAINST THE SCHEDULE.
    module SO (N : ℕ) = StartsOne k (CB.fD N) (oM N)
    module NT (N : ℕ) = Nths (oM N)

    -- The lane among some that ends at an end of one of them.
    waitedOn-some : ∀ {N} (Rs : List (LaneRec N)) {R c} → R ∈ Rs → TR (LaneRec.tab R) c end
                  → Σ (Σ (LaneRec N) λ R′ → TR (LaneRec.tab R′) c end) λ w → waitedOn Rs c ≡ just w
    waitedOn-some (R₁ ∷ Rs) {c = c} (here refl) x with endsAt (LaneRec.tab R₁) c in eq
    ... | just x′ = (R₁ , x′) , refl
    ... | nothing with trans (sym eq) (proj₂ (endsAt-some {m = LaneRec.tab R₁} x))
    ...   | ()
    waitedOn-some (R₁ ∷ Rs) {c = c} (there m) x with endsAt (LaneRec.tab R₁) c
    ... | just x′ = (R₁ , x′) , refl
    ... | nothing = waitedOn-some Rs m x

    queued-∈ : ∀ N (a : A) acc c (w : Σ (LaneRec N) λ R → TR (LaneRec.tab R) c end) → waitedOn acc c ≡ just w
             → queuedRec N (proj₁ w) (proj₂ w) a ∈ maybe′ (λ w′ → [ queuedRec N (proj₁ w′) (proj₂ w′) a ]) [] (waitedOn acc c)
    queued-∈ N a acc c w e = subst (λ m → queuedRec N (proj₁ w) (proj₂ w) a ∈ maybe′ (λ w′ → [ queuedRec N (proj₁ w′) (proj₂ w′) a ]) [] m) (sym e) (here refl)

    -- A subscription's record is subscribed there, for its value.
    oneBy-sound : ∀ N {q a acc s R} (d : Dec (s ≡ q ⊕ [ ix 1 ])) → oM N q (out a) → Σ Pos (λ c → s ≡ c ⊕ [ ix 1 ])
                → R ∈ oneBy N q a acc s (does d) → LaneRec.st R ≡ s × LaneRec.a R ≡ a
    oneBy-sound N {q} (yes e) xo _ m =
      val-sound N (valAtPos N q) (λ {v} ev → ≟-true {ValAt.q v} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) (valsAt N) ev)) e xo m
      where
        val-sound : ∀ N {q s a R} (mv : Maybe (ValAt N)) → (∀ {v} → mv ≡ just v → ValAt.q v ≡ q) → s ≡ q ⊕ [ ix 1 ]
                  → oM N q (out a) → R ∈ maybe′ (λ v → [ valRec N v ]) [] mv → LaneRec.st R ≡ s × LaneRec.a R ≡ a
        val-sound N (just v) hq e′ xo′ (here eq) =
          trans (cong LaneRec.st eq) (trans (cong (_⊕ [ ix 1 ]) (hq refl)) (sym e′))
          , trans (cong LaneRec.a eq) (o-func (subst (λ z → oM N z (out (ValAt.a v))) (hq refl) (ValAt.row v)) xo′)
        val-sound N (just _) _ _ _ (there ())
        val-sound N nothing  _ _ _ ()
    oneBy-sound N {q} {a} {acc} (no ne) xo (c , refl) m = queued-sound N c (waitedOn acc (up (c ⊕ [ ix 1 ]))) m
      where
        queued-sound : ∀ N {a R} c (mw : Maybe (Σ (LaneRec N) λ R′ → TR (LaneRec.tab R′) (up (c ⊕ [ ix 1 ])) end))
                     → R ∈ maybe′ (λ w → [ queuedRec N (proj₁ w) (proj₂ w) a ]) [] mw → LaneRec.st R ≡ c ⊕ [ ix 1 ] × LaneRec.a R ≡ a
        queued-sound N c (just _) (here refl) = cong (_⊕ [ ix 1 ]) (up-⊕ c (ix 1)) , refl
        queued-sound N c (just _) (there ())
        queued-sound N c nothing  ()

    one-sound : ∀ N {i q a ls acc R} {sl : Pos × Tb.Listed B} → oM N q (out a) → CB.BN.Starts N i q ls (proj₁ sl) → R ∈ one N q a acc sl
              → LaneRec.st R ≡ proj₁ sl × LaneRec.a R ≡ a
    one-sound N {q = q} {sl = s , _} xo sts m = oneBy-sound N (s ≟ᵖ (q ⊕ [ ix 1 ])) xo (SO.start-pos N sts) m

    -- An entry's subscription has its record: its value's, or one queued
    -- at the end of a lane of a lower level, whose entry lies before.
    seated : ∀ F N {pre j q a ss post} → entriesAt k N ≡ pre ++ (j , q , a , ss) ∷ post → j < F
           → ∀ {sl} → sl ∈ ss → Σ (LaneRec N) λ R → R ∈ one N q a (SR.recs N pre []) sl
    seated zero    N eq () m
    seated (suc F) N {pre} {j} {q} {a} {ss} {post} eq lt {s , l} m = by (s ≟ᵖ (q ⊕ [ ix 1 ])) (SO.start-shape N sts)
      where
        fe = proj₁ (ent-fine k N) (subst ((j , q , a , ss) ∈_) (sym eq) (∈-++⁺ʳ pre (here refl)))
        sts = proj₁ (proj₁ (proj₂ fe) m)
        xo = NT.nth-val N (proj₁ fe)
        acc = SR.recs N pre []
        by : (d : Dec (s ≡ q ⊕ [ ix 1 ]))
           → s ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c → s ≡ c ⊕ [ ix 1 ] × q ≺ c × CB.BN.Kth N (_≡ c) (CB.BN.Sched N j) 0)
           → Σ (LaneRec N) λ R → R ∈ oneBy N q a acc s (does d)
        by (yes _) _ = valRec N (valAt q a (proj₁ (mg-valAt N xo)))
          , subst (λ v → valRec N (valAt q a (proj₁ (mg-valAt N xo))) ∈ maybe′ (λ v′ → [ valRec N v′ ]) [] v) (sym (proj₂ (mg-valAt N xo))) (here refl)
        by (no ne) (inj₁ e) = ⊥-elim (ne e)
        by (no ne) (inj₂ (c , e , _ , k₀)) = queuedRec N (proj₁ (proj₁ Wt)) (proj₂ (proj₁ Wt)) a , queued-∈ N a acc (up s) (proj₁ Wt) (proj₂ Wt)
          where
            SE = SO.sched-end N j k₀
            en = proj₂ (proj₂ SE)
            nth′ = proj₁ (proj₂ (proj₂ (proj₂ en)))
            sts′ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ en))))
            aft = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ en))))
            fa = proj₂ (ent-fine k N) nth′
            sl′ = proj₂ (proj₂ (proj₁ (ent-fine k N) (proj₂ fa))) sts′
            SP = split pre (rising-before pre (subst Rising eq (ent-rising k N)) (subst (λ z → (proj₁ SE , proj₁ en , proj₁ (proj₂ en) , proj₁ fa) ∈ z) eq (proj₂ fa)) (proj₁ (proj₂ SE)))
            IH = seated F N {proj₁ SP} {post = proj₁ (proj₂ SP) ++ (j , q , a , ss) ∷ post}
                   (trans eq (trans (cong (_++ (j , q , a , ss) ∷ post) (proj₂ (proj₂ SP))) (++-assoc (proj₁ SP) _ ((j , q , a , ss) ∷ post))))
                   (≤-trans (proj₁ (proj₂ SE)) (≤-pred lt)) (proj₂ sl′)
            os = one-sound N {sl = _ , proj₁ sl′} (NT.nth-val N nth′) sts′ (proj₂ IH)
            R∈ : proj₁ IH ∈ acc
            R∈ = subst (λ z → proj₁ IH ∈ SR.recs N z []) (sym (proj₂ (proj₂ SP))) (SR.one-∈ N (proj₁ SP) {post = proj₁ (proj₂ SP)} (proj₂ sl′) (proj₂ IH))
            tc : TR (LaneRec.tab (proj₁ IH)) c end
            tc = subst₂ (λ w b → TR (Tab n (f b) ρ w N) c end) (sym (proj₁ os)) (sym (proj₂ os)) (proj₁ (proj₁ aft))
            Wt : Σ (Σ (LaneRec N) λ R → TR (LaneRec.tab R) (up s) end) λ w → waitedOn acc (up s) ≡ just w
            Wt = subst (λ c′ → Σ (Σ (LaneRec N) λ R → TR (LaneRec.tab R) c′ end) λ w → waitedOn acc c′ ≡ just w)
                  (sym (trans (cong up e) (up-⊕ c (ix 1)))) (waitedOn-some acc R∈ tc)

    -- A value's record, read off the listing or its value's.
    rc-is : ∀ N {q a} (xo : oM N q (out a)) {t} → lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT N (entriesAt k N) []) ≡ just t → RCc N xo ≡ proj₂ t
    rc-is N {q} {a} xo e = cong (maybe′ proj₂ (valRec N (valAt q a (proj₁ (mg-valAt N xo))))) e

    rc-none : ∀ N {q a} (xo : oM N q (out a)) → lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT N (entriesAt k N) []) ≡ nothing
            → RCc N xo ≡ valRec N (valAt q a (proj₁ (mg-valAt N xo)))
    rc-none N {q} {a} xo e = cong (maybe′ proj₂ (valRec N (valAt q a (proj₁ (mg-valAt N xo))))) e

    -- A started lane's value has a tagged record.
    rec-of : ∀ N {i q a s′} → CB.BN.Sub N i q s′ a → Σ (LaneRec N) λ R → (q , R) ∈ SR.recsT N (entriesAt k N) []
    rec-of N {i} {q} (nth , sts) =
      proj₁ R₀ , subst (λ es → (q , proj₁ R₀) ∈ SR.recsT N es []) (sym (proj₂ (proj₂ SP))) (SR.recsT-⁺ N (proj₁ SP) (proj₂ sl) (proj₂ R₀))
      where
        fa = proj₂ (ent-fine k N) nth
        sl = proj₂ (proj₂ (proj₁ (ent-fine k N) (proj₂ fa))) sts
        SP = split (entriesAt k N) (proj₂ fa)
        R₀ = seated (suc i) N (proj₂ (proj₂ SP)) ≤-refl (proj₂ sl)

    -- A tagged record is a scheduled lane's, subscribed at its start.
    rec-sub : ∀ N {q′ R′} → (q′ , R′) ∈ SR.recsT N (entriesAt k N) []
            → Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂
    rec-sub N {q′} m with SR.recsT-⁻ N (entriesAt k N) m
    ... | pre₂ , j₂ , a₂ , ss₂ , post₂ , eq₂ , (s₂ , l₂) , sm , R∈ = j₂ , s₂ , a₂ , (nth₂ , sts₂) , one-sound N {sl = s₂ , l₂} (NT.nth-val N nth₂) sts₂ R∈
      where
        fe = proj₁ (ent-fine k N) (subst ((j₂ , q′ , a₂ , ss₂) ∈_) (sym eq₂) (∈-++⁺ʳ pre₂ (here refl)))
        nth₂ = proj₁ fe
        sts₂ = proj₁ (proj₁ (proj₂ fe) sm)

    -- One value, one lane.
    same-lane : ∀ N {i j q a a₂ s′ s₂} → CB.BN.Sub N i q s′ a → CB.BN.Sub N j q s₂ a₂ → s₂ ≡ s′ × a₂ ≡ a
    same-lane N (nth , sts) (nth₂ , sts₂) with NT.nth-inj N nth₂ nth
    ... | refl = SO.starts-unique N sts₂ sts , o-func (NT.nth-val N nth₂) (NT.nth-val N nth)

    -- A started lane's record is subscribed at its start, for its value.
    cc-rc-sub : ∀ N {i q a s′} (xo : oM N q (out a)) → CB.BN.Sub N i q s′ a → LaneRec.st (RCc N xo) ≡ s′ × LaneRec.a (RCc N xo) ≡ a
    cc-rc-sub N {i} {q} {a} {s′} xo (nth , sts) = go (lastWith hq (SR.recsT N (entriesAt k N) [])) refl
      where
        hq : Pos × LaneRec N → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq (SR.recsT N (entriesAt k N) []) ≡ m → LaneRec.st (RCc N xo) ≡ s′ × LaneRec.a (RCc N xo) ≡ a
        go nothing e = ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some hq (SR.recsT N (entriesAt k N) []) (proj₂ (rec-of N (nth , sts))) (≟-refl q)))))
        go (just (q′ , R′)) e = fin (rec-sub N (lastWith-∈ hq (SR.recsT N (entriesAt k N) []) e))
          where
            rc : RCc N xo ≡ R′
            rc = rc-is N xo e
            qq : q′ ≡ q
            qq = ≟-true {q′} {q} (lastWith-h hq (SR.recsT N (entriesAt k N) []) e)
            fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂)
                → LaneRec.st (RCc N xo) ≡ s′ × LaneRec.a (RCc N xo) ≡ a
            fin (j , s₂ , a₂ , sb , st≡ , a≡) =
              trans (cong LaneRec.st rc) (trans st≡ (proj₁ sl)) , trans (cong LaneRec.a rc) (trans a≡ (proj₂ sl))
              where
                sl = same-lane N {i} {j} {q} {a} {a₂} {s′} {s₂} (nth , sts) (subst (λ z → CB.BN.Sub N j z s₂ a₂) qq sb)

    -- A value's record seated at its row, or queued at the end of a lane
    -- of a lower level.
    SeatView : ∀ N {q a} → oM N q (out a) → Set
    SeatView N {q} xo = LaneRec.seat (RCc N xo) ≡ q
      ⊎ Σ ℕ λ j → Σ A λ a₂ → Values.Nth (oM N) j q a₂ × Σ Pos λ c → CB.BN.Starts N j q (CB.BN.Sched N j) (c ⊕ [ ix 1 ])
        × LaneRec.seat (RCc N xo) ≡ c × CB.BN.Kth N (_≡ c) (CB.BN.Sched N j) 0

    rc-seat : ∀ N {q a} (xo : oM N q (out a)) → SeatView N xo
    rc-seat N {q} {a} xo = go (lastWith hq (SR.recsT N (entriesAt k N) [])) refl
      where
        hq : Pos × LaneRec N → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq (SR.recsT N (entriesAt k N) []) ≡ m → SeatView N xo
        go nothing e = inj₁ (cong LaneRec.seat (rc-none N xo e))
        go (just (q′ , R′)) e = fin (rec-sub N (lastWith-∈ hq (SR.recsT N (entriesAt k N) []) e))
          where
            qq : q′ ≡ q
            qq = ≟-true {q′} {q} (lastWith-h hq (SR.recsT N (entriesAt k N) []) e)
            fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂) → SeatView N xo
            fin (j₂ , s₂ , a₂ , sb′ , st≡ , _) = shape (SO.start-shape N (proj₂ sb))
              where
                sb : CB.BN.Sub N j₂ q s₂ a₂
                sb = subst (λ z → CB.BN.Sub N j₂ z s₂ a₂) qq sb′
                stq : LaneRec.seat (RCc N xo) ⊕ [ ix 1 ] ≡ s₂
                stq = trans (cong LaneRec.st (rc-is N xo e)) st≡
                shape : s₂ ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c → s₂ ≡ c ⊕ [ ix 1 ] × q ≺ c × CB.BN.Kth N (_≡ c) (CB.BN.Sched N j₂) 0) → SeatView N xo
                shape (inj₁ e₁) = inj₁ (⊕-injˡ (LaneRec.seat (RCc N xo)) q (trans stq e₁))
                shape (inj₂ (c , e₁ , _ , k₀)) =
                  inj₂ (j₂ , a₂ , proj₁ sb , c , subst (CB.BN.Starts N j₂ q (CB.BN.Sched N j₂)) e₁ (proj₂ sb) , ⊕-injˡ (LaneRec.seat (RCc N xo)) c (trans stq e₁) , k₀)

    -- A record's table is its value's at its subscription.
    tab-of : ∀ N (R : LaneRec N) {s₀ a₀ c e} → LaneRec.st R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (Tab n (f a₀) ρ s₀ N) c e → TR (LaneRec.tab R) c e
    tab-of N R refl refl y = y

    -- The lane a queued one waited on: of a lower level, started, its
    -- record ending at the queued one's seat, subscribed before.
    Waited : ∀ N → ℕ → Pos → Set
    Waited N j c = Σ ℕ λ j′ → j′ < j × Σ Pos λ q′ → Σ A λ a′ → Σ (Values.Nth (oM N) j′ q′ a′) λ nth′
      → (Started N (NT.nth-val N nth′) × TR (LaneRec.tab (RCc N (NT.nth-val N nth′))) c end) × LaneRec.st (RCc N (NT.nth-val N nth′)) ≺ c

    -- Over its parts as variables: a projection of the schedule against
    -- its `where` name compares two whole records (`docs/agda-traps.md`).
    waited-of : ∀ N {j c j′ q′ a′ s₀} → j′ < j → (nth′ : Values.Nth (oM N) j′ q′ a′) → CB.BN.Starts N j′ q′ (CB.BN.Sched N j′) s₀
              → TR (Tab n (f a′) ρ s₀ N) c end → s₀ ≺ c → Waited N j c
    waited-of N {c = c} {j′} {q′} {a′} {s₀} lt nth′ sts′ y l =
      j′ , lt , q′ , a′ , nth′ , ((j′ , s₀ , (nth′ , sts′) , sym (proj₁ r)) , tab-of N (RCc N (NT.nth-val N nth′)) (proj₁ r) (proj₂ r) y)
      , subst (_≺ c) (sym (proj₁ r)) l
      where
        r = cc-rc-sub N (NT.nth-val N nth′) (nth′ , sts′)

    waited : ∀ N {j c} → CB.BN.Kth N (_≡ c) (CB.BN.Sched N j) 0 → Waited N j c
    waited N {j} {c} k₀ = go (SO.sched-end N j k₀)
      where
        go : _ → Waited N j c
        go (_ , lt , _ , _ , _ , nth′ , sts′ , (y , _) , l) = waited-of N lt nth′ sts′ y l

    ----------------------------------------------------------------------
    -- EVERY SEAT IN A VALUE'S WORLD: a value's lane under its row's
    -- second child, a queued one under the end of the lane it waited on,
    -- in that lane's world; so no seat holds the source's rows.
    module IO (N : ℕ) = InvAt (tab-at n s uρ (lw env) ad N)
    module IR {N} (R : LaneRec N) = InvAt (tab-at n (f (LaneRec.a R)) uρ (lw env) (LaneRec.adm R) N)

    Hs : ℕ → Pos → Set
    Hs N = Hots (DenOf.den (lw env) N)

    Rooted′ : ∀ N → LaneRec N → Set
    Rooted′ N R = Σ Pos λ q₀ → Σ A λ a₀ → TR (S N) q₀ (out a₀) × W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) (LaneRec.st R)

    waitedOn-∈ : ∀ {N} (Rs : List (LaneRec N)) {c w} → waitedOn Rs c ≡ just w → proj₁ w ∈ Rs
    waitedOn-∈ (R₁ ∷ Rs) {c} e with endsAt (LaneRec.tab R₁) c
    waitedOn-∈ (R₁ ∷ Rs) refl | just x = here refl
    waitedOn-∈ (R₁ ∷ Rs) e    | nothing = there (waitedOn-∈ Rs e)

    rooted-oneBy : ∀ N {q a acc st R} b → (∀ {R′} → R′ ∈ acc → Rooted′ N R′) → R ∈ oneBy N q a acc st b → Rooted′ N R
    rooted-oneBy N {q} true _ m =
      let (v , _ , eq) = maybe-∈ {g = valRec N} (valAtPos N q) m
      in subst (Rooted′ N) (sym eq) (ValAt.q v , ValAt.a v , ValAt.row v , here)
    rooted-oneBy N {q} {a} {acc} {st} false ra m =
      subst (Rooted′ N) (sym (proj₂ (proj₂ Pq))) (go (ra (waitedOn-∈ acc (proj₁ (proj₂ Pq)))))
      where
        Pq = maybe-∈ {g = λ w → queuedRec N (proj₁ w) (proj₂ w) a} (waitedOn acc (up st)) m
        w′ = proj₁ Pq
        go : Rooted′ N (proj₁ w′) → Rooted′ N (queuedRec N (proj₁ w′) (proj₂ w′) a)
        go (q₀ , a₀ , r , w) = q₀ , a₀ , r , inW (w-in w (step (inW (IR.world (proj₁ w′) (proj₂ w′))) plain-ix))

    rooted-recs : ∀ N es {acc} → (∀ {R} → R ∈ acc → Rooted′ N R) → ∀ {R} → R ∈ SR.recs N es acc → Rooted′ N R
    rooted-recs N []                     ra m = ra m
    rooted-recs N ((j , q , a , ss) ∷ es) {acc} ra m = rooted-recs N es ra′ m
      where
        ra′ : ∀ {R} → R ∈ acc ++ SR.new N acc (j , q , a , ss) → Rooted′ N R
        ra′ {R} m′ with ∈-++⁻ acc m′
        ... | inj₁ h = ra h
        ... | inj₂ h with SR.cm⁻ N {g = one N q a acc} {xs = ss} h
        ...   | (s′ , l′) , _ , h′ = rooted-oneBy N (does (s′ ≟ᵖ (q ⊕ [ ix 1 ]))) ra h′

    seats-rooted : ∀ N {R} → R ∈ Seats N → Rooted′ N R
    seats-rooted N = rooted-recs N (entriesAt k N) (λ ())

    -- A seat's row lies in a value's world.
    seat-world : ∀ N {R y e} → R ∈ Seats N → TR (LaneRec.tab R) y e
               → Σ Pos λ q₀ → Σ A λ a₀ → TR (S N) q₀ (out a₀) × W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) y
    seat-world N {R} m y with seats-rooted N m
    ... | q₀ , a₀ , r , w = q₀ , a₀ , r , inW (w-in w (IR.world R y))

    -- A position no seat holds, or ends just above.
    unheld-c : ∀ N {y} → (∀ {q₀ a₀} → TR (S N) q₀ (out a₀) → W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) y → ⊥) → holder (Seats N) y ≡ nothing
    unheld-c N {y} none = lastWith-none (λ R → rowAt (LaneRec.tab R) y) (Seats N) λ m → false-if λ h →
      let W₀ = seat-world N m (proj₂ (rowAt-E _ h)) in none (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀)))

    no-end-c : ∀ N {y} → (∀ {q₀ a₀} → TR (S N) q₀ (out a₀) → W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) (up y) → ⊥)
             → lastWith (λ R → endAt (LaneRec.tab R) (up y)) (Seats N) ≡ nothing
    no-end-c N {y} none = lastWith-none (λ R → endAt (LaneRec.tab R) (up y)) (Seats N) λ m → false-if λ h →
      let W₀ = seat-world N m (endAt-E _ h) in none (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀)))

    -- No source row lies under a value's world, nor its marker.
    src-out : ∀ N {k e q₀ a₀ w} → TR (S N) k e → TR (S N) q₀ (out a₀) → W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) w → w ⊑ k → ⊥
    src-out N x r w le = IO.under N r x plain-ix w le

    mark-out : ∀ N {q a q₀ a₀} → TR (S N) q (out a) → TR (S N) q₀ (out a₀) → W⁼ (Hs N) (q₀ ⊕ [ ix 1 ]) (q ⊕ [ ix 0 ]) → ⊥
    mark-out N {q} {q₀ = q₀} xo r w with w-up {x = q} {l = ix 0} plain-ix w
    ... | inj₁ eq = ix10 (⊕-injʳ q₀ q eq)
    ... | inj₂ w′ = IO.under N r xo plain-ix w′ (⊑-refl q)

    cc-unheld : ∀ N {y e} → TR (S N) y e → holder (Seats N) y ≡ nothing
    cc-unheld N {y} x = unheld-c N λ r w → src-out N x r w (⊑-refl y)

    cc-mark-unheld : ∀ N {q a} → TR (S N) q (out a) → holder (Seats N) (q ⊕ [ ix 0 ]) ≡ nothing
    cc-mark-unheld N xo = unheld-c N λ r w → mark-out N xo r w

    cc-end-above : ∀ N {y e} → TR (S N) y e → lastWith (λ R → endAt (LaneRec.tab R) (up y)) (Seats N) ≡ nothing
    cc-end-above N {y} x = no-end-c N λ r w → src-out N x r w (up-⊑ y)

    cc-mark-above : ∀ N {q a} → TR (S N) q (out a) → lastWith (λ R → endAt (LaneRec.tab R) (up (q ⊕ [ ix 0 ]))) (Seats N) ≡ nothing
    cc-mark-above N {q} xo = no-end-c N λ r w → src-out N xo r w (subst (_⊑ q) (sym (up-⊕ q (ix 0))) (⊑-refl q))

    -- A hand-off decided: some entry starts a lane at the second child.
    cc-hand? : ∀ N c → Dec (CB.BN.Queued N c)
    cc-hand? N c with any? (λ e → any? (λ sl → proj₁ sl ≟ᵖ (c ⊕ [ ix 1 ])) (proj₂ (proj₂ (proj₂ e)))) (entriesAt k N)
    ... | yes h with find h
    ...   | (j , q , a , ss) , me , h′ with find h′
    ...     | (s′ , l) , ms , refl = yes (j , q , a , proj₁ (proj₁ (ent-fine k N) me) , proj₁ (proj₁ (proj₂ (proj₁ (ent-fine k N) me)) ms))
    cc-hand? N c | no ¬h = no absent
      where
        absent : ¬ CB.BN.Queued N c
        absent (j , q , a , nth , sts) = ¬h (lose me (lose (proj₂ sl) refl))
          where
            me = proj₂ (proj₂ (ent-fine k N) nth)
            sl = proj₂ (proj₂ (proj₁ (ent-fine k N) me)) sts

    ----------------------------------------------------------------------
    -- TWO LANES SHARE NO ROW: under distinct values' second children,
    -- or the later under an end of the earlier, whose rows keep clear of
    -- it (`denotation.Laws.BoundedInv`).
    module Lanes (N : ℕ) where
      -- `BoundedI`'s members reached by name: applying it here copies it
      -- into every consumer of the seating (`docs/agda-traps.md`).
      okN : Ok (Hs N) p
      okN = admits-at (lw env) ad N
      fiN : ∀ a → InvD (Hs N) (CB.fD N a)
      fiN a s′ oks = inv-sub proj₁ (tab-inv (3 + N) n (f a) (den-ex (lw env) N) (den-ok (lw env) N) (uρ N) s′ oks)
      IoN = tab-at n s uρ (lw env) ad N

      Lr = BoundedI.Lr okN k (CB.fD N) fiN IoN
      rel = λ {i i′ q s′ a q′ s₂ a′} → BoundedI.rel okN k (CB.fD N) fiN IoN {i} {i′} {q} {s′} {a} {q′} {s₂} {a′}
      apart-lead = λ {r r′ b b′ w y} → BoundedI.apart-lead okN k (CB.fD N) fiN IoN {r} {r′} {b} {b′} {w} {y}
      LI = λ {i q s′ a} → BoundedI.LI okN k (CB.fD N) fiN IoN {i} {q} {s′} {a}
      row-w = λ {i q s′ a y e} → BoundedI.row-w okN k (CB.fD N) fiN IoN {i} {q} {s′} {a} {y} {e}
      lane-end = λ {i q s′ a c c′} → BoundedI.lane-end okN k (CB.fD N) fiN IoN {i} {q} {s′} {a} {c} {c′}
      nest-lead = λ {i q s′ a c y y′} → BoundedI.nest-lead okN k (CB.fD N) fiN IoN {i} {q} {s′} {a} {c} {y} {y′}
      lr-w = λ {i q s′ a y} → BoundedI.lr-w okN k (CB.fD N) fiN IoN {i} {q} {s′} {a} {y}
      sub-fun = λ {i q q′ s′ s₂ a a′} → BoundedI.sub-fun okN k (CB.fD N) fiN IoN {i} {q} {q′} {s′} {s₂} {a} {a′}

      -- A lane's table row lies in its world.
      tw : ∀ {i q s₁ a y e} → CB.BN.Sub N i q s₁ a → TR (Tab n (f a) ρ s₁ N) y e → W (Hs N) s₁ y
      tw {s₁ = s₁} {a} sb x = InvAt.world (LI sb) (ent (3 + N) n (f a) (uρ N) s₁ x)

      -- The earlier lane's row, past its subscription, against the
      -- later's.
      early : ∀ {i i′ q s₁ a q′ s₂ a′ y e e′} → i < i′ → CB.BN.Sub N i q s₁ a → CB.BN.Sub N i′ q′ s₂ a′
            → After (CB.fD N a) s₁ y e → TR (Tab n (f a′) ρ s₂ N) y e′ → ⊥
      early {y = y} lt sb sb′ x x′ with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr xr′ ne (inW (nest rw (row-w sb x))) (nest rw′ (tw sb′ x′)) (⊑-refl y)
      ... | BoundedI.queued-in {c} ac Q v with c ≟ᵖ y
      ...   | yes refl = not-up (InvAt.real (LI sb) (proj₁ x)) (nest⁼ v (inW (tw sb′ x′))) (⊑-refl _)
      ...   | no ne = nest-lead sb ac Q (BoundedI.lr-row x (λ ay _ → ne (lane-end sb ac ay))) (nest v (tw sb′ x′)) (⊑-refl y)

      -- The earlier lane's shown row against the later's.
      early-lr : ∀ {i i′ q s₁ a q′ s₂ a′ y e′} → i < i′ → CB.BN.Sub N i q s₁ a → CB.BN.Sub N i′ q′ s₂ a′
               → Lr a s₁ y → TR (Tab n (f a′) ρ s₂ N) y e′ → ⊥
      early-lr {y = y} lt sb sb′ l x′ with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr xr′ ne (inW (nest rw (lr-w sb l))) (nest rw′ (tw sb′ x′)) (⊑-refl y)
      ... | BoundedI.queued-in ac Q v = nest-lead sb ac Q l (nest v (tw sb′ x′)) (⊑-refl y)

      -- The earlier lane's row against the later's world.
      late : ∀ {i i′ q s₁ a q′ s₂ a′ y e} → i < i′ → CB.BN.Sub N i q s₁ a → CB.BN.Sub N i′ q′ s₂ a′
           → TR (Tab n (f a) ρ s₁ N) y e → W (Hs N) s₂ y → ⊥
      late {s₁ = s₁} {a} {y = y} lt sb sb′ x w with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr′ xr (λ eq → ne (sym eq)) (inW (nest rw′ w)) (nest rw (tw sb x)) (⊑-refl y)
      ... | BoundedI.queued-in ac _ v = InvAt.under (LI sb) (proj₁ ac) (ent (3 + N) n (f a) (uρ N) s₁ x) plain-ix (nest⁼ v (inW w)) (⊑-refl y)

    -- One level, one value.
    sub-fun-at : ∀ N {i j q q′ s s′ a a′} → j ≡ i → CB.BN.Sub N j q′ s′ a′ → CB.BN.Sub N i q s a → q′ ≡ q × a′ ≡ a × s′ ≡ s
    sub-fun-at N refl sb₂ sb = Lanes.sub-fun N sb₂ sb

    -- A record lists a started lane's row past its subscription exactly
    -- when it is that lane's value's, whichever test reads the row.
    held-by-c : ∀ N (h : Maybe (Tb.Listed B) → Bool) {q a y e} → (∀ {m} → TR m y e → h m ≡ true) → (∀ {m} → h m ≡ true → Σ (Ev B) (TR m y))
              → (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) y e → LaneRec.st (RCc N xo) ≺ y
              → ∀ {t} → t ∈ SR.recsT N (entriesAt k N) [] → h (LaneRec.tab (proj₂ t)) ≡ does (proj₁ t ≟ᵖ q)
    held-by-c N h {q} {a} {y} {e} hI hE xo (i , s′ , sb , _) x lt {q′ , R′} m = go (rec-sub N m) (q′ ≟ᵖ q)
      where
        rc = cc-rc-sub N xo sb
        x′ : TR (Tab n (f a) ρ s′ N) y e
        x′ = subst₂ (λ w b → TR (Tab n (f b) ρ w N) y e) (proj₁ rc) (proj₂ rc) x
        aft : After (CB.fD N a) s′ y e
        aft = ent (3 + N) n (f a) (uρ N) s′ x′ , subst (_≺ y) (proj₁ rc) lt
        go : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂)
           → (d : Dec (q′ ≡ q)) → h (LaneRec.tab R′) ≡ does d
        go (j , s₂ , a₂ , sb₂ , st≡ , a≡) (yes qq) =
          trans (cong₂ (λ b w → h (Tab n (f b) ρ w N)) (trans a≡ (proj₂ sl)) (trans st≡ (proj₁ sl))) (hI x′)
          where
            sl = same-lane N {i} {j} {q} {a} {a₂} {s′} {s₂} sb (subst (λ z → CB.BN.Sub N j z s₂ a₂) qq sb₂)
        go (j , s₂ , a₂ , sb₂ , st≡ , a≡) (no ne) =
          false-if λ h′ → apart-c (<-cmp j i) (proj₂ (hE (trans (sym (cong₂ (λ b w → h (Tab n (f b) ρ w N)) a≡ st≡)) h′)))
          where
            apart-c : Tri (j < i) (j ≡ i) (i < j) → ∀ {e₂} → TR (Tab n (f a₂) ρ s₂ N) y e₂ → ⊥
            apart-c (tri< j<i _ _) x₂ = Lanes.late N j<i sb₂ sb x₂ (Lanes.row-w N sb aft)
            apart-c (tri≈ _ ji _)  x₂ = ne (proj₁ (sub-fun-at N ji sb₂ sb))
            apart-c (tri> _ _ i<j) x₂ = Lanes.early N i<j sb sb₂ aft x₂

    -- The last record listing such a row is the lane's.
    holds-c : ∀ N (h : Maybe (Tb.Listed B) → Bool) {q a y e} → (∀ {m} → TR m y e → h m ≡ true) → (∀ {m} → h m ≡ true → Σ (Ev B) (TR m y))
            → (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) y e → LaneRec.st (RCc N xo) ≺ y
            → lastWith (λ R → h (LaneRec.tab R)) (Seats N) ≡ just (RCc N xo)
    holds-c N h {q} hI hE xo st@(i , s′ , sb , _) x lt =
      trans (cong (lastWith (λ R → h (LaneRec.tab R))) (SR.recs-T N (entriesAt k N) []))
        (trans (lastWith-map (λ R → h (LaneRec.tab R)) proj₂ T)
          (trans (cong (M.map proj₂) (lastWith-cong _ hq T (held-by-c N h hI hE xo st x lt)))
            (pk (lastWith hq T) refl)))
      where
        T = SR.recsT N (entriesAt k N) []
        hq : Pos × LaneRec N → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        pk : ∀ m → lastWith hq T ≡ m → M.map proj₂ m ≡ just (RCc N xo)
        pk nothing e = ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some hq T (proj₂ (rec-of N sb)) (≟-refl q)))))
        pk (just t) e = cong just (sym (rc-is N xo e))

    -- A lane's row lies past its subscription.
    rc-after : ∀ N {q a y e} (xo : oM N q (out a)) → TR (LaneRec.tab (RCc N xo)) y e → LaneRec.st (RCc N xo) ≺ y
    rc-after N xo x = world-after (IR.world (RCc N xo) x) (IR.real (RCc N xo) x)

    opaque
      -- The seats' holding, as the merge's.
      cc-holder : ∀ N {q a y e} (xo : TR (S N) q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) y e → LaneRec.st (RCc N xo) ≺ y
                → holder (Seats N) y ≡ just (RCc N xo)
      cc-holder N {y = y} = holds-c N (λ m → rowAt m y) (λ {m} → rowAt-I m) (λ {m} → rowAt-E m)

      -- A queued end's lane is the last ending just above its first child.
      cc-hand-above : ∀ N {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB.BN.Queued N c
                    → lastWith (λ R → endAt (LaneRec.tab R) (up (c ⊕ [ ix 0 ]))) (Seats N) ≡ just (RCc N xo)
      cc-hand-above N {c = c} xo st cx _ =
        subst (λ z → lastWith (λ R → endAt (LaneRec.tab R) z) (Seats N) ≡ just (RCc N xo)) (sym (up-⊕ c (ix 0)))
          (holds-c N (λ m → endAt m c) (λ {m} → endAt-I m) (λ {m} h → end , endAt-E m h) xo st cx (rc-after N xo cx))

      -- No record lists a queued end's first child: its own lane is flat
      -- there, and the others keep clear of the hand-off.
      cc-hand-unheld : ∀ N {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB.BN.Queued N c
                     → holder (Seats N) (c ⊕ [ ix 0 ]) ≡ nothing
      cc-hand-unheld N {q} {a} {c} xo (i , s′ , sb , _) cx Q =
        trans (cong (λ Rs → holder Rs (c ⊕ [ ix 0 ])) (SR.recs-T N (entriesAt k N) []))
          (trans (lastWith-map (λ R → rowAt (LaneRec.tab R) (c ⊕ [ ix 0 ])) proj₂ T)
            (cong (M.map proj₂) (lastWith-none _ T λ {t} m → false-if λ h → no-row m (proj₂ (rowAt-E (LaneRec.tab (proj₂ t)) h)))))
        where
          T : List (Pos × LaneRec N)
          T = SR.recsT N (entriesAt k N) []
          rc : LaneRec.st (RCc N xo) ≡ s′ × LaneRec.a (RCc N xo) ≡ a
          rc = cc-rc-sub N xo sb
          cx′ : TR (Tab n (f a) ρ s′ N) c end
          cx′ = subst₂ (λ w b → TR (Tab n (f b) ρ w N) c end) (proj₁ rc) (proj₂ rc) cx
          ac : After (CB.fD N a) s′ c end
          ac = ent (3 + N) n (f a) (uρ N) s′ cx′ , subst (_≺ c) (proj₁ rc) (rc-after N xo cx)
          l : Lanes.Lr N a s′ (c ⊕ [ ix 0 ])
          l = BoundedI.lr-hand ac Q refl
          apart-c : ∀ {j q₂ s₂ a₂ e₂} → CB.BN.Sub N j q₂ s₂ a₂ → TR (Tab n (f a₂) ρ s₂ N) (c ⊕ [ ix 0 ]) e₂ → ⊥
          apart-c {j} sb₂ x₂ = by (<-cmp j i) sb₂ x₂
            where
              by : ∀ {q₂ s₂ a₂ e₂} → Tri (j < i) (j ≡ i) (i < j) → CB.BN.Sub N j q₂ s₂ a₂ → TR (Tab n (f a₂) ρ s₂ N) (c ⊕ [ ix 0 ]) e₂ → ⊥
              by (tri< j<i _ _) sb₂′ x₂′ = Lanes.late N j<i sb₂′ sb x₂′ (Lanes.lr-w N sb l)
              by (tri> _ _ i<j) sb₂′ x₂′ = Lanes.early-lr N i<j sb sb₂′ l x₂′
              by {q₂} {s₂} {a₂} {e₂} (tri≈ _ ji _) sb₂′ x₂′ =
                InvAt.flat (Lanes.LI N sb) (proj₁ ac)
                  (ent (3 + N) n (f a) (uρ N) s′ (subst₂ (λ w b → TR (Tab n (f b) ρ w N) (c ⊕ [ ix 0 ]) e₂) (proj₂ (proj₂ sf)) (proj₁ (proj₂ sf)) x₂′))
                where
                  sf : q₂ ≡ q × a₂ ≡ a × s₂ ≡ s′
                  sf = sub-fun-at N ji sb₂′ sb
          no-row : ∀ {t e₂} → t ∈ T → TR (LaneRec.tab (proj₂ t)) (c ⊕ [ ix 0 ]) e₂ → ⊥
          no-row {q₂ , R₂} {e₂} m x = fin (rec-sub N m)
            where
              fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q₂ s₂ a₂ × LaneRec.st R₂ ≡ s₂ × LaneRec.a R₂ ≡ a₂) → ⊥
              fin (j , s₂ , a₂ , sb₂ , st≡ , a≡) = apart-c sb₂ (subst₂ (λ w b → TR (Tab n (f b) ρ w N) (c ⊕ [ ix 0 ]) e₂) st≡ a≡ x)

    ----------------------------------------------------------------------
    -- WHAT THE BOUNDED MERGE'S SEATING OWES BEYOND ITS DEFINITIONS.
    postulate
      -- the elaborated lanes are the plain ones' images
      cc-lane-at* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Started N xo → TR (ETab (RCc N xo) N) l e′ → LaneC* N (val* N q) a l e′
      cc-lane-of* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e*} → oM* N q* (out a*) → LaneC* N q* a* l e*
                  → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → (Started N xo × TR (ETab (RCc N xo) N) l e*) × q* ≡ val* N q
      cc-lane-same : ∀ {N N′ q a} (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → LaneRec.stE (RCc N xo) ≡ LaneRec.stE (RCc N′ xo′)
                   → ∀ M y → Same (Out.rel (LaneRec.lane (RCc N′ xo′))) (Out.rel (LaneRec.lane (RCc N xo))) M y
      -- a hand-off: decided, alike in the image, at no outer row, past
      -- no put, at a lane's seat whose waited-on lane holds it
      cc-hand→* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB.BN.Queued N c
                → CB*.BN.Queued N (lφ (RCc N xo) c)
      cc-hand*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB*.BN.Queued N (lφ (RCc N xo) c)
                → CB.BN.Queued N c
      cc-hand-not-src : ∀ N {q a c e} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB.BN.Queued N c → ¬ TR (S N) (c ⊕ [ ix 0 ]) e
      cc-put-unhanded : ∀ N {q a y e l} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) y e → lPut (RCc N xo) y l → ¬ CB*.BN.Queued N l

    -- A value's lane is seated at its row, or queued at the end of a
    -- started lane.
    cc-seat-of : ∀ N {q a} (xo : oM N q (out a))
      → LaneRec.seat (RCc N xo) ≡ q
      ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM N q′ (out a′)) λ xo′ → (Started N xo′ × TR (LaneRec.tab (RCc N xo′)) (LaneRec.seat (RCc N xo)) end)
        × CB.BN.Queued N (LaneRec.seat (RCc N xo))
    cc-seat-of N {q} xo = view (rc-seat N xo)
      where
        Goal = LaneRec.seat (RCc N xo) ≡ q
          ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM N q′ (out a′)) λ xo′ → (Started N xo′ × TR (LaneRec.tab (RCc N xo′)) (LaneRec.seat (RCc N xo)) end)
            × CB.BN.Queued N (LaneRec.seat (RCc N xo))
        view : SeatView N xo → Goal
        view (inj₁ e) = inj₁ e
        view (inj₂ (j , a₂ , nth₂ , c , sts₂ , es , k₀)) = from (waited N k₀)
          where
            from : Waited N j c → Goal
            from (_ , _ , q′ , a′ , nth′ , (stt , tc) , _) =
              inj₂ (q′ , a′ , NT.nth-val N nth′ , (stt , subst (λ z → TR (LaneRec.tab (RCc N (NT.nth-val N nth′))) z end) (sym es) tc)
                   , subst (CB.BN.Queued N) (sym es) (j , q , a₂ , nth₂ , sts₂))

    -- A started lane's rows, as its record lists them.
    RTc : ∀ N {q a} → oM N q (out a) → EmissionSet B
    RTc N xo y e = Started N xo × TR (LaneRec.tab (RCc N xo)) y e

    RTc* : ∀ N {q a} → oM N q (out a) → EmissionSet (IE B)
    RTc* N xo l e′ = Started N xo × TR (ETab (RCc N xo) N) l e′

    -- A lane's row is its record's, subscribed at its start.
    lane→c : ∀ N {q a y e} (xo : oM N q (out a)) → LaneC N q a y e → RTc N xo y e × LaneRec.st (RCc N xo) ≺ y
    lane→c N {q} {a} {y} {e} xo (i , s′ , sb , ly , lt) =
      ((i , s′ , sb , sym (proj₁ rs)) , subst₂ (λ w b → TR (Tab n (f b) ρ w N) y e) (sym (proj₁ rs)) (sym (proj₂ rs)) ly)
      , subst (_≺ y) (sym (proj₁ rs)) lt
      where rs = cc-rc-sub N xo sb

    →lane-c : ∀ N {q a y e} (xo : oM N q (out a)) → RTc N xo y e → LaneRec.st (RCc N xo) ≺ y → LaneC N q a y e
    →lane-c N {q} {a} {y} {e} xo ((i , s′ , sb , eq) , ty) lt =
      i , s′ , sb , subst₂ (λ w b → TR (Tab n (f b) ρ w N) y e) (proj₁ rs) (proj₂ rs) ty , subst (_≺ y) (proj₁ rs) lt
      where rs = cc-rc-sub N xo sb

    -- Which proof places a value is no matter: its lane is the one its
    -- start subscribes.
    rt-irr-c : ∀ N {q a y e} (xo xo′ : oM N q (out a)) → RTc N xo y e → RTc N xo′ y e
    rt-irr-c N {q} {a} {y} {e} xo xo′ ((i , s′ , sb , _) , ty) =
      (i , s′ , sb , sym (proj₁ r′))
      , subst₂ (λ w b → TR (Tab n (f b) ρ w N) y e) (trans (proj₁ r) (sym (proj₁ r′))) (trans (proj₂ r) (sym (proj₂ r′))) ty
      where
        r = cc-rc-sub N xo sb
        r′ = cc-rc-sub N xo′ sb

    -- THE BOUNDED MERGE'S SEATING.
    ccSeat : Seating
    ccSeat = record
      { Seats = Seats
      ; RC′ = RCc
      ; RT = RTc
      ; RT* = RTc*
      ; Lane = LaneC
      ; Hand = λ N → CB.BN.Queued N
      ; Lane* = LaneC*
      ; Hand* = λ N → CB*.BN.Queued N
      ; rt-tab = λ N xo y → proj₂ y
      ; rt*-tab = λ N xo y → proj₂ y
      ; rt-of = λ N xo y y₀ → proj₁ y , y₀
      ; rt*-of = λ N xo y y′ → proj₁ y , y′
      ; rt-of* = λ N xo y y₀ → proj₁ y , y₀
      ; lns-unheld = cc-unheld
      ; lns-mark-unheld = cc-mark-unheld
      ; lns-end-above = cc-end-above
      ; lns-mark-above = cc-mark-above
      ; lns-holder = λ N xo y lt → cc-holder N xo (proj₁ y) (proj₂ y) lt
      ; lane→ = lane→c
      ; →lane = →lane-c
      ; lane-at* = λ N xo y → cc-lane-at* N xo (proj₁ y) (proj₂ y)
      ; lane-of* = cc-lane-of*
      ; lane-same = cc-lane-same
      ; rt-irr = rt-irr-c
      ; hand? = cc-hand?
      ; hand→* = λ N xo y h → cc-hand→* N xo (proj₁ y) (proj₂ y) h
      ; hand*← = λ N xo y h → cc-hand*← N xo (proj₁ y) (proj₂ y) h
      ; hand-not-src = λ N xo y h → cc-hand-not-src N xo (proj₁ y) (proj₂ y) h
      ; put-unhanded = λ N xo y pu → cc-put-unhanded N xo (proj₁ y) (proj₂ y) pu
      ; seat-of = cc-seat-of
      ; hand-unheld = λ N xo y h → cc-hand-unheld N xo (proj₁ y) (proj₂ y) h
      ; hand-above = λ N xo y h → cc-hand-above N xo (proj₁ y) (proj₂ y) h
      }

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S JOINER: a value with an index runs, none is
    -- cut off, a queued lane hands its place on; its rows its listing's,
    -- each lane's read as is.
    module Cv (N : ℕ) = JoinCong {L = CB.BN.Lane N} {L′ = LaneC N} {o = oM N} {o′ = oM N} {Over = Ended (oM N)} {Over′ = Ended (oM N)}
      (λ _ _ → ⊥) (CB.BN.Indexed N) (CB.BN.Indexed N) (λ _ _ → ⊥) (CB.BN.Queued N)
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent (3 + N) n (f a) (uρ N) s′ ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    module Cv* (N : ℕ) = JoinCong {L = CB*.BN.Lane N} {L′ = LaneC* N} {o = oM* N} {o′ = oM* N} {Over = Ended (oM* N)} {Over′ = Ended (oM* N)}
      (λ _ _ → ⊥) (CB*.BN.Indexed N) (CB*.BN.Indexed N) (λ _ _ → ⊥) (CB*.BN.Queued N)
      (λ { (i , s′ , sb , (ly , _) , lt) → i , s′ , sb , ly , lt })
      (λ { {a = a} (i , s′ , sb , ly , lt) → i , s′ , sb , ent (3 + N) n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) (uρ*c N) s′ ly , lt })
      (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x) (λ x → x)

    postulate
      -- its end decided, plain and elaborated
      cc-done? : ∀ N c → Dec (JoinS.J.Done oM LaneC (λ N → CB.BN.Indexed N) (λ _ _ _ → ⊥) (λ N → CB.BN.Queued N) N c)
      cc-done*? : ∀ N c → Dec (JoinS.J.Done oM* LaneC* (λ N → CB*.BN.Indexed N) (λ _ _ _ → ⊥) (λ N → CB*.BN.Queued N) N c)
      -- a value runs exactly where its image does
      cc-runs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → CB.BN.Indexed N q → CB*.BN.Indexed N (val* N q)
      cc-runs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → CB*.BN.Indexed N (val* N q) → CB.BN.Indexed N q

    -- The lane a queued one waited on ran.
    cc-seat-runs : ∀ N {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → CB.BN.Indexed N q
                 → RTc N xo′ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo)) → CB.BN.Indexed N q′
    cc-seat-runs N xo xo′ _ ((i , _ , (nth , _) , _) , _) _ = i , _ , nth

    ccJ : Seated.Joiner ccSeat
    ccJ = record
      { op = mergeᶠ (just k) ; Runs = λ N → CB.BN.Indexed N ; Off = λ _ _ _ → ⊥ ; Runs* = λ N → CB*.BN.Indexed N ; Off* = λ _ _ _ → ⊥
      ; tr→ = λ {N} x → Cv.to N (cc-tr→ n f s uρ p {N} k x)
      ; tr← = λ {N} j → cc-tr← n f s uρ p {N} k (Cv.from N j)
      ; tr*→ = λ {N} y → Cv*.to N (cc-tr→ n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} k y)
      ; tr*← = λ {N} j → cc-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} k (Cv*.from N j)
      ; done? = cc-done? ; done*? = cc-done*?
      ; runs→ = cc-runs→ ; runs← = cc-runs←
      ; off-up = λ { _ () } ; left-on = λ _ _ _ _ _ → inj₁ (λ ())
      ; left-on* = λ _ _ _ _ _ → inj₁ (λ ()) ; left-pin* = λ { _ _ _ _ _ _ _ _ () } ; img-on = λ { _ _ _ _ _ _ _ _ () } ; put-on = λ { _ _ _ _ _ _ _ () } ; on← = λ { _ _ _ _ _ _ _ _ _ () }
      ; seat-runs = λ N xo xo′ r y h → cc-seat-runs N xo xo′ r y h , (λ ())
      ; lead-on = λ _ _ _ _ _ _ _ _ _ _ → inj₁ (λ ()) }

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S SEAT ORDER: a queued lane's subscription lies
    -- past its waited-on lane's end, so every pair fair to the end is
    -- fair to it.
    open MergeCorr.Joiners.Seated n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat using (RS; RS*; HandAt)
    module CJ = MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    open CJ using (φ′; Late′; op; hand-φ; mg-φ-mark; module MJ; module MJ*)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ using (SFair; LParts; LKeep; Under; under-fair; SeatOrd; src-after; SrcParts; src-parts)

    -- A LANE'S SUBSCRIPTION AGAINST THE SOURCE: a value's lane, or one
    -- queued behind a chain of lanes each ending in the instant it
    -- started, under the chain's root value's second child (`Rooted`);
    -- otherwise under no source row.
    Rooted : ∀ N {q a} → oM N q (out a) → Set
    Rooted N xo = Σ Pos λ b → Σ A λ a′ → oM N b (out a′) × Σ (List Label) λ ls → RS N xo ≡ b ⊕ˡ (ix 1 ∷ ls)

    Unrooted : ∀ N {q a} → oM N q (out a) → Set
    Unrooted N xo = ∀ {b e} → oM N b e → ¬ b ⊑ RS N xo

    postulate
      cc-src-pos : ∀ N {q a} (xo : oM N q (out a)) → Rooted N xo ⊎ Unrooted N xo
      -- a rooted lane subscribed under its root's image's second child
      cc-root* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′ ls} (xo : oM N q (out a)) → oM N b (out a′) → RS N xo ≡ b ⊕ˡ (ix 1 ∷ ls)
               → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ val* N b ⊕ˡ (ix 1 ∷ ls*)

    -- Each fact over an abstract subscription, then applied: matching on
    -- the root under the seat's own spelling exhausts the heap.

    -- A source row a subscription under a value's second child lies
    -- under is the value's.
    root-at : ∀ N {b e b₀ a₀ ls w} → oM N b e → oM N b₀ (out a₀) → w ≡ b₀ ⊕ˡ (ix 1 ∷ ls) → b ⊑ w → b ≡ b₀
    root-at N {b} {b₀ = b₀} {ls = ls} x x₀ refl bu with b ≟ᵖ b₀
    ... | yes e₁ = e₁
    ... | no ne with ⊑-cmp {b} {b₀} bu (⊑-⊕ˡ b₀ (ix 1 ∷ ls))
    ...   | inj₁ bb = ⊥-elim (rel-pre (Out.rel Os) x x₀ ne bb)
    ...   | inj₂ bb = ⊥-elim (rel-pre (Out.rel Os) x₀ x (λ e₂ → ne (sym e₂)) bb)

    -- The source's rows but the value fair to every subscription under
    -- its second child.
    src-fair-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a′ w w* ls ls*} → oM N b (out a′) → w ≡ b ⊕ˡ (ix 1 ∷ ls) → w* ≡ RO.φ N b ⊕ˡ (sub c₁ ∷ ls*)
                → Parts (maps env) ρ (Out.rel Os) N w w* (λ y → ¬ y ⊑ w)
    src-fair-at N {b} {ls = ls} {ls*} xb refl refl =
        (λ zs zs* x u nl nk → proj₁ FB zs zs* x u nl (nb nk))
      , (λ zs zs* x pu nk → proj₂ FB zs zs* x pu (nb nk))
      where
        FB = RestAt.fair-below (Out.rest Os) N {l = ix 1} {ls = ls} {l* = sub c₁} {ls* = ls*} xb tt (nl-ev (RO.corr N) xb (λ ()))
        nb : ∀ {k} → ¬ k ⊑ (b ⊕ˡ (ix 1 ∷ ls)) → ¬ k ≡ b
        nb nk refl = nk (⊑-⊕ˡ b (ix 1 ∷ ls))

    mark-sub-at : ∀ {b w ls} → w ≡ b ⊕ˡ (ix 1 ∷ ls) → (b ⊕ [ ix 0 ]) ≺ w
    mark-sub-at {b} {ls = ls} refl = ≺-≼-≺ {b ⊕ [ ix 0 ]} {b ⊕ [ ix 1 ]} {(b ⊕ [ ix 1 ]) ⊕ˡ ls} (ticks b 0) (⊑-≼ (⊑-⊕ˡ (b ⊕ [ ix 1 ]) ls))

    sub-after-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a′ w w* ls ls*} → oM N b (out a′) → w ≡ b ⊕ˡ (ix 1 ∷ ls) → w* ≡ RO.φ N b ⊕ˡ (sub c₁ ∷ ls*)
                 → p ≺ w × c₁ ≺ w*
    sub-after-at N {b} {ls = ls} {ls*} xb refl refl =
        ≼-≺-≺ {p} {b} {b ⊕ˡ (ix 1 ∷ ls)} (RO.after xb) (≺-≼-≺ {b} {b ⊕ [ ix 1 ]} {b ⊕ˡ (ix 1 ∷ ls)} (≺-ext b []) (⊑-≼ (⊑-⊕ˡ (b ⊕ [ ix 1 ]) ls)))
      , src-after N xb tt (nl-ev (RO.corr N) xb (λ ())) (sub c₁ ∷ ls*)

    cc-root-out : ∀ N {q a b e} (xo : oM N q (out a)) → oM N b e → b ⊑ RS N xo → Σ A λ a′ → e ≡ out a′
    cc-root-out N {b = b} {e} xo x bu = go (cc-src-pos N xo)
      where
        go : Rooted N xo ⊎ Unrooted N xo → Σ A λ a′ → e ≡ out a′
        go (inj₁ (b₀ , a₀ , x₀ , ls , eq)) = a₀ , RO.func x (subst (λ z → oM N z (out a₀)) (sym (root-at N {ls = ls} x x₀ eq bu)) x₀)
        go (inj₂ u) = ⊥-elim (u x bu)

    -- A LANE'S CHAIN: its value's own lane, or one queued at the end of a
    -- lane with a chain, past that lane's subscription.  Declared over
    -- its seats abstractly: a declaration normalises its constructors'
    -- types, which on a concrete seat unfolds the listing.
    module ChainOf (N : ℕ) (seat Rs : ∀ {q a} → oM N q (out a) → Pos) (End : ∀ {q a} → oM N q (out a) → Pos → Set) (Hd : Pos → Set) where
      data Chain : ∀ {q a} → oM N q (out a) → Set where
        own : ∀ {q a} (xo : oM N q (out a)) → seat xo ≡ q → Chain xo
        behind : ∀ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Chain xo′ → End xo′ (seat xo) → Rs xo′ ≺ seat xo → Hd (seat xo) → Chain xo

    module Ch (N : ℕ) = ChainOf N (λ xo → LaneRec.seat (RCc N xo)) (RS N) (λ xo′ c → RTc N xo′ c end) (CB.BN.Queued N)
    open Ch using (Chain; own; behind)

    opaque
      -- A lane's chain, down the levels of the lanes it waited on.
      chainF : ∀ F N {q a} (xo : oM N q (out a)) → (∀ {j a′} → Values.Nth (oM N) j q a′ → j < F) → Chain N xo
      chainF zero N xo h = view (rc-seat N xo)
        where
          view : SeatView N xo → Chain N xo
          view (inj₁ e) = own xo e
          view (inj₂ (j , _ , nth₂ , _)) = ⊥-elim (n≮0 (h nth₂))
      chainF (suc F) N {q} xo h = view (rc-seat N xo)
        where
          view : SeatView N xo → Chain N xo
          view (inj₁ e) = own xo e
          view (inj₂ (j , a₂ , nth₂ , c , sts₂ , es , k₀)) = from (waited N k₀)
            where
              from : Waited N j c → Chain N xo
              from (j′ , lt′ , q′ , a′ , nth′ , (stt , tc) , rs) =
                behind xo (NT.nth-val N nth′)
                  (chainF F N (NT.nth-val N nth′) (λ n₃ → subst (_< F) (sym (NT.nth-inj N n₃ nth′)) (≤-trans lt′ (≤-pred (h nth₂)))))
                  (stt , subst (λ z → TR (LaneRec.tab (RCc N (NT.nth-val N nth′))) z end) (sym es) tc)
                  (subst (LaneRec.st (RCc N (NT.nth-val N nth′)) ≺_) (sym es) rs)
                  (subst (CB.BN.Queued N) (sym es) (j , q , a₂ , nth₂ , sts₂))

      cc-chain : ∀ N {q a} (xo : oM N q (out a)) → Chain N xo
      cc-chain N xo = view (rc-seat N xo)
        where
          view : SeatView N xo → Chain N xo
          view (inj₁ e) = own xo e
          view (inj₂ (j , _ , nth₂ , _)) = chainF (suc j) N xo (λ n₃ → subst (_< suc j) (sym (NT.nth-inj N n₃ nth₂)) ≤-refl)

    postulate
      -- a queued lane subscribed under its waited-on end's image
      cc-behind* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
                 → RTc N xo′ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                 → Σ Label λ l* → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ Rel.φ (Out.rel (LaneRec.lane (RCc N xo′))) N (LaneRec.seat (RCc N xo)) ⊕ˡ (l* ∷ ls*)
      -- a lane's row whose image lies under the image of a source value
      -- under its subscription lies under the value: neither side nests
      -- a row of another table under the value
      cc-img-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {q′ a′ k a₀ c e} (xo′ : oM N q′ (out a′)) → TR (LaneRec.tab (RCc N xo′)) c e → Unpinned e
                   → ¬ Rel.Late (Out.rel (LaneRec.lane (RCc N xo′))) N c → oM N k (out a₀) → k ⊑ RS N xo′
                   → RO.φ N k ⊑ Rel.φ (Out.rel (LaneRec.lane (RCc N xo′))) N c → k ⊑ c

    -- A position under a subscription, its image strictly under the
    -- subscription's image, is twin to a later one queued at a row past
    -- the subscription, its image under the row's: ordered before it on
    -- both sides, and at its instant as the row is at the subscription's
    -- (the row's `Corr.home`).
    root-twin-at : ∀ {k k* c c* s w*} (l* : Label) (ls* : List Label) (l : Label) (ls : List Label)
                 → w* ≡ c* ⊕ˡ (l* ∷ ls*) → k ⊑ s → s ≺ c → (k* ⊕ˡ (l ∷ ls)) ≼ c*
                 → (instantOf c* ≡ instantOf (k* ⊕ˡ (l ∷ ls)) ⇔ instantOf c ≡ instantOf s) → (k* ⊑ c* → k ⊑ c) → ¬ k ⊑ (c ⊕ [ ix 1 ])
                 → Twin k k* (c ⊕ [ ix 1 ]) w*
    root-twin-at {k} {k*} {c} {c*} l* ls* l ls refl (vs , refl) sc sc* H dn nk =
      mk⇔ (λ _ → kw*) (λ _ → kw) , mk⇔ to from , nk
      , (λ u → ≺-irrefl {k} (≺-≼-≺ {k} {c ⊕ [ ix 1 ]} {k} kw (⊑-≼ u))) , nk*
      , (λ u → ≺-irrefl {k*} (≺-≼-≺ {k*} {c* ⊕ˡ (l* ∷ ls*)} {k*} kw* (⊑-≼ u)))
      where
        ks* : k* ≺ (k* ⊕ˡ (l ∷ ls))
        ks* = ≺-≼-≺ {k*} {k* ⊕ [ l ]} {(k* ⊕ [ l ]) ⊕ˡ ls} (≺-ext k* []) (⊑-≼ (⊑-⊕ˡ (k* ⊕ [ l ]) ls))
        cw* : c* ≺ (c* ⊕ˡ (l* ∷ ls*))
        cw* = ≺-≼-≺ {c*} {c* ⊕ [ l* ]} {(c* ⊕ [ l* ]) ⊕ˡ ls*} (≺-ext c* []) (⊑-≼ (⊑-⊕ˡ (c* ⊕ [ l* ]) ls*))
        kc* : k* ≺ c*
        kc* = ≺-≼-≺ {k*} {k* ⊕ˡ (l ∷ ls)} {c*} ks* sc*
        kw* : k* ≺ (c* ⊕ˡ (l* ∷ ls*))
        kw* = ≺-trans {k*} {c*} {c* ⊕ˡ (l* ∷ ls*)} kc* cw*
        kw : k ≺ (c ⊕ [ ix 1 ])
        kw = ≼-≺-≺ {k} {k ⊕ vs} {c ⊕ [ ix 1 ]} (⊑-≼ {k} {k ⊕ vs} (vs , refl)) (≺-trans {k ⊕ vs} {c} {c ⊕ [ ix 1 ]} sc (≺-ext c []))
        iS : instantOf (k ⊕ vs) ≡ instantOf k
        iS = inst-⊕ k vs
        iS* : instantOf (k* ⊕ˡ (l ∷ ls)) ≡ instantOf k*
        iS* = inst-ˡ k* (l ∷ ls)
        iW : instantOf (c ⊕ [ ix 1 ]) ≡ instantOf c
        iW = inst-⊕ c [ ix 1 ]
        iW* : instantOf (c* ⊕ˡ (l* ∷ ls*)) ≡ instantOf c*
        iW* = inst-ˡ c* (l* ∷ ls*)
        to : instantOf k ≡ instantOf (c ⊕ [ ix 1 ]) → instantOf k* ≡ instantOf (c* ⊕ˡ (l* ∷ ls*))
        to e = trans (sym iS*) (trans (sym (Equivalence.from H (trans (sym iW) (trans (sym e) (sym iS))))) (sym iW*))
        from : instantOf k* ≡ instantOf (c* ⊕ˡ (l* ∷ ls*)) → instantOf k ≡ instantOf (c ⊕ [ ix 1 ])
        from e = trans (sym iS) (trans (sym (Equivalence.to H (trans (sym iW*) (trans (sym e) (sym iS*))))) (sym iW))
        nk* : ¬ k* ⊑ (c* ⊕ˡ (l* ∷ ls*))
        nk* u = [ (λ kc → nk (⊑-trans (dn kc) (⊑-snoc⁺ c))) , (λ ck → ≺-irrefl {c*} (≼-≺-≺ {c*} {k*} {c*} (⊑-≼ ck) kc*)) ]′
                  (⊑-cmp {k*} {c*} {c* ⊕ˡ (l* ∷ ls*)} u (⊑-⊕ˡ c* (l* ∷ ls*)))

    -- A source value under the waited-on lane's subscription and not under
    -- the queued one's is the waited-on chain's root (`root-at`), its image
    -- under the waited-on lane's elaborated subscription (`cc-root*`):
    -- twin to the queued one.
    cc-root-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ k a₀} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
                 → RTc N xo′ (LaneRec.seat (RCc N xo)) end → RS N xo′ ≺ LaneRec.seat (RCc N xo) → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                 → oM N k (out a₀) → k ⊑ RS N xo′ → ¬ k ⊑ RS N xo → Twin k (RO.φ N k) (RS N xo) (laneX (RS* N xo))
    cc-root-twin N {k = k} xo xo′ tc lt hd x kb nk = go (cc-src-pos N xo′)
      where
        R′ = Out.rel (LaneRec.lane (RCc N xo′))
        nl = nl-ev (Rel.corr R′ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) (λ ())
        B* = cc-behind* N xo xo′ tc hd
        go : Rooted N xo′ ⊎ Unrooted N xo′ → Twin k (RO.φ N k) (RS N xo) (laneX (RS* N xo))
        go (inj₁ (b , a₁ , xb , ls , eq)) =
          root-twin-at (proj₁ B*) (proj₁ (proj₂ B*)) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ R*) (proj₂ (proj₂ B*)) kb lt
            (subst (λ z → z ≼ Rel.φ R′ N (LaneRec.seat (RCc N xo))) s*eq (Rel.after-φ R′ ⦃ LaneRec.ok (RCc N xo′) ⦄ (proj₂ tc) tt nl))
            (subst (λ z → instantOf (Rel.φ R′ N (LaneRec.seat (RCc N xo))) ≡ instantOf z ⇔ instantOf (LaneRec.seat (RCc N xo)) ≡ instantOf (RS N xo′)) s*eq
              (Corr.home (Rel.corr R′ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) tt nl))
            (λ u → cc-img-under N xo′ (proj₂ tc) tt nl x kb u) nk
          where
            R* = cc-root* N {ls = ls} xo′ xb eq
            s*eq : laneX (RS* N xo′) ≡ RO.φ N k ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ R*)
            s*eq = subst (λ z → laneX (RS* N xo′) ≡ RO.φ N z ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ R*)) (sym (root-at N {ls = ls} x xb eq kb)) (proj₂ R*)
        go (inj₂ u) = ⊥-elim (u x kb)

    -- The source's rows under a waited-on lane's subscription and not
    -- under the queued one's: values (`cc-root-out`), so marked against
    -- it by their twin; and no skip.
    cc-root-far : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
                → RTc N xo′ (LaneRec.seat (RCc N xo)) end → RS N xo′ ≺ LaneRec.seat (RCc N xo) → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                → SrcParts N (RS N xo) (laneX (RS* N xo)) (λ k → k ⊑ RS N xo′ × ¬ k ⊑ RS N xo)
    cc-root-far N xo xo′ tc lt hd = rowR , putR
      where
        rowR : ∀ {k e} zs zs* → oM N k e → Unpinned e → ¬ RO.Late N k → k ⊑ RS N xo′ × ¬ k ⊑ RS N xo
             → Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) true (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
        rowR {k} {e} zs zs* x u nl (kb , nk) = go (cc-root-out N xo′ x kb)
          where
            go : Σ A (λ a₀ → e ≡ out a₀) → Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) true (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
            go (a₀ , refl) =
              RestAt.fair-mark (Out.rest Os) N x tt nl (⊑-⊕ˡ k zs) (⊑-⊕ˡ (RO.φ N k) zs*)
                (linked-r* (linked-l* (RestAt.linked (Out.rest Os) N x tt nl) zs) zs*)
                (twin-ext zs zs* [] [] (cc-root-twin N xo xo′ tc lt hd x kb nk))
        putR : ∀ {k l} zs zs* → oM N k skip → RO.Put N k l → k ⊑ RS N xo′ × ¬ k ⊑ RS N xo
             → Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) false (k ⊕ˡ zs) (l ⊕ˡ zs*)
        putR zs zs* x _ (kb , _) = ⊥-elim (skip-out (proj₂ (cc-root-out N xo′ x kb)))

    -- A record's subscription, its seat's second child, read over the
    -- record abstractly: read off a concrete seat, the listing is
    -- unfolded.
    st-at : ∀ {N} (R : LaneRec N) {c} → LaneRec.seat R ≡ c → LaneRec.st R ≡ c ⊕ [ ix 1 ]
    st-at R refl = refl

    -- A value's own lane subscribed under its row's image.
    cc-own* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneRec.seat (RCc N xo) ≡ q
            → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ RO.φ N q ⊕ˡ (sub c₁ ∷ ls*)
    cc-own* N xo eq = ix 1 ∷ ix 0 ∷ ix 1 ∷ proj₁ R* , proj₂ R*
      where R* = cc-root* N {ls = []} xo xo (st-at (RCc N xo) eq)

    -- A pair fair to a waited-on lane is ordered against the subscription
    -- queued at its end as against the end.
    behind-ord : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
               → RTc N xo′ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
               → ∀ {b u u*} → Fair (maps env) ρ N (RS N xo′) (laneX (RS* N xo′)) b u u* → Order b u u* (RS N xo) (laneX (RS* N xo))
    behind-ord N xo xo′ tc hd {b} {u} {u*} F =
      subst₂ (Order b u u*) (sym (st-at (RCc N xo) refl)) (sym (proj₂ (proj₂ B*)))
        (ord-down {b} {u} {u*} [ ix 1 ] (proj₁ B* ∷ proj₁ (proj₂ B*))
          (RestAt.twin (Out.rest (LaneRec.lane (RCc N xo′))) N ⦃ LaneRec.ok (RCc N xo′) ⦄ F (proj₂ tc) tt
             (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RCc N xo′))) N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) (λ ()))))
      where B* = cc-behind* N xo xo′ tc hd

    -- THE LANES A LANE'S SUBSCRIPTION LIES UNDER: each under its image;
    -- its reader seen from a pair fair to the bounded merge, or to the
    -- lane it queued on, as another part's.  A pair of the outer's not
    -- over a lane under no lane of a reader in it.
    postulate
      cc-own-sub-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → ∀ {u u*} → Fair (maps env) ρ N p p* true u u*
                       → LaneFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) u u*
      cc-queued-sub-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
                          → RTc N xo′ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                          → ∀ {u u*} → Fair (maps env) ρ N (RS N xo′) (laneX (RS* N xo′)) true u u* → LaneFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) u u*
      cc-o-free : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z*
                → ∀ {q a} (xo : oM N q (out a)) → ¬ z ⊑ RS N xo → LaneFree ρ N (RS N xo) z

    -- A lane's subscription and its image lie in the same lanes.
    cc-sub-lanes : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneAt (maps env) ρ N (RS N xo) (laneX (RS* N xo))
    cc-sub-lanes N xo = lane-of {Ψ = maps env} {ρ = ρ} {N = N} (λ i → LaneRec.alX (RCc N xo) i N ⦃ LaneRec.ok (RCc N xo) ⦄)

    -- The source's rows not under a lane's subscription fair to it, along
    -- its chain.
    chain-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo
               → SrcParts N (RS N xo) (laneX (RS* N xo)) (λ y → ¬ y ⊑ RS N xo)
    chain-fair N xo (own _ eq) = src-parts (src-fair-at N {ls = []} {ls* = proj₁ (cc-own* N xo eq)} xo (st-at (RCc N xo) eq) (proj₂ (cc-own* N xo eq)))
    chain-fair N xo (behind _ xo′ ch tc lt hd) =
        (λ zs zs* x u nl nk → rowBy zs zs* x u nl nk (⊑? _ (RS N xo′)))
      , (λ zs zs* x pu nk → putBy zs zs* x pu nk (⊑? _ (RS N xo′)))
      where
        PF = chain-fair N xo′ ch
        RF = cc-root-far N xo xo′ tc lt hd
        FT = fair-to (behind-ord N xo xo′ tc hd) (λ _ → cc-sub-lanes N xo) (cc-queued-sub-fair N xo xo′ tc hd)
        rowBy : ∀ {k e} zs zs* → TR (S N) k e → Unpinned e → ¬ RO.Late N k → ¬ k ⊑ RS N xo → Dec (k ⊑ RS N xo′)
              → Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) true (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
        rowBy zs zs* x u nl nk (yes kb) = proj₁ RF zs zs* x u nl (kb , nk)
        rowBy zs zs* x u nl nk (no kb)  = FT (proj₁ PF zs zs* x u nl kb)
        putBy : ∀ {k l} zs zs* → TR (S N) k skip → RO.Put N k l → ¬ k ⊑ RS N xo → Dec (k ⊑ RS N xo′)
              → Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) false (k ⊕ˡ zs) (l ⊕ˡ zs*)
        putBy zs zs* x pu nk (yes kb) = proj₂ RF zs zs* x pu (kb , nk)
        putBy zs zs* x pu nk (no kb)  = FT (proj₂ PF zs zs* x pu kb)

    cc-src-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → SrcParts N (RS N xo) (laneX (RS* N xo)) (λ y → ¬ y ⊑ RS N xo)
    cc-src-fair N xo = chain-fair N xo (cc-chain N xo)

    -- A lane subscribes past the source's, as its image past the image's,
    -- along its chain.
    chain-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo → p ≺ RS N xo × c₁ ≺ laneX (RS* N xo)
    chain-after N xo (own _ eq) = sub-after-at N {ls = []} {ls* = proj₁ (cc-own* N xo eq)} xo (st-at (RCc N xo) eq) (proj₂ (cc-own* N xo eq))
    chain-after N xo (behind _ xo′ ch tc lt hd) =
        subst (p ≺_) (sym (st-at (RCc N xo) refl)) (≺-trans {p} {RS N xo′} {c ⊕ [ ix 1 ]} (proj₁ A′) (≺-trans {RS N xo′} {c} {c ⊕ [ ix 1 ]} lt (≺-ext c [])))
      , subst (c₁ ≺_) (sym (proj₂ (proj₂ B*)))
          (≺-≼-≺ {c₁} {laneX (RS* N xo′)} {φc ⊕ˡ (proj₁ B* ∷ proj₁ (proj₂ B*))} (proj₂ A′)
            (≼-trans {laneX (RS* N xo′)} {φc} {φc ⊕ˡ (proj₁ B* ∷ proj₁ (proj₂ B*))}
              (Rel.after-φ R′ ⦃ LaneRec.ok (RCc N xo′) ⦄ (proj₂ tc) tt (nl-ev (Rel.corr R′ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) (λ ())))
              (⊑-≼ (⊑-⊕ˡ φc (proj₁ B* ∷ proj₁ (proj₂ B*))))))
      where
        c = LaneRec.seat (RCc N xo)
        R′ = Out.rel (LaneRec.lane (RCc N xo′))
        φc = Rel.φ R′ N c
        A′ = chain-after N xo′ ch
        B* = cc-behind* N xo xo′ tc hd

    -- A subscription past an earlier one and before a row is in the
    -- earlier's instant exactly when the row is, on both sides: a burst
    -- spans every position between its ends (`btw`).
    inst-step : ∀ {a a* s s* c c* w w*} → a ≺ s → s ≺ c → a* ≺ s* → s* ≼ c*
              → instantOf w ≡ instantOf c → instantOf w* ≡ instantOf c*
              → (instantOf c* ≡ instantOf s* ⇔ instantOf c ≡ instantOf s)
              → (instantOf s ≡ instantOf a ⇔ instantOf s* ≡ instantOf a*)
              → (instantOf w ≡ instantOf a ⇔ instantOf w* ≡ instantOf a*)
    inst-step {a} {a*} {s} {s*} {c} {c*} {w} {w*} as sc as* sc* iw iw* H I = mk⇔ to from
      where
        to : instantOf w ≡ instantOf a → instantOf w* ≡ instantOf a*
        to e = trans iw* (trans (Equivalence.from H (trans ica (sym iS))) (Equivalence.to I iS))
          where
            ica : instantOf c ≡ instantOf a
            ica = trans (sym iw) e
            iS : instantOf s ≡ instantOf a
            iS = btw a s c as sc (sym ica)
        from : instantOf w* ≡ instantOf a* → instantOf w ≡ instantOf a
        from e = trans iw (trans (Equivalence.to H (trans ica* (sym iS*))) (Equivalence.from I iS*))
          where
            ica* : instantOf c* ≡ instantOf a*
            ica* = trans (sym iw*) e
            iS* : instantOf s* ≡ instantOf a*
            iS* = [ (λ lt → btw a* s* c* as* lt (sym ica*)) , (λ eq → subst (λ z → instantOf z ≡ instantOf a*) (sym eq) ica*) ]′ (≼-split {s*} {c*} sc*)

    -- A lane subscribes in the source's subscribe instant exactly when
    -- its elaborated subscription is in the lanes' flatMap's: its value
    -- is (`Corr.home`), or, queued, the end it waits on is in the
    -- waited-on lane's (`inst-step`).
    chain-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo
               → (instantOf (RS N xo) ≡ instantOf p ⇔ instantOf (laneX (RS* N xo)) ≡ instantOf c₁)
    chain-inst N {q} xo (own _ eq) = mk⇔ to′ from′
      where
        HS = Corr.home (RO.corr N) xo tt (nl-ev (RO.corr N) xo (λ ()))
        O* = cc-own* N xo eq
        iR : instantOf (RS N xo) ≡ instantOf q
        iR = trans (cong instantOf (st-at (RCc N xo) eq)) (inst-⊕ q [ ix 1 ])
        i-S* : instantOf (laneX (RS* N xo)) ≡ instantOf (RO.φ N q)
        i-S* = trans (cong instantOf (proj₂ O*)) (inst-ˡ (RO.φ N q) (sub c₁ ∷ proj₁ O*))
        to′ : instantOf (RS N xo) ≡ instantOf p → instantOf (laneX (RS* N xo)) ≡ instantOf c₁
        to′ e = trans i-S* (trans (Equivalence.from HS (trans (sym iR) e)) (sym ic₁))
        from′ : instantOf (laneX (RS* N xo)) ≡ instantOf c₁ → instantOf (RS N xo) ≡ instantOf p
        from′ e = trans iR (Equivalence.to HS (trans (sym i-S*) (trans e ic₁)))
    chain-inst N xo (behind _ xo′ ch tc lt hd) =
      inst-step {p} {c₁} {RS N xo′} {laneX (RS* N xo′)} {c} {φc} {RS N xo} {laneX (RS* N xo)}
        (proj₁ A′) lt (proj₂ A′) (Rel.after-φ R′ ⦃ LaneRec.ok (RCc N xo′) ⦄ (proj₂ tc) tt nl)
        (trans (cong instantOf (st-at (RCc N xo) refl)) (inst-⊕ c [ ix 1 ]))
        (trans (cong instantOf (proj₂ (proj₂ B*))) (inst-ˡ φc (proj₁ B* ∷ proj₁ (proj₂ B*))))
        (Corr.home (Rel.corr R′ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) tt nl)
        (chain-inst N xo′ ch)
      where
        c = LaneRec.seat (RCc N xo)
        R′ = Out.rel (LaneRec.lane (RCc N xo′))
        φc = Rel.φ R′ N c
        nl = nl-ev (Rel.corr R′ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) (λ ())
        A′ = chain-after N xo′ ch
        B* = cc-behind* N xo xo′ tc hd

    cc-sub-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → (instantOf (RS N xo) ≡ instantOf p ⇔ instantOf (laneX (RS* N xo)) ≡ instantOf c₁)
    cc-sub-inst N xo = chain-inst N xo (cc-chain N xo)

    -- A source value a lane subscribes under is its chain's root
    -- (`root-at`), the lane subscribed under the value's second child and
    -- its image's (`cc-root*`): the value's marker, before both, is twin
    -- to the lane's rows as the subscription is (`Corr.home`).
    cc-mark-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′ y e} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo
                 → RTc N xo y e → RS N xo ≺ y → Unpinned e → ¬ RL (RCc N xo) y
                 → Twin (b ⊕ [ ix 0 ]) (φ′ N (b ⊕ [ ix 0 ])) y (φ′ N y)
    cc-mark-twin N {b = b} {y = y} xo xb bu ry lt un nl = go (cc-src-pos N xo)
      where
        R = RCc N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        nlL : ¬ Rel.Late RL′ N y
        nlL = nl
        mk : ∀ {b₀ a₀} → oM N b₀ (out a₀) → ∀ ls → RS N xo ≡ b₀ ⊕ˡ (ix 1 ∷ ls) → Twin (b₀ ⊕ [ ix 0 ]) (φ′ N (b₀ ⊕ [ ix 0 ])) y (φ′ N y)
        mk {b₀} x₀ ls eq =
          subst (λ z → Twin (b₀ ⊕ [ ix 0 ]) z y (φ′ N y)) (sym (mg-φ-mark N x₀))
            ( mk⇔ (λ _ → past {v ⊕ [ ix 0 ]} (ticks v 0)) (λ _ → by)
            , ⇔-subst i-s refl i-s* i-φ (flip⇔ (Corr.home (Rel.corr RL′ N ⦃ LaneRec.ok R ⦄) (proj₂ ry) un nlL))
            , (λ w → ≺-absurd {y} {b₀ ⊕ [ ix 1 ]} (under-past (sib-row b₀ ix01) (ticks b₀ 0) w) b1y)
            , (λ w → ≺-irrefl {y} (≼-≺-≺ {y} {b₀ ⊕ [ ix 0 ]} {y} (⊑-≼ w) by))
            , (λ w → ≺-irrefl {φ′ N y} (past {φ′ N y} (under-past (sib-row v ix01) (ticks v 0) w)))
            , (λ w → ≺-irrefl {φ′ N y} (past {φ′ N y} (≼-≺-≺ {φ′ N y} {v ⊕ [ ix 0 ]} {v ⊕ [ ix 1 ]} (⊑-≼ w) (ticks v 0)))) )
          where
            v = val* N b₀
            R* = cc-root* N {ls = ls} xo x₀ eq
            eq* : laneX (RS* N xo) ≡ v ⊕ˡ (ix 1 ∷ proj₁ R*)
            eq* = proj₂ R*
            bS : (b₀ ⊕ [ ix 1 ]) ≼ RS N xo
            bS = ⊑-≼ (subst ((b₀ ⊕ [ ix 1 ]) ⊑_) (sym eq) (⊑-⊕ˡ (b₀ ⊕ [ ix 1 ]) ls))
            b1y : (b₀ ⊕ [ ix 1 ]) ≺ y
            b1y = ≼-≺-≺ {b₀ ⊕ [ ix 1 ]} {RS N xo} {y} bS lt
            by : (b₀ ⊕ [ ix 0 ]) ≺ y
            by = ≺-trans {b₀ ⊕ [ ix 0 ]} {b₀ ⊕ [ ix 1 ]} {y} (ticks b₀ 0) b1y
            past : ∀ {z} → z ≺ (v ⊕ [ ix 1 ]) → z ≺ φ′ N y
            past {z} h = subst (z ≺_) (trans (sym (LCo.lφ-ˡ R y)) (sym (CJ.lane-φ xo ry lt)))
              (≺-≼-≺ {z} {φL y} (≺-≼-≺ {z} {laneX (RS* N xo)}
                 (≺-≼-≺ {z} {v ⊕ [ ix 1 ]} h (⊑-≼ (subst ((v ⊕ [ ix 1 ]) ⊑_) (sym eq*) (⊑-⊕ˡ (v ⊕ [ ix 1 ]) (proj₁ R*)))))
                 (Rel.after-φ RL′ ⦃ LaneRec.ok R ⦄ (proj₂ ry) un nlL))
               (⊑-≼ (⊑-⊕ˡ (φL y) (LCo.lZs R y))))
            i-s : instantOf (RS N xo) ≡ instantOf (b₀ ⊕ [ ix 0 ])
            i-s = trans (cong instantOf eq) (trans (inst-ˡ b₀ (ix 1 ∷ ls)) (sym (inst-⊕ b₀ [ ix 0 ])))
            i-s* : instantOf (laneX (RS* N xo)) ≡ instantOf (v ⊕ [ ix 0 ])
            i-s* = trans (cong instantOf eq*) (trans (inst-ˡ v (ix 1 ∷ proj₁ R*)) (sym (inst-⊕ v [ ix 0 ])))
            i-φ : instantOf (φL y) ≡ instantOf (φ′ N y)
            i-φ = sym (trans (cong instantOf (CJ.lane-φ xo ry lt)) (trans (cong instantOf (LCo.lφ-ˡ R y)) (inst-ˡ (φL y) (LCo.lZs R y))))
        go : Rooted N xo ⊎ Unrooted N xo → Twin (b ⊕ [ ix 0 ]) (φ′ N (b ⊕ [ ix 0 ])) y (φ′ N y)
        go (inj₁ (b₀ , a₀ , x₀ , ls , eq)) =
          subst (λ z → Twin (z ⊕ [ ix 0 ]) (φ′ N (z ⊕ [ ix 0 ])) y (φ′ N y)) (sym (root-at N {ls = ls} xb x₀ eq bu)) (mk x₀ ls eq)
        go (inj₂ u) = ⊥-elim (u xb bu)

    cc-mark-sub : ∀ N {q a b a′} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo → (b ⊕ [ ix 0 ]) ≺ RS N xo
    cc-mark-sub N {b = b} xo xb bu = go (cc-src-pos N xo)
      where
        go : Rooted N xo ⊎ Unrooted N xo → (b ⊕ [ ix 0 ]) ≺ RS N xo
        go (inj₁ (b₀ , a₀ , x₀ , ls , eq)) = subst (λ z → (z ⊕ [ ix 0 ]) ≺ RS N xo) (sym (root-at N {ls = ls} xb x₀ eq bu)) (mark-sub-at {ls = ls} eq)
        go (inj₂ u) = ⊥-elim (u xb bu)

    -- A value a lane's subscription lies under is its root, and its
    -- guard, before its second child on both sides, is fair to the lane.
    mark-fair-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′ ls ls*} (xo : oM N q (out a)) → oM N b (out a′) → RS N xo ≡ b ⊕ˡ (ix 1 ∷ ls)
                 → laneX (RS* N xo) ≡ val* N b ⊕ˡ (ix 1 ∷ ls*) → SFair N xo true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])
    mark-fair-at N {b = b} {ls = ls} {ls*} xo xb e e* =
      subst₂ (λ w w* → Fair (maps env) ρ N w w* true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])) (sym e) (sym e*)
        (RestAt.fair-mark (Out.rest Os) N xb tt nl ([ ix 0 ] , refl) (⊑-trans (⊑-⊕ˡ (RO.φ N b) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ([ ix 0 ] , refl))
           (linked-r (linked-r* (linked-l (RestAt.linked (Out.rest Os) N xb tt nl) (ix 0)) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (ix 0))
           (twin-ext [] [] ls ls* (sib-twin b (val* N b))))
      where nl = nl-ev (RO.corr N) xb (λ ())

    cc-mark-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo
                 → SFair N xo true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])
    cc-mark-fair N {b = b} xo xb bu = go (cc-src-pos N xo)
      where
        go : Rooted N xo ⊎ Unrooted N xo → SFair N xo true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])
        go (inj₁ (b₀ , a₀ , x₀ , ls , eq)) = mark-fair-at N {ls = ls} {ls* = proj₁ R*} xo xb eq′ (proj₂ R*)
          where
            eq′ : RS N xo ≡ b ⊕ˡ (ix 1 ∷ ls)
            eq′ = subst (λ v → RS N xo ≡ v ⊕ˡ (ix 1 ∷ ls)) (sym (root-at N {ls = ls} xb x₀ eq bu)) eq
            R* = cc-root* N {ls = ls} xo xb eq′
        go (inj₂ u) = ⊥-elim (u xb bu)

    postulate
      -- an end a lane is seated under, the lane subscribed under its
      -- second child, as its image's
      cc-hand-sub : ∀ N {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ c end → CB.BN.Queued N c → c ⊑ RS N xo
                  → Σ (List Label) λ ls → RS N xo ≡ c ⊕ˡ (ix 1 ∷ ls)
      cc-hand-sub* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c ls} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ c end → CB.BN.Queued N c
                   → RS N xo ≡ c ⊕ˡ (ix 1 ∷ ls) → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ lφ (RCc N xo′) c ⊕ˡ (ix 1 ∷ ls*)

    -- An end a lane is seated under: its hand-off, before its second
    -- child on both sides, is fair to the lane.
    hand-fair-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c ls ls*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ c end → CB.BN.Queued N c
                 → RS N xo ≡ c ⊕ˡ (ix 1 ∷ ls) → laneX (RS* N xo) ≡ lφ (RCc N xo′) c ⊕ˡ (ix 1 ∷ ls*)
                 → SFair N xo true (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
    hand-fair-at N {c = c} {ls} {ls*} xo xo′ te h e e* =
      subst₂ (λ w w* → Fair (maps env) ρ N w w* true (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))) (sym e) (sym e*)
        (subst (Fair (maps env) ρ N (c ⊕ˡ (ix 1 ∷ ls)) (lφ R c ⊕ˡ (ix 1 ∷ ls*)) true (c ⊕ [ ix 0 ])) (sym (hand-φ N xo′ te h))
          (RestAt.fair-mark (Out.rest R₁) N ⦃ LaneRec.ok R ⦄ (proj₂ te) tt nl₁ ([ ix 0 ] , refl) φ⊑ lnk
             (twin-ext [] [] ls ls* (sib-twin c (lφ R c)))))
      where
        R = RCc N xo′
        R₁ = LaneRec.lane R
        nl₁ : ¬ Rel.Late (Out.rel R₁) N c
        nl₁ = nl-ev (Rel.corr (Out.rel R₁) N ⦃ LaneRec.ok R ⦄) (proj₂ te) (λ ())
        φ⊑ : Rel.φ (Out.rel R₁) N c ⊑ (lφ R c ⊕ [ ix 0 ])
        φ⊑ = subst (λ w → Rel.φ (Out.rel R₁) N c ⊑ (w ⊕ [ ix 0 ])) (sym (LCo.lφ-ˡ R c))
               (⊑-trans (⊑-⊕ˡ (Rel.φ (Out.rel R₁) N c) (LCo.lZs R c)) ([ ix 0 ] , refl))
        lnk : Linked (c ⊕ [ ix 0 ]) (lφ R c ⊕ [ ix 0 ])
        lnk = subst (λ w → Linked (c ⊕ [ ix 0 ]) (w ⊕ [ ix 0 ])) (sym (LCo.lφ-ˡ R c))
               (linked-r (linked-r* (linked-l (RestAt.linked (Out.rest R₁) N ⦃ LaneRec.ok R ⦄ (proj₂ te) tt nl₁) (ix 0)) (LCo.lZs R c)) (ix 0))

    cc-hand-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ c end → CB.BN.Queued N c → c ⊑ RS N xo
                 → SFair N xo true (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
    cc-hand-fair N xo xo′ te h cu = hand-fair-at N {ls = proj₁ hsx} {ls* = proj₁ hsx*} xo xo′ te h (proj₂ hsx) (proj₂ hsx*)
      where
        hsx = cc-hand-sub N xo xo′ te h cu
        hsx* = cc-hand-sub* N {ls = proj₁ hsx} xo xo′ te h (proj₂ hsx)

    -- An elaborated lane at its subscription's instant.
    inst-laneX : ∀ z → instantOf (laneX z) ≡ instantOf z
    inst-laneX z = trans (inst-ˡ (laneL z) (laneXt z)) (inst-ˡ z (ix 0 ∷ ix 1 ∷ []))

    -- A lane's seat's marker imaged at its elaborated subscription's
    -- instant: a value's own, past the value's image (`mg-φ-mark`); a
    -- queued one's, past the waited-on end's (`hand-φ`, `cc-behind*`).
    chain-seat-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo
                   → instantOf (φ′ N (LaneRec.seat (RCc N xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* N xo)
    chain-seat-img N {q} xo (own _ eq) =
      trans (cong (λ z → instantOf (φ′ N (z ⊕ [ ix 0 ]))) eq)
        (trans (cong instantOf (mg-φ-mark N xo))
          (trans (inst-⊕ (val* N q) [ ix 0 ])
            (trans (sym (inst-ˡ (val* N q) (ix 1 ∷ proj₁ R*)))
              (trans (cong instantOf (sym (proj₂ R*))) (inst-laneX (RS* N xo))))))
      where R* = cc-root* N {ls = []} xo xo (st-at (RCc N xo) eq)
    chain-seat-img N xo (behind _ xo₁ _ tc _ hd) =
      trans (cong instantOf (hand-φ N xo₁ tc hd))
        (trans (inst-⊕ (lφ R c) [ ix 0 ])
          (trans (cong instantOf (LCo.lφ-ˡ R c))
            (trans (inst-ˡ φc (LCo.lZs R c))
              (trans (sym (inst-ˡ φc (proj₁ B* ∷ proj₁ (proj₂ B*))))
                (trans (cong instantOf (sym (proj₂ (proj₂ B*)))) (inst-laneX (RS* N xo)))))))
      where
        R = RCc N xo₁
        c = LaneRec.seat (RCc N xo)
        φc = Rel.φ (Out.rel (LaneRec.lane R)) N c
        B* = cc-behind* N xo xo₁ tc hd

    cc-seat-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → instantOf (φ′ N (LaneRec.seat (RCc N xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* N xo)
    cc-seat-img N xo = chain-seat-img N xo (cc-chain N xo)

    postulate
      cc-hand-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {y y′ e′} → HandAt N y → TR (Pd op N) y′ e′ → Unpinned e′ → ¬ Late′ N y′ → ¬ y′ ≡ y
                   → Twin y (φ′ N y) y′ (φ′ N y′)
      cc-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → RTc N xo y (pin r) → RS N xo ≺ y → lPut (RCc N xo) y l
                  → RTc* N xo l (pin p′) → (∀ {u u*} → SFair N xo true u u* → u* ≺ p′ → u ≺ r)
                  → (xo₀ : oM N q₀ (out a₀)) → ¬ q₀ ≡ q → RTc N xo₀ k₀ (out b) → RS N xo₀ ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
      cc-hand-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {y q a c e} → HandAt N y → (xo : oM N q (out a)) → RTc N xo c e → RS N xo ≺ c → Unpinned e
                        → ¬ RL (RCc N xo) c → ¬ c ≡ y → Twin y (φ′ N y) c (φ′ N c)

    cc-sub-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → p ≺ RS N xo × c₁ ≺ laneX (RS* N xo)
    cc-sub-after N xo = chain-after N xo (cc-chain N xo)

    -- The source's subscription, under its anchor's image.
    spZs : List Label
    spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

    -- A pair fair to the bounded merge fair to each lane, along its
    -- chain: to a value's own as to the value's row, twin to it; to a
    -- queued one as to the lane it waited on.
    chain-seat-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo
                    → ∀ {b u u*} → Fair (maps env) ρ N p p* b u u* → SFair N xo b u u*
    chain-seat-fair N {q} xo (own _ eq) = fair-to {Ψ = maps env} {ρ = ρ} {N = N} {p = p} {p* = p*} {q = RS N xo} {q* = laneX (RS* N xo)} own-ord
      (λ _ → cc-sub-lanes N xo) (cc-own-sub-fair N xo)
      where
        O* = cc-own* N xo eq
        own-ord : ∀ {b u u*} → Fair (maps env) ρ N p p* b u u* → Order b u u* (RS N xo) (laneX (RS* N xo))
        own-ord {b} {u} {u*} F =
          subst₂ (Order b u u*) (sym (st-at (RCc N xo) eq)) (sym (proj₂ O*))
            (ord-down {b} {u} {u*} {q} {RO.φ N q} [ ix 1 ] (sub c₁ ∷ proj₁ O*)
              (RestAt.twin (Out.rest Os) N
                 (fair-dn {Ψ = maps env} {ρ = ρ} {N = N} {p = p} {p* = p*} [] spZs (λ ()) F)
                 xo tt (nl-ev (RO.corr N) xo (λ ()))))
    chain-seat-fair N xo (behind _ xo′ ch tc lt hd) F = fair-to (behind-ord N xo xo′ tc hd) (λ _ → cc-sub-lanes N xo) (cc-queued-sub-fair N xo xo′ tc hd) (chain-seat-fair N xo′ ch F)

    cc-seat-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) {b u u*} → Fair (maps env) ρ N p p* b u u* → SFair N xo b u u*
    cc-seat-fair N xo = chain-seat-fair N xo (cc-chain N xo)

    -- A lane queued at the end of a lane under a pair, itself not under
    -- it, fair to the pair.
    BehindUnder : ℕ → Pos → Pos → Set₁
    BehindUnder N z z* = ∀ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ (LaneRec.seat (RCc N xo)) end
                       → CB.BN.Queued N (LaneRec.seat (RCc N xo)) → z ⊑ RS N xo′ → ¬ z ⊑ RS N xo → SFair N xo true z z*

    -- A pair fair to the outer's rows and subscription fair to each lane
    -- not under it, along its chain: to a value's own as to the value's
    -- row, to a queued one as to the lane it waited on.
    chain-o-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z* → BehindUnder N z z*
                 → ∀ {q a} (xo : oM N q (out a)) → Chain N xo → ¬ z ⊑ RS N xo → SFair N xo true z z*
    chain-o-fair N {z} {z*} BF _ {q} xo (own _ eq) nz =
      subst₂ (λ w w* → Fair (maps env) ρ N w w* true z z*) (sym (st-at (RCc N xo) eq)) (sym (proj₂ O*))
        (proj₁ BF {l = ix 1} {ls = []} {l* = sub c₁} {ls* = proj₁ O*} xo tt (nl-ev (RO.corr N) xo (λ ()))
          (λ zq → nz (subst (z ⊑_) (sym (st-at (RCc N xo) eq)) (⊑-trans zq (⊑-⊕ˡ q [ ix 1 ]))))
          (subst (λ w → LaneFree ρ N w z) (st-at (RCc N xo) eq) (cc-o-free N BF xo nz)))
      where O* = cc-own* N xo eq
    chain-o-fair N {z} BF bu xo (behind _ xo′ ch tc lt hd) nz = dec (⊑? z (RS N xo′))
      (λ u → bu xo xo′ tc hd u nz)
      (λ nu → fair-to (behind-ord N xo xo′ tc hd) (λ _ → cc-sub-lanes N xo) (cc-queued-sub-fair N xo xo′ tc hd) (chain-o-fair N BF bu xo′ ch nu))

    cc-o-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z* → BehindUnder N z z*
              → ∀ {q a} (xo : oM N q (out a)) → ¬ z ⊑ RS N xo → SFair N xo true z z*
    cc-o-fair N BF bu xo = chain-o-fair N BF bu xo (cc-chain N xo)

    -- A pair cut before the bounded merge, cut before each lane alike,
    -- along its chain: as before its value's row, or the end it waited
    -- on.
    chain-seat-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p
                    → ∀ {qv a} (xo : oM N qv (out a)) → Chain N xo → Lvl true q q* (RS N xo) (laneX (RS* N xo))
    chain-seat-seen N {q} {q*} al′ ct qp {qv} xo (own _ eq) =
      subst₂ (Lvl true q q*) (sym (st-at (RCc N xo) eq)) (sym (proj₂ O*))
        (down {true} {q} {q*} {qv} {RO.φ N qv} C qv′ (proj₁ C qv′) [ ix 1 ] (sub c₁ ∷ proj₁ O*))
      where
        O* = cc-own* N xo eq
        qv′ : q ≺ qv
        qv′ = ≺-≼-≺ {q} {p} {qv} qp (RO.after xo)
        C : Lvl true q q* qv (RO.φ N qv)
        C = cut (RestAt.seen (Out.rest Os) N al′ (lvl-sub* {true} {q} {q*} {p} {p*} ct (proj₁ ct qp) spZs) qp) xo tt (nl-ev (RO.corr N) xo (λ ()))
    chain-seat-seen N {q} {q*} al′ ct qp xo (behind _ xo′ ch tc lt hd) =
      subst₂ (Lvl true q q*) (sym (st-at (RCc N xo) refl)) (sym (proj₂ (proj₂ B*)))
        (down {true} {q} {q*} {c} {φ₁ c} C qc (proj₁ C qc) [ ix 1 ] (proj₁ B* ∷ proj₁ (proj₂ B*)))
      where
        c = LaneRec.seat (RCc N xo)
        R₁ = Out.rel (LaneRec.lane (RCc N xo′))
        φ₁ = Rel.φ R₁ N
        B* = cc-behind* N xo xo′ tc hd
        qs : q ≺ RS N xo′
        qs = ≺-trans {q} {p} {RS N xo′} qp (proj₁ (chain-after N xo′ ch))
        qc : q ≺ c
        qc = ≺-trans {q} {RS N xo′} {c} qs lt
        nl₁ : ¬ Rel.Late R₁ N c
        nl₁ = nl-ev (Rel.corr R₁ N ⦃ LaneRec.ok (RCc N xo′) ⦄) (proj₂ tc) (λ ())
        C : Lvl true q q* c (φ₁ c)
        C = cut (RestAt.seen (Out.rest (LaneRec.lane (RCc N xo′))) N ⦃ LaneRec.ok (RCc N xo′) ⦄ al′ (chain-seat-seen N al′ ct qp xo′ ch) qs)
                (proj₂ tc) tt nl₁

    cc-seat-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p
                 → ∀ {qv a} (xo : oM N qv (out a)) → Lvl true q q* (RS N xo) (laneX (RS* N xo))
    cc-seat-seen N al′ ct qp xo = chain-seat-seen N al′ ct qp xo (cc-chain N xo)

    -- Two lanes: one queued under the other's end, or the one's
    -- subscription fair to the other's stream.
    LanesPos : ∀ N {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set₁
    LanesPos N xo xo′ = (Under N xo xo′ ⊎ Under N xo′ xo) ⊎ SFair N xo′ true (RS N xo) (laneX (RS* N xo))

    -- A lane's subscription under an end another lane hands off.
    HandUnder : ∀ N {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set
    HandUnder N xo xo′ = Σ Pos λ c → RTc N xo′ c end × CB.BN.Queued N c × c ⊑ RS N xo

    -- A subscription under a handed end, its image under the end's
    -- (`cc-hand-sub`, `cc-hand-sub*`).
    hand-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → HandUnder N xo xo′ → Under N xo xo′
    hand-under N xo xo′ (c , te , h , cu) = c , proj₂ te , h , hsx , img (LCo.lzs-sub R c)
      where
        R = RCc N xo′
        hsx = cc-hand-sub N xo xo′ te h cu
        hsx* = cc-hand-sub* N {ls = proj₁ hsx} xo xo′ te h (proj₂ hsx)
        φc = Rel.φ (Out.rel (LaneRec.lane R)) N c
        img : ∀ {l} → (Σ (List Label) λ zs → LCo.lZs R c ≡ l ∷ zs) → Σ Label λ l* → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ φc ⊕ˡ (l* ∷ ls*)
        img {l} (zs , ez) =
          l , zs ++ ix 1 ∷ proj₁ hsx*
          , trans (proj₂ hsx*) (trans (cong (_⊕ˡ (ix 1 ∷ proj₁ hsx*)) (trans (LCo.lφ-ˡ R c) (cong (φc ⊕ˡ_) ez)))
                                      (sym (⊕ˡ-++ φc (l ∷ zs) (ix 1 ∷ proj₁ hsx*))))

    -- A queued lane's subscription, under its waited-on lane's end and
    -- the end's image, marked against a subscription twin to it
    -- (`RestAt.fair-mark`).
    mark-behind : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′))
                → RTc N xo₁ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                → Twin (RS N xo) (laneX (RS* N xo)) (RS N xo′) (laneX (RS* N xo′)) → SFair N xo′ true (RS N xo) (laneX (RS* N xo))
    mark-behind N xo xo₁ xo′ tc hd tw =
      subst₂ (SFair N xo′ true) (sym st-eq) (sym (proj₂ (proj₂ B*)))
        (RestAt.fair-mark (Out.rest R₁) N ⦃ LaneRec.ok (RCc N xo₁) ⦄ (proj₂ tc) tt nl₁
           (⊑-⊕ˡ c [ ix 1 ]) (⊑-⊕ˡ (φ₁ c) (proj₁ B* ∷ proj₁ (proj₂ B*)))
           (linked-r* (linked-l* (RestAt.linked (Out.rest R₁) N ⦃ LaneRec.ok (RCc N xo₁) ⦄ (proj₂ tc) tt nl₁) [ ix 1 ]) (proj₁ B* ∷ proj₁ (proj₂ B*)))
           (subst₂ (λ v v* → Twin v v* (RS N xo′) (laneX (RS* N xo′))) st-eq (proj₂ (proj₂ B*)) tw))
      where
        B* = cc-behind* N xo xo₁ tc hd
        R₁ = LaneRec.lane (RCc N xo₁)
        c = LaneRec.seat (RCc N xo)
        φ₁ = Rel.φ (Out.rel R₁) N
        st-eq : RS N xo ≡ c ⊕ [ ix 1 ]
        st-eq = st-at (RCc N xo) refl
        nl₁ : ¬ Rel.Late (Out.rel R₁) N c
        nl₁ = nl-ev (Rel.corr (Out.rel R₁) N ⦃ LaneRec.ok (RCc N xo₁) ⦄) (proj₂ tc) (λ ())

    -- A value's own lane's subscription, under its value's row and the
    -- row's image, marked against a subscription twin to it.
    mark-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → LaneRec.seat (RCc N xo) ≡ q
             → Twin (RS N xo) (laneX (RS* N xo)) (RS N xo′) (laneX (RS* N xo′)) → SFair N xo′ true (RS N xo) (laneX (RS* N xo))
    mark-own N {q} xo xo′ eq tw =
      subst₂ (SFair N xo′ true) (sym st-eq) (sym (proj₂ O*))
        (RestAt.fair-mark (Out.rest Os) N xo tt nl (⊑-⊕ˡ q [ ix 1 ]) (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ proj₁ O*))
           (linked-r* (linked-l* (RestAt.linked (Out.rest Os) N xo tt nl) [ ix 1 ]) (sub c₁ ∷ proj₁ O*))
           (subst₂ (λ v v* → Twin v v* (RS N xo′) (laneX (RS* N xo′))) st-eq (proj₂ O*) tw))
      where
        O* = cc-own* N xo eq
        st-eq : RS N xo ≡ q ⊕ [ ix 1 ]
        st-eq = st-at (RCc N xo) eq
        nl : ¬ RO.Late N q
        nl = nl-ev (RO.corr N) xo (λ ())

    -- Two values' own lanes: each subscribes under its value's row, which
    -- the other's subscription does not lie under, so is fair to it.
    own-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
             → LaneRec.seat (RCc N xo) ≡ q → LaneRec.seat (RCc N xo′) ≡ q′ → SFair N xo′ true (RS N xo) (laneX (RS* N xo))
    own-fair N {q} xo xo′ ne eq eq′ =
      subst₂ (SFair N xo′ true) (sym (st-at (RCc N xo) eq)) (sym (proj₂ (cc-own* N xo eq)))
        (proj₁ (cc-src-fair N xo′) [ ix 1 ] (sub c₁ ∷ proj₁ (cc-own* N xo eq)) xo tt (nl-ev (RO.corr N) xo (λ ()))
          (λ bu → ne (sym (root-at N {ls = []} xo xo′ (st-at (RCc N xo′) eq′) bu))))

    -- A lane record, whichever proof of its value's row.
    rc-irr : ∀ N {q a} (xo xo′ : oM N q (out a)) → RCc N xo ≡ RCc N xo′
    rc-irr N {q} {a} xo xo′ =
      cong (λ v → maybe′ proj₂ (valRec N v) (lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT N (entriesAt k N) [])))
           (just-injective (trans (sym (proj₂ (mg-valAt N xo))) (proj₂ (mg-valAt N xo′))))

    -- A subscription under a record's handed end, its image under the
    -- end's.
    UnderR : ∀ N {q a} → oM N q (out a) → LaneRec N → Set
    UnderR N xo R = Σ Pos λ c → TR (LaneRec.tab R) c end × CB.BN.Queued N c
      × (Σ (List Label) λ ls → RS N xo ≡ c ⊕ˡ (ix 1 ∷ ls))
      × (Σ Label λ l* → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ Rel.φ (Out.rel (LaneRec.lane R)) N c ⊕ˡ (l* ∷ ls*))

    -- Under a lane, as under any lane of its value.
    under-at : ∀ N {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′)) → q₁ ≡ q′
             → Under N xo xo₁ → Under N xo xo′
    under-at N {q₁ = q₁} {a₁} xo xo₁ xo′ refl u = under-a (o-func xo₁ xo′) xo′
      where
        under-a : ∀ {a′} → a₁ ≡ a′ → (xo″ : oM N q₁ (out a′)) → Under N xo xo″
        under-a refl xo″ = subst (UnderR N xo) (rc-irr N xo₁ xo″) u

    -- A queued lane's subscription twin to a pair fair to the lane it
    -- waited on: the waited-on end is (`RestAt.twin`), and the
    -- subscription lies under it on both sides (`cc-behind*`).
    behind-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′))
                → RTc N xo₁ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
                → SFair N xo₁ true (RS N xo′) (laneX (RS* N xo′)) → Twin (RS N xo) (laneX (RS* N xo)) (RS N xo′) (laneX (RS* N xo′))
    behind-twin N xo xo₁ xo′ tc hd F =
      subst₂ (λ v v* → Twin v v* (RS N xo′) (laneX (RS* N xo′))) (sym st-eq) (sym (proj₂ (proj₂ B*)))
        (twin-sym (twin-ext [] [] [ ix 1 ] (proj₁ B* ∷ proj₁ (proj₂ B*))
          (RestAt.twin (Out.rest R₁) N ⦃ LaneRec.ok (RCc N xo₁) ⦄ F (proj₂ tc) tt nl₁)))
      where
        B* = cc-behind* N xo xo₁ tc hd
        R₁ = LaneRec.lane (RCc N xo₁)
        c = LaneRec.seat (RCc N xo)
        st-eq : RS N xo ≡ c ⊕ [ ix 1 ]
        st-eq = st-at (RCc N xo) refl
        nl₁ : ¬ Rel.Late (Out.rel R₁) N c
        nl₁ = nl-ev (Rel.corr (Out.rel R₁) N ⦃ LaneRec.ok (RCc N xo₁) ⦄) (proj₂ tc) (λ ())

    postulate
      -- a lane has one end
      cc-end-one : ∀ N {q a c c′} (xo : oM N q (out a)) → TR (LaneRec.tab (RCc N xo)) c end → TR (LaneRec.tab (RCc N xo)) c′ end → c ≡ c′
      -- another value's lane subscribed under a lane's subscription lies
      -- under an end that lane hands off
      cc-sub-nest : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                  → RS N xo ⊑ RS N xo′ → HandUnder N xo′ xo
      -- a value's own lane lies under no handed end (`BoundedI.nb-root`)
      cc-own-free : ∀ N {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → LaneRec.seat (RCc N xo) ≡ q → Under N xo xo′ → ⊥
      -- a lane queued behind one under another's handed end: under that
      -- end too, or its subscription twin to the other's
      -- DEAD ROUTE: twins by the two chains' distinct source roots
      --   (`rel-twin`): a lane queued behind a hot reader's end lies
      --   under no source value.
      cc-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
              → RTc N xo₁ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo)) → Under N xo₁ xo′
              → Under N xo xo′ ⊎ Twin (RS N xo) (laneX (RS* N xo)) (RS N xo′) (laneX (RS* N xo′))

    -- A queued lane against another, given the lane it waited on against
    -- the other: a queued lane is twin to whatever is fair to the lane it
    -- waited on (`behind-twin`).
    behind-l : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
             → RTc N xo₁ (LaneRec.seat (RCc N xo)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo))
             → (¬ q₁ ≡ q′ → LanesPos N xo′ xo₁) → LanesPos N xo xo′
    behind-l N {q₁ = q₁} {q′ = q′} xo xo₁ xo′ ne tc hd rec = go (q′ ≟ᵖ q₁)
      where
        c = LaneRec.seat (RCc N xo)
        st-eq : RS N xo ≡ c ⊕ [ ix 1 ]
        st-eq = st-at (RCc N xo) refl
        fromL : LanesPos N xo′ xo₁ → LanesPos N xo xo′
        fromL (inj₁ (inj₁ (c₂ , te₂ , _ , (ls , eq) , _))) =
          inj₁ (inj₂ (hand-under N xo′ xo (cc-sub-nest N xo xo′ ne
            (subst₂ _⊑_ (sym st-eq) (sym (subst (λ z → RS N xo′ ≡ z ⊕ˡ (ix 1 ∷ ls)) (cc-end-one N xo₁ te₂ (proj₂ tc)) eq))
              (⊑-⊕ˡ (c ⊕ [ ix 1 ]) ls)))))
        fromL (inj₁ (inj₂ u)) =
          [ (λ u′ → inj₁ (inj₁ u′)) , (λ tw → inj₂ (mark-behind N xo xo₁ xo′ tc hd tw)) ]′ (cc-past N xo xo₁ xo′ ne tc hd u)
        fromL (inj₂ F) = inj₂ (mark-behind N xo xo₁ xo′ tc hd (behind-twin N xo xo₁ xo′ tc hd F))
        go : Dec (q′ ≡ q₁) → LanesPos N xo xo′
        go (yes e) = inj₁ (inj₁ (under-at N xo xo₁ xo′ (sym e) (hand-under N xo xo₁ (c , tc , hd , subst (c ⊑_) (sym st-eq) (⊑-snoc⁺ c)))))
        go (no ne₁) = fromL (rec (λ e → ne₁ (sym e)))

    -- A value's own lane against a queued one, given the own lane against
    -- the lane the queued one waited on.
    own-l : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ q′ a′} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
          → LaneRec.seat (RCc N xo) ≡ q → RTc N xo₁ (LaneRec.seat (RCc N xo′)) end → CB.BN.Queued N (LaneRec.seat (RCc N xo′))
          → (¬ q₁ ≡ q → LanesPos N xo xo₁) → LanesPos N xo xo′
    own-l N {q} {q₁ = q₁} xo xo₁ xo′ ne eq tc hd rec = go (q ≟ᵖ q₁)
      where
        c = LaneRec.seat (RCc N xo′)
        st-eq′ : RS N xo′ ≡ c ⊕ [ ix 1 ]
        st-eq′ = st-at (RCc N xo′) refl
        fromL : LanesPos N xo xo₁ → LanesPos N xo xo′
        fromL (inj₁ (inj₁ u)) = ⊥-elim (cc-own-free N xo xo₁ eq u)
        fromL (inj₁ (inj₂ u)) =
          [ (λ u′ → inj₁ (inj₂ u′)) , (λ tw → inj₂ (mark-own N xo xo′ eq (twin-sym tw))) ]′ (cc-past N xo′ xo₁ xo (λ e → ne (sym e)) tc hd u)
        fromL (inj₂ F) = inj₂ (mark-own N xo xo′ eq (twin-sym (behind-twin N xo′ xo₁ xo tc hd F)))
        go : Dec (q ≡ q₁) → LanesPos N xo xo′
        go (yes e) = inj₁ (inj₂ (under-at N xo′ xo₁ xo (sym e) (hand-under N xo′ xo₁ (c , tc , hd , subst (c ⊑_) (sym st-eq′) (⊑-snoc⁺ c)))))
        go (no ne₁) = fromL (rec (λ e → ne₁ (sym e)))

    -- Two values' lanes, down their chains, both ways round: one under
    -- the other's handed end, or the one's subscription fair to the
    -- other's lane.  Each queued lane defers to the lane it waited on.
    lanes-both : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
               → Chain N xo → Chain N xo′ → LanesPos N xo xo′ × LanesPos N xo′ xo
    lanes-both N xo xo′ ne (own _ eq) (own _ eq′) = inj₂ (own-fair N xo xo′ ne eq eq′) , inj₂ (own-fair N xo′ xo (λ e → ne (sym e)) eq′ eq)
    lanes-both N xo xo′ ne ch@(own _ eq) (behind _ xo₁′ ch₁′ tc′ _ hd′) =
        own-l N xo xo₁′ xo′ ne eq tc′ hd′ (λ n → proj₁ (lanes-both N xo xo₁′ n ch ch₁′))
      , behind-l N xo′ xo₁′ xo (λ e → ne (sym e)) tc′ hd′ (λ n → proj₁ (lanes-both N xo xo₁′ n ch ch₁′))
    lanes-both N xo xo′ ne (behind _ xo₁ ch₁ tc _ hd) ch′@(own _ eq′) =
        behind-l N xo xo₁ xo′ ne tc hd (λ n → proj₂ (lanes-both N xo₁ xo′ (λ e → n (sym e)) ch₁ ch′))
      , own-l N xo′ xo₁ xo (λ e → ne (sym e)) eq′ tc hd (λ n → proj₂ (lanes-both N xo₁ xo′ (λ e → n (sym e)) ch₁ ch′))
    lanes-both N xo xo′ ne ch@(behind _ xo₁ ch₁ tc _ hd) ch′@(behind _ xo₁′ ch₁′ tc′ _ hd′) =
        behind-l N xo xo₁ xo′ ne tc hd (λ n → proj₂ (lanes-both N xo₁ xo′ (λ e → n (sym e)) ch₁ ch′))
      , behind-l N xo′ xo₁′ xo (λ e → ne (sym e)) tc′ hd′ (λ n → proj₁ (lanes-both N xo xo₁′ n ch ch₁′))

    -- A lane's rows fair to a subscription fair to it.
    apart-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′))
               → SFair N xo′ true (RS N xo) (laneX (RS* N xo)) → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′)
    apart-fair N xo xo′ F = (λ zs zs* x u nl _ → proj₁ FA zs zs* x u nl tt) , (λ zs zs* x pu _ → proj₂ FA zs zs* x pu tt)
      where FA = RestAt.fair-apart (Out.rest (LaneRec.lane (RCc N xo′))) N ⦃ LaneRec.ok (RCc N xo′) ⦄ F

    cc-lanes-hang : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                  → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo
    cc-lanes-hang N xo xo′ ne = go (proj₁ (lanes-both N xo xo′ ne (cc-chain N xo) (cc-chain N xo′)))
      where
        go : LanesPos N xo xo′ → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo
        go (inj₁ (inj₁ u)) = inj₁ (under-fair N xo xo′ u)
        go (inj₁ (inj₂ u)) = inj₂ u
        go (inj₂ F)        = inj₁ (apart-fair N xo xo′ F)

    ccOrd : SeatOrd
    ccOrd = record
      { src-fair = cc-src-fair ; root-out = cc-root-out ; mark-twin = cc-mark-twin ; mark-sub = cc-mark-sub ; lanes-hang = cc-lanes-hang ; sub-after = cc-sub-after
      ; sub-inst = cc-sub-inst ; hand-twin = cc-hand-twin ; pin-past = cc-pin-past ; hand-lane-twin = cc-hand-lane-twin ; seat-img = cc-seat-img }

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S CORRESPONDENCE, by the shared assembly, its end
    -- decided as its image's.
    postulate
      cc-done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
      cc-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RTc N xo c end → RS N xo ≺ c
                   → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RCc N xo) c)

    module SP = MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd

    -- The assembly's one member named, not its module applied: the copy
    -- never finishes (`docs/agda-traps.md`).
    corr-by = MergeOrd.SeatOrdBy.Fields.j-corr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd

    cc-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr {B} p c₁ (φ′ N) (CJ.Put′ N) (Late′ N) (TR (Pd op N)) (TR (CJ.Q′ N))
    cc-corr = corr-by (λ N {c} → cc-done-src N {c}) (λ N {q} {a} {c} → cc-done-lane N {q} {a} {c})
