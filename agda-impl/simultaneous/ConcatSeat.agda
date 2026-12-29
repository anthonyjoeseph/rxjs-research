{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE AS A SEATING (`MergeCorr.Joiners.Seating`), its
-- plain half (`ccPlain`; the elaborated is `ConcatJoin`'s): its
-- lanes are the merge's, each seated where the listing subscribes it,
-- at its value's row or, queued, at the end of the lane whose end frees
-- its slot.  A queued lane hands its place on at that end
-- (`Bounded.Queued`); no lane is cut off.
--
-- A value's lane record is the listing's: the entries list each value
-- with its lane at the one start `Bounded.Starts` allows
-- (`quickcheck.Tabled.Exact.Bounded`), and the records are built level by
-- level from them (`recs`), a queued lane's from the lane it waited on.
-- A value whose lane the listing never starts has no row, so its
-- record is its value's and its rows (`RT`) are none.
module simultaneous.ConcatSeat where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_; length)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
import Data.Maybe as M
open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; <-cmp)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import denotation.Laws.Worlds using (Ok; InvD; _⊑_; ⊑-refl; ⊕-injˡ; ⊕-injʳ; InvAt; W; W⁼; here; inW; step; plain-ix; w-up; Hots;
  nest; nest⁼; not-up; world-after)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Cut using (inv-sub)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import denotation.Laws.JoinInv using (ix10)
open import simultaneous.Sends using (w-in)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; does; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; _≺_; out; end; EmissionSet; After; module Values)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Up using (up; up-⊕)
open import quickcheck.Tabled using (Table; values; afterL; module Order)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (module BoundedC)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Order)
open import simultaneous.TableDen using (tab-at; tab-inv; den-ex; den-ok; DenOf; Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.JoinLanes using (module CcJ)
open import simultaneous.ListTR using (ent; bounded-entries; laneD)
open import quickcheck.Tabled.Exact.Bounded using (LevelsFine)
open import quickcheck.Tabled.Exact.Base using (≟-true; ≟-refl)
open import simultaneous.SeatRecs using (Rising; rising-before; split; maybe-∈; no-just; endsAt-some; module LevelsRise; module StartsOne; module Recs)
open import simultaneous.BoundedDone using (queued?)
open import simultaneous.MergeHeld using (module MergeHeld; lastWith-h; lastWith-some; lastWith-none; lastWith-map; lastWith-cong; false-if; rowAt-I; rowAt-E; up-⊑)
open import simultaneous.TableFlat using (lastWith; lastWith-∈)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.Budget using (Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module ConcatSeat {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad*

  -- The bounded merge's entries: each value with its
  -- subscriptions, as the schedule starts them, level by level.
  opaque
    entriesAt : ℕ → List (ℕ × Pos × A × List (Pos × Table B))
    entriesAt k = BoundedC.grown k (λ a → Tab n (f a) ρ) S

    ent-fine : ∀ k → LevelsFine k (laneD (3 + leaves n) (defers n) f ρ) (TR S) (afterL (λ a → Tab n (f a) ρ)) (entriesAt k)
    ent-fine k = bounded-entries (3 + leaves n) (defers n) k f s ρ p

    ent-rising : ∀ k → Rising (entriesAt k)
    ent-rising k = proj₂ (LevelsRise.levels-rising k (afterL (λ a → Tab n (f a) ρ)) S (length (values S)) 0 [] (Order.nths (values S) 0))

  module Seat (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)

    module LCo = LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls

    -- The bounded joins, plain and elaborated.
    module CB  = CcJ k oM (λ a q → LM a q)
    module CB* = CcJ k oM* (λ a q → LM* a q)

    -- A subscription's lane: its value's, under the value's row, or a
    -- queued one, under the end of the lane it waited on.
    oneBy : Pos → A → List LaneRec → Pos → Bool → List LaneRec
    oneBy q a acc st true  = maybe′ (λ v → [ valRec v ]) [] (valAtPos q)
    oneBy q a acc st false = maybe′ (λ w → [ queuedRec (proj₁ w) (proj₂ w) a ]) [] (waitedOn acc (up st))

    one : Pos → A → List LaneRec → Pos × Table B → List LaneRec
    one q a acc (st , _) = oneBy q a acc st (does (st ≟ᵖ (q ⊕ [ ix 1 ])))

    -- Each entry's lanes, after those of the levels before, each tagged
    -- with its value's row.
    module SR = Recs one

    Seats : List LaneRec
    Seats = SR.recs (entriesAt k) []

    -- A value's lane record: the listing's, or its value's where the
    -- listing starts none.
    RCc : ∀ {q a} → oM q (out a) → LaneRec
    RCc {q} {a} xo =
      maybe′ proj₂ (valRec (valAt q a xo))
        (lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT (entriesAt k) []))

    -- A value's lane started where its record is subscribed.
    Started : ∀ {q a} → oM q (out a) → Set
    Started {q} {a} xo = Σ ℕ λ i → Σ Pos λ s′ → CB.BN.Sub i q s′ a × s′ ≡ LaneRec.st (RCc xo)

    -- The value at `q`'s lane, wherever the schedule subscribes it, read
    -- off its listing as is.
    LaneC : Pos → A → EmissionSet B
    LaneC q a y e = Σ ℕ λ i → Σ Pos λ s′ → CB.BN.Sub i q s′ a × LM a s′ y e × s′ ≺ y

    LaneC* : Pos → A → EmissionSet (IE B)
    LaneC* q a y e = Σ ℕ λ i → Σ Pos λ s′ → CB*.BN.Sub i q s′ a × LM* a s′ y e × s′ ≺ y

    ----------------------------------------------------------------------
    -- THE RECORDS AGAINST THE SCHEDULE.
    module SO = StartsOne k CB.fD oM
    module NT = Nths oM

    -- The lane among some that ends at an end of one of them.
    waitedOn-some : ∀ (Rs : List LaneRec) {R c} → R ∈ Rs → TR (LaneRec.tab R) c end
                  → Σ (Σ LaneRec λ R′ → TR (LaneRec.tab R′) c end) λ w → waitedOn Rs c ≡ just w
    waitedOn-some (R₁ ∷ Rs) {c = c} (here refl) x with endsAt (LaneRec.tab R₁) c in eq
    ... | just x′ = (R₁ , x′) , refl
    ... | nothing with trans (sym eq) (proj₂ (endsAt-some {m = LaneRec.tab R₁} x))
    ...   | ()
    waitedOn-some (R₁ ∷ Rs) {c = c} (there m) x with endsAt (LaneRec.tab R₁) c
    ... | just x′ = (R₁ , x′) , refl
    ... | nothing = waitedOn-some Rs m x

    queued-∈ : ∀ (a : A) acc c (w : Σ LaneRec λ R → TR (LaneRec.tab R) c end) → waitedOn acc c ≡ just w
             → queuedRec (proj₁ w) (proj₂ w) a ∈ maybe′ (λ w′ → [ queuedRec (proj₁ w′) (proj₂ w′) a ]) [] (waitedOn acc c)
    queued-∈ a acc c w e = subst (λ m → queuedRec (proj₁ w) (proj₂ w) a ∈ maybe′ (λ w′ → [ queuedRec (proj₁ w′) (proj₂ w′) a ]) [] m) (sym e) (here refl)

    -- A subscription's record is subscribed there, for its value.
    oneBy-sound : ∀ {q a acc s R} (d : Dec (s ≡ q ⊕ [ ix 1 ])) → oM q (out a) → Σ Pos (λ c → s ≡ c ⊕ [ ix 1 ])
                → R ∈ oneBy q a acc s (does d) → LaneRec.st R ≡ s × LaneRec.a R ≡ a
    oneBy-sound {q} (yes e) xo _ m =
      val-sound (valAtPos q) (λ {v} ev → ≟-true {ValAt.q v} {q} (lastWith-h (λ v′ → does (ValAt.q v′ ≟ᵖ q)) valsAt ev)) e xo m
      where
        val-sound : ∀ {q s a R} (mv : Maybe ValAt) → (∀ {v} → mv ≡ just v → ValAt.q v ≡ q) → s ≡ q ⊕ [ ix 1 ]
                  → oM q (out a) → R ∈ maybe′ (λ v → [ valRec v ]) [] mv → LaneRec.st R ≡ s × LaneRec.a R ≡ a
        val-sound (just v) hq e′ xo′ (here eq) =
          trans (cong LaneRec.st eq) (trans (cong (_⊕ [ ix 1 ]) (hq refl)) (sym e′))
          , trans (cong LaneRec.a eq) (o-func (subst (λ z → oM z (out (ValAt.a v))) (hq refl) (ValAt.row v)) xo′)
        val-sound (just _) _ _ _ (there ())
        val-sound nothing  _ _ _ ()
    oneBy-sound {q} {a} {acc} (no ne) xo (c , refl) m = queued-sound c (waitedOn acc (up (c ⊕ [ ix 1 ]))) m
      where
        queued-sound : ∀ {a R} c (mw : Maybe (Σ LaneRec λ R′ → TR (LaneRec.tab R′) (up (c ⊕ [ ix 1 ])) end))
                     → R ∈ maybe′ (λ w → [ queuedRec (proj₁ w) (proj₂ w) a ]) [] mw → LaneRec.st R ≡ c ⊕ [ ix 1 ] × LaneRec.a R ≡ a
        queued-sound c (just _) (here refl) = cong (_⊕ [ ix 1 ]) (up-⊕ c (ix 1)) , refl
        queued-sound c (just _) (there ())
        queued-sound c nothing  ()

    one-sound : ∀ {i q a ls acc R} {sl : Pos × Table B} → oM q (out a) → CB.BN.Starts i q ls (proj₁ sl) → R ∈ one q a acc sl
              → LaneRec.st R ≡ proj₁ sl × LaneRec.a R ≡ a
    one-sound {q = q} {sl = s , _} xo sts m = oneBy-sound (s ≟ᵖ (q ⊕ [ ix 1 ])) xo (SO.start-pos sts) m

    -- An entry's subscription has its record: its value's, or one queued
    -- at the end of a lane of a lower level, whose entry lies before.
    seated : ∀ F {pre j q a ss post} → entriesAt k ≡ pre ++ (j , q , a , ss) ∷ post → j < F
           → ∀ {sl} → sl ∈ ss → Σ LaneRec λ R → R ∈ one q a (SR.recs pre []) sl
    seated zero eq () m
    seated (suc F) {pre} {j} {q} {a} {ss} {post} eq lt {s , l} m = by (s ≟ᵖ (q ⊕ [ ix 1 ])) (SO.start-shape sts)
      where
        fe = proj₁ (ent-fine k) (subst ((j , q , a , ss) ∈_) (sym eq) (∈-++⁺ʳ pre (here refl)))
        sts = proj₁ (proj₁ (proj₂ fe) m)
        xo = NT.nth-val (proj₁ fe)
        acc = SR.recs pre []
        by : (d : Dec (s ≡ q ⊕ [ ix 1 ]))
           → s ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c → s ≡ c ⊕ [ ix 1 ] × q ≺ c × CB.BN.Kth (_≡ c) (CB.BN.Sched j) 0)
           → Σ LaneRec λ R → R ∈ oneBy q a acc s (does d)
        by (yes _) _ = valRec (valAt q a (proj₁ (mg-valAt xo)))
          , subst (λ v → valRec (valAt q a (proj₁ (mg-valAt xo))) ∈ maybe′ (λ v′ → [ valRec v′ ]) [] v) (sym (proj₂ (mg-valAt xo))) (here refl)
        by (no ne) (inj₁ e) = ⊥-elim (ne e)
        by (no ne) (inj₂ (c , e , _ , k₀)) = queuedRec (proj₁ (proj₁ Wt)) (proj₂ (proj₁ Wt)) a , queued-∈ a acc (up s) (proj₁ Wt) (proj₂ Wt)
          where
            SE = SO.sched-end j k₀
            en = proj₂ (proj₂ SE)
            nth′ = proj₁ (proj₂ (proj₂ (proj₂ en)))
            sts′ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ en))))
            aft = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ en))))
            fa = proj₂ (ent-fine k) nth′
            sl′ = proj₂ (proj₂ (proj₁ (ent-fine k) (proj₂ fa))) sts′
            SP = split pre (rising-before pre (subst Rising eq (ent-rising k)) (subst (λ z → (proj₁ SE , proj₁ en , proj₁ (proj₂ en) , proj₁ fa) ∈ z) eq (proj₂ fa)) (proj₁ (proj₂ SE)))
            IH = seated F {proj₁ SP} {post = proj₁ (proj₂ SP) ++ (j , q , a , ss) ∷ post}
                   (trans eq (trans (cong (_++ (j , q , a , ss) ∷ post) (proj₂ (proj₂ SP))) (++-assoc (proj₁ SP) _ ((j , q , a , ss) ∷ post))))
                   (≤-trans (proj₁ (proj₂ SE)) (≤-pred lt)) sl′
            os = one-sound {sl = _ , afterL (λ a → Tab n (f a) ρ) (proj₁ (proj₂ en)) (proj₁ (proj₂ (proj₂ en)))} (NT.nth-val nth′) sts′ (proj₂ IH)
            R∈ : proj₁ IH ∈ acc
            R∈ = subst (λ z → proj₁ IH ∈ SR.recs z []) (sym (proj₂ (proj₂ SP))) (SR.one-∈ (proj₁ SP) {post = proj₁ (proj₂ SP)} sl′ (proj₂ IH))
            tc : TR (LaneRec.tab (proj₁ IH)) c end
            tc = subst₂ (λ w b → TR (Tab n (f b) ρ w) c end) (sym (proj₁ os)) (sym (proj₂ os)) (proj₁ (proj₁ aft))
            Wt : Σ (Σ LaneRec λ R → TR (LaneRec.tab R) (up s) end) λ w → waitedOn acc (up s) ≡ just w
            Wt = subst (λ c′ → Σ (Σ LaneRec λ R → TR (LaneRec.tab R) c′ end) λ w → waitedOn acc c′ ≡ just w)
                  (sym (trans (cong up e) (up-⊕ c (ix 1)))) (waitedOn-some acc R∈ tc)

    -- A value's record, read off the listing or its value's.
    rc-is : ∀ {q a} (xo : oM q (out a)) {t} → lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT (entriesAt k) []) ≡ just t → RCc xo ≡ proj₂ t
    rc-is {q} {a} xo e = cong (maybe′ proj₂ (valRec (valAt q a xo))) e

    rc-none : ∀ {q a} (xo : oM q (out a)) → lastWith (λ t → does (proj₁ t ≟ᵖ q)) (SR.recsT (entriesAt k) []) ≡ nothing
            → RCc xo ≡ valRec (valAt q a xo)
    rc-none {q} {a} xo e = cong (maybe′ proj₂ (valRec (valAt q a xo))) e

    -- A started lane's value has a tagged record.
    rec-of : ∀ {i q a s′} → CB.BN.Sub i q s′ a → Σ LaneRec λ R → (q , R) ∈ SR.recsT (entriesAt k) []
    rec-of {i} {q} (nth , sts) =
      proj₁ R₀ , subst (λ es → (q , proj₁ R₀) ∈ SR.recsT es []) (sym (proj₂ (proj₂ SP))) (SR.recsT-⁺ (proj₁ SP) sl (proj₂ R₀))
      where
        fa = proj₂ (ent-fine k) nth
        sl = proj₂ (proj₂ (proj₁ (ent-fine k) (proj₂ fa))) sts
        SP = split (entriesAt k) (proj₂ fa)
        R₀ = seated (suc i) (proj₂ (proj₂ SP)) ≤-refl sl

    -- A tagged record is a scheduled lane's, subscribed at its start.
    rec-sub : ∀ {q′ R′} → (q′ , R′) ∈ SR.recsT (entriesAt k) []
            → Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂
    rec-sub {q′} m with SR.recsT-⁻ (entriesAt k) m
    ... | pre₂ , j₂ , a₂ , ss₂ , post₂ , eq₂ , (s₂ , l₂) , sm , R∈ = j₂ , s₂ , a₂ , (nth₂ , sts₂) , one-sound {sl = s₂ , l₂} (NT.nth-val nth₂) sts₂ R∈
      where
        fe = proj₁ (ent-fine k) (subst ((j₂ , q′ , a₂ , ss₂) ∈_) (sym eq₂) (∈-++⁺ʳ pre₂ (here refl)))
        nth₂ = proj₁ fe
        sts₂ = proj₁ (proj₁ (proj₂ fe) sm)

    -- One value, one lane.
    same-lane : ∀ {i j q a a₂ s′ s₂} → CB.BN.Sub i q s′ a → CB.BN.Sub j q s₂ a₂ → s₂ ≡ s′ × a₂ ≡ a
    same-lane (nth , sts) (nth₂ , sts₂) with NT.nth-inj nth₂ nth
    ... | refl = SO.starts-unique sts₂ sts , o-func (NT.nth-val nth₂) (NT.nth-val nth)

    -- A started lane's record is subscribed at its start, for its value.
    cc-rc-sub : ∀ {i q a s′} (xo : oM q (out a)) → CB.BN.Sub i q s′ a → LaneRec.st (RCc xo) ≡ s′ × LaneRec.a (RCc xo) ≡ a
    cc-rc-sub {i} {q} {a} {s′} xo (nth , sts) = go (lastWith hq (SR.recsT (entriesAt k) [])) refl
      where
        hq : Pos × LaneRec → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq (SR.recsT (entriesAt k) []) ≡ m → LaneRec.st (RCc xo) ≡ s′ × LaneRec.a (RCc xo) ≡ a
        go nothing e = ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some hq (SR.recsT (entriesAt k) []) (proj₂ (rec-of (nth , sts))) (≟-refl q)))))
        go (just (q′ , R′)) e = fin (rec-sub (lastWith-∈ hq (SR.recsT (entriesAt k) []) e))
          where
            rc : RCc xo ≡ R′
            rc = rc-is xo e
            qq : q′ ≡ q
            qq = ≟-true {q′} {q} (lastWith-h hq (SR.recsT (entriesAt k) []) e)
            fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂)
                → LaneRec.st (RCc xo) ≡ s′ × LaneRec.a (RCc xo) ≡ a
            fin (j , s₂ , a₂ , sb , st≡ , a≡) =
              trans (cong LaneRec.st rc) (trans st≡ (proj₁ sl)) , trans (cong LaneRec.a rc) (trans a≡ (proj₂ sl))
              where
                sl = same-lane {i} {j} {q} {a} {a₂} {s′} {s₂} (nth , sts) (subst (λ z → CB.BN.Sub j z s₂ a₂) qq sb)

    -- A value's record seated at its row, or queued at the end of a lane
    -- of a lower level.
    SeatView : ∀ {q a} → oM q (out a) → Set
    SeatView {q} xo = LaneRec.seat (RCc xo) ≡ q
      ⊎ Σ ℕ λ j → Σ A λ a₂ → Values.Nth oM j q a₂ × Σ Pos λ c → CB.BN.Starts j q (CB.BN.Sched j) (c ⊕ [ ix 1 ])
        × LaneRec.seat (RCc xo) ≡ c × CB.BN.Kth (_≡ c) (CB.BN.Sched j) 0

    rc-seat : ∀ {q a} (xo : oM q (out a)) → SeatView xo
    rc-seat {q} {a} xo = go (lastWith hq (SR.recsT (entriesAt k) [])) refl
      where
        hq : Pos × LaneRec → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        go : ∀ m → lastWith hq (SR.recsT (entriesAt k) []) ≡ m → SeatView xo
        go nothing e = inj₁ (cong LaneRec.seat (rc-none xo e))
        go (just (q′ , R′)) e = fin (rec-sub (lastWith-∈ hq (SR.recsT (entriesAt k) []) e))
          where
            qq : q′ ≡ q
            qq = ≟-true {q′} {q} (lastWith-h hq (SR.recsT (entriesAt k) []) e)
            fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂) → SeatView xo
            fin (j₂ , s₂ , a₂ , sb′ , st≡ , _) = shape (SO.start-shape (proj₂ sb))
              where
                sb : CB.BN.Sub j₂ q s₂ a₂
                sb = subst (λ z → CB.BN.Sub j₂ z s₂ a₂) qq sb′
                stq : LaneRec.seat (RCc xo) ⊕ [ ix 1 ] ≡ s₂
                stq = trans (cong LaneRec.st (rc-is xo e)) st≡
                shape : s₂ ≡ q ⊕ [ ix 1 ] ⊎ Σ Pos (λ c → s₂ ≡ c ⊕ [ ix 1 ] × q ≺ c × CB.BN.Kth (_≡ c) (CB.BN.Sched j₂) 0) → SeatView xo
                shape (inj₁ e₁) = inj₁ (⊕-injˡ (LaneRec.seat (RCc xo)) q (trans stq e₁))
                shape (inj₂ (c , e₁ , _ , k₀)) =
                  inj₂ (j₂ , a₂ , proj₁ sb , c , subst (CB.BN.Starts j₂ q (CB.BN.Sched j₂)) e₁ (proj₂ sb) , ⊕-injˡ (LaneRec.seat (RCc xo)) c (trans stq e₁) , k₀)

    -- A record's table is its value's at its subscription.
    tab-of : ∀ (R : LaneRec) {s₀ a₀ c e} → LaneRec.st R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (Tab n (f a₀) ρ s₀) c e → TR (LaneRec.tab R) c e
    tab-of R refl refl y = y

    -- The lane a queued one waited on: of a lower level, started, its
    -- record ending at the queued one's seat, subscribed before.
    Waited : ℕ → Pos → Set
    Waited j c = Σ ℕ λ j′ → j′ < j × Σ Pos λ q′ → Σ A λ a′ → Σ (Values.Nth oM j′ q′ a′) λ nth′
      → (Started (NT.nth-val nth′) × TR (LaneRec.tab (RCc (NT.nth-val nth′))) c end) × LaneRec.st (RCc (NT.nth-val nth′)) ≺ c

    -- Over its parts as variables: a projection of the schedule against
    -- its `where` name compares two whole records (`docs/agda-traps.md`).
    waited-of : ∀ {j c j′ q′ a′ s₀} → j′ < j → (nth′ : Values.Nth oM j′ q′ a′) → CB.BN.Starts j′ q′ (CB.BN.Sched j′) s₀
              → TR (Tab n (f a′) ρ s₀) c end → s₀ ≺ c → Waited j c
    waited-of {c = c} {j′} {q′} {a′} {s₀} lt nth′ sts′ y l =
      j′ , lt , q′ , a′ , nth′ , ((j′ , s₀ , (nth′ , sts′) , sym (proj₁ r)) , tab-of (RCc (NT.nth-val nth′)) (proj₁ r) (proj₂ r) y)
      , subst (_≺ c) (sym (proj₁ r)) l
      where
        r = cc-rc-sub (NT.nth-val nth′) (nth′ , sts′)

    waited : ∀ {j c} → CB.BN.Kth (_≡ c) (CB.BN.Sched j) 0 → Waited j c
    waited {j} {c} k₀ = go (SO.sched-end j k₀)
      where
        go : _ → Waited j c
        go (_ , lt , _ , _ , _ , nth′ , sts′ , (y , _) , l) = waited-of lt nth′ sts′ y l

    ----------------------------------------------------------------------
    -- EVERY SEAT IN A VALUE'S WORLD: a value's lane under its row's
    -- second child, a queued one under the end of the lane it waited on,
    -- in that lane's world; so no seat holds the source's rows.
    module IO = InvAt (tab-at n s (lw env) ad)
    module IR (R : LaneRec) = InvAt (tab-at n (f (LaneRec.a R)) (lw env) (LaneRec.adm R))

    Hs : Pos → Set
    Hs = Hots (DenOf.den (lw env))

    Rooted′ : LaneRec → Set
    Rooted′ R = Σ Pos λ q₀ → Σ A λ a₀ → TR S q₀ (out a₀) × W⁼ Hs (q₀ ⊕ [ ix 1 ]) (LaneRec.st R)

    waitedOn-∈ : ∀ (Rs : List LaneRec) {c w} → waitedOn Rs c ≡ just w → proj₁ w ∈ Rs
    waitedOn-∈ (R₁ ∷ Rs) {c} e with endsAt (LaneRec.tab R₁) c
    waitedOn-∈ (R₁ ∷ Rs) refl | just x = here refl
    waitedOn-∈ (R₁ ∷ Rs) e    | nothing = there (waitedOn-∈ Rs e)

    rooted-oneBy : ∀ {q a acc st R} b → (∀ {R′} → R′ ∈ acc → Rooted′ R′) → R ∈ oneBy q a acc st b → Rooted′ R
    rooted-oneBy {q} true _ m =
      let (v , _ , eq) = maybe-∈ {g = valRec} (valAtPos q) m
      in subst Rooted′ (sym eq) (ValAt.q v , ValAt.a v , ValAt.row v , here)
    rooted-oneBy {q} {a} {acc} {st} false ra m =
      subst Rooted′ (sym (proj₂ (proj₂ Pq))) (go (ra (waitedOn-∈ acc (proj₁ (proj₂ Pq)))))
      where
        Pq = maybe-∈ {g = λ w → queuedRec (proj₁ w) (proj₂ w) a} (waitedOn acc (up st)) m
        w′ = proj₁ Pq
        go : Rooted′ (proj₁ w′) → Rooted′ (queuedRec (proj₁ w′) (proj₂ w′) a)
        go (q₀ , a₀ , r , w) = q₀ , a₀ , r , inW (w-in w (step (inW (IR.world (proj₁ w′) (proj₂ w′))) plain-ix))

    rooted-recs : ∀ es {acc} → (∀ {R} → R ∈ acc → Rooted′ R) → ∀ {R} → R ∈ SR.recs es acc → Rooted′ R
    rooted-recs []                     ra m = ra m
    rooted-recs ((j , q , a , ss) ∷ es) {acc} ra m = rooted-recs es ra′ m
      where
        ra′ : ∀ {R} → R ∈ acc ++ SR.new acc (j , q , a , ss) → Rooted′ R
        ra′ {R} m′ with ∈-++⁻ acc m′
        ... | inj₁ h = ra h
        ... | inj₂ h with SR.cm⁻ {g = one q a acc} {xs = ss} h
        ...   | (s′ , l′) , _ , h′ = rooted-oneBy (does (s′ ≟ᵖ (q ⊕ [ ix 1 ]))) ra h′

    seats-rooted : ∀ {R} → R ∈ Seats → Rooted′ R
    seats-rooted = rooted-recs (entriesAt k) (λ ())

    -- A seat's row lies in a value's world.
    seat-world : ∀ {R y e} → R ∈ Seats → TR (LaneRec.tab R) y e
               → Σ Pos λ q₀ → Σ A λ a₀ → TR S q₀ (out a₀) × W⁼ Hs (q₀ ⊕ [ ix 1 ]) y
    seat-world {R} m y with seats-rooted m
    ... | q₀ , a₀ , r , w = q₀ , a₀ , r , inW (w-in w (IR.world R y))

    -- A position no seat holds, or ends just above.
    unheld-c : ∀ {y} → (∀ {q₀ a₀} → TR S q₀ (out a₀) → W⁼ Hs (q₀ ⊕ [ ix 1 ]) y → ⊥) → holder Seats y ≡ nothing
    unheld-c {y} none = lastWith-none (λ R → rowAt (LaneRec.tab R) y) Seats λ m → false-if λ h →
      let W₀ = seat-world m (proj₂ (rowAt-E _ h)) in none (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀)))

    no-end-c : ∀ {y} → (∀ {q₀ a₀} → TR S q₀ (out a₀) → W⁼ Hs (q₀ ⊕ [ ix 1 ]) (up y) → ⊥)
             → lastWith (λ R → endAt (LaneRec.tab R) (up y)) Seats ≡ nothing
    no-end-c {y} none = lastWith-none (λ R → endAt (LaneRec.tab R) (up y)) Seats λ m → false-if λ h →
      let W₀ = seat-world m (endAt-E _ h) in none (proj₁ (proj₂ (proj₂ W₀))) (proj₂ (proj₂ (proj₂ W₀)))

    -- No source row lies under a value's world, nor its marker.
    src-out : ∀ {k e q₀ a₀ w} → TR S k e → TR S q₀ (out a₀) → W⁼ Hs (q₀ ⊕ [ ix 1 ]) w → w ⊑ k → ⊥
    src-out x r w le = IO.under r x plain-ix w le

    mark-out : ∀ {q a q₀ a₀} → TR S q (out a) → TR S q₀ (out a₀) → W⁼ Hs (q₀ ⊕ [ ix 1 ]) (q ⊕ [ ix 0 ]) → ⊥
    mark-out {q} {q₀ = q₀} xo r w with w-up {x = q} {l = ix 0} plain-ix w
    ... | inj₁ eq = ix10 (⊕-injʳ q₀ q eq)
    ... | inj₂ w′ = IO.under r xo plain-ix w′ (⊑-refl q)

    cc-unheld : ∀ {y e} → TR S y e → holder Seats y ≡ nothing
    cc-unheld {y} x = unheld-c λ r w → src-out x r w (⊑-refl y)

    cc-mark-unheld : ∀ {q a} → TR S q (out a) → holder Seats (q ⊕ [ ix 0 ]) ≡ nothing
    cc-mark-unheld xo = unheld-c λ r w → mark-out xo r w

    cc-end-above : ∀ {y e} → TR S y e → lastWith (λ R → endAt (LaneRec.tab R) (up y)) Seats ≡ nothing
    cc-end-above {y} x = no-end-c λ r w → src-out x r w (up-⊑ y)

    cc-mark-above : ∀ {q a} → TR S q (out a) → lastWith (λ R → endAt (LaneRec.tab R) (up (q ⊕ [ ix 0 ]))) Seats ≡ nothing
    cc-mark-above {q} xo = no-end-c λ r w → src-out xo r w (subst (_⊑ q) (sym (up-⊕ q (ix 0))) (⊑-refl q))

    -- A hand-off decided: some entry starts a lane at the second child.
    cc-hand? : ∀ c → Dec (CB.BN.Queued c)
    cc-hand? = queued? k (laneD (3 + leaves n) (defers n) f ρ) (TR S) (afterL (λ a → Tab n (f a) ρ)) (entriesAt k) (ent-fine k)

    ----------------------------------------------------------------------
    -- TWO LANES SHARE NO ROW: under distinct values' second children,
    -- or the later under an end of the earlier, whose rows keep clear of
    -- it (`denotation.Laws.BoundedInv`).
    module Lanes where
      -- `BoundedI`'s members reached by name: applying it here copies it
      -- into every consumer of the seating (`docs/agda-traps.md`).
      okN : Ok Hs p
      okN = proj₁ ad
      fiN : ∀ a → InvD Hs (CB.fD a)
      fiN a s′ oks = inv-sub proj₁ (tab-inv (3 + leaves n) (defers n) (f a) (den-ex (lw env)) (den-ok (lw env)) s′ oks)
      IoN = tab-at n s (lw env) ad

      Lr = BoundedI.Lr okN k CB.fD fiN IoN
      rel = λ {i i′ q s′ a q′ s₂ a′} → BoundedI.rel okN k CB.fD fiN IoN {i} {i′} {q} {s′} {a} {q′} {s₂} {a′}
      apart-ww = λ {r r′ b b′ y} → BoundedI.apart-ww okN k CB.fD fiN IoN {r} {r′} {b} {b′} {y}
      apart-lead = λ {r r′ b b′ w y} → BoundedI.apart-lead okN k CB.fD fiN IoN {r} {r′} {b} {b′} {w} {y}
      LI = λ {i q s′ a} → BoundedI.LI okN k CB.fD fiN IoN {i} {q} {s′} {a}
      row-w = λ {i q s′ a y e} → BoundedI.row-w okN k CB.fD fiN IoN {i} {q} {s′} {a} {y} {e}
      lane-end = λ {i q s′ a c c′} → BoundedI.lane-end okN k CB.fD fiN IoN {i} {q} {s′} {a} {c} {c′}
      nest-lead = λ {i q s′ a c y y′} → BoundedI.nest-lead okN k CB.fD fiN IoN {i} {q} {s′} {a} {c} {y} {y′}
      lr-w = λ {i q s′ a y} → BoundedI.lr-w okN k CB.fD fiN IoN {i} {q} {s′} {a} {y}
      sub-fun = λ {i q q′ s′ s₂ a a′} → BoundedI.sub-fun okN k CB.fD fiN IoN {i} {q} {q′} {s′} {s₂} {a} {a′}

      -- A lane's table row lies in its world.
      tw : ∀ {i q s₁ a y e} → CB.BN.Sub i q s₁ a → TR (Tab n (f a) ρ s₁) y e → W Hs s₁ y
      tw {s₁ = s₁} {a} sb x = InvAt.world (LI sb) (ent x)

      -- The earlier lane's row, past its subscription, against the
      -- later's.
      early : ∀ {i i′ q s₁ a q′ s₂ a′ y e e′} → i < i′ → CB.BN.Sub i q s₁ a → CB.BN.Sub i′ q′ s₂ a′
            → After (CB.fD a) s₁ y e → TR (Tab n (f a′) ρ s₂) y e′ → ⊥
      early {y = y} lt sb sb′ x x′ with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr xr′ ne (inW (nest rw (row-w sb x))) (nest rw′ (tw sb′ x′)) (⊑-refl y)
      ... | BoundedI.queued-in {c} ac Q v with c ≟ᵖ y
      ...   | yes refl = not-up (InvAt.real (LI sb) (proj₁ x)) (nest⁼ v (inW (tw sb′ x′))) (⊑-refl _)
      ...   | no ne = nest-lead sb ac Q (BoundedI.lr-row x (λ ay _ → ne (lane-end sb ac ay))) (nest v (tw sb′ x′)) (⊑-refl y)

      -- The earlier lane's shown row against the later's.
      early-lr : ∀ {i i′ q s₁ a q′ s₂ a′ y e′} → i < i′ → CB.BN.Sub i q s₁ a → CB.BN.Sub i′ q′ s₂ a′
               → Lr a s₁ y → TR (Tab n (f a′) ρ s₂) y e′ → ⊥
      early-lr {y = y} lt sb sb′ l x′ with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr xr′ ne (inW (nest rw (lr-w sb l))) (nest rw′ (tw sb′ x′)) (⊑-refl y)
      ... | BoundedI.queued-in ac Q v = nest-lead sb ac Q l (nest v (tw sb′ x′)) (⊑-refl y)

      -- The earlier lane's row against the later's world.
      late : ∀ {i i′ q s₁ a q′ s₂ a′ y e} → i < i′ → CB.BN.Sub i q s₁ a → CB.BN.Sub i′ q′ s₂ a′
           → TR (Tab n (f a) ρ s₁) y e → W Hs s₂ y → ⊥
      late {s₁ = s₁} {a} {y = y} lt sb sb′ x w with rel lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ = apart-lead xr′ xr (λ eq → ne (sym eq)) (inW (nest rw′ w)) (nest rw (tw sb x)) (⊑-refl y)
      ... | BoundedI.queued-in ac _ v = InvAt.under (LI sb) (proj₁ ac) (ent x) plain-ix (nest⁼ v (inW w)) (⊑-refl y)

    -- One level, one value.
    sub-fun-at : ∀ {i j q q′ s s′ a a′} → j ≡ i → CB.BN.Sub j q′ s′ a′ → CB.BN.Sub i q s a → q′ ≡ q × a′ ≡ a × s′ ≡ s
    sub-fun-at refl sb₂ sb = Lanes.sub-fun sb₂ sb

    -- A record lists a started lane's row past its subscription exactly
    -- when it is that lane's value's, whichever test reads the row.
    held-by-c : ∀ (h : Table B → Bool) {q a y e} → (∀ {m} → TR m y e → h m ≡ true) → (∀ {m} → h m ≡ true → Σ (Ev B) (TR m y))
              → (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) y e → LaneRec.st (RCc xo) ≺ y
              → ∀ {t} → t ∈ SR.recsT (entriesAt k) [] → h (LaneRec.tab (proj₂ t)) ≡ does (proj₁ t ≟ᵖ q)
    held-by-c h {q} {a} {y} {e} hI hE xo (i , s′ , sb , _) x lt {q′ , R′} m = go (rec-sub m) (q′ ≟ᵖ q)
      where
        rc = cc-rc-sub xo sb
        x′ : TR (Tab n (f a) ρ s′) y e
        x′ = subst₂ (λ w b → TR (Tab n (f b) ρ w) y e) (proj₁ rc) (proj₂ rc) x
        aft : After (CB.fD a) s′ y e
        aft = ent x′ , subst (_≺ y) (proj₁ rc) lt
        go : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q′ s₂ a₂ × LaneRec.st R′ ≡ s₂ × LaneRec.a R′ ≡ a₂)
           → (d : Dec (q′ ≡ q)) → h (LaneRec.tab R′) ≡ does d
        go (j , s₂ , a₂ , sb₂ , st≡ , a≡) (yes qq) =
          trans (cong₂ (λ b w → h (Tab n (f b) ρ w)) (trans a≡ (proj₂ sl)) (trans st≡ (proj₁ sl))) (hI x′)
          where
            sl = same-lane {i} {j} {q} {a} {a₂} {s′} {s₂} sb (subst (λ z → CB.BN.Sub j z s₂ a₂) qq sb₂)
        go (j , s₂ , a₂ , sb₂ , st≡ , a≡) (no ne) =
          false-if λ h′ → apart-c (<-cmp j i) (proj₂ (hE (trans (sym (cong₂ (λ b w → h (Tab n (f b) ρ w)) a≡ st≡)) h′)))
          where
            apart-c : Tri (j < i) (j ≡ i) (i < j) → ∀ {e₂} → TR (Tab n (f a₂) ρ s₂) y e₂ → ⊥
            apart-c (tri< j<i _ _) x₂ = Lanes.late j<i sb₂ sb x₂ (Lanes.row-w sb aft)
            apart-c (tri≈ _ ji _)  x₂ = ne (proj₁ (sub-fun-at ji sb₂ sb))
            apart-c (tri> _ _ i<j) x₂ = Lanes.early i<j sb sb₂ aft x₂

    -- The last record listing such a row is the lane's.
    holds-c : ∀ (h : Table B → Bool) {q a y e} → (∀ {m} → TR m y e → h m ≡ true) → (∀ {m} → h m ≡ true → Σ (Ev B) (TR m y))
            → (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) y e → LaneRec.st (RCc xo) ≺ y
            → lastWith (λ R → h (LaneRec.tab R)) Seats ≡ just (RCc xo)
    holds-c h {q} hI hE xo st@(i , s′ , sb , _) x lt =
      trans (cong (lastWith (λ R → h (LaneRec.tab R))) (SR.recs-T (entriesAt k) []))
        (trans (lastWith-map (λ R → h (LaneRec.tab R)) proj₂ T)
          (trans (cong (M.map proj₂) (lastWith-cong _ hq T (held-by-c h hI hE xo st x lt)))
            (pk (lastWith hq T) refl)))
      where
        T = SR.recsT (entriesAt k) []
        hq : Pos × LaneRec → Bool
        hq t = does (proj₁ t ≟ᵖ q)
        pk : ∀ m → lastWith hq T ≡ m → M.map proj₂ m ≡ just (RCc xo)
        pk nothing e = ⊥-elim (no-just (trans (sym e) (proj₂ (lastWith-some hq T (proj₂ (rec-of sb)) (≟-refl q)))))
        pk (just t) e = cong just (sym (rc-is xo e))

    -- A lane's row lies past its subscription.
    rc-after : ∀ {q a y e} (xo : oM q (out a)) → TR (LaneRec.tab (RCc xo)) y e → LaneRec.st (RCc xo) ≺ y
    rc-after xo x = world-after (IR.world (RCc xo) x) (IR.real (RCc xo) x)

    opaque
      -- The seats' holding, as the merge's.
      cc-holder : ∀ {q a y e} (xo : TR S q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) y e → LaneRec.st (RCc xo) ≺ y
                → holder Seats y ≡ just (RCc xo)
      cc-holder {y = y} = holds-c (λ m → rowAt m y) (λ {m} → rowAt-I m) (λ {m} → rowAt-E m)

      -- A queued end's lane is the last ending just above its first child.
      cc-hand-above : ∀ {q a c} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) c end → CB.BN.Queued c
                    → lastWith (λ R → endAt (LaneRec.tab R) (up (c ⊕ [ ix 0 ]))) Seats ≡ just (RCc xo)
      cc-hand-above {c = c} xo st cx _ =
        subst (λ z → lastWith (λ R → endAt (LaneRec.tab R) z) Seats ≡ just (RCc xo)) (sym (up-⊕ c (ix 0)))
          (holds-c (λ m → endAt m c) (λ {m} → endAt-I m) (λ {m} h → end , endAt-E m h) xo st cx (rc-after xo cx))

      -- No record lists a queued end's first child: its own lane is flat
      -- there, and the others keep clear of the hand-off.
      cc-hand-unheld : ∀ {q a c} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) c end → CB.BN.Queued c
                     → holder Seats (c ⊕ [ ix 0 ]) ≡ nothing
      cc-hand-unheld {q} {a} {c} xo (i , s′ , sb , _) cx Q =
        trans (cong (λ Rs → holder Rs (c ⊕ [ ix 0 ])) (SR.recs-T (entriesAt k) []))
          (trans (lastWith-map (λ R → rowAt (LaneRec.tab R) (c ⊕ [ ix 0 ])) proj₂ T)
            (cong (M.map proj₂) (lastWith-none _ T λ {t} m → false-if λ h → no-row m (proj₂ (rowAt-E (LaneRec.tab (proj₂ t)) h)))))
        where
          T : List (Pos × LaneRec)
          T = SR.recsT (entriesAt k) []
          rc : LaneRec.st (RCc xo) ≡ s′ × LaneRec.a (RCc xo) ≡ a
          rc = cc-rc-sub xo sb
          cx′ : TR (Tab n (f a) ρ s′) c end
          cx′ = subst₂ (λ w b → TR (Tab n (f b) ρ w) c end) (proj₁ rc) (proj₂ rc) cx
          ac : After (CB.fD a) s′ c end
          ac = ent cx′ , subst (_≺ c) (proj₁ rc) (rc-after xo cx)
          l : Lanes.Lr a s′ (c ⊕ [ ix 0 ])
          l = BoundedI.lr-hand ac Q refl
          apart-c : ∀ {j q₂ s₂ a₂ e₂} → CB.BN.Sub j q₂ s₂ a₂ → TR (Tab n (f a₂) ρ s₂) (c ⊕ [ ix 0 ]) e₂ → ⊥
          apart-c {j} sb₂ x₂ = by (<-cmp j i) sb₂ x₂
            where
              by : ∀ {q₂ s₂ a₂ e₂} → Tri (j < i) (j ≡ i) (i < j) → CB.BN.Sub j q₂ s₂ a₂ → TR (Tab n (f a₂) ρ s₂) (c ⊕ [ ix 0 ]) e₂ → ⊥
              by (tri< j<i _ _) sb₂′ x₂′ = Lanes.late j<i sb₂′ sb x₂′ (Lanes.lr-w sb l)
              by (tri> _ _ i<j) sb₂′ x₂′ = Lanes.early-lr i<j sb sb₂′ l x₂′
              by {q₂} {s₂} {a₂} {e₂} (tri≈ _ ji _) sb₂′ x₂′ =
                InvAt.flat (Lanes.LI sb) (proj₁ ac)
                  (ent (subst₂ (λ w b → TR (Tab n (f b) ρ w) (c ⊕ [ ix 0 ]) e₂) (proj₂ (proj₂ sf)) (proj₁ (proj₂ sf)) x₂′))
                where
                  sf : q₂ ≡ q × a₂ ≡ a × s₂ ≡ s′
                  sf = sub-fun-at ji sb₂′ sb
          no-row : ∀ {t e₂} → t ∈ T → TR (LaneRec.tab (proj₂ t)) (c ⊕ [ ix 0 ]) e₂ → ⊥
          no-row {q₂ , R₂} {e₂} m x = fin (rec-sub m)
            where
              fin : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub j q₂ s₂ a₂ × LaneRec.st R₂ ≡ s₂ × LaneRec.a R₂ ≡ a₂) → ⊥
              fin (j , s₂ , a₂ , sb₂ , st≡ , a≡) = apart-c sb₂ (subst₂ (λ w b → TR (Tab n (f b) ρ w) (c ⊕ [ ix 0 ]) e₂) st≡ a≡ x)

    -- A hand-off is at no outer row: its lane's end is in a value's
    -- world.
    cc-hand-not-src : ∀ {q a c e} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) c end → ¬ TR S (c ⊕ [ ix 0 ]) e
    cc-hand-not-src {c = c} xo st cx x = src-out x (proj₁ (proj₂ (proj₂ W₀))) (inW (step (proj₂ (proj₂ (proj₂ W₀))) plain-ix)) (⊑-refl (c ⊕ [ ix 0 ]))
      where
        W₀ = seat-world (lastWith-∈ (λ R → rowAt (LaneRec.tab R) c) Seats (cc-holder xo st cx (rc-after xo cx))) cx

    -- A value's lane is seated at its row, or queued at the end of a
    -- started lane.
    cc-seat-of : ∀ {q a} (xo : oM q (out a))
      → LaneRec.seat (RCc xo) ≡ q
      ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM q′ (out a′)) λ xo′ → (Started xo′ × TR (LaneRec.tab (RCc xo′)) (LaneRec.seat (RCc xo)) end)
        × CB.BN.Queued (LaneRec.seat (RCc xo))
    cc-seat-of {q} xo = view (rc-seat xo)
      where
        Goal = LaneRec.seat (RCc xo) ≡ q
          ⊎ Σ Pos λ q′ → Σ A λ a′ → Σ (oM q′ (out a′)) λ xo′ → (Started xo′ × TR (LaneRec.tab (RCc xo′)) (LaneRec.seat (RCc xo)) end)
            × CB.BN.Queued (LaneRec.seat (RCc xo))
        view : SeatView xo → Goal
        view (inj₁ e) = inj₁ e
        view (inj₂ (j , a₂ , nth₂ , c , sts₂ , es , k₀)) = from (waited k₀)
          where
            from : Waited j c → Goal
            from (_ , _ , q′ , a′ , nth′ , (stt , tc) , _) =
              inj₂ (q′ , a′ , NT.nth-val nth′ , (stt , subst (λ z → TR (LaneRec.tab (RCc (NT.nth-val nth′))) z end) (sym es) tc)
                   , subst CB.BN.Queued (sym es) (j , q , a₂ , nth₂ , sts₂))

    -- A started lane's rows, as its record lists them.
    RTc : ∀ {q a} → oM q (out a) → EmissionSet B
    RTc xo y e = Started xo × TR (LaneRec.tab (RCc xo)) y e

    RTc* : ∀ {q a} → oM q (out a) → EmissionSet (IE B)
    RTc* xo l e′ = Started xo × TR (ETab (RCc xo)) l e′

    -- A lane's row is its record's, subscribed at its start.
    lane→c : ∀ {q a y e} (xo : oM q (out a)) → LaneC q a y e → RTc xo y e × LaneRec.st (RCc xo) ≺ y
    lane→c {q} {a} {y} {e} xo (i , s′ , sb , ly , lt) =
      ((i , s′ , sb , sym (proj₁ rs)) , subst₂ (λ w b → TR (Tab n (f b) ρ w) y e) (sym (proj₁ rs)) (sym (proj₂ rs)) ly)
      , subst (_≺ y) (sym (proj₁ rs)) lt
      where rs = cc-rc-sub xo sb

    →lane-c : ∀ {q a y e} (xo : oM q (out a)) → RTc xo y e → LaneRec.st (RCc xo) ≺ y → LaneC q a y e
    →lane-c {q} {a} {y} {e} xo ((i , s′ , sb , eq) , ty) lt =
      i , s′ , sb , subst₂ (λ w b → TR (Tab n (f b) ρ w) y e) (proj₁ rs) (proj₂ rs) ty , subst (_≺ y) (proj₁ rs) lt
      where rs = cc-rc-sub xo sb

    -- Which proof places a value is no matter: its lane is the one its
    -- start subscribes.
    rt-irr-c : ∀ {q a y e} (xo xo′ : oM q (out a)) → RTc xo y e → RTc xo′ y e
    rt-irr-c {q} {a} {y} {e} xo xo′ ((i , s′ , sb , _) , ty) =
      (i , s′ , sb , sym (proj₁ r′))
      , subst₂ (λ w b → TR (Tab n (f b) ρ w) y e) (trans (proj₁ r) (sym (proj₁ r′))) (trans (proj₂ r) (sym (proj₂ r′))) ty
      where
        r = cc-rc-sub xo sb
        r′ = cc-rc-sub xo′ sb

    -- THE BOUNDED MERGE'S SEATING, its plain half.
    ccPlain : PlainSeating
    PlainSeating.Seats ccPlain = Seats
    PlainSeating.RC′ ccPlain = RCc
    PlainSeating.RT ccPlain = RTc
    PlainSeating.Lane ccPlain = LaneC
    PlainSeating.Hand ccPlain = CB.BN.Queued
    PlainSeating.rt-tab ccPlain = λ xo y → proj₂ y
    PlainSeating.rt-of ccPlain = λ xo y y₀ → proj₁ y , y₀
    PlainSeating.lns-unheld ccPlain = cc-unheld
    PlainSeating.lns-mark-unheld ccPlain = cc-mark-unheld
    PlainSeating.lns-end-above ccPlain = cc-end-above
    PlainSeating.lns-mark-above ccPlain = cc-mark-above
    PlainSeating.lns-holder ccPlain = λ xo y lt → cc-holder xo (proj₁ y) (proj₂ y) lt
    PlainSeating.lane→ ccPlain = lane→c
    PlainSeating.→lane ccPlain = →lane-c
    PlainSeating.rt-irr ccPlain = rt-irr-c
    PlainSeating.hand? ccPlain = cc-hand?
    PlainSeating.hand-not-src ccPlain = λ xo y _ → cc-hand-not-src xo (proj₁ y) (proj₂ y)
    PlainSeating.seat-of ccPlain = cc-seat-of
    PlainSeating.hand-unheld ccPlain = λ xo y h → cc-hand-unheld xo (proj₁ y) (proj₂ y) h
    PlainSeating.hand-above ccPlain = λ xo y h → cc-hand-above xo (proj₁ y) (proj₂ y) h
