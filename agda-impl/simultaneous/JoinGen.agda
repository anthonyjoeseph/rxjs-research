{-# OPTIONS --guardedness #-}

-- A SEATED JOINER'S PAIR (`GenBase.Pairs.PairBy.bcorr`), over any seating
-- whose lanes are ordered as its `SeatOrd` says.  What the seating owes
-- beyond its order is `GenBase.Hold`; what the joiner owes is `Pairs.Hangs`.
--
-- A lane's pair is its record's, read at the lane's subscription
-- (`Pairs.lane-bcorr`).  Another lane's rows cut it as they are fair to the
-- lane's subscription (`SeatOrd.lanes-hang`): every row but an end the
-- lane is seated under, whose hand-off is fair to the lane
-- (`Hold.hand-fair`); or, the other lane seated under this one's end, as
-- that lane's rows are cut by this one's pairs (`Pairs.queued-row`).  A
-- source row is fair to a lane unless the lane's subscription lies under
-- it, when it is a value cut as its guard (`Hold.mark-fair`).

module simultaneous.JoinGen where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)
open import Function using (Equivalence; _⇔_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-≺-≺; ≺→≼; ≺-absurd)
open import simultaneous.Horizon using (Tag; held; module Cuts; past-child)
open import simultaneous.HorizonTree using (Cut; bd; bdP)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonJoinPair using (module JoinPair)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; retarget)
open import simultaneous.TreeBounded using (tree-bounded)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev; off*-mark)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; module SubX)
open import simultaneous.TableEnv using (LinkedOn; Ren; Aligned; EnvR; maps; lw; lw*; Admits; dbd; SameBd; Out; wk; _⊕ˡ_; RestAt; Order;
  twin-sym; ord-ext; ⊑-⊕ˡ; EnvCut; BdFair; Fair; LaneFree; shownᵇ; Twin; fair-ord)
open import simultaneous.MergeCorr using (dec; skip-out)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.JoinHang using (past-ext; ext⇔; kid; chain; ord-off)
open JoinBd using (outerB; laneB; laneH)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)

-- A pair under two guards' twin cuts their parents alike: each parent
-- lies just before its guard, which the pair lies over on neither side.
guard-ord : ∀ {r r* z z*} → Twin (r ⊕ [ ix 0 ]) (r* ⊕ [ ix 0 ]) z z* → (r ≺ z → r* ≺ z*) × (r* ≺ z* → r ≺ z)
guard-ord {r} {r*} {z} {z*} tw =
    (λ h → ≺-trans {r*} {r* ⊕ [ ix 0 ]} {z*} (≺-ext r* []) (Equivalence.to (proj₁ tw) (kid r h (proj₁ (proj₂ (proj₂ (proj₂ tw)))))))
  , (λ h → ≺-trans {r} {r ⊕ [ ix 0 ]} {z} (≺-ext r []) (Equivalence.from (proj₁ tw) (kid r* h (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ tw))))))))

-- A twin, read as an order both ways.
twin⇔ : ∀ {u u* z z*} → Twin u u* z z* → (u ≺ z → u* ≺ z*) × (u* ≺ z* → u ≺ z)
twin⇔ tw = Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

module JoinGen {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open ShareBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (share-bd→; share-bd←)

  ----------------------------------------------------------------------
  -- A SEATED JOINER'S PARTS' PAIRS.
  module GenBase {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok) renaming (mg-val← to mc-val←)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (lput-xr; lput-x; SFair; LParts; lZs; lφ-ˡ; twin-lane; lp-lrow; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; hand-put)
    module SO = MergeParts.SeatOrdOf.SeatOrd SO

    BdoM BdoM* : ℕ → Pos → Tag → Set
    BdoM  N = bdP n s ρ uρ (dbd (lw env)) p N
    BdoM* N = bd n eachS ρ*c uρ*c (dbd Dc) c₁ N

    -- The source's elaborated boundaries, at the share's subscription.
    BdS* : ℕ → Pos → Tag → Set
    BdS* N = bd n (elab (wk ρι) s) ρ*s uρ*s (dbd Ds) sp* N

    -- THE OUTER'S MAP: a value at its elaborated value, any other row
    -- where the join puts it.
    φo : ℕ → Pos → Pos
    φo N k = if isVal N k then val* N k else φ′ N k

    -- `each` hangs as its shared hot does.
    opaque
      unfolding shD
      g-each-bd→ : ∀ N {b g} → BdoM* N b g → BdS* N b g
      g-each-bd→ N (outerB x)      = share-bd→ N x
      g-each-bd→ N (laneB _ _ () _)
      g-each-bd→ N (laneH _ _ () _)

      g-each-bd← : ∀ N {b g} → BdS* N b g → BdoM* N b g
      g-each-bd← N y = outerB (share-bd← N y)

    -- A lane's own rows, cut alike by a pair.
    OwnBtw : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
    OwnBtw N xo z z* = ∀ {k e} → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)

    -- A LANE SUBSCRIBED UNDER A PAIR (a connect's burst holding over the
    -- row its value came on): its rows' images and its placements lie
    -- past the elaborated pair, its shown rows' subscriptions fair to it
    -- where the pair lies over no such row.
    LUnder : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
    LUnder N xo z z* = (∀ {k e} → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → z* ≺ φ′ N k)
                     × (∀ {k e l} → RT N xo k e → RS N xo ≺ k → Put′ N k l → z* ≼ l)
                     × (∀ {y e l ls l* ls*} → RT N xo y e → RS N xo ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                        → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*)

    -- A source's pair, as its record hands it over: at its marks, cutting
    -- its rows alike, the environment's, fair under its shown rows.
    OPair : ℕ → Pos → Pos → Set₁
    OPair N z z* = Mark (RO.Bd N) z × Mark (RO.Bd* N) z*
                 × Inter.Between (Own (oM N) (RO.Late N)) (RO.φ N) (OwnPut (oM N) (RO.Put N)) (RO.Bd N) (RO.Bd* N) z z*
                 × EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z*

    -- A lane's pair, as its record hands it over.
    LPair : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
    LPair N xo z z* = Mark (Rel.Bd* Rₗ N) z*
                    × Inter.Between (Own (TR Tₗ) (Rel.Late Rₗ N)) (Rel.φ Rₗ N) (OwnPut (TR Tₗ) (Rel.Put Rₗ N)) (Rel.Bd Rₗ N) (Rel.Bd* Rₗ N) z z*
                    × EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) (TR Tₗ) (Rel.φ Rₗ N) (Rel.Late Rₗ N) z z*
      where Rₗ = Out.rel (LaneRec.lane (RC N xo))
            Tₗ = LaneRec.tab (RC N xo)

    -- A lane's pair, ordered against every pair fair to the lane, its
    -- elaborated mark under no image of the lane's own rows.
    LOrd : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
    LOrd N xo z z* = (∀ {b u u*} → SFair N xo b u u* → Order b u u* z z*)
                   × (∀ {k e} → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → ¬ φ′ N k ⊑ z*)

    -- WHAT THE SEATING OWES ITS PAIRS: its lanes' boundaries their
    -- records', apart from the join's rows; an outer pair fair to every
    -- lane; a value a lane's subscription lies under, and an end it is
    -- seated under, fair to the lane through their guards.
    record Hold : Set₁ where
      field
        BdL BdL* : ℕ → Pos → A → Pos → Tag → Set
        -- a lane hangs, on either side, only once its record is subscribed
        Subd : ∀ N {q a} → oM N q (out a) → Set
        subd-of : ∀ N {q a b g} (xo : oM N q (out a)) → BdL N q a b g → Subd N xo
        subd-of* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → BdL* N (val* N q) a b g → Subd N xo
        bdl→ : ∀ N {q a b g} (xo : oM N q (out a)) → BdL N q a b g → Rel.Bd (Out.rel (LaneRec.lane (RC N xo))) N b g
        bdl← : ∀ N {q a b g} (xo : oM N q (out a)) → Subd N xo → Rel.Bd (Out.rel (LaneRec.lane (RC N xo))) N b g → BdL N q a b g
        bdl*→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → BdL* N (val* N q) a b g → Rel.Bd* (Out.rel (LaneRec.lane (RC N xo))) N b g
        bdl*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → Subd N xo → Rel.Bd* (Out.rel (LaneRec.lane (RC N xo))) N b g → BdL* N (val* N q) a b g
        gap-l  : ∀ N {q a b g y e} → oM N q (out a) → BdL N q a b g → MJ.Jc N y e → ¬ y ⊑ b
        gap-l* : ∀ N {q a b g y e} → oM* N q (out a) → BdL* N q a b g → MJ*.Jc N y e → ¬ y ⊑ b
        held-l  : ∀ N {q a b r y e} → oM N q (out a) → BdL N q a b (held r) → MJ.Jc N y e → ¬ y ⊑ r
        held-l* : ∀ N {q a b r y e} → oM* N q (out a) → BdL* N q a b (held r) → MJ*.Jc N y e → ¬ y ⊑ r
        held-in-l  : ∀ N {q a b r} → oM N q (out a) → BdL N q a b (held r) → r ≺ b
        held-in-l* : ∀ N {q a b r} → oM* N q (out a) → BdL* N q a b (held r) → r ≺ b
        o-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → OPair N z z* → ∀ {q a} (xo : oM N q (out a)) → ¬ z ⊑ RS N xo → SFair N xo true z z*
        o-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → OPair N z z* → ∀ {q a} (xo : oM N q (out a)) → z ⊑ RS N xo → LUnder N xo z z*
        l-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                → LPair N xo z z* → z ⊑ RS N xo′ → LUnder N xo′ z z*
        l-free : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
               → LPair N xo z z* → ¬ z ⊑ RS N xo′ → LaneFree ρ N (RS N xo′) z
        mark-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo
                  → SFair N xo true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])
        hand-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RT N xo′ c end → Hand N c → c ⊑ RS N xo
                  → SFair N xo true (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))

    -- A lane's row, read at another proof of its value.
    lane-move : ∀ N {q a a′ k e} (xo′ : oM N q (out a′)) → a ≡ a′ → Lane N q a k e → RT N xo′ k e × RS N xo′ ≺ k
    lane-move N xo′ refl yl = lane→ N xo′ yl

    module Pairs (Hd : Hold) where
      open Hold Hd

      module JP (N : ℕ) = JoinPair (Lane N) (oM N) (Ended (oM N)) (Runs N) (Off N)
        (Lane* N) (oM* N) (Ended (oM* N)) (Runs* N) (Off* N) (Hand N) (Hand* N)
        (BdoM N) (BdL N) (BdoM* N) (BdL* N) (λ _ → ⊥) (λ _ _ → ⊥)
        (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put′ N) (Put′ N) (λ _ _ → Put′ N)

      -- What more each part's pairs carry: an outer pair the source's,
      -- fair to every lane; a lane's its record's, its own rows cut alike,
      -- its shown rows read as the join's.
      OFair : ℕ → Pos → Pos → Set₁
      OFair N z z* = ∀ {q a} (xo : oM N q (out a)) → (¬ z ⊑ RS N xo → SFair N xo true z z*) × (z ⊑ RS N xo → LUnder N xo z z*)

      record OX (N : ℕ) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkOX
        field
          o-fairs : OFair N z z*
          o-cut   : EnvCut (maps env) ρ N z z*
          o-bd    : BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z*

      -- A pair fair to whatever lies under a lane's rows.
      RowFair : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
      RowFair N xo z z* = ∀ {y e l ls l* ls*} → TR (LaneRec.tab (RC N xo)) y e → T (shownᵇ e) → ¬ Rel.Late (Out.rel (LaneRec.lane (RC N xo))) N y → ¬ z ⊑ y
                        → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
                        → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N y ⊕ˡ (l* ∷ ls*)) true z z*

      -- A lane queued under the lane's end, under the pair, past it.
      QUnder : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
      QUnder N xo z z* = ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                       → (z ⊑ RS N xo′ → LUnder N xo′ z z*) × (¬ z ⊑ RS N xo′ → LaneFree ρ N (RS N xo′) z)

      record LX (N : ℕ) {q : Pos} {a : A} (xo : oM N q (out a)) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkLX
        field
          l-ord   : LOrd N xo z z*
          l-own   : OwnBtw N xo z z*
          l-cut   : EnvCut (maps env) ρ N z z*
          l-rows  : RowFair N xo z z*
          l-lanes : ∀ {w w*} → SFair N xo true w w* → LaneFree ρ N w z → Fair (maps env) ρ N w w* true z z*
          l-under : QUnder N xo z z*

      -- A LANE QUEUED UNDER ANOTHER'S END subscribes under the end on both
      -- sides, so a pair fair to what lies under the other's rows is fair
      -- to it, and its rows to the pair; one subscribed under the pair lies
      -- past it.
      queued-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                  → RowFair N xo z z* → ¬ z ⊑ RS N xo′ → LaneFree ρ N (RS N xo′) z → LParts N xo′ z z* (λ _ → ⊤)
      queued-fair N {z = z} {z*} xo xo′ (c , tc , _ , (ls , e) , (l* , ls* , e*)) rf nz lf =
        RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄
          (subst₂ (λ w w* → Fair (maps env) ρ N w w* true z z*) (sym e) (sym e*)
            (rf {l = ix 1} {ls = ls} {l* = l*} {ls* = ls*} tc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄) tc (λ ()))
              (λ zc → nz (subst (z ⊑_) (sym e) (⊑-trans zc (⊑-⊕ˡ c (ix 1 ∷ ls)))))
              (subst (λ w → LaneFree ρ N w z) e lf)))

      queued-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                 → RowFair N xo z z* → QUnder N xo z z* → OwnBtw N xo′ z z*
      queued-row N {z = z} {z*} xo xo′ U rf qu {k} y ly un nl = dec (⊑? z (RS N xo′))
        (λ u → (λ lt → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {RS N xo′} {k} (⊑-≼ u) ly)))
             , (λ lt* → ⊥-elim (≺-absurd {φ′ N k} {z*} lt* (proj₁ (proj₁ (qu xo′ U) u) y ly un nl))))
        (λ nu → twin⇔ (fair-ord (lp-lrow N xo′ (queued-fair N xo xo′ U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) nu (proj₂ (qu xo′ U) nu)) y ly un (lane-nl xo′ y ly nl) tt)))

      queued-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                 → RowFair N xo z z* → QUnder N xo z z* → ∀ {k e l} → RT N xo′ k e → RS N xo′ ≺ k → Put′ N k l → (k ≺ z → l ≺ z*) × (l ≺ z* → k ≺ z)
      queued-put N {z = z} {z*} xo xo′ U rf qu {k} {l = l} y ly pl = dec (⊑? z (RS N xo′))
        (λ u → (λ lt → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {RS N xo′} {k} (⊑-≼ u) ly)))
             , (λ lt* → ⊥-elim (proj₁ (proj₂ (proj₁ (qu xo′ U) u)) y ly pl lt*)))
        (λ nu → let O = proj₁ (fair-ord (lp-put N xo′ (queued-fair N xo xo′ U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) nu (proj₂ (qu xo′ U) nu)) y ly pl tt))
                in Equivalence.to O , Equivalence.from O)

      queued-off : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z* k e} (xo′ : oM N q′ (out a′)) (xo : oM N q (out a)) → Under N xo xo′
                 → RowFair N xo′ z z* → QUnder N xo′ z z* → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → ¬ φ′ N k ⊑ z*
      queued-off N {z = z} {z*} {k} xo′ xo U rf qu y ly un nl = dec (⊑? z (RS N xo))
        (λ u h → ⊑-≼ h (proj₁ (proj₁ (qu xo U) u) y ly un nl))
        (λ nu → ord-off {true} (fair-ord (lp-lrow N xo (queued-fair N xo′ xo U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) nu (proj₂ (qu xo U) nu)) y ly un (lane-nl xo y ly nl) tt)))

      ----------------------------------------------------------------------
      -- THE OUTER: the source's pairs, at the tree's boundaries on both
      -- sides, the elaborated one's through `each`.
      φo-val : ∀ N {q a} → oM N q (out a) → φo N q ≡ val* N q
      φo-val N {q} x = cong (λ c → if c then val* N q else φ′ N q) (MergeHeld.mg-is-val n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N x)

      g-val← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a*} → oM* N q* (out a*) → Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q
      g-val← N y = let (q , a , x , eq) = mc-val← N y in q , a , x , trans eq (sym (φo-val N x))

      g-φ-val : ∀ N {q a} → oM N q (out a) → φ′ N (q ⊕ [ ix 0 ]) ≡ φo N q ⊕ [ ix 0 ]
      g-φ-val N x = trans (mg-φ-mark N x) (cong (_⊕ [ ix 0 ]) (sym (φo-val N x)))

      g-nl-out : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ Late′ N q
      g-nl-out N x l = nl-ev (RO.corr N) x (λ ()) (src-late→ x l)

      g-val→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ A λ a* → oM* N (φo N q) (out a*)
      g-val→ N {a = a} x = a , subst (λ z → oM* N z (out a)) (sym (φo-val N x)) (each-row x)

      g-φ-outer : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → φ′ N k ≡ φo N k
      g-φ-outer N {k} x nv = cong (λ c → if c then val* N k else φ′ N k) (sym (MergeHeld.mg-not-val n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N x nv))

      module TBs = Cuts.Bounded (tree-bounded false n s* ρ*s uρ*s Ds sp* adS)

      g-src-off* : ∀ N {z* y e} → Mark (BdS* N) z* → Cut n s* ρ*s sp* N y e → ¬ y ⊑ z*
      g-src-off* N (_ , _ , b , inj₁ refl) y = TBs.gap b y
      g-src-off* N (_ , _ , b , inj₂ refl) y yr = TBs.gap b y (⊑-trans yr (TBs.held-under b))

      g-skip-off* : ∀ N ⦃ _ : OkAt Sp N ⦄ {z* k} → Mark (BdS* N) z* → oM N k skip → ¬ RO.Late N k → ¬ RO.φ N k ⊑ z*
      g-skip-off* N (b , g , y , eq) x nlo = off*-mark (Out.rel Os) (skip , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) y , eq)

      g-val-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k a} → oM N k (out a) → Σ (Ev (IE A)) (Cut n s* ρ*s sp* N (RO.φ N k))
      g-val-img N {k} x = pick (Corr.row→ (RO.corr N) x tt)
        where
          pick : _ → Σ (Ev (IE A)) (Cut n s* ρ*s sp* N (RO.φ N k))
          pick (inj₁ ((e′ , y , _) , _)) = e′ , y
          pick (inj₂ (() , _))

      g-src-ext : ∀ N {o b} → ¬ o ⊑ b → (o ≺ b → srcAt N o ≺ b) × (srcAt N o ≺ b → o ≺ b)
      g-src-ext N {o} {b} no = subst (λ w → (o ≺ b → w ≺ b) × (w ≺ b → o ≺ b)) (sym (srcAt-ˡ N o)) (ext⇔ (srcZs N o) no)

      g-o-pa : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
             → Btw (Own (oM N) (RO.Late N)) (RO.φ N) z z* → PA (OwnPut (oM N) (RO.Put N)) z z* → JP.IO.PutAfter N z z*
      g-o-pa N _ _ _ _ (inj₂ ())
      g-o-pa N {z} {z*} _ _ _ pa {k} {l} (inj₁ ((_ , x) , pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq , _) =
            pa ((skip , x₀) , pu) (≼-≺-≺ {l′} {l} {z*} (subst (l′ ≼_) (sym (trans eq (srcAt-ˡ N l′))) (⊑-≼ (⊑-⊕ˡ l′ (srcZs N l′)))) lt)

      g-o-pb : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
             → Btw (Own (oM N) (RO.Late N)) (RO.φ N) z z* → PB (OwnPut (oM N) (RO.Put N)) z z* → JP.IO.PutBefore N z z*
      g-o-pb N _ _ _ _ (inj₂ ())
      g-o-pb N {z} {z*} _ mz* _ pb {k} {l} (inj₁ ((_ , x) , pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq , (_ , r)) =
            subst (_≺ z*) (sym eq) (proj₁ (g-src-ext N {l′} {z*} (g-src-off* N mz* r)) (pb ((skip , x₀) , pu) lt))

      g-o-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* k} → Mark (BdoM N) z → Mark (BdS* N) z*
              → Btw (Own (oM N) (RO.Late N)) (RO.φ N) z z*
              → oM N k end → ¬ Late′ N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      g-o-end N {z} {z*} {k} mz (b , g , y , eq) btw x nl =
        retarget {k} {z} {z*} {srcφ N k} {φ′ N k} (mg-φ-src N x (λ ()) tt)
          (chain {k} {z} {RO.φ N k} {srcφ N k} {z*} (btw (end , x , tt , nlo))
            (g-src-ext N {RO.φ N k} {z*} (off*-mark (Out.rel Os) (end , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) y , eq))))
        where nlo = λ l → nl (src-late← x l)

      g-o-btw : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
              → Btw (Own (oM N) (RO.Late N)) (RO.φ N) z z* → JP.IO.Between N z z*
      g-o-btw N mz mz* btw (inj₂ ())
      g-o-btw N mz mz* btw (inj₁ (pin _ , _ , () , _))
      g-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (out a , x , _ , nl)) =
        retarget {k} {z} {z*} {val* N k} {φo N k} (φo-val N x)
          (chain {k} {z} {RO.φ N k} {val* N k} {z*} (btw (out a , x , tt , λ l → nl (src-late← x l)))
            (past-ext {RO.φ N k} {z*} (sub c₁) (ix 1 ∷ ix 0 ∷ []) (g-src-off* N mz* (proj₂ (g-val-img N x)))))
      g-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (skip , x , _ , nl)) =
        retarget {k} {z} {z*} {srcφ N k} {φo N k} (trans (sym (g-φ-outer N x (λ ()))) (mg-φ-src N x (λ ()) tt))
          (chain {k} {z} {RO.φ N k} {srcφ N k} {z*} (btw (skip , x , tt , nlo))
            (g-src-ext N {RO.φ N k} {z*} (g-skip-off* N mz* x nlo)))
        where nlo = λ l → nl (src-late← x l)
      g-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (end , x , _ , nl)) =
        retarget {k} {z} {z*} {φ′ N k} {φo N k} (sym (g-φ-outer N x (λ ()))) (g-o-end N mz mz* btw x nl)

      outer-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → JP.IO.BCorrX N (OX N)
      outer-bcorr N = record { to = to′ ; from = from′ }
        where
          R₀ = Out.rel Os
          module IB = Inter (Own (oM N) (Rel.Late R₀ N)) (Rel.φ R₀ N) (OwnPut (oM N) (Rel.Put R₀ N)) (Rel.Bd R₀ N) (Rel.Bd* R₀ N)
          X₀ : Pos → Pos → Set₁
          X₀ z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z*
          C : IB.BCorrX X₀
          C = RestAt.bcorr-env (Out.rest Os) N
          module C = Inter.BCorrX C

          -- the source's pair, fair to a lane over it, past one under it
          ox : ∀ {z z*} → Mark (Rel.Bd R₀ N) z → Mark (Rel.Bd* R₀ N) z* → IB.Between z z* → X₀ z z* → OX N z z*
          ox mz mz* btw x = mkOX (λ {q} {a} xo → o-fair N (mz , mz* , btw , x) xo , o-under N (mz , mz* , btw , x) xo) (proj₁ x) (proj₂ x)

          tagTo : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd R₀ N b g → Rel.Bd* R₀ N b* g* → IB.TagToX X₀ g g* → JP.IO.TagToX N (OX N) g g*
          tagTo _ _ _ _ IB.plain-free             = Inter.plain-free
          tagTo x y x₀ y₀ (IB.both-held btw x′)   = Inter.both-held (g-o-btw N (mark-q x) (mark-q y) btw) (ox (mark-q x₀) (mark-q y₀) btw x′)

          tagFrom : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd R₀ N b g → Rel.Bd* R₀ N b* g* → IB.TagFromX X₀ g g* → JP.IO.TagFromX N (OX N) g g*
          tagFrom _ _ _ _ IB.elab-free            = Inter.elab-free
          tagFrom x y x₀ y₀ (IB.both-held btw x′) = Inter.both-held (g-o-btw N (mark-q x) (mark-q y) btw) (ox (mark-q x₀) (mark-q y₀) btw x′)

          to′ : ∀ {b g} → BdoM N b g → Σ Pos λ b* → Σ Tag λ g* → BdoM* N b* g* × JP.IO.Between N b b* × JP.IO.PutAfter N b b* × OX N b b* × JP.IO.TagToX N (OX N) g g*
          to′ x =
            let x₀ = SameBd.from (Out.bd-pin Os) x
                (b* , g* , y , btw , pa , xr , tg) = C.to x₀
                y′ = SameBd.to (Out.bd-pin* Os) y
            in b* , g* , g-each-bd← N y′ , g-o-btw N (mark x) (mark y′) btw , g-o-pa N (mark x) (mark y′) btw pa , ox (mark x₀) (mark y) btw xr , tagTo x y′ x₀ y tg

          from′ : ∀ {b* g*} → BdoM* N b* g* → Σ Pos λ b → Σ Tag λ g → BdoM N b g × JP.IO.Between N b b* × JP.IO.PutBefore N b b* × OX N b b* × JP.IO.TagFromX N (OX N) g g*
          from′ y =
            let y′ = g-each-bd→ N y
                y₀ = SameBd.from (Out.bd-pin* Os) y′
                (b , g , x , btw , pb , xr , tg) = C.from y₀
                x′ = SameBd.to (Out.bd-pin Os) x
            in b , g , x′ , g-o-btw N (mark x′) (mark y′) btw , g-o-pb N (mark x′) (mark y′) btw pb , ox (mark x) (mark y₀) btw xr , tagFrom x′ y′ x y₀ tg

      ----------------------------------------------------------------------
      -- A LANE'S PAIR: its record's; a lane row's image the record's
      -- under a reader label, off the record's marks; a placement one
      -- label under the record's, which lands on an elaborated row.

      -- A lane's own rows, cut as a pair cuts the lane's.
      own-btw : ∀ N {q a q* a* z z*} (xo : oM N q (out a)) → JP.IL.Between N q a q* a* z z* → OwnBtw N xo z z*
      own-btw N xo btw y ly un nl = btw (inj₁ (_ , →lane N xo y ly , un , nl))

      lane-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → JP.IL.BCorrX N q a (φo N q) a* (LX N xo)
      lane-bcorr N {q} {a} {a*} xo x* =
        subst₂ (λ q* a′ → JP.IL.BCorrX N q a q* a′ (LX N xo)) (sym (φo-val N xo)) (sym a≡) lcorr
        where
          a≡ : a* ≡ a
          a≡ = each-func (subst (λ w → oM* N w (out a*)) (φo-val N xo) x*) (each-row xo)
          R = RC N xo
          instance
            rcI : OkAt (LaneRec.Sl R) N
            rcI = rc-ok N xo
          RL′ = Out.rel (LaneRec.lane R)
          module IR = Inter (Own (TR (LaneRec.tab R)) (Rel.Late RL′ N)) (Rel.φ RL′ N) (OwnPut (TR (LaneRec.tab R)) (Rel.Put RL′ N)) (Rel.Bd RL′ N) (Rel.Bd* RL′ N)
          XR : Pos → Pos → Set₁
          XR z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) (TR (LaneRec.tab R)) (Rel.φ RL′ N) (Rel.Late RL′ N) z z*
          C : IR.BCorrX XR
          C = RestAt.bcorr-env (Out.rest (LaneRec.lane R)) N
          module C = Inter.BCorrX C

          btw : ∀ {z z*} → Mark (Rel.Bd* RL′ N) z* → IR.Between z z* → JP.IL.Between N q a (val* N q) a z z*
          btw {z} {z*} mz* b {k} (inj₁ (e , yl , un , nl)) =
            retarget {k} {z} {z*} {Rel.φ RL′ N k ⊕ˡ lZs R k} {φ′ N k} (trans (lane-φ xo y ly) (lφ-ˡ R k))
              (chain {k} {z} {Rel.φ RL′ N k} {Rel.φ RL′ N k ⊕ˡ lZs R k} {z*} (b o) (ext⇔ (lZs R k) (off*-mark RL′ o mz*)))
            where
              y = proj₁ (lane→ N xo yl)
              ly = proj₂ (lane→ N xo yl)
              o : Own (TR (LaneRec.tab R)) (Rel.Late RL′ N) k
              o = e , rt-tab N xo y , un , lane-nl xo y ly nl
          btw mz* b (inj₂ ())

          pa : ∀ {z z*} → IR.PutAfter z z* → JP.IL.PutAfter N q a (val* N q) a z z*
          pa {z} {z*} h {k} {l} (inj₁ ((e , yl) , pl)) lt =
            h ((e , rt-tab N xo y) , proj₁ (proj₂ w))
              (≺-trans {proj₁ w} {proj₁ w ⊕ [ proj₁ (proj₂ (proj₂ w)) ]} {z*} (≺-ext (proj₁ w) []) (subst (_≺ z*) (proj₂ (proj₂ (proj₂ w))) lt))
            where
              y = proj₁ (lane→ N xo yl)
              w = lput-x {N} {R} {k} {l} (lane-put→ xo y (proj₂ (lane→ N xo yl)) pl)
          pa h (inj₂ ()) lt

          pb : ∀ {z z* g*} → Rel.Bd* RL′ N z* g* → IR.PutBefore z z* → JP.IL.PutBefore N q a (val* N q) a z z*
          pb {z} {z*} b* h {k} {l} (inj₁ ((e , yl) , pl)) lt =
            subst (_≺ z*) (sym (proj₂ (proj₂ (proj₂ (proj₂ w)))))
              (past-child {proj₁ w} {z*} (proj₁ (proj₂ (proj₂ (proj₂ w)))) (h ((e , rt-tab N xo y) , proj₁ (proj₂ w)) lt)
                (Cuts.Bounded.gap (Rel.bounded* RL′) b* (proj₂ (proj₁ (proj₂ (proj₂ w))))))
            where
              y = proj₁ (lane→ N xo yl)
              w = lput-xr {N} {R} {k} {l} (lane-put→ xo y (proj₂ (lane→ N xo yl)) pl)
          pb b* h (inj₂ ()) lt

          lord : ∀ {z z*} → Mark (Rel.Bd* RL′ N) z* → IR.Between z z* → JP.IL.Between N q a (val* N q) a z z* → XR z z* → LX N xo z z*
          lord {z} {z*} mz* ib bt (ec , bf) = mkLX
              ( proj₁ (proj₂ bf)
              , λ {k} {e} y ly un nl h → off*-mark RL′ (e , rt-tab N xo y , un , lane-nl xo y ly nl) mz*
                  (⊑-trans (⊑-⊕ˡ (Rel.φ RL′ N k) (lZs R k)) (subst (_⊑ z*) (trans (lane-φ xo y ly) (lφ-ˡ R k)) h)))
              (own-btw N {q* = val* N q} {a* = a} xo bt) ec (λ {y} {e} {l} {ls} {l*} {ls*} → proj₁ bf {y} {e} {l} {ls} {l*} {ls*}) (proj₂ (proj₂ bf))
              (λ {q′} {a′} xo′ U → (λ u → l-under N xo xo′ U (mz* , ib , ec , bf) u) , (λ nu → l-free N xo xo′ U (mz* , ib , ec , bf) nu))

          tagTo : ∀ {b* g g*} → Rel.Bd* RL′ N b* g* → IR.TagToX XR g g* → JP.IL.TagToX N q a (val* N q) a (LX N xo) g g*
          tagTo _ IR.plain-free          = Inter.plain-free
          tagTo y (IR.both-held b xr)    = Inter.both-held (btw (mark-q y) b) (lord (mark-q y) b (btw (mark-q y) b) xr)

          tagFrom : ∀ {b* g g*} → Rel.Bd* RL′ N b* g* → IR.TagFromX XR g g* → JP.IL.TagFromX N q a (val* N q) a (LX N xo) g g*
          tagFrom _ IR.elab-free         = Inter.elab-free
          tagFrom y (IR.both-held b xr)  = Inter.both-held (btw (mark-q y) b) (lord (mark-q y) b (btw (mark-q y) b) xr)

          to′ : Subd N xo → ∀ {b g} → BdL N q a b g → Σ Pos λ b* → Σ Tag λ g* → BdL* N (val* N q) a b* g* × JP.IL.Between N q a (val* N q) a b b*
              × JP.IL.PutAfter N q a (val* N q) a b b* × LX N xo b b* × JP.IL.TagToX N q a (val* N q) a (LX N xo) g g*
          to′ lv x = let (b* , g* , y , b , pa′ , xr , tg) = C.to (bdl→ N xo x)
                     in b* , g* , bdl*← N xo lv y , btw (mark y) b , pa pa′ , lord (mark y) b (btw (mark y) b) xr , tagTo y tg

          from′ : Subd N xo → ∀ {b* g*} → BdL* N (val* N q) a b* g* → Σ Pos λ b → Σ Tag λ g → BdL N q a b g × JP.IL.Between N q a (val* N q) a b b*
                × JP.IL.PutBefore N q a (val* N q) a b b* × LX N xo b b* × JP.IL.TagFromX N q a (val* N q) a (LX N xo) g g*
          from′ lv y = let y′ = bdl*→ N xo y
                           (b , g , x , bt , pb′ , xr , tg) = C.from y′
                       in b , g , bdl← N xo lv x , btw (mark y′) bt , pb y′ pb′ , lord (mark y′) bt (btw (mark y′) bt) xr , tagFrom y′ tg

          lcorr : JP.IL.BCorrX N q a (val* N q) a (LX N xo)
          lcorr = record { to = λ x → to′ (subd-of N xo x) x ; from = λ y → from′ (subd-of* N xo y) y }

      ----------------------------------------------------------------------
      -- EACH PART'S ROWS CUT THE OTHER PARTS' MARKS ALIKE.  An outer pair
      -- is fair to every lane, so the lane's rows order against it.
      outer-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.Between N z z* → OX N z z* → JP.Lanes N z z*
      outer-lane N {z} {z*} _ _ _ (mkOX of _ _) xo {k} (e , yl , un , nl) =
        dec (⊑? z (RS N xo))
          (λ u → (λ lt → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {RS N xo} {k} (⊑-≼ u) ly)))
               , (λ lt* → ⊥-elim (≺-absurd {φ′ N k} {z*} lt* (proj₁ (proj₂ (of xo) u) y ly un nl))))
          (λ nu → twin⇔ (twin-sym (twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) (rt-tab N xo y) un (lane-nl xo y ly nl)))))
        where
          y = proj₁ (lane→ N xo yl)
          ly = proj₂ (lane→ N xo yl)

      outer-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutBefore N z z* → OX N z z* → JP.LanesP N z z*
      outer-lane-put N {z} {z*} _ _ _ (mkOX of _ _) {q} xo {k} {l} ((e , yl) , pl) lt =
        dec (⊑? z (RS N xo)) (λ u → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {RS N xo} {k} (⊑-≼ u) ly)))
          (λ nu → go nu (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)))
        where
          y = proj₁ (lane→ N xo yl)
          ly = proj₂ (lane→ N xo yl)
          go : ∀ {l} → ¬ z ⊑ RS N xo → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go nu (l′ , pu , x , refl) =
            let ah = RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) (rt-tab N xo y) pu
            in ord-ext {l′} {z*} (x ∷ []) [] (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)

      outer-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OX N z z* → JP.LanesA N z z*
      outer-lane-put← N {z} {z*} _ _ _ (mkOX of _ _) {q} xo {k} {l} ((e , yl) , pl) lt =
        dec (⊑? z (RS N xo)) (λ u → ⊥-elim (proj₁ (proj₂ (proj₂ (of xo) u)) y ly pl lt))
          (λ nu → go nu (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)) lt)
        where
          y = proj₁ (lane→ N xo yl)
          ly = proj₂ (lane→ N xo yl)
          go : ∀ {l} → ¬ z ⊑ RS N xo → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k ≺ z
          go nu (l′ , pu , x , refl) h =
            Equivalence.from (proj₁ (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) (rt-tab N xo y) pu))
              (≺-trans {l′} {l′ ⊕ [ x ]} {z*} (≺-ext l′ []) h)

      -- A source row's image below the source's.
      φo-ˡ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → Unpinned e → Σ (List Label) λ zs* → φo N k ≡ RO.φ N k ⊕ˡ zs*
      φo-ˡ N {e = out _} x _ = sub c₁ ∷ ix 1 ∷ ix 0 ∷ [] , φo-val N x
      φo-ˡ N {k} {skip} x u  = srcZs N (RO.φ N k) , trans (sym (g-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (RO.φ N k)))
      φo-ˡ N {k} {end} x u   = srcZs N (RO.φ N k) , trans (sym (g-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (RO.φ N k)))
      φo-ˡ N {e = pin _} x ()

      -- An outer row a lane's subscription lies under is a value, cut as
      -- its guard, which is fair to the lane.
      root-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z z*} (xo : oM N q (out a)) → (∀ {b u u*} → SFair N xo b u u* → Order b u u* z z*)
                 → oM N k e → (Σ A λ a′ → e ≡ out a′) → k ⊑ RS N xo → (k ≺ z → φo N k ≺ z*) × (φo N k ≺ z* → k ≺ z)
      root-under N {k = k} {z = z} {z*} xo ord x (_ , refl) bu =
        subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (φo-val N x))
          (guard-ord {k} {val* N k} {z} {z*} (ord (mark-fair N xo x bu)))

      -- Any other is fair to the lane.
      root-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z z*} (xo : oM N q (out a)) → (∀ {b u u*} → SFair N xo b u u* → Order b u u* z z*)
                 → oM N k e → Unpinned e → ¬ Late′ N k → ¬ k ⊑ RS N xo → (k ≺ z → φo N k ≺ z*) × (φo N k ≺ z* → k ≺ z)
      root-apart N {k = k} {z = z} {z*} xo ord x un nl nb =
        subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
          (twin⇔ (ord (proj₁ (SO.src-fair N xo) [] (proj₁ zs) x un (λ l → nl (src-late← x l)) nb)))
        where zs = φo-ˡ N x un

      lane-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                 → JP.IL.Between N q a (φo N q) a* z z* → LX N xo z z* → Btw (Own (oM N) (Late′ N)) (φo N) z z*
      lane-outer N xo _ _ _ _ (mkLX xl _ _ _ _ _) {k} (e , x , un , nl) =
        dec (⊑? k (RS N xo)) (λ bu → root-under N xo (proj₁ xl) x (SO.root-out N xo x bu) bu) (root-apart N xo (proj₁ xl) x un nl)

      -- A source put is fair to every lane: no lane's subscription lies
      -- under a skip.
      src-put-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l} (xo : oM N q (out a)) → SrcPut N k l → SFair N xo false k l
      src-put-fair N {k = k} xo (l′ , x₀ , pu , eq , _) =
        subst (SFair N xo false k) (sym (trans eq (srcAt-ˡ N l′))) (proj₂ (SO.src-fair N xo) [] (srcZs N l′) x₀ pu nq)
        where
          nq : ¬ k ⊑ RS N xo
          nq bu = skip-out (proj₂ (SO.root-out N xo x₀ bu))

      lane-outer-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                     → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N xo z z* → PB (OwnPut (oM N) (Put′ N)) z z*
      lane-outer-put N xo _ _ _ _ (mkLX xl _ _ _ _ _) ((e , x) , pl) lt = Equivalence.to (proj₁ (proj₁ xl (src-put-fair N xo (src-put N x pl)))) lt

      lane-outer-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                      → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N xo z z* → PA (OwnPut (oM N) (Put′ N)) z z*
      lane-outer-put← N xo _ _ _ _ (mkLX xl _ _ _ _ _) ((e , x) , pl) lt = Equivalence.from (proj₁ (proj₁ xl (src-put-fair N xo (src-put N x pl)))) lt

      -- A lane's elaborated marks, read at its value's image.
      mark*-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdL* N (φo N q) a*) z* → Mark (BdL* N (val* N q) a) z*
      mark*-val N {q} {a} {a*} {z*} xo x* m =
        subst₂ (λ w v → Mark (BdL* N w v) z*) (φo-val N xo) (each-func (subst (λ w → oM* N w (out a*)) (φo-val N xo) x*) (each-row xo)) m

      -- Another lane's row, against a lane's subscription: kept, or an
      -- end it hands off that the subscription lies under.
      kept-or-held : ∀ N {q a q′ a′ k e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RT N xo′ k e
                   → LKeep N xo xo′ k ⊎ (k ⊑ RS N xo × RT N xo′ k end × Hand N k)
      kept-or-held N {k = k} {end} xo xo′ y =
        dec (⊑? k (RS N xo))
          (λ bu → dec (hand? N k) (λ h → inj₂ (bu , y , h)) (λ nh → inj₁ (kept-row N xo xo′ y (λ _ → nh))))
          (λ nb → inj₁ (λ hd → nb (proj₁ hd)))
      kept-or-held N {e = out _} xo xo′ y = inj₁ (kept-row N xo xo′ y (λ ()))
      kept-or-held N {e = skip}  xo xo′ y = inj₁ (kept-row N xo xo′ y (λ ()))
      kept-or-held N {e = pin _} xo xo′ y = inj₁ (kept-row N xo xo′ y (λ ()))

      -- An end a lane is seated under, ordered as its hand-off.
      held-ord : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ k z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → (∀ {b u u*} → SFair N xo b u u* → Order b u u* z z*)
               → k ⊑ RS N xo × RT N xo′ k end × Hand N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      held-ord N {k = k} {z} {z*} xo xo′ ord (bu , te , h) =
        subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (lane-φ xo′ te (lane-past N xo′ te)))
          (guard-ord {k} {lφ (RC N xo′) k} {z} {z*}
            (subst (λ w → Twin (k ⊕ [ ix 0 ]) w z z*) (hand-φ N xo′ te h) (ord (hand-fair N xo xo′ te h bu))))

      lane-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                → JP.IL.Between N q a (φo N q) a* z z* → LX N xo z z*
                → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (Lane N q′ a′) (Late′ N)) (φ′ N) z z*
      lane-lane N {z = z} {z*} xo x* mz mz* _ (mkLX xl _ _ rf _ qu) xo′ ne {k} (e′ , yl′ , un′ , nl′) = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          kept : LKeep N xo xo′ k ⊎ (k ⊑ RS N xo × RT N xo′ k end × Hand N k) → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′)
               → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
          kept (inj₁ kk) L = twin⇔ (proj₁ xl (lp-lrow N xo′ L y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′) kk))
          kept (inj₂ hd) _ = held-ord N xo xo′ (proj₁ xl) hd
          hang : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
          hang (inj₁ L) = kept (kept-or-held N xo xo′ y′) L
          hang (inj₂ U) = queued-row N xo xo′ U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) qu y′ ly′ un′ nl′

      lane-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                    → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N xo z z*
                    → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (Lane N q′ a′) (Put′ N)) z z*
      lane-lane-put N {z = z} {z*} xo x* mz mz* _ (mkLX xl _ _ rf _ qu) xo′ ne {k} {l} ((e′ , yl′) , pl) lt = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          hang : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo → l ≺ z*
          hang (inj₁ L) = Equivalence.to (proj₁ (proj₁ xl (lp-put N xo′ L y′ ly′ pl (kept-put N xo xo′ y′ ly′ pl)))) lt
          hang (inj₂ U) = proj₁ (queued-put N xo xo′ U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) qu y′ ly′ pl) lt

      lane-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                     → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N xo z z*
                     → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (Lane N q′ a′) (Put′ N)) z z*
      lane-lane-put← N {z = z} {z*} xo x* mz mz* _ (mkLX xl _ _ rf _ qu) xo′ ne {k} {l} ((e′ , yl′) , pl) lt = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          hang : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo → k ≺ z
          hang (inj₁ L) = Equivalence.from (proj₁ (proj₁ xl (lp-put N xo′ L y′ ly′ pl (kept-put N xo xo′ y′ ly′ pl)))) lt
          hang (inj₂ U) = proj₂ (queued-put N xo xo′ U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → rf {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) qu y′ ly′ pl) lt

      ----------------------------------------------------------------------
      -- THE JOIN'S PUT ROWS, SPLIT BY PART: a source skip, a lane's row,
      -- or a hand-off put on its own image.
      PSplit : ℕ → Pos → Pos → Set
      PSplit N k l = (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l) ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × Lane N q a k e′ × Put′ N k l)
                   ⊎ (Σ Pos λ q → Σ A λ a → Σ Pos λ c → oM N q (out a) × Runs N q × Lane N q a c end × ¬ Off N q c × Hand N c × k ≡ c ⊕ [ ix 0 ] × l ≡ φ′ N k)

      part-split : ∀ N {k e l} → Part N k e → Put′ N k l → PSplit N k l
      part-split N (pmark xo) pl                  = ⊥-elim (Rel.flat (Out.rel Os) xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
      part-split N (psrc x₀ _ _) pl               = inj₁ (_ , x₀ , pl)
      part-split N (plane {q} {a} xo y ly _ _) pl = inj₂ (inj₁ (q , a , _ , xo , →lane N xo y ly , pl))
      part-split N (phand {c = c} xo y ly r nc h) pl =
        inj₂ (inj₂ (_ , _ , c , xo , r , →lane N xo y ly , nc , h , refl , hand-put N (_ , _ , xo , c , y , ly , h , refl) pl))

      put-split : ∀ N {k e l} → MJ.Jc N k e → Put′ N k l → PSplit N k l
      put-split N j pl = part-split N (part j) pl

      img-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ (Ev (IE B)) (MJ*.Jc N (φ′ N (q ⊕ [ ix 0 ])))
      img-val N x = proj₁ im , j*→ (proj₁ (proj₂ im))
        where im = img-mark N x

      φj-hand : ∀ N {q a c} → oM N q (out a) → Lane N q a c end → Hand N c → φ′ N (c ⊕ [ ix 0 ]) ≡ φ′ N c ⊕ [ ix 0 ]
      φj-hand N xo yl h = trans (hand-φ N xo y h) (cong (_⊕ [ ix 0 ]) (sym (lane-φ xo y (proj₂ (lane→ N xo yl)))))
        where y = proj₁ (lane→ N xo yl)

      nl-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → oM N q (out a) → Lane N q a c end → Hand N c → ¬ Late′ N c
      nl-hand N xo yl _ = lane-end-late xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl))

      ----------------------------------------------------------------------
      -- WHAT THE JOINER OWES ITS PAIR: its boundaries the join's, a lane
      -- cut alike across a pair and staying cut, and its end decided as
      -- its image's.
      record Hangs : Set₁ where
        field
          bd→  : ∀ N {b g} → JP.JBd N b g → jbd op N b g
          bd←  : ∀ N {b g} → jbd op N b g → JP.JBd N b g
          bd*→ : ∀ N {b g} → JP.JBd* N b g → jbd* op N b g
          bd*← : ∀ N {b g} → jbd* op N b g → JP.JBd* N b g
          off*-up : ∀ N {q k k′} → Off* N q k → k ≺ k′ → Off* N q k′
          cut→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z)
               → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ Off N q z → ¬ Off* N (φo N q) z*
          cut← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z)
               → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ Off* N (φo N q) z* → ¬ Off N q z
          done-src  : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
          done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c
                    → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC N xo) c)

      ----------------------------------------------------------------------
      -- THE JOINER'S PAIR: `JoinPair`'s over its parts' pairs at the tree's
      -- boundaries, restricted to the rows the listing shows.
      module PairBy (H : Hangs) where
        open Hangs H
        open Imaged (λ N {c} → done-src N {c}) (λ N {q} {a} {c} → done-lane N {q} {a} {c}) using () renaming (img-hand to i-hand)

        gap-o : ∀ N {b g y e} → BdoM N b g → MJ.Jc N y e → ¬ y ⊑ b
        gap-o N b₀ y = Cuts.Bounded.gap (jtree op) (bd→ N (outerB b₀)) (tr← y)

        gap-o* : ∀ N {b g y e} → BdoM* N b g → MJ*.Jc N y e → ¬ y ⊑ b
        gap-o* N b₀ y = Cuts.Bounded.gap (jbounded* op) (bd*→ N (outerB b₀)) (tr*← y)

        held-o : ∀ N {b r y e} → BdoM N b (held r) → MJ.Jc N y e → ¬ y ⊑ r
        held-o N b₀ y yr = gap-o N b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jtree op) (bd→ N (outerB b₀))))

        held-o* : ∀ N {b r y e} → BdoM* N b (held r) → MJ*.Jc N y e → ¬ y ⊑ r
        held-o* N b₀ y yr = gap-o* N b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jbounded* op) (bd*→ N (outerB b₀))))

        img-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → oM N q (out a) → Runs N q → Lane N q a c end → ¬ Off N q c → Hand N c
                 → Σ (Ev (IE B)) (MJ*.Jc N (φ′ N (c ⊕ [ ix 0 ])))
        img-hand N xo r yl nc h = proj₁ im , j*→ (proj₁ (proj₂ im))
          where im = i-hand N xo r (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) nc h

        bcorrX : ∀ N ⦃ _ : OkAt Sp N ⦄ {ℓ} (JX : Pos → Pos → Set ℓ) → (∀ {z z*} → OX N z z* → JX z z*)
               → (∀ {q a z z*} (x : oM N q (out a)) → LX N x z z* → JX z z*)
               → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N) JX
        bcorrX N JX xO xL =
          SubX.restrict {Row = Own (TR (Pd op N)) (Late′ N)} {Row′ = JP.JRow N} {φ = φ′ N} {Puts = OwnPut (TR (Pd op N)) (Put′ N)} {Puts′ = JP.JPut N}
                       {Bd = JP.JBd N} {Bd* = JP.JBd* N} row put (bd→ N) (bd← N) (bd*→ N) (bd*← N)
          (MP.CX.corrX JX xO xL)
          where
            module MP = JoinPair.Pair (Lane N) (oM N) (Ended (oM N)) (Runs N) (Off N) (Lane* N) (oM* N) (Ended (oM* N)) (Runs* N) (Off* N) (Hand N) (Hand* N) (BdoM N) (BdL N) (BdoM* N) (BdL* N) (λ _ → ⊥) (λ _ _ → ⊥) (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put′ N) (Put′ N) (λ _ _ → Put′ N)
              (OX N) (λ {q} {a} x → LX N x) (outer-bcorr N) (g-val→ N) (g-val← N)
                (λ x r → subst (Runs* N) (sym (φo-val N x)) (runs→ N x r)) (λ x r* → runs← N x (subst (Runs* N) (φo-val N x) r*))
                (λ x x′ → o-func x x′) (lane-bcorr N)
                (g-φ-outer N) (g-φ-val N) (λ _ _ → refl) (λ ()) (λ ()) (g-nl-out N) (λ l → l) (λ _ _ l → l)
                (put-split N) (img-val N) (φj-hand N) (img-hand N) (nl-hand N)
                (gap-o N) (gap-o* N) (held-o N) (held-o* N)
                (gap-l N) (gap-l* N) (held-l N) (held-l* N) (held-in-l N) (held-in-l* N)
                (cut→ N) (cut← N) (λ {q} {k} {k′} c lt → off-up N c (≺→≼ {k} {k′} lt)) (off*-up N)
                (outer-lane N) (outer-lane-put N) (outer-lane-put← N) (lane-outer N) (lane-outer-put N) (lane-outer-put← N)
                (lane-lane N) (lane-lane-put N) (lane-lane-put← N)
            row : ∀ {k} → Own (TR (Pd op N)) (Late′ N) k → JP.JRow N k
            row (e , x , un , nl) = inj₁ (e , j→ x , un , nl)

            put : ∀ {k l} → OwnPut (TR (Pd op N)) (Put′ N) k l → JP.JPut N k l
            put ((e , x) , pl) = inj₁ ((e , j→ x) , pl)

        -- A PUT SKIP'S IMAGE lies over no boundary of the elaborated join:
        -- an outer row's is the source's, below it; past that, a
        -- boundary's partner pair is ordered apart from every pair fair
        -- to its lane, which another lane's rows are unless that lane is
        -- queued under the lane's end (`Pairs.queued-off`), and a lane's
        -- own pair keeps its rows' images off its mark (`LOrd`).
        put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) y skip → ¬ Late′ N y → Put′ N y l → jbd* op N b g → ¬ φ′ N y ⊑ b
        put-off* {N} {y} {b = b₀′} {g₀} x nl pl b₀ = po-go (part (j→ x))
          where
            po-lane-pair : ∀ {q* a* b g} → oM* N q* (out a*) → BdL* N q* a* b g
                      → (∀ {q a} (xo : oM N q (out a)) → Mark (BdL* N (val* N q) a) b → ∀ {b′} → LX N xo b′ b → ⊥) → ⊥
            po-lane-pair {q*} {a*} {b} {g} x* bl k = po-pick (g-val← N x*)
              where
                po-pick : (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q) → ⊥
                po-pick (q , a , xo , e) = from-lx (Inter.BCorrX.from (lane-bcorr N xo x*′) bl′)
                  where
                    x*′ = subst (λ v → oM* N v (out a*)) e x*
                    bl′ = subst (λ v → BdL* N v a* b g) e bl
                    from-lx : (Σ Pos λ b′ → Σ Tag λ g′ → BdL N q a b′ g′ × JP.IL.Between N q a (φo N q) a* b′ b
                                × JP.IL.PutBefore N q a (φo N q) a* b′ b × LX N xo b′ b × JP.IL.TagFromX N q a (φo N q) a* (LX N xo) g′ g) → ⊥
                    from-lx (_ , _ , _ , _ , _ , lx , _) = k xo (mark*-val N xo x*′ (mark bl′)) lx

            po-outer : ∀ {e₀ b g} → oM N y e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → JP.JBd* N b g → ¬ φ′ N y ⊑ b
            po-outer {e₀} {b} {g} x₀ ne u₀ bd h = po-on bd
              where
                nlo = λ l → nl (src-late← x₀ l)
                zs = φo-ˡ N x₀ u₀
                φ≡ : φ′ N y ≡ RO.φ N y ⊕ˡ proj₁ zs
                φ≡ = trans (g-φ-outer N x₀ ne) (proj₂ zs)
                po-nb : ∀ {q a} (xo : oM N q (out a)) → ¬ y ⊑ RS N xo
                po-nb xo bu = ne (proj₂ (SO.root-out N xo x₀ bu))
                po-lane : ∀ {q* a*} → oM* N q* (out a*) → BdL* N q* a* b g → ⊥
                po-lane x* bl = po-lane-pair x* bl λ xo _ lo →
                  ord-off {true} (proj₁ (LX.l-ord lo) (proj₁ (SO.src-fair N xo) [] (proj₁ zs) x₀ u₀ nlo (po-nb xo))) (subst (_⊑ b) φ≡ h)
                po-on : JP.JBd* N b g → ⊥
                po-on (outerB b₁)      = off*-mark (Out.rel Os) (e₀ , x₀ , u₀ , nlo) (_ , _ , SameBd.from (Out.bd-pin* Os) (g-each-bd→ N b₁) , inj₁ refl)
                                        (⊑-trans (subst (RO.φ N y ⊑_) (sym φ≡) (⊑-⊕ˡ (RO.φ N y) (proj₁ zs))) h)
                po-on (laneB x* _ bl _) = po-lane x* bl
                po-on (laneH x* _ bl _) = po-lane x* bl

            po-inlane : ∀ {q a e₀ b g} (xo : oM N q (out a)) → RT N xo y e₀ → RS N xo ≺ y → (¬ e₀ ≡ end → e₀ ≡ skip) → (e₀ ≡ end → ¬ Hand N y)
                   → JP.JBd* N b g → ¬ φ′ N y ⊑ b
            po-inlane {q} {a} {e₀} {b} {g} xo yt ly ee nh bd h = po-on bd
              where
                un = unp₀ ee tt
                nlL = lane-nl xo yt ly nl
                po-other : ∀ {q′ a′ b′} (xo′ : oM N q′ (out a′)) → Mark (BdL* N (val* N q′) a′) b → LX N xo′ b′ b → ¬ q′ ≡ q → ⊥
                po-other {b′ = b′} xo′ m lo ne = po-hang (SO.lanes-hang N xo′ xo (λ e → ne (sym e)))
                  where
                    po-hang : LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo) ⊎ Under N xo xo′ → ⊥
                    po-hang (inj₁ L) = ord-off {true} (proj₁ (LX.l-ord lo) (lp-lrow N xo L yt ly un nlL (kept-row N xo′ xo yt nh))) h
                    po-hang (inj₂ U) = queued-off N xo′ xo U (λ {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀} → LX.l-rows lo {y₀} {e₀} {l₀} {ls₀} {l*₀} {ls*₀}) (LX.l-under lo) yt ly un nl h
                po-lane : ∀ {q* a*} → oM* N q* (out a*) → BdL* N q* a* b g → ⊥
                po-lane x* bl = po-lane-pair x* bl λ {q′} {a′} xo′ m lo → dec (q′ ≟ᵖ q)
                  (λ { refl → proj₂ (LX.l-ord lo) (proj₁ (lane-move N xo′ (o-func xo xo′) (→lane N xo yt ly))) (proj₂ (lane-move N xo′ (o-func xo xo′) (→lane N xo yt ly))) un nl h })
                  (po-other xo′ m lo)
                po-on : JP.JBd* N b g → ⊥
                po-on (outerB b₁) =
                  let fb = Inter.BCorrX.from (outer-bcorr N) b₁
                      ofx = OX.o-fairs (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fb)))))) xo
                  in dec (⊑? (proj₁ fb) (RS N xo))
                       (λ u → ⊑-≼ h (proj₁ (proj₂ ofx u) yt ly un nl))
                       (λ nu → proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (twin-lane N xo yt ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                          (proj₁ ofx nu) (rt-tab N xo yt) un nlL)))))) h)
                po-on (laneB x* _ bl _) = po-lane x* bl
                po-on (laneH x* _ bl _) = po-lane x* bl

            -- a hand-off's row is imaged, so over no boundary
            po-go : Part N y skip → ¬ φ′ N y ⊑ b₀′
            po-go (pmark xo)              = ⊥-elim (Rel.flat (Out.rel Os) xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
            po-go (psrc x₀ ne up)         = po-outer x₀ ne (up tt) (bd*← N b₀)
            po-go (plane xo yt ly ee nh)  = po-inlane xo yt ly ee nh (bd*← N b₀)
            po-go (phand xo yt ly r nc h) = Cuts.Bounded.gap (jbounded* op) b₀ (tr*← (proj₂ (img-hand N xo r (→lane N xo yt ly) nc h)))

        bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
        bcorr N = Inter.forget (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
                    (bcorrX N (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt))
