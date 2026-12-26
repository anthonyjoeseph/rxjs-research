{-# OPTIONS --safe --guardedness #-}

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

open import Data.Bool using (false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)
open import Function using (Equivalence; _⇔_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; module Joining)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; inW; module InvAt)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-≺-≺; ≺→≼)
open import simultaneous.Horizon using (Tag; held; module Cuts; past-child)
open import simultaneous.HorizonTree using (Cut; bd; bdP)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonJoinPair using (module JoinPair)
open import simultaneous.HorizonConn using (Mark; mark; mark-gap; mark-q; retarget)
open import simultaneous.TreeBounded using (tree-bounded)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev; off*-mark)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (ix0-first; module Inter; Own; OwnPut; _∪²_; Btw; PB; PA; module SubX)
open import simultaneous.TablePos using (asRow; asRoot; asPut; Ren; wk; Tab*; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (Aligned; Admits; dbd; tab-at)
open import simultaneous.TableFair using (EnvCut; Meet; LinkedOn; BdFair; Fair; Hung; Seated; seat-dn) renaming (seat-of to seated-at)
open import simultaneous.TableEnv using (cut-to; cut-from; World; EnvR; maps; lw; lw*; SameBd; Out; RestAt)
open import simultaneous.Hung using (hung-row; hung-put; hung-shown)
open import simultaneous.SrcSeen using (SrcShown; fewer)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.PosDown using (bh-btw; past-ext; ext⇔; chain)
open JoinBd using (outerB; laneB; laneH)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)

-- A pair two guards meet cuts their parents alike: each parent
-- lies just before its guard, which the pair lies over on neither side.
guard-ord : ∀ {r r* z z*} → Meet asRow (r ⊕ [ ix 0 ]) (r* ⊕ [ ix 0 ]) z z* → (r ≺ z → r* ≺ z*) × (r* ≺ z* → r ≺ z)
guard-ord {r} {r*} {z} {z*} tw =
    (λ h → ≺-trans {r*} {r* ⊕ [ ix 0 ]} {z*} (≺-ext r* []) (Equivalence.to (proj₁ tw) (ix0-first {r} {z} h (proj₁ (proj₂ tw)))))
  , (λ h → ≺-trans {r} {r ⊕ [ ix 0 ]} {z} (≺-ext r []) (Equivalence.from (proj₁ tw) (ix0-first {r*} {z*} h (proj₂ (proj₂ tw)))))

-- A meeting, read as an order both ways.
meet⇔ : ∀ {u u* z z*} → u ≺ z ⇔ u* ≺ z* → (u ≺ z → u* ≺ z*) × (u* ≺ z* → u ≺ z)
meet⇔ o = Equivalence.to o , Equivalence.from o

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
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (Clear; module Clear; module SrcClear; under₁; under⁺; mkBehind; lput-xr; lput-x; SFair; Under; LParts; lZs; lφ-ˡ; lzs-sub; twin-lane; lp-lrow; lp-put; kept-put; kept-or-held; lφ-ext; behind-see; clear-hand; end-nl;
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

    -- The joiner's puts, and the source's pins, which it drops, as they
    -- are shown past it.
    Shown Put⁺ : ℕ → Pos → Pos → Set
    Shown N = SrcShown (oM N) (TR (Tab* n (wk ρι) s ρ*s sp* N)) (RO.Put N)
    Put⁺ N  = Put′ N ∪² Shown N

    -- The source's boundary's pair, as its record has it.
    OBd : ℕ → Pos → Pos → Set₁
    OBd N = BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N)

    ----------------------------------------------------------------------
    -- EACH HOT'S HANGS CUT THE JOIN'S ROWS: the source's as its
    -- subscription sees them, a lane's as its own does.
    private
      Hung₀ : ℕ → _ → Pos → Pos → Set₁
      Hung₀ = Hung (maps env)

      src-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ → Seated (maps env) ρ N p sp*
      src-seat N = seat-dn [] (ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []) (seated-at lk N)

    src-hung : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → Unpinned e → ¬ RO.Late N k → ∀ zs zs* → Hung₀ N asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
    src-hung N x un nl = hung-row env N (src-seat N) (Out.rest Os) x un nl

    src-put-hung : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → SrcPut N k l → Hung₀ N asPut k l
    src-put-hung N {k} (l′ , x , pu , eq , _) =
      subst (Hung₀ N asPut k) (sym (trans eq (srcAt-ˡ N l′)))
        (hung-put env N (src-seat N) (Out.rest Os) ad x pu (inW (InvAt.world (tab-at n s uρ (lw env) ad N) x)) [] (srcZs N l′))

    shown-hung : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → Shown N k l → Hung₀ N asPut k l
    shown-hung N = hung-shown env N (src-seat N) (Out.rest Os) ad (λ x → inW (InvAt.world (tab-at n s uρ (lw env) ad N) x))

    module _ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) where
      private
        R = RC N xo
        instance
          rcH : OkAt (LaneRec.Sl R) N
          rcH = rc-ok N xo
        ls-seat : Seated (maps env) ρ N (RS N xo) (laneX (RS* N xo))
        ls-seat = seated-at (LaneRec.lkX R) N ⦃ rcH ⦄

      lane-hung : ∀ {k e} → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → Hung₀ N asRow k (φ′ N k)
      lane-hung {k} y ly un nl = subst (Hung₀ N asRow k) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
        (hung-row env N ls-seat (Out.rest (LaneRec.lane R)) (rt-tab N xo y) un (lane-nl xo y ly nl) [] (lZs R k))

      hand-hung : ∀ {k} → RT N xo k end → RS N xo ≺ k → Hand N k → Hung₀ N asRow (k ⊕ [ ix 0 ]) (φ′ N (k ⊕ [ ix 0 ]))
      hand-hung {k} y ly h = subst (Hung₀ N asRow (k ⊕ [ ix 0 ])) (sym (trans (hand-φ N xo y h) (lφ-ext R k [ ix 0 ])))
        (hung-row env N ls-seat (Out.rest (LaneRec.lane R)) (rt-tab N xo y) tt (end-nl N xo y ly) [ ix 0 ] (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R k) ++ [ ix 0 ])))

      lane-put-hung : ∀ {k e l} → RT N xo k e → RS N xo ≺ k → Put′ N k l → Hung₀ N asPut k l
      lane-put-hung {k} {l = l} y ly pl = go (lput-x {N} {R} {k} {l} (lane-put→ xo y ly pl))
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → Hung₀ N asPut k l
          go (l′ , pu , x , refl) = hung-put env N ls-seat (Out.rest (LaneRec.lane R)) (LaneRec.adm R) (rt-tab N xo y) pu
            (inW (InvAt.world (tab-at n (f (LaneRec.a R)) uρ (lw env) (LaneRec.adm R) N) (rt-tab N xo y))) [] [ x ]

    -- WHAT THE SEATING OWES ITS PAIRS: its lanes' boundaries their
    -- records', apart from the join's rows; an outer pair fair to every
    -- lane, and in no lane's world, nor a lane's in one's queued under it.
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
        o-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} → OBd N z z* → (xo : oM N q (out a)) → SFair N xo asRoot z z*
        o-out  : ∀ N ⦃ _ : OkAt Sp N ⦄ {z q a} → Mark (BdoM N) z → (xo : oM N q (out a)) → ¬ World ρ N (RS N xo) z
        l-out  : ∀ N ⦃ _ : OkAt Sp N ⦄ {z q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo → Mark (BdL N q a) z → ¬ World ρ N (RS N xo′) z

    module Pairs (Hd : Hold) where
      open Hold Hd

      module JP (N : ℕ) = JoinPair (Lane N) (oM N) (Ended (oM N)) (Runs N) (Off N)
        (Lane* N) (oM* N) (Ended (oM* N)) (Runs* N) (Off* N) (Hand N) (Hand* N)
        (BdoM N) (BdL N) (BdoM* N) (BdL* N) (λ _ → ⊥) (λ _ _ → ⊥)
        (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put⁺ N) (Put⁺ N) (λ _ _ → Put′ N)

      -- What more each part's pairs carry: an outer pair the source's, a
      -- lane's its record's (`RestAt.bcorr-env`).  Records, so that a
      -- consumer's copy compares by name and never by contents.
      record OX (N : ℕ) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkOX
        field
          o-cut   : EnvCut (maps env) ρ N z z*
          o-bd    : OBd N z z*

      record LX (N : ℕ) {q : Pos} {a : A} (xo : oM N q (out a)) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkLX
        field
          l-cut   : EnvCut (maps env) ρ N z z*
          l-bd    : BdFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) (TR (LaneRec.tab (RC N xo))) (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N) (RL (RC N xo)) z z*

      -- A BOUNDARY FAIR TO A LANE, SEEN AS A CREATOR, orders against the
      -- lane's rows and its puts (`RestAt.twin`, `RestAt.put-to`,
      -- `RestAt.put-from`).
      root-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z z*} (xo : oM N q (out a)) → SFair N xo asRoot z z* → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k
               → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      root-row N {k = k} {z = z} {z*} xo F y ly un nl =
        retarget {k} {z} {z*} {Rel.φ R N k ⊕ˡ lZs (RC N xo) k} {φ′ N k} (trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k))
          (chain {k} {z} {Rel.φ R N k} {Rel.φ R N k ⊕ˡ lZs (RC N xo) k} {z*} (bh-btw bh) (ext⇔ (lZs (RC N xo) k) (proj₂ (proj₂ (proj₂ bh)))))
        where
          R = Out.rel (LaneRec.lane (RC N xo))
          bh = RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ F (rt-tab N xo y) un (lane-nl xo y ly nl)

      root-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l z z*} (xo : oM N q (out a)) → EnvCut (maps env) ρ N z z* → SFair N xo asRoot z z* → RT N xo k e → RS N xo ≺ k → Put′ N k l
               → k ≺ z → l ≺ z*
      root-put N {k = k} {l = l} {z} {z*} xo ec F y ly pl lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) =
            let (h , off) = RestAt.put-to (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (cut-to (maps env) ρ N ec) F (rt-tab N xo y) pu lt
            in proj₁ (ext⇔ {l′} {z*} (x ∷ []) off) h

      root-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l z z*} (xo : oM N q (out a)) → ¬ World ρ N (RS N xo) z → EnvCut (maps env) ρ N z z* → SFair N xo asRoot z z*
                → RT N xo k e → RS N xo ≺ k → Put′ N k l → l ≺ z* → k ≺ z
      root-put← N {k = k} {l = l} {z} {z*} xo nw ec F y ly pl lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)) lt
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k ≺ z
          go (l′ , pu , x , refl) h =
            [ proj₁ , ⊥-elim ]′ (RestAt.put-from (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ nw (cut-from (maps env) ρ N ec) F (rt-tab N xo y) pu
              (≺-trans {l′} {l′ ⊕ [ x ]} {z*} (≺-ext l′ []) h))

      -- A LANE QUEUED UNDER ANOTHER'S END subscribes under the end on both
      -- sides, so the other's pair is fair to it as to all under its rows.
      queued-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                  → BdFair (maps env) ρ N (RS N xo) (laneX (RS* N xo)) (TR (LaneRec.tab (RC N xo))) (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N) (RL (RC N xo)) z z*
                  → SFair N xo′ asRoot z z*
      queued-fair N {z = z} {z*} xo xo′ (under₁ (mkBehind c yc lc _ e ls* e*)) bf =
        subst₂ (λ w w* → Fair (maps env) ρ N w w* asRoot z z*) (sym e) (sym (trans e* (lφ-ext (RC N xo) c (ix 1 ∷ ls*))))
          (BdFair.below bf (end , rt-tab N xo yc , tt , end-nl N xo yc lc) (ix 1) [] (sub (readerR (RS* N xo))) (proj₁ (lzs-sub (RC N xo) c) ++ (ix 1 ∷ ls*)))
      queued-fair N xo xo′ (under⁺ {xo₁ = xo₁} B U) bf = behind-see N B (queued-fair N xo xo₁ U bf)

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
      g-o-pa N {z* = z*} _ _ _ pa (inj₁ (_ , inj₂ ((r , x) , l′ , pu , refl , _))) lt =
        pa ((pin r , x) , pu) (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {z*} (≺-ext l′ []) lt)
      g-o-pa N {z} {z*} _ _ _ pa {k} {l} (inj₁ ((_ , x) , inj₁ pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq , _) =
            pa ((skip , x₀) , pu) (≼-≺-≺ {l′} {l} {z*} (subst (l′ ≼_) (sym (trans eq (srcAt-ˡ N l′))) (⊑-≼ (⊑-⊕ˡ l′ (srcZs N l′)))) lt)

      g-o-pb : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
             → Btw (Own (oM N) (RO.Late N)) (RO.φ N) z z* → PB (OwnPut (oM N) (RO.Put N)) z z* → JP.IO.PutBefore N z z*
      g-o-pb N _ _ _ _ (inj₂ ())
      g-o-pb N {z* = z*} _ mz* _ pb (inj₁ (_ , inj₂ ((r , x) , l′ , pu , refl , (_ , y)))) lt =
        past-child {l′} {z*} (ix 0) (pb ((pin r , x) , pu) lt) (g-src-off* N mz* y)
      g-o-pb N {z} {z*} _ mz* _ pb {k} {l} (inj₁ ((_ , x) , inj₁ pl)) lt = go (src-put N x pl)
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

          both : ∀ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z* → IB.Between z z* → IB.Placed z z* → JP.IO.Placed N z z*
          both mz mz* btw (pb , pa) = g-o-pb N mz mz* btw pb , g-o-pa N mz mz* btw pa

          ox : ∀ {z z*} → X₀ z z* → OX N z z*
          ox (ec , bf) = mkOX ec bf

          tagTo : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → IB.TagToX X₀ g g* → JP.IO.TagToX N (OX N) g g*
          tagTo _ _ IB.plain-free           = Inter.plain-free
          tagTo x y (IB.both-held btw pw x′)   = Inter.both-held (g-o-btw N (mark-q x) (mark-q y) btw) (both (mark-q x) (mark-q y) btw pw) (ox x′)

          tagFrom : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → IB.TagFromX X₀ g g* → JP.IO.TagFromX N (OX N) g g*
          tagFrom _ _ IB.elab-free          = Inter.elab-free
          tagFrom x y (IB.both-held btw pw x′) = Inter.both-held (g-o-btw N (mark-q x) (mark-q y) btw) (both (mark-q x) (mark-q y) btw pw) (ox x′)

          to′ : ∀ {b g} → BdoM N b g → Σ Pos λ b* → Σ Tag λ g* → BdoM* N b* g* × JP.IO.Between N b b* × JP.IO.Placed N b b* × OX N b b* × JP.IO.TagToX N (OX N) g g*
          to′ x =
            let x₀ = SameBd.from (Out.bd-pin Os) x
                (b* , g* , y , btw , pa , xr , tg) = C.to x₀
                y′ = SameBd.to (Out.bd-pin* Os) y
            in b* , g* , g-each-bd← N y′ , g-o-btw N (mark x) (mark y′) btw , both (mark x) (mark y′) btw pa , ox xr , tagTo x y′ tg

          from′ : ∀ {b* g*} → BdoM* N b* g* → Σ Pos λ b → Σ Tag λ g → BdoM N b g × JP.IO.Between N b b* × JP.IO.Placed N b b* × OX N b b* × JP.IO.TagFromX N (OX N) g g*
          from′ y =
            let y′ = g-each-bd→ N y
                y₀ = SameBd.from (Out.bd-pin* Os) y′
                (b , g , x , btw , pb , xr , tg) = C.from y₀
                x′ = SameBd.to (Out.bd-pin Os) x
            in b , g , x′ , g-o-btw N (mark x′) (mark y′) btw , both (mark x′) (mark y′) btw pb , ox xr , tagFrom x′ y′ tg

      ----------------------------------------------------------------------
      -- A LANE'S PAIR: its record's; a lane row's image the record's
      -- under a reader label, off the record's marks; a placement one
      -- label under the record's, which lands on an elaborated row.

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

          pb : ∀ {z z*} → Mark (Rel.Bd* RL′ N) z* → IR.PutBefore z z* → JP.IL.PutBefore N q a (val* N q) a z z*
          pb {z} {z*} m* h {k} {l} (inj₁ ((e , yl) , pl)) lt =
            subst (_≺ z*) (sym (proj₂ (proj₂ (proj₂ (proj₂ w)))))
              (past-child {proj₁ w} {z*} (proj₁ (proj₂ (proj₂ (proj₂ w)))) (h ((e , rt-tab N xo y) , proj₁ (proj₂ w)) lt)
                (mark-gap (Rel.bounded* RL′) (proj₂ (proj₁ (proj₂ (proj₂ w)))) m*))
            where
              y = proj₁ (lane→ N xo yl)
              w = lput-xr {N} {R} {k} {l} (lane-put→ xo y (proj₂ (lane→ N xo yl)) pl)
          pb _ h (inj₂ ()) lt

          tagTo : ∀ {b* g g*} → Rel.Bd* RL′ N b* g* → IR.TagToX XR g g* → JP.IL.TagToX N q a (val* N q) a (LX N xo) g g*
          tagTo _ IR.plain-free          = Inter.plain-free
          tagTo y (IR.both-held b pw (ec , bf))    = Inter.both-held (btw (mark-q y) b) (pb (mark-q y) (proj₁ pw) , pa (proj₂ pw)) (mkLX ec bf)

          tagFrom : ∀ {b* g g*} → Rel.Bd* RL′ N b* g* → IR.TagFromX XR g g* → JP.IL.TagFromX N q a (val* N q) a (LX N xo) g g*
          tagFrom _ IR.elab-free         = Inter.elab-free
          tagFrom y (IR.both-held b pw (ec , bf))  = Inter.both-held (btw (mark-q y) b) (pb (mark-q y) (proj₁ pw) , pa (proj₂ pw)) (mkLX ec bf)

          to′ : Subd N xo → ∀ {b g} → BdL N q a b g → Σ Pos λ b* → Σ Tag λ g* → BdL* N (val* N q) a b* g* × JP.IL.Between N q a (val* N q) a b b*
              × JP.IL.Placed N q a (val* N q) a b b* × LX N xo b b* × JP.IL.TagToX N q a (val* N q) a (LX N xo) g g*
          to′ lv x = let (b* , g* , y , b , pa′ , (ec , bf) , tg) = C.to (bdl→ N xo x)
                     in b* , g* , bdl*← N xo lv y , btw (mark y) b , (pb (mark y) (proj₁ pa′) , pa (proj₂ pa′)) , mkLX ec bf , tagTo y tg

          from′ : Subd N xo → ∀ {b* g*} → BdL* N (val* N q) a b* g* → Σ Pos λ b → Σ Tag λ g → BdL N q a b g × JP.IL.Between N q a (val* N q) a b b*
                × JP.IL.Placed N q a (val* N q) a b b* × LX N xo b b* × JP.IL.TagFromX N q a (val* N q) a (LX N xo) g g*
          from′ lv y = let y′ = bdl*→ N xo y
                           (b , g , x , bt , pb′ , (ec , bf) , tg) = C.from y′
                       in b , g , bdl← N xo lv x , btw (mark y′) bt , (pb (mark y′) (proj₁ pb′) , pa (proj₂ pb′)) , mkLX ec bf , tagFrom y′ tg

          lcorr : JP.IL.BCorrX N q a (val* N q) a (LX N xo)
          lcorr = record { to = λ x → to′ (subd-of N xo x) x ; from = λ y → from′ (subd-of* N xo y) y }

      ----------------------------------------------------------------------
      -- EACH PART'S ROWS CUT THE OTHER PARTS' MARKS ALIKE.  An outer pair
      -- is fair to every lane, so the lane's rows order against it.
      outer-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.Between N z z* → OX N z z* → JP.Lanes N z z*
      outer-lane N _ _ _ (mkOX _ bf) xo (e , yl , un , nl) = root-row N xo (o-fair N bf xo) (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) un nl

      outer-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutBefore N z z* → OX N z z* → JP.LanesP N z z*
      outer-lane-put N _ _ _ (mkOX ec bf) xo ((e , yl) , pl) = root-put N xo ec (o-fair N bf xo) (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) pl

      outer-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OX N z z* → JP.LanesA N z z*
      outer-lane-put← N mz _ _ (mkOX ec bf) xo ((e , yl) , pl) =
        root-put← N xo (o-out N mz xo) ec (o-fair N bf xo) (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) pl

      -- A source row's image below the source's.
      φo-ˡ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → Unpinned e → Σ (List Label) λ zs* → φo N k ≡ RO.φ N k ⊕ˡ zs*
      φo-ˡ N {e = out _} x _ = sub c₁ ∷ ix 1 ∷ ix 0 ∷ [] , φo-val N x
      φo-ˡ N {k} {skip} x u  = srcZs N (RO.φ N k) , trans (sym (g-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (RO.φ N k)))
      φo-ˡ N {k} {end} x u   = srcZs N (RO.φ N k) , trans (sym (g-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (RO.φ N k)))
      φo-ˡ N {e = pin _} x ()

      lane-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                 → JP.IL.Between N q a (φo N q) a* z z* → LX N xo z z* → Btw (Own (oM N) (Late′ N)) (φo N) z z*
      lane-outer N {z = z} {z*} xo _ _ _ _ (mkLX _ bf) {k} (e , x , un , nl) = by e x un
        where
          C = SO.src-clear N xo
          -- A value is cut as its guard, which is fair to the lane.
          val : ∀ {a′} → oM N k (out a′) → (k ≺ z → φo N k ≺ z*) × (φo N k ≺ z* → k ≺ z)
          val x₀ = subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (φo-val N x₀))
            (guard-ord {k} {val* N k} {z} {z*} (BdFair.ords bf (SrcClear.marks C [] [] x₀) (src-hung N x₀ tt (nl-ev (RO.corr N) x₀ (λ ())) [ ix 0 ] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))))
          row : ∀ {e₀} → oM N k e₀ → Unpinned e₀ → (∀ {a′} → ¬ e₀ ≡ out a′) → (k ≺ z → φo N k ≺ z*) × (φo N k ≺ z* → k ≺ z)
          row x₀ u₀ ne =
            subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
              (meet⇔ {k} {RO.φ N k ⊕ˡ proj₁ zs} {z} {z*} (proj₁ (BdFair.ords bf {asRow} {k} {RO.φ N k ⊕ˡ proj₁ zs} (SrcClear.rows C [] (proj₁ zs) x₀ u₀ ne nl₀) (src-hung N x₀ u₀ nl₀ [] (proj₁ zs)))))
            where
              nl₀ = λ l → nl (src-late← x₀ l)
              zs = φo-ˡ N x₀ u₀
          by : ∀ e₀ → oM N k e₀ → Unpinned e₀ → (k ≺ z → φo N k ≺ z*) × (φo N k ≺ z* → k ≺ z)
          by (out _) x₀ _  = val x₀
          by skip    x₀ u₀ = row x₀ u₀ (λ ())
          by end     x₀ u₀ = row x₀ u₀ (λ ())
          by (pin _) _ ()

      -- A source put is fair to every lane.
      src-put-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l} (xo : oM N q (out a)) → SrcPut N k l → SFair N xo asPut k l
      src-put-fair N {k = k} xo (l′ , x₀ , pu , eq , _) =
        subst (SFair N xo asPut k) (sym (trans eq (srcAt-ˡ N l′))) (SrcClear.puts (SO.src-clear N xo) [] (srcZs N l′) x₀ (λ ()) pu)

      -- A source pin's, as shown past the core, too.
      shown-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l} (xo : oM N q (out a)) → Shown N k l → SFair N xo asPut k l
      shown-fair N xo ((_ , x) , _ , pu , refl , _) = SrcClear.puts (SO.src-clear N xo) [] [ ix 0 ] x (λ ()) pu

      lane-outer-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                     → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N xo z z* → PB (OwnPut (oM N) (Put⁺ N)) z z*
      lane-outer-put N xo _ _ _ _ (mkLX _ bf) (_ , inj₂ sp) lt = Equivalence.to (BdFair.ords bf (shown-fair N xo sp) (shown-hung N sp)) lt
      lane-outer-put N xo _ _ _ _ (mkLX _ bf) ((e , x) , inj₁ pl) lt = let sp = src-put N x pl in Equivalence.to (BdFair.ords bf (src-put-fair N xo sp) (src-put-hung N sp)) lt

      lane-outer-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                      → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N xo z z* → PA (OwnPut (oM N) (Put⁺ N)) z z*
      lane-outer-put← N xo _ _ _ _ (mkLX _ bf) (_ , inj₂ sp) lt = Equivalence.from (BdFair.ords bf (shown-fair N xo sp) (shown-hung N sp)) lt
      lane-outer-put← N xo _ _ _ _ (mkLX _ bf) ((e , x) , inj₁ pl) lt = let sp = src-put N x pl in Equivalence.from (BdFair.ords bf (src-put-fair N xo sp) (src-put-hung N sp)) lt

      -- A handed-off end of a lane seen from another, ordered as its
      -- hand-off's row.
      held-ord : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ k z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → (∀ {b u u*} → SFair N xo b u u* → Hung (maps env) N b u u* → Meet b u u* z z*)
               → Clear N xo′ (RS N xo) (laneX (RS* N xo)) → RT N xo′ k end × Hand N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      held-ord N {k = k} {z} {z*} xo xo′ ord C (te , h) =
        subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (lane-φ xo′ te lt))
          (guard-ord {k} {lφ (RC N xo′) k} {z} {z*}
            (subst (λ w → Meet asRow (k ⊕ [ ix 0 ]) w z z*) (hand-φ N xo′ te h) (ord (clear-hand N xo′ C te lt h) (hand-hung N xo′ te lt h))))
        where lt = lane-past N xo′ te

      lane-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                → JP.IL.Between N q a (φo N q) a* z z* → LX N xo z z*
                → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (Lane N q′ a′) (Late′ N)) (φ′ N) z z*
      lane-lane N {z = z} {z*} xo x* mz mz* _ (mkLX _ bf) xo′ ne {k} (e′ , yl′ , un′ , nl′) = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          hang : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
          hang (inj₁ C) =
            [ (λ kk → meet⇔ {k} {φ′ N k} {z} {z*} (proj₁ (BdFair.ords bf (lp-lrow N xo′ (Clear.lane C) y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′) kk) (lane-hung N xo′ y′ ly′ un′ nl′))))
            , held-ord N xo xo′ (BdFair.ords bf) C ]′ (kept-or-held N xo′ y′)
          hang (inj₂ U) = root-row N xo′ (queued-fair N xo xo′ U bf) y′ ly′ un′ nl′

      lane-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                    → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N xo z z*
                    → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (Lane N q′ a′) (Put′ N)) z z*
      lane-lane-put N {z = z} {z*} xo x* mz mz* _ (mkLX ec bf) xo′ ne {k} {l} ((e′ , yl′) , pl) lt = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          hang : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → l ≺ z*
          hang (inj₁ C) = Equivalence.to (BdFair.ords bf (lp-put N xo′ (Clear.lane C) y′ ly′ pl (kept-put N xo′ y′ ly′ pl)) (lane-put-hung N xo′ y′ ly′ pl)) lt
          hang (inj₂ U) = root-put N xo′ ec (queued-fair N xo xo′ U bf) y′ ly′ pl lt

      lane-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} (xo : oM N q (out a)) → oM* N (φo N q) (out a*) → Mark (BdL N q a) z → Mark (BdL* N (φo N q) a*) z*
                     → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N xo z z*
                     → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (Lane N q′ a′) (Put′ N)) z z*
      lane-lane-put← N {z = z} {z*} xo x* mz mz* _ (mkLX ec bf) xo′ ne {k} {l} ((e′ , yl′) , pl) lt = hang (SO.lanes-hang N xo xo′ ne)
        where
          y′ = proj₁ (lane→ N xo′ yl′)
          ly′ = proj₂ (lane→ N xo′ yl′)
          hang : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → k ≺ z
          hang (inj₁ C) = Equivalence.from (BdFair.ords bf (lp-put N xo′ (Clear.lane C) y′ ly′ pl (kept-put N xo′ y′ ly′ pl)) (lane-put-hung N xo′ y′ ly′ pl)) lt
          hang (inj₂ U) = root-put← N xo′ (l-out N xo xo′ U mz) ec (queued-fair N xo xo′ U bf) y′ ly′ pl lt

      ----------------------------------------------------------------------
      -- THE JOIN'S PUT ROWS, SPLIT BY PART: a source skip, a lane's row,
      -- or a hand-off put on its own image.
      PSplit : ℕ → Pos → Pos → Set
      PSplit N k l = (Σ (Ev A) λ e′ → oM N k e′ × Put⁺ N k l) ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × Lane N q a k e′ × Put′ N k l)
                   ⊎ (Σ Pos λ q → Σ A λ a → Σ Pos λ c → oM N q (out a) × Runs N q × Lane N q a c end × ¬ Off N q c × Hand N c × k ≡ c ⊕ [ ix 0 ] × l ≡ φ′ N k)

      part-split : ∀ N {k e l} → Part N k e → Put′ N k l → PSplit N k l
      part-split N (pmark xo) pl                  = ⊥-elim (Rel.flat (Out.rel Os) xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
      part-split N (psrc x₀ _ _) pl               = inj₁ (_ , x₀ , inj₁ pl)
      part-split N (plane {q} {a} xo y ly _ _) pl = inj₂ (inj₁ (q , a , _ , xo , →lane N xo y ly , pl))
      part-split N (phand {c = c} xo y ly r nc h) pl =
        inj₂ (inj₂ (_ , _ , c , xo , r , →lane N xo y ly , nc , h , refl , hand-put N (_ , _ , xo , c , y , ly , h , refl) pl))

      put-split : ∀ N {k e l} → MJ.Jc N k e → Put⁺ N k l → PSplit N k l
      put-split N j (inj₁ pl)               = part-split N (part j) pl
      put-split N _ (inj₂ sp@((r , x) , _)) = inj₁ (pin r , x , inj₂ sp)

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
               → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N) ∪² Shown N) (jbd op N) (jbd* op N) JX
        bcorrX N JX xO xL =
          SubX.restrict {Row = Own (TR (Pd op N)) (Late′ N)} {Row′ = JP.JRow N} {φ = φ′ N} {Puts = OwnPut (TR (Pd op N)) (Put′ N) ∪² Shown N} {Puts′ = JP.JPut N}
                       {Bd = JP.JBd N} {Bd* = JP.JBd* N} row put (bd→ N) (bd← N) (bd*→ N) (bd*← N)
          (MP.CX.corrX JX xO xL)
          where
            module MP = JoinPair.Pair (Lane N) (oM N) (Ended (oM N)) (Runs N) (Off N) (Lane* N) (oM* N) (Ended (oM* N)) (Runs* N) (Off* N) (Hand N) (Hand* N) (BdoM N) (BdL N) (BdoM* N) (BdL* N) (λ _ → ⊥) (λ _ _ → ⊥) (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put⁺ N) (Put⁺ N) (λ _ _ → Put′ N)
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

            put : ∀ {k l} → (OwnPut (TR (Pd op N)) (Put′ N) ∪² Shown N) k l → JP.JPut N k l
            put (inj₁ ((e , x) , pl))       = inj₁ ((e , j→ x) , inj₁ pl)
            put (inj₂ sp@((r , x) , _)) = inj₁ ((pin r , Joining.opin x) , inj₂ sp)

        bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
        bcorr N = Inter.forget (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
                    (fewer (bcorrX N (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt)))
