{-# OPTIONS --guardedness #-}

-- A SEATED JOINER'S ROWS SETTLE ACROSS CUTS (`GenHang.stable`), over any
-- seated joiner whose pair `JoinGen` gives, given what its seating owes
-- beyond (`GenHang.Settles`).
--
-- A row whose image lies before a shallower cut's elaborated hangs is the
-- shallower cut's, imaged alike: a marker or an outer row by the source's
-- record (`rel-pull`); a lane's row by its value's, then by its lane's,
-- the lane seated alike there (`Settles.seat-settle`); a completion and a
-- hand-off as their images (`Settles.done*-agree`, `Settles.hand*-agree`).
-- A placed row likewise, a hand-off's placement its image.

module simultaneous.JoinGenHang where

open import Data.Bool using (T; if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe)
import Data.Maybe as M
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Function using (Equivalence; _⇔_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeEach using (out-agree)
open import simultaneous.TableFlat using (end-agree)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; ⊑-snoc⁺; inside-⊑)
open import denotation.Laws.Modulus using (≼-trans; ≼-≺-≺; ≼-refl; AgreeTo; upto)
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.HorizonJoin using (module JoinBd)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Stable; Steady; PinPull; rel-pull; rel-put-pull; Same)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; ⊑-⊕ˡ; Tab)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat; unpin-pin←)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenPin using (module JoinGenPin)
open JoinBd using (outerB)

module JoinGenHang {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenHang {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; hand-put; lZs; lφ-ˡ)
    open JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (g-each-bd←)
    open JoinGen.GenBase.Pairs.Hangs H using (bd*→; done-src; done-lane)
    open JoinGenPin.GenPin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J using (PinAt; mkPin; pin-at)

    -- Before the elaborated joiner's hangs at a cut.
    CQ : ℕ → Pos → Set
    CQ N z = Cuts.Clear (λ M → TR (Q′ M)) (jbd* op) N z

    clear-≼ : ∀ {N} z w → z ≼ w → CQ N w → CQ N z
    clear-≼ z w h cl bd = ≼-≺-≺ {z} {w} h (cl bd)

    -- Before a lane's elaborated hangs at a cut.
    LClear : ℕ → ∀ {N′} → LaneRec N′ → Pos → Set
    LClear N R z = Cuts.Clear (λ M → TR (tabE (LaneRec.a R) (LaneRec.stE R) M)) (Rel.Bd* (Out.rel (LaneRec.lane R))) N z

    -- Before a lane's plain hangs at a cut, and before those of its
    -- elaborated ones a connect holds.
    LClear₀ : ℕ → ∀ {N′} → LaneRec N′ → Pos → Set
    LClear₀ N R z = Cuts.Clear (λ M → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M)) (Rel.Bd (Out.rel (LaneRec.lane R))) N z

    LHeld : ℕ → ∀ {N′} → LaneRec N′ → Pos → Pos → Set
    LHeld N R r z = Cuts.HeldClear (λ M → TR (tabE (LaneRec.a R) (LaneRec.stE R) M)) (Rel.Bd* (Out.rel (LaneRec.lane R))) N r z

    -- Where a lane's row hangs: at its image, shown, or where placed.
    ZRow : ∀ N {q a} → oM N q (out a) → Pos → Ev B → Pos → Set
    ZRow N xo k e z = (z ≡ Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k × Unpinned e × ¬ RL (RC N xo) k)
                    ⊎ Σ Pos λ l → Σ (lPut (RC N xo) k l) λ lp → z ≡ proj₁ (proj₁ lp)

    -- Two cuts' lane records of one lane: one value, one seat, one
    -- elaborated subscription.
    SeatSame : ∀ {N N′} → LaneRec N → LaneRec N′ → Set
    SeatSame R R′ = LaneRec.a R ≡ LaneRec.a R′ × LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.stE R ≡ LaneRec.stE R′

    -- A value's lane started: its record's rows are the lane's.
    Live : ∀ N {q a} → oM N q (out a) → Set
    Live N xo = ∀ {k e} → TR (LaneRec.tab (RC N xo)) k e → RT N xo k e

    -- A pin's row settled at a cut, its lane uncut at its connect there.
    KeptPulled : ∀ N N′ → Pos → A → Pos → Pos → Pos → Set
    KeptPulled N N′ q a k r l =
      Σ (oM N q (out a)) λ xo → RT N xo k (pin r) × RS N xo ≺ k × Put′ N k l × Runs N q × ¬ Off N q r × (Late′ N′ k → Late′ N k)

    -- WHAT A SEATED JOINER OWES ITS ROWS' SETTLING: its elaborated end
    -- and hand-off decided alike in two cuts agreeing up to them; a
    -- value's image before its lane's elaborated subscription; and a
    -- running, uncut lane row's lane, at a shallower cut before which
    -- where the row hangs lies, running, uncut, clear, seated alike and
    -- started there; and so a pin's lane, uncut at its connect, where the
    -- cut settles both connects, or cut at the pin but not at its connect,
    -- where its placement lies before the cut's hangs.
    record Settles : Set₁ where
      field
        done*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
        hand*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (Hand* N z → Hand* N′ z) × (Hand* N′ z → Hand* N z)
        val-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → RO.φ N q ≼ laneX (RS* N xo)
        seat-settle : ∀ {N N′ q a k e z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
                    → RT N′ xo′ k e → RS N′ xo′ ≺ k → Runs N′ q → ¬ Off N′ q k
                    → ZRow N′ xo′ k e z → laneX (RS* N′ xo′) ≼ z → CQ N z
                    → Runs N q × ¬ Off N q k × LClear N (RC N′ xo′) z × SeatSame (RC N xo) (RC N′ xo′) × Live N xo
                      × OkAt (LaneRec.Sl (RC N′ xo′)) N
        off? : ∀ N q k → Dec (Off N q k)
        kept-pull : ∀ {N N′ q a k r l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
                  → RT N′ xo′ k (pin r) → RS N′ xo′ ≺ k → Runs N′ q → ¬ Off N′ q r → T (inside r k) → Off N′ q k → Put′ N′ k l → CQ N l
                  → KeptPulled N N′ q a k r l
        pin-settle : ∀ {N N′ q a k r l′ r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
                   → RT N′ xo′ k (pin r) → RS N′ xo′ ≺ k → Runs N′ q → ¬ Off N′ q r → T (inside r k)
                   → Rel.Put (Out.rel (LaneRec.lane (RC N′ xo′))) N′ k l′ → TR (LaneRec.tab* (RC N′ xo′)) l′ (pin r*)
                   → Cuts.Clear (λ M → TR (Pd op M)) (jbd op) N r → CQ N r* → Cuts.HeldClear (λ M → TR (Q′ M)) (jbd* op) N r* l′
                   → Σ (oM N q (out a)) λ xo → Runs N q × ¬ Off N q r × LClear₀ N (RC N′ xo′) r × LClear N (RC N′ xo′) r* × LHeld N (RC N′ xo′) r* l′
                     × SeatSame (RC N xo) (RC N′ xo′) × Live N xo × OkAt (LaneRec.Sl (RC N′ xo′)) N

    ----------------------------------------------------------------------
    -- ONE LANE, TWO CUTS: a row of the deeper cut's record, imaged before
    -- the shallower's hangs, is the shallower record's, imaged alike; a
    -- placement likewise.  Over abstract records, matched to one lane.

    row-pull : ∀ {N N′ k e} (R : LaneRec N) (R′ : LaneRec N′) ⦃ o : OkAt (LaneRec.Sl R′) N ⦄ ⦃ o′ : OkAt (LaneRec.Sl R′) N′ ⦄ → SeatSame R R′
             → (∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane R)) M y) → N ≤ N′
             → TR (LaneRec.tab R′) k e → Unpinned e → ¬ RL R′ k → LClear N R′ (Rel.φ (Out.rel (LaneRec.lane R′)) N′ k)
             → TR (LaneRec.tab R) k e × ¬ RL R k × lφ R k ≡ lφ R′ k
    row-pull {N} {N′} {k} {e} R@(laneRec a sa st _ _ _ _ _ _ _ _) R′@(laneRec _ _ _ _ _ _ _ _ _ _ ln′) ⦃ o ⦄ ⦃ o′ ⦄ (refl , refl , refl) sm le y′ un nl lc =
      proj₁ pr , Same.nl→ (sm N k) (proj₁ (proj₂ pr)) ,
      trans (lφ-ˡ R k) (trans (cong₂ _⊕ˡ_ (trans (sym (Same.φ≡ (sm N k))) (proj₁ (proj₂ (proj₂ pr)))) zs≡) (sym (lφ-ˡ R′ k)))
      where
        R₁ = Out.rel ln′
        pr = rel-pull R₁ ⦃ o ⦄ ⦃ o′ ⦄ le y′ un nl lc
        ag : AgreeTo k (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N)) (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′))
        ag = Cuts.Bounded.fwd (Rel.bounded R₁) {N} {k} (proj₂ (proj₂ (proj₂ pr))) le
        zs≡ : lZs R k ≡ lZs R′ k
        zs≡ = cong (λ b → if b then sub (readerR st) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR st) ∷ [])
                (end-agree (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′)
                  (proj₁ (upto ag {k} {end} (≼-refl {k}))) (proj₂ (upto ag {k} {end} (≼-refl {k}))))

    lput-pull : ∀ {N N′ k e₀ l} (R : LaneRec N) (R′ : LaneRec N′) ⦃ o : OkAt (LaneRec.Sl R′) N ⦄ ⦃ o′ : OkAt (LaneRec.Sl R′) N′ ⦄ → SeatSame R R′
              → (∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane R)) M y) → N ≤ N′
              → TR (LaneRec.tab R′) k e₀ → (lp : lPut R′ k l) → LClear N R′ (proj₁ (proj₁ lp))
              → TR (LaneRec.tab R) k e₀ × lPut R k l × (RL R′ k → RL R k)
    lput-pull {N} {N′} {k} {e₀} {l} (laneRec a sa st _ _ _ _ _ _ _ _) (laneRec _ _ _ _ _ _ _ _ _ _ ln′) ⦃ o ⦄ ⦃ o′ ⦄ (refl , refl , refl) sm le y′
              ((l′ , P′ , bnd , fm , e* , r , ne , spin) , ef′ , sk′) lc =
      proj₁ pp , ((l′ , Same.put→ (sm N k) (proj₁ (proj₂ pp)) , bnd , fm , e* , r₀ , ne , λ x → spin (up x)) , trans end≡ ef′ , λ x → sk′ (up x))
      , λ l₀ → Same.lt→ (sm N k) (proj₂ (proj₂ (proj₂ pp)) l₀)
      where
        R₁ = Out.rel ln′
        pp = rel-put-pull R₁ ⦃ o ⦄ ⦃ o′ ⦄ le y′ P′ lc
        ag : AgreeTo k (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N)) (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′))
        ag = Cuts.Bounded.fwd (Rel.bounded R₁) {N} {k} (proj₁ (proj₂ (proj₂ pp))) le
        up : ∀ {e} → TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k e → TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k e
        up {e} = proj₁ (upto ag {k} {e} (≼-refl {k}))
        end≡ : endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k ≡ endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k
        end≡ = end-agree (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′)
                 (proj₁ (upto ag {k} {end} (≼-refl {k}))) (proj₂ (upto ag {k} {end} (≼-refl {k})))
        r₀ = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* R₁) {N} {l′} lc le) {l′} {e*} (≼-refl {l′})) r

    -- A lane's pin settles where both its connects do, placed alike.
    lpin-pull : ∀ {N N′ k r l r* l′} (R : LaneRec N) (R′ : LaneRec N′) ⦃ o : OkAt (LaneRec.Sl R′) N ⦄ ⦃ o′ : OkAt (LaneRec.Sl R′) N′ ⦄ → SeatSame R R′
              → (∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane R)) M y) → N ≤ N′
              → TR (LaneRec.tab R′) k (pin r) → lPut R′ k l → Rel.Put (Out.rel (LaneRec.lane R′)) N′ k l′ → laneX (LaneRec.stE R′) ≼ l′ → l ≡ l′ ⊕ [ ix 0 ]
              → TR (LaneRec.tab* R′) l′ (pin r*) → LClear₀ N R′ r → LClear N R′ r* → LHeld N R′ r* l′
              → TR (LaneRec.tab R) k (pin r) × lPut R k l
    lpin-pull {N} {N′} {k} {r} {l} {r*} {l′} (laneRec a sa st _ _ _ _ _ _ _ _) (laneRec _ _ _ _ _ _ _ _ _ _ ln′) ⦃ o ⦄ ⦃ o′ ⦄ (refl , refl , refl) sm le y′
              (_ , ef′ , _) P′ bnd at yr lc₀ lc hc =
      y , ((l′ , Same.put→ (sm N k) (proj₂ pp) , bnd , inj₂ at , pin r* , r₀ , (λ _ ()) , (λ _ → r* , refl , at)) , trans end≡ ef′ , λ x → inj₂ (r , Rel.func R₁ x y))
      where
        R₁ = Out.rel ln′
        pp = Steady.pin-pull (Rel.steady R₁) ⦃ o ⦄ ⦃ o′ ⦄ le y′ P′ yr lc₀ lc hc
        y = proj₁ pp
        no-end : ∀ {X : Set} {r₁ : Pos} {t : Maybe (Tb.Listed B)} → (∀ {e e′} → TR t k e → TR t k e′ → e ≡ e′) → TR t k (pin r₁) → TR t k end → X
        no-end fn x z with fn x z
        ... | ()
        end≡ : endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k ≡ endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k
        end≡ = end-agree (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′)
                 (no-end (Rel.func R₁) y) (no-end (Rel.func R₁) y′)
        r₀ = proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* R₁) {N} {r*} {l′} lc hc le {l′} (≼-refl {l′})) yr

    module Settled (St : Settles) where
      open Settles St

      ----------------------------------------------------------------------
      -- THE SOURCE'S ROWS.
      src-cl : ∀ {N z} ⦃ _ : OkAt Sp N ⦄ → CQ N z → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N z
      src-cl {N} cl bd = cl (bd*→ N (outerB (g-each-bd← N (SameBd.to (Out.bd-pin* Os) bd))))

      src-at-same : ∀ {N N′ l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N l → srcAt N l ≡ srcAt N′ l
      src-at-same {N} {N′} {l} le cl =
        cong (λ c → if c then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ])
          (out-agree (Tab n s* ρ*s sp* N) (Tab n s* ρ*s sp* N′) (λ {e} y → proj₁ (upto ag {l} {e} (≼-refl {l})) y)
                     (λ {e} y → proj₂ (upto ag {l} {e} (≼-refl {l})) y))
        where ag = Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l} cl le

      mark-⊑ : ∀ N {q a} → oM N q (out a) → RO.φ N q ⊑ φ′ N (q ⊕ [ ix 0 ])
      mark-⊑ N {q} xo = subst (RO.φ N q ⊑_) (sym (mg-φ-mark N xo)) (⊑-trans (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (⊑-snoc⁺ (val* N q)))

      src-⊑ : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RO.φ N k ⊑ φ′ N k
      src-⊑ N {k} x ne u = subst (RO.φ N k ⊑_) (sym (trans (mg-φ-src N x ne u) (srcAt-ˡ N (RO.φ N k)))) (⊑-⊕ˡ (RO.φ N k) (srcZs N (RO.φ N k)))

      src-pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
               → oM N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      src-pull {N} {N′} {k} le x′ ne u nl cl* = x , (λ l → nlo (src-late→ x l)) , φ≡
        where
          clk = src-cl {z = RO.φ N′ k} (clear-≼ (RO.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*)
          pr = rel-pull (Out.rel Os) le x′ u (λ l → nl (src-late← x′ l)) clk
          x = proj₁ pr
          nlo = proj₁ (proj₂ pr)
          φ≡ : φ′ N k ≡ φ′ N′ k
          φ≡ = trans (mg-φ-src N x ne u) (trans (cong (srcAt N) (proj₁ (proj₂ (proj₂ pr))))
                 (trans (src-at-same {l = RO.φ N′ k} le clk) (sym (mg-φ-src N′ x′ ne u))))

      -- A completion settles as its image's does.
      done-via : ∀ {N N′ c z z′} → N ≤ N′ → (MJ.J.Done N c ⇔ MJ*.J.Done N z) → (MJ.J.Done N′ c ⇔ MJ*.J.Done N′ z′) → z ≡ z′ → CQ N z′
               → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-via le e e′ refl cl =
        (λ d′ → Equivalence.from e (proj₂ (done*-agree le cl) (Equivalence.to e′ d′)))
        , (λ d → Equivalence.from e′ (proj₁ (done*-agree le cl) (Equivalence.to e d)))

      done-o : ∀ {N N′ c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N c end → oM N′ c end → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-o {N} {N′} le x x′ eq cl* =
        done-via le (done-src N x) (done-src N′ x′)
          (trans (sym (mg-φ-src N x (λ ()) tt)) (trans eq (mg-φ-src N′ x′ (λ ()) tt)))
          (subst (CQ N) (mg-φ-src N′ x′ (λ ()) tt) cl*)

      ----------------------------------------------------------------------
      -- A LANE'S ROWS: its value settled by the source's record, then its
      -- lane seated alike, then the row by the lane's record.

      LanePulled : ∀ N N′ {q a} → oM N′ q (out a) → Pos → Ev B → Set
      LanePulled N N′ {q} {a} xo′ k e =
        Σ (oM N q (out a)) λ xo → Σ (RT N xo k e) λ _ → Σ (RS N xo ≺ k) λ _
        → ¬ RL (RC N xo) k × lφ (RC N xo) k ≡ lφ (RC N′ xo′) k × Runs N q × ¬ Off N q k

      lane-pull : ∀ {N N′ q a k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → RT N′ xo′ k e → RS N′ xo′ ≺ k
                → Unpinned e → ¬ RL (RC N′ xo′) k → Runs N′ q → ¬ Off N′ q k → CQ N (lφ (RC N′ xo′) k) → LanePulled N N′ xo′ k e
      lane-pull {N} {N′} {q} {a} {k} {e} le xo′ y′ ly′ un nl′ rn′ nc′ cl* =
        xo , lv (proj₁ rp) , subst (_≺ k) (cong (_⊕ [ ix 1 ]) (sym (proj₁ (proj₂ sa)))) ly′ , proj₁ (proj₂ rp) , proj₂ (proj₂ rp) , rn , nc
        where
          R′ = RC N′ xo′
          RL′ = Out.rel (LaneRec.lane R′)
          z = Rel.φ RL′ N′ k
          aφ : laneX (RS* N′ xo′) ≼ z
          aφ = Rel.after-φ RL′ ⦃ rc-ok N′ xo′ ⦄ (rt-tab N′ xo′ y′) un nl′
          clz : CQ N z
          clz = clear-≼ z (lφ R′ k) (⊑-≼ (subst (z ⊑_) (sym (lφ-ˡ R′ k)) (⊑-⊕ˡ z (lZs R′ k)))) cl*
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
                 (src-cl {z = RO.φ N′ q} (clear-≼ (RO.φ N′ q) z (≼-trans {RO.φ N′ q} {laneX (RS* N′ xo′)} {z} (val-sub N′ xo′) aφ) clz))
          xo : oM N q (out a)
          xo = proj₁ pr
          ss = seat-settle le xo xo′ y′ ly′ rn′ nc′ (inj₁ (refl , un , nl′)) aφ clz
          rn = proj₁ ss
          nc = proj₁ (proj₂ ss)
          lc = proj₁ (proj₂ (proj₂ ss))
          sa = proj₁ (proj₂ (proj₂ (proj₂ ss)))
          lv = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ ss))))
          ok< = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ ss))))
          rp = row-pull (RC N xo) R′ ⦃ ok< ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₂ (proj₂ sa))) le (rt-tab N′ xo′ y′) un nl′ lc

      -- A hand-off's lane is handed off alike where its end settles.
      hand-fwd : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
               → RT N xo c end → RT N′ xo′ c end → lφ (RC N xo) c ≡ lφ (RC N′ xo′) c → CQ N (lφ (RC N′ xo′) c) → Hand N′ c → Hand N c
      hand-fwd {N} le xo xo′ y y′ eq cl h′ =
        hand*← N xo y (subst (Hand* N) (sym eq) (proj₂ (hand*-agree le cl) (hand→* _ xo′ y′ h′)))

      hand-back : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
                → RT N xo c end → RT N′ xo′ c end → lφ (RC N xo) c ≡ lφ (RC N′ xo′) c → CQ N (lφ (RC N′ xo′) c) → Hand N c → Hand N′ c
      hand-back {N} {N′} le xo xo′ y y′ eq cl h =
        hand*← N′ xo′ y′ (subst (Hand* N′) eq (proj₁ (hand*-agree le (subst (CQ N) (sym eq) cl)) (hand→* N xo y h)))

      done-l : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
             → (y : RT N xo c end) (y′ : RT N′ xo′ c end) → (ly : RS N xo ≺ c) (ly′ : RS N′ xo′ ≺ c) → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-l {N} {N′} le xo xo′ y y′ ly ly′ eq cl* =
        done-via le (done-lane N xo y ly) (done-lane N′ xo′ y′ ly′)
          (trans (sym (lane-φ xo y ly)) (trans eq (lane-φ xo′ y′ ly′)))
          (subst (CQ N) (lane-φ xo′ y′ ly′) cl*)

      -- A hand-off's row settles where its lane's end does.
      HandPulled : ∀ N N′ {q a} → oM N′ q (out a) → Pos → Set
      HandPulled N N′ {q} {a} xo′ c =
        Σ (oM N q (out a)) λ xo → Σ (RT N xo c end) λ _ → Σ (RS N xo ≺ c) λ _
        → Runs N q × ¬ Off N q c × Hand N c × φ′ N (c ⊕ [ ix 0 ]) ≡ φ′ N′ (c ⊕ [ ix 0 ])

      hand-pull : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → Runs N′ q → (y′ : RT N′ xo′ c end)
                → RS N′ xo′ ≺ c → ¬ Off N′ q c → Hand N′ c → CQ N (φ′ N′ (c ⊕ [ ix 0 ])) → HandPulled N N′ xo′ c
      hand-pull {N} {N′} {c = c} le xo′ rn′ y′ ly′ nc′ h′ cl* =
        xo , y , ly , rn , nc , h , trans (hand-φ N xo y h) (trans (cong (_⊕ [ ix 0 ]) eqL) (sym (hand-φ N′ xo′ y′ h′)))
        where
          R′ = RC N′ xo′
          cl : CQ N (lφ R′ c)
          cl = clear-≼ (lφ R′ c) (φ′ N′ (c ⊕ [ ix 0 ])) (⊑-≼ (subst (lφ R′ c ⊑_) (sym (hand-φ N′ xo′ y′ h′)) (⊑-snoc⁺ (lφ R′ c)))) cl*
          lp = lane-pull le xo′ y′ ly′ tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R′)) N′ ⦃ rc-ok N′ xo′ ⦄) (rt-tab N′ xo′ y′) (λ ())) rn′ nc′ cl
          xo = proj₁ lp
          y = proj₁ (proj₂ lp)
          ly = proj₁ (proj₂ (proj₂ lp))
          eqL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lp))))
          rn = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          nc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          h = hand-fwd le xo xo′ y y′ eqL cl h′

      ----------------------------------------------------------------------
      -- THE ROWS.
      pull-j : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
             → TR (Pd op N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      pull-j {N} {N′} le (Joining.val {q} xo′) _ nl cl* =
        j← (Joining.val xo) tt , mark-late xo
        , trans (mg-φ-mark N xo) (trans (cong (λ z → (z ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 0 ]) (proj₁ (proj₂ (proj₂ pr)))) (sym (mg-φ-mark N′ xo′)))
        where
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
                 (src-cl {z = RO.φ N′ q} (clear-≼ (RO.φ N′ q) (φ′ N′ (q ⊕ [ ix 0 ])) (⊑-≼ (mark-⊑ N′ xo′)) cl*))
          xo = proj₁ pr
      pull-j le (Joining.step x′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl* in j← (Joining.step x) un , nl₀ , eq
      pull-j le (Joining.opin _) () _ _
      pull-j le (Joining.oend x′ d′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl*
        in j← (Joining.oend x (proj₁ (done-o le x x′ eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.opass x′ nd′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) tt nl cl*
        in j← (Joining.opass x (λ d → nd′ (proj₂ (done-o le x x′ eq cl*) d))) un , nl₀ , eq
      pull-j {N} {N′} {k} le (Joining.lane {q} {a} xo′ rn′ yl′ nc′ w) un nl cl* =
        j← (Joining.lane xo rn (→lane N xo y ly) nc w) un , (λ l → nlR (lane-late→ xo y ly l)) , trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly′)))
        where
          y′ = proj₁ (lane→ N′ xo′ yl′)
          ly′ = proj₂ (lane→ N′ xo′ yl′)
          lp = lane-pull le xo′ y′ ly′ un (lane-nl xo′ y′ ly′ nl) rn′ nc′ (subst (CQ N) (lane-φ xo′ y′ ly′) cl*)
          xo = proj₁ lp
          y = proj₁ (proj₂ lp)
          ly = proj₁ (proj₂ (proj₂ lp))
          nlR = proj₁ (proj₂ (proj₂ (proj₂ lp)))
          eqL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lp))))
          rn = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          nc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
      pull-j {N} {N′} {k} le (Joining.lend {q} {a} xo′ rn′ yl′ nc′ nh′ d′) un nl cl* =
        j← (Joining.lend xo rn (→lane N xo y ly) nc (λ h → nh′ (hand-back le xo xo′ y y′ eqL clL h)) (proj₁ (done-l le xo xo′ y y′ ly ly′ eq cl*) d′)) un
        , (λ l → nlR (lane-late→ xo y ly l)) , eq
        where
          y′ = proj₁ (lane→ N′ xo′ yl′)
          ly′ = proj₂ (lane→ N′ xo′ yl′)
          clL = subst (CQ N) (lane-φ xo′ y′ ly′) cl*
          lp = lane-pull le xo′ y′ ly′ un (lane-nl xo′ y′ ly′ nl) rn′ nc′ clL
          xo = proj₁ lp
          y = proj₁ (proj₂ lp)
          ly = proj₁ (proj₂ (proj₂ lp))
          nlR = proj₁ (proj₂ (proj₂ (proj₂ lp)))
          eqL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lp))))
          rn = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          nc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          eq = trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly′)))
      pull-j {N} {N′} {k} le (Joining.lpass {q} {a} xo′ rn′ yl′ nc′ nh′ nd′) un nl cl* =
        j← (Joining.lpass xo rn (→lane N xo y ly) nc (λ h → nh′ (hand-back le xo xo′ y y′ eqL clL h)) (λ d → nd′ (proj₂ (done-l le xo xo′ y y′ ly ly′ eq cl*) d))) un
        , (λ l → nlR (lane-late→ xo y ly l)) , eq
        where
          y′ = proj₁ (lane→ N′ xo′ yl′)
          ly′ = proj₂ (lane→ N′ xo′ yl′)
          clL = subst (CQ N) (lane-φ xo′ y′ ly′) cl*
          lp = lane-pull le xo′ y′ ly′ tt (lane-nl xo′ y′ ly′ nl) rn′ nc′ clL
          xo = proj₁ lp
          y = proj₁ (proj₂ lp)
          ly = proj₁ (proj₂ (proj₂ lp))
          nlR = proj₁ (proj₂ (proj₂ (proj₂ lp)))
          eqL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lp))))
          rn = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          nc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lp)))))
          eq = trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly′)))
      pull-j {N} {N′} le (Joining.hand xo′ rn′ yl′ nc′ h′) un nl cl* =
        let (xo , y , ly , rn , nc , h , eq) = hand-pull le xo′ rn′ (proj₁ (lane→ N′ xo′ yl′)) (proj₂ (lane→ N′ xo′ yl′)) nc′ h′ cl*
        in j← (Joining.hand xo rn (→lane N xo y ly) nc h) tt , hand-late xo y h , eq
      pull-j le (Joining.left _ _ _ _ _) () _ _
      pull-j le (Joining.run () _) _ _ _
      pull-j le (Joining.rend () _ _) _ _ _
      pull-j le (Joining.rpass () _ _) _ _ _
      pull-j le (Joining.rhand () _) _ _ _

      end-skip : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
      end-skip ()

      -- No lane's end is placed.
      end-put : ∀ {N q a c l} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Put′ N c l → ⊥
      end-put {N} xo y ly pl = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) (rt-tab N xo y))) (proj₁ (proj₂ (lane-put→ xo y ly pl)))) tt

      -- A lane's pinned row before its cut is the joiner's.
      left-row : ∀ {N q a k r} (xo : oM N q (out a)) → Runs N q → RT N xo k (pin r) → RS N xo ≺ k → ¬ Off N q r
               → T (inside r k) → TR (Pd op N) k (pin r)
      left-row {N} xo rn y ly nc ins =
        unpin-pin← (srcPins N) (P op N) (tr← (Joining.left xo rn (→lane N xo y ly) nc ins))
          (λ m → held-apart xo y ly (inj₁ (_ , proj₂ (src-pk→ m) , (λ ()))))

      -- A lane's placed row settles where its placement does.
      lane-put-pull : ∀ {N N′ q a k e₀ l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → RT N′ xo′ k e₀ → RS N′ xo′ ≺ k
                    → Runs N′ q → ¬ Off N′ q k → Put′ N′ k l → CQ N l
                    → Σ (oM N q (out a)) λ xo → Σ (RT N xo k e₀) λ _ → Σ (RS N xo ≺ k) λ _ → Put′ N k l × Runs N q × ¬ Off N q k × (Late′ N′ k → Late′ N k)
      lane-put-pull {N} {N′} {q} {a} {k} {e₀} {l} le xo′ y′ ly′ rn′ nc′ pl cl* =
        xo , y , ly , lane-put← xo y ly (proj₁ (proj₂ lpp)) , proj₁ ss , proj₁ (proj₂ ss)
        , (λ l₀ → lane-late← xo y ly (proj₂ (proj₂ lpp) (lane-late→ xo′ y′ ly′ l₀)))
        where
          R′ = RC N′ xo′
          lp′ = lane-put→ xo′ y′ ly′ pl
          l′ : Pos
          l′ = proj₁ (proj₁ lp′)
          P′ = proj₁ (proj₂ (proj₁ lp′))
          bnd : laneX (RS* N′ xo′) ≼ l′
          bnd = proj₁ (proj₂ (proj₂ (proj₁ lp′)))
          fm = proj₁ (proj₂ (proj₂ (proj₂ (proj₁ lp′))))
          step : ∀ {x} → l ≡ l′ ⊕ [ x ] → l′ ≼ l
          step e = subst (l′ ≼_) (sym e) (⊑-≼ (⊑-snoc⁺ l′))
          up≼ : (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE R′)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l′ ≼ l
          up≼ (inj₁ e) = step e
          up≼ (inj₂ e) = step e
          cl′ : CQ N l′
          cl′ = clear-≼ l′ l (up≼ fm) cl*
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
                 (src-cl {z = RO.φ N′ q} (clear-≼ (RO.φ N′ q) l′ (≼-trans {RO.φ N′ q} {laneX (RS* N′ xo′)} {l′} (val-sub N′ xo′) bnd) cl′))
          xo : oM N q (out a)
          xo = proj₁ pr
          ss = seat-settle le xo xo′ y′ ly′ rn′ nc′ (inj₂ (l , lp′ , refl)) bnd cl′
          sa = proj₁ (proj₂ (proj₂ (proj₂ ss)))
          lpp = lput-pull (RC N xo) R′ ⦃ proj₂ (proj₂ (proj₂ (proj₂ (proj₂ ss)))) ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₂ (proj₂ sa))) le
                  (rt-tab N′ xo′ y′) lp′ (proj₁ (proj₂ (proj₂ ss)))
          y : RT N xo k e₀
          y = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ ss)))) (proj₁ lpp)
          ly : RS N xo ≺ k
          ly = subst (_≺ k) (cong (_⊕ [ ix 1 ]) (sym (proj₁ (proj₂ sa)))) ly′

      put-j : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → TR (Pd op N′) k e → Put′ N′ k l → CQ N l
            → Σ (Ev B) (λ e′ → TR (Pd op N) k e′) × Put′ N k l × (Late′ N′ k → Late′ N k)
      put-j {N′ = N′} le (Joining.val xo′) _ pl _ = ⊥-elim (RO.flat xo′ (proj₁ (proj₂ (outer-put N′ (inj₂ (_ , _ , xo′ , refl)) pl))))
      put-j {N} {N′} {k} {l = l} le (Joining.step x′) _ pl cl* =
        let (l′ , x₁ , pu , eq , (e′ , r′)) = src-put N′ x′ pl
            clr = src-cl {z = l′} (clear-≼ l′ l (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N′ l′))) (⊑-⊕ˡ l′ (srcZs N′ l′)))) cl*)
            (x , pu₀ , _ , ll) = rel-put-pull (Out.rel Os) le x₁ pu clr
            r = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l′} clr le) {l′} {e′} (≼-refl {l′})) r′
        in (skip , j← (Joining.step x) tt) , subst (Put′ N k) (trans (src-at-same {l = l′} le clr) (sym eq)) (src-put← x pu₀ r) , (λ l₀ → src-late← x (ll (src-late→ x′ l₀)))
      put-j le (Joining.opin x′) x _ _ = ⊥-elim (no-opin x x′)
      put-j {N′ = N′} le (Joining.oend x′ _) _ pl _ = ⊥-elim (end-skip (RO.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N′ = N′} le (Joining.opass x′ _) _ pl _ = ⊥-elim (end-skip (RO.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N} {N′} {k} le (Joining.lane xo′ rn′ yl′ nc′ w) _ pl cl* =
        let (xo , y , ly , pu , rn , nc , ll) = lane-put-pull le xo′ (proj₁ (lane→ N′ xo′ yl′)) (proj₂ (lane→ N′ xo′ yl′)) rn′ nc′ pl cl*
        in (_ , lane-row xo rn y ly nc w) , pu , ll
      put-j {N′ = N′} le (Joining.lend xo′ _ yl′ _ _ _) _ pl _ = ⊥-elim (end-put xo′ (proj₁ (lane→ N′ xo′ yl′)) (proj₂ (lane→ N′ xo′ yl′)) pl)
      put-j {N′ = N′} le (Joining.lpass xo′ _ yl′ _ _ _) _ pl _ = ⊥-elim (end-put xo′ (proj₁ (lane→ N′ xo′ yl′)) (proj₂ (lane→ N′ xo′ yl′)) pl)
      put-j {N} {N′} {k} {l = l} le (Joining.left {q} {a} {r = r} xo′ rn′ yl′ nc′ ins) _ pl cl* = at (kept (off? N′ q k))
        where
          y′ = proj₁ (lane→ N′ xo′ yl′)
          ly′ = proj₂ (lane→ N′ xo′ yl′)
          kept : Dec (Off N′ q k) → KeptPulled N N′ q a k r l
          kept (no nck) =
            let (xo , y , ly , pu , rn , nc , ll) = lane-put-pull le xo′ y′ ly′ rn′ nck pl cl*
            in xo , y , ly , pu , rn , (λ o → nc (off-up N o (⊑-≼ (inside-⊑ r k ins)))) , ll
          kept (yes ck) = kept-pull le xo′ y′ ly′ rn′ nc′ ins ck pl cl*
          at : KeptPulled N N′ q a k r l → Σ (Ev B) (λ e′ → TR (Pd op N) k e′) × Put′ N k l × (Late′ N′ k → Late′ N k)
          at (xo , y , ly , pu , rn , nc , ll) = (_ , left-row xo rn y ly nc ins) , pu , ll
      put-j {N} {N′} {l = l} le (Joining.hand {c = c} xo′ rn′ yl′ nc′ h′) _ pl cl* =
        (skip , j← (Joining.hand xo rn (→lane N xo y ly) nc h) tt)
        , subst (putAt N (c ⊕ [ ix 0 ]) l) (sym (hand-unheld N xo y h))
            (inj₂ (subst (λ w → T (M.is-just w)) (sym (hand-above N xo y h)) tt , (skip , tr← (Joining.hand xo rn (→lane N xo y ly) nc h)) , trans eqh (sym eq)))
        , (λ l₀ → ⊥-elim (hand-late xo′ y′ h′ l₀))
        where
          y′ = proj₁ (lane→ N′ xo′ yl′)
          ly′ = proj₂ (lane→ N′ xo′ yl′)
          eqh : l ≡ φ′ N′ (c ⊕ [ ix 0 ])
          eqh = hand-put N′ (_ , _ , xo′ , c , y′ , ly′ , h′ , refl) pl
          hp = hand-pull le xo′ rn′ y′ ly′ nc′ h′ (subst (CQ N) eqh cl*)
          xo = proj₁ hp
          y = proj₁ (proj₂ hp)
          ly = proj₁ (proj₂ (proj₂ hp))
          rn = proj₁ (proj₂ (proj₂ (proj₂ hp)))
          nc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ hp))))
          h = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ hp)))))
          eq = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ hp)))))
      put-j le (Joining.run () _) _ _ _
      put-j le (Joining.rend () _ _) _ _ _
      put-j le (Joining.rpass () _ _) _ _ _
      put-j le (Joining.rhand () _) _ _ _

      -- A PIN OF THE JOINER PLACED ON AN ELABORATED PIN whose connect the
      -- shallower cut settles is the shallower cut's, placed there: its
      -- lane's, by the lane's record.
      pin-j : PinPull Sp (λ N → TR (Pd op N)) (λ N → TR (Q′ N)) Put′ (jbd op) (jbd* op)
      pin-j {N} {N′} {k} {r} {l} {r*} le x pl yq cp cq hc = go (pin-at N′ x pl yq)
        where
          go : PinAt N′ k r l r* → TR (Pd op N) k (pin r) × Put′ N k l
          go (mkPin xo′ y′ ly′ rn′ nr′ ins lp l′ P′ bnd yr at) =
            left-row xo rn (lv (proj₁ q)) ly nr ins , lane-put← xo (lv (proj₁ q)) ly (proj₂ q)
            where
              l′≼ : l′ ≼ l
              l′≼ = subst (l′ ≼_) (sym at) (⊑-≼ (⊑-snoc⁺ l′))
              ss = pin-settle le xo′ y′ ly′ rn′ nr′ ins P′ yr cp cq (λ {b} bd → ≼-≺-≺ {l′} {l} {b} l′≼ (hc bd))
              xo = proj₁ ss
              rn = proj₁ (proj₂ ss)
              nr = proj₁ (proj₂ (proj₂ ss))
              t₁ = proj₂ (proj₂ (proj₂ ss))
              t₂ = proj₂ (proj₂ (proj₂ t₁))
              sa = proj₁ t₂
              lv = proj₁ (proj₂ t₂)
              q = lpin-pull (RC N xo) (RC N′ xo′) ⦃ proj₂ (proj₂ t₂) ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₂ (proj₂ sa))) le
                    (rt-tab N′ xo′ y′) lp P′ bnd at yr (proj₁ t₁) (proj₁ (proj₂ t₁)) (proj₁ (proj₂ (proj₂ t₁)))
              ly : RS N xo ≺ k
              ly = subst (_≺ k) (cong (_⊕ [ ix 1 ]) (sym (proj₁ (proj₂ sa)))) ly′

      stable : Stable Sp (λ N → TR (Pd op N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      stable = record
        { pull     = λ le x un nl cl* → pull-j le (j→ x) un nl cl*
        ; put-pull = λ le x pl cl* → put-j le (j→ x) x pl cl*
        ; pin-pull = pin-j }
