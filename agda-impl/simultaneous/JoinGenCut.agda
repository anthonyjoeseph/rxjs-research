{-# OPTIONS --guardedness #-}

-- WHAT A SEATED JOINER OWES ITS ROWS' SETTLING ACROSS CUTS
-- (`GenCut.Settles`), and one lane's rows read at two cuts
-- (`GenCut.row-pull`, `GenCut.lput-pull`, `GenCut.lpin-pull`): what
-- depends on the seating and the joiner alone, not on its seat order.

module simultaneous.JoinGenCut where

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
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat; unpin-pin←)
open import simultaneous.LaneCorr using (module LaneCorr)

module JoinGenCut {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenCut {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)

    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lZs; lφ-ˡ)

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
