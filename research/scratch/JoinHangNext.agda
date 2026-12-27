{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S ROWS SETTLE ACROSS CUTS, WITH NO HANG MATCHED TO
-- ANOTHER: `simultaneous.JoinGenHang`, reading of its parts' records their
-- rows' stability alone, never that a row before the elaborated hangs is
-- before the plain ones.
--
-- Where that was read, two cuts were made to agree at a lane's row to
-- decide its end alike; the row pulled keeps its event (`PutSame`), and a
-- position lists one event, which decides it.
--
-- Asked of the parts: that a pulled placement keeps its event (`sameO`,
-- `sameL`); the joiner then keeps its own (`put-same`).
module scratch.JoinHangNext where

open import Data.Bool using (T; if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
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
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; ⊑-snoc⁺; inside-⊑)
open import denotation.Laws.Modulus using (≼-trans; ≼-≺-≺; ≼-refl; upto)
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.HorizonJoin using (module JoinBd)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Stable; PinPull; Same)
open import simultaneous.TableFlat using (end-agree)
open import scratch.NextRow using (PutSame)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; _⊕ˡ_; ⊑-⊕ˡ; Tab)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; Out)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat; unpin-pin←)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenPin using (module JoinGenPin)
open import simultaneous.JoinGenCut using (module JoinGenCut)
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
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; hand-put; lZs; lφ-ˡ)
    open JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (g-each-bd←)
    open JoinGen.GenBase.Pairs.Hangs H using (bd*→; done-src; done-lane)
    open JoinGenPin.GenPin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J using (PinAt; mkPin; pin-at)
    open JoinGenCut.GenCut n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (row-pull; lput-pull)

    module Settled (St : Settles) (sameO : PutSame (Out.rel Os)) (sameL : ∀ {M} (R : LaneRec M) → PutSame (Out.rel (LaneRec.lane R))) where
      open Settles St

      ----------------------------------------------------------------------
      -- ONE LANE, TWO CUTS: a row of the deeper cut's record, imaged before
      -- the shallower's hangs, is the shallower record's, imaged alike; a
      -- placement likewise.  The row is one event at both cuts, so an end
      -- at both or neither.
      row-pull : ∀ {N N′ k e} (R : LaneRec N) (R′ : LaneRec N′) ⦃ o : OkAt (LaneRec.Sl R′) N ⦄ ⦃ o′ : OkAt (LaneRec.Sl R′) N′ ⦄ → SeatSame R R′
               → (∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane R)) M y) → N ≤ N′
               → TR (LaneRec.tab R′) k e → Unpinned e → ¬ RL R′ k → LClear N R′ (Rel.φ (Out.rel (LaneRec.lane R′)) N′ k)
               → TR (LaneRec.tab R) k e × ¬ RL R k × lφ R k ≡ lφ R′ k
      row-pull {N} {N′} {k} {e} R@(laneRec a sa st _ _ _ _ _ _ _ _) R′@(laneRec _ _ _ _ _ _ _ _ _ _ ln′) ⦃ o ⦄ ⦃ o′ ⦄ (refl , refl , refl) sm le y′ un nl lc =
        proj₁ pr , Same.nl→ (sm N k) (proj₁ (proj₂ pr)) ,
        trans (lφ-ˡ R k) (trans (cong₂ _⊕ˡ_ (trans (sym (Same.φ≡ (sm N k))) (proj₂ (proj₂ pr))) zs≡) (sym (lφ-ˡ R′ k)))
        where
          R₁ = Out.rel ln′
          pr = Stable.pull (Rel.stable R₁) ⦃ o ⦄ ⦃ o′ ⦄ le y′ un nl lc
          zs≡ : lZs R k ≡ lZs R′ k
          zs≡ = cong (λ b → if b then sub (readerR st) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR st) ∷ [])
                  (end-agree (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′)
                    (λ z → subst (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k) (Rel.func R₁ (proj₁ pr) z) y′)
                    (λ z′ → subst (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k) (Rel.func R₁ y′ z′) (proj₁ pr)))

      lput-pull : ∀ {N N′ k e₀ l} (R : LaneRec N) (R′ : LaneRec N′) ⦃ o : OkAt (LaneRec.Sl R′) N ⦄ ⦃ o′ : OkAt (LaneRec.Sl R′) N′ ⦄ → SeatSame R R′
                → (∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane R)) M y) → N ≤ N′
                → TR (LaneRec.tab R′) k e₀ → (lp : lPut R′ k l) → LClear N R′ (proj₁ (proj₁ lp))
                → TR (LaneRec.tab R) k e₀ × lPut R k l × (RL R′ k → RL R k)
      lput-pull {N} {N′} {k} {e₀} {l} (laneRec a sa st _ _ _ _ _ _ _ _) R′@(laneRec _ _ _ _ _ _ _ _ _ _ ln′) ⦃ o ⦄ ⦃ o′ ⦄ (refl , refl , refl) sm le y′
                ((l′ , P′ , bnd , fm , e* , r , ne , spin) , ef′ , sk′) lc =
        x₀ , ((l′ , Same.put→ (sm N k) (proj₁ (proj₂ pp)) , bnd , fm , e* , r₀ , ne , λ x → spin (up x)) , trans end≡ ef′ , λ x → sk′ (up x))
        , λ l₀ → Same.lt→ (sm N k) (proj₂ (proj₂ pp) l₀)
        where
          R₁ = Out.rel ln′
          pp = Stable.put-pull (Rel.stable R₁) ⦃ o ⦄ ⦃ o′ ⦄ le y′ P′ lc
          x₀ : TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k e₀
          x₀ = sameL R′ ⦃ o ⦄ ⦃ o′ ⦄ le y′ P′ lc
          up : ∀ {e} → TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k e → TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k e
          up z = subst (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k) (Rel.func R₁ x₀ z) y′
          end≡ : endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k ≡ endAt (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) k
          end≡ = end-agree (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N′) (up {end})
                   (λ z′ → subst (TR (Tab n (f a) ρ (sa ⊕ [ ix 1 ]) N) k) (Rel.func R₁ y′ z′) x₀)
          r₀ = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* R₁) {N} {l′} lc le) {l′} {e*} (≼-refl {l′})) r

      ----------------------------------------------------------------------
      -- THE SOURCE'S ROWS.
      src-cl : ∀ {N z} ⦃ _ : OkAt Sp N ⦄ → CQ N z → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N z
      src-cl {N} cl bd = cl (bd*→ N (outerB (g-each-bd← N bd)))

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
          pr = Stable.pull (Rel.stable (Out.rel Os)) le x′ u (λ l → nl (src-late← x′ l)) clk
          x = proj₁ pr
          nlo = proj₁ (proj₂ pr)
          φ≡ : φ′ N k ≡ φ′ N′ k
          φ≡ = trans (mg-φ-src N x ne u) (trans (cong (srcAt N) (proj₂ (proj₂ pr)))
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
          pr = Stable.pull (Rel.stable (Out.rel Os)) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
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
          rp = row-pull (RC N xo) R′ ⦃ ok< ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₁ (proj₂ sa)) (proj₂ (proj₂ sa))) le (rt-tab N′ xo′ y′) un nl′ lc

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
        , trans (mg-φ-mark N xo) (trans (cong (λ z → (z ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 0 ]) (proj₂ (proj₂ pr))) (sym (mg-φ-mark N′ xo′)))
        where
          pr = Stable.pull (Rel.stable (Out.rel Os)) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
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
          pr = Stable.pull (Rel.stable (Out.rel Os)) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
                 (src-cl {z = RO.φ N′ q} (clear-≼ (RO.φ N′ q) l′ (≼-trans {RO.φ N′ q} {laneX (RS* N′ xo′)} {l′} (val-sub N′ xo′) bnd) cl′))
          xo : oM N q (out a)
          xo = proj₁ pr
          ss = seat-settle le xo xo′ y′ ly′ rn′ nc′ (inj₂ (l , lp′ , refl)) bnd cl′
          sa = proj₁ (proj₂ (proj₂ (proj₂ ss)))
          lpp = lput-pull (RC N xo) R′ ⦃ proj₂ (proj₂ (proj₂ (proj₂ (proj₂ ss)))) ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₁ (proj₂ sa)) (proj₂ (proj₂ sa))) le
                  (rt-tab N′ xo′ y′) lp′ (proj₁ (proj₂ (proj₂ ss)))
          y : RT N xo k e₀
          y = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ ss)))) (proj₁ lpp)
          ly : RS N xo ≺ k
          ly = subst (_≺ k) (cong (_⊕ [ ix 1 ]) (sym (proj₁ (proj₂ sa)))) ly′

      put-j : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → TR (Pd op N′) k e → Put′ N′ k l → CQ N l
            → TR (Pd op N) k e × Put′ N k l × (Late′ N′ k → Late′ N k)
      put-j {N′ = N′} le (Joining.val xo′) _ pl _ = ⊥-elim (RO.flat xo′ (proj₁ (proj₂ (outer-put N′ (inj₂ (_ , _ , xo′ , refl)) pl))))
      put-j {N} {N′} {k} {l = l} le (Joining.step x′) _ pl cl* =
        let (l′ , x₁ , pu , eq , (e′ , r′)) = src-put N′ x′ pl
            clr = src-cl {z = l′} (clear-≼ l′ l (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N′ l′))) (⊑-⊕ˡ l′ (srcZs N′ l′)))) cl*)
            x = sameO le x₁ pu clr
            (_ , pu₀ , ll) = Stable.put-pull (Rel.stable (Out.rel Os)) le x₁ pu clr
            r = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l′} clr le) {l′} {e′} (≼-refl {l′})) r′
        in j← (Joining.step x) tt , subst (Put′ N k) (trans (src-at-same {l = l′} le clr) (sym eq)) (src-put← x pu₀ r) , (λ l₀ → src-late← x (ll (src-late→ x′ l₀)))
      put-j le (Joining.opin x′) x _ _ = ⊥-elim (no-opin x x′)
      put-j {N′ = N′} le (Joining.oend x′ _) _ pl _ = ⊥-elim (end-skip (RO.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N′ = N′} le (Joining.opass x′ _) _ pl _ = ⊥-elim (end-skip (RO.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N} {N′} {k} le (Joining.lane xo′ rn′ yl′ nc′ w) _ pl cl* =
        let (xo , y , ly , pu , rn , nc , ll) = lane-put-pull le xo′ (proj₁ (lane→ N′ xo′ yl′)) (proj₂ (lane→ N′ xo′ yl′)) rn′ nc′ pl cl*
        in lane-row xo rn y ly nc w , pu , ll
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
          at : KeptPulled N N′ q a k r l → TR (Pd op N) k (pin r) × Put′ N k l × (Late′ N′ k → Late′ N k)
          at (xo , y , ly , pu , rn , nc , ll) = left-row xo rn y ly nc ins , pu , ll
      put-j {N} {N′} {l = l} le (Joining.hand {c = c} xo′ rn′ yl′ nc′ h′) _ pl cl* =
        j← (Joining.hand xo rn (→lane N xo y ly) nc h) tt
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
              q = lpin-pull (RC N xo) (RC N′ xo′) ⦃ proj₂ (proj₂ t₂) ⦄ ⦃ rc-ok N′ xo′ ⦄ sa (lane-same xo xo′ (proj₁ (proj₂ sa)) (proj₂ (proj₂ sa))) le
                    (rt-tab N′ xo′ y′) lp P′ bnd at yr (proj₁ t₁) (proj₁ (proj₂ t₁)) (proj₁ (proj₂ (proj₂ t₁)))
              ly : RS N xo ≺ k
              ly = subst (_≺ k) (cong (_⊕ [ ix 1 ]) (sym (proj₁ (proj₂ sa)))) ly′

      stable : Stable Sp (λ N → TR (Pd op N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      stable = record
        { pull     = λ le x un nl cl* → pull-j le (j→ x) un nl cl*
        ; put-pull = λ le x pl cl* → let (x₀ , r) = put-j le (j→ x) x pl cl* in (_ , x₀) , r
        ; pin-pull = pin-j }

      -- THE JOINER'S PULLED PLACEMENT KEEPS ITS EVENT.
      put-same : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (Pd op N′) k e → Put′ N′ k l → CQ N l → TR (Pd op N) k e
      put-same le x pl cl* = proj₁ (put-j le (j→ x) x pl cl*)
