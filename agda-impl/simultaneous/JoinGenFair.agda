{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S ROWS AMONG THE LANES (`GenFair`): whatever subscribes
-- under a live row of the joiner is seated, sees the joiner's other rows
-- as another part's, and what made each put's instant; the joiner's puts
-- against a creator, its pins' connects against its own rows, and its
-- boundaries' pairs seen as creators.
--
-- Each fact is a part's.  Under a row of the source's, the source's other
-- rows are its record's, and every lane is another part of what
-- subscribes there; under a lane's row, the lane's other rows are its
-- record's, and the rest are fair to the lane's subscription, which
-- orders every pair fair to it against its rows.  A lane seated under
-- another's end is the one the end's record sees, from under any other of
-- its rows, and from under the end's hand-off by the seating
-- (`Rests.hand-back`).

module simultaneous.JoinGenFair where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_; _≟ᵖ_; cascade)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; _≼_; out; end)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊑-snoc⁺; nest⁼)
open import denotation.Laws.Modulus using (≼-≺-≺; ≼-trans)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.SrcSeen using (fewer)
open import simultaneous.TablePos using (asRow; asPut; asRoot; Ren; _⊕ˡ_; ⊑-⊕ˡ; ⊕ˡ-++; inst-ˡ)
open import simultaneous.PosDown using (walk-r; walk₂; past-dn; bh-btw)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (Prior; EnvCut; LinkedOn; Fair; Good; good; there′; back; Seated; roots; BdFair; bdFair; fair-ext; abroad; beyond)
open import simultaneous.TableEnv using (RestAt; EnvR; EnvTo; EnvFrom; maps; lw; lw*; Out; World)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeCorr using (dec; skip-out; module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenPin using (module JoinGenPin)
open import simultaneous.JoinGenRest using (module JoinGenRest)
open import simultaneous.MergeOrd using (module MergeOrd)

module JoinGenFair {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenFair {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (Clear; module Clear; module SrcClear; Under; under₁; under⁺; mkBehind; LKeep; step-good; lput-end; SFair; LParts; lZs; lφ-ext; lzs-sub; kept-row; kept-put; end-nl; lane-see; behind-see; behind-fair; end-sib; clear-map; clear-hand;
      srcZs; srcAt-ˡ; SrcPut; src-put; hand-put; Base; base; Kind; obase; base-one; outer-fair)
    open JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (module Hold; module Pairs)
    open Pairs Hd using (OX; mkOX; LX; mkLX; queued-fair; module PairBy)
    open JoinGenRest.GenRest n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H using (Ψ; JParts; LRow; Rests; module Rests; module Ordered)

    module By (Rs : Rests) where
      open Rests Rs
      open Ordered Rs using (φL; nlv; lane-img; hand-img; sameL; not-hand; handAt; fair-src; tw-hand; mark-put; LPut; lput; module Asm; bse; SParts; sb-of; spt-of; lr-of;
        lpt-of; hr-of; lanes-asm)
      open MergeOrd.SeatOrdBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (end-pin; under-pin)
      open JoinGenPin.GenPin n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J using (PinAt; mkPin; pin-at)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))
      module Hd = Hold Hd

      -- A value's marker, imaged under its value's image.
      mark-img : ∀ N {b a} → oM N b (out a) → φ′ N (b ⊕ [ ix 0 ]) ≡ RO.φ N b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])
      mark-img N xb = mg-φ-mark N xb

      src-img : ∀ N {b e} → oM N b e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → φ′ N b ≡ RO.φ N b ⊕ˡ srcZs N (RO.φ N b)
      src-img N {b} x ne un = trans (mg-φ-src N x ne un) (srcAt-ˡ N (RO.φ N b))

      ----------------------------------------------------------------------
      -- UNDER ANY LIVE ROW: what holds under every live row of the source's
      -- and of each lane's.
      under-row : ∀ N ⦃ _ : OkAt Sp N ⦄ (P : Pos → Pos → Set₁)
                → (∀ {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ l ls l* ls* → P (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*)))
                → (∀ {q a k e₀} (xo : oM N q (out a)) → RT N xo k e₀ → Unpinned e₀ → ¬ RL (RC N xo) k → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φL (RC N xo) k ⊕ˡ (l* ∷ ls*)))
                → ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φ′ N k ⊕ˡ (l* ∷ ls*))
      under-row N P S L {k} x un nl = by (part (j→ x))
        where
          by : Part N k _ → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φ′ N k ⊕ˡ (l* ∷ ls*))
          by (pmark xb)                 = walk₂ P (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mark-img N xb) (S xb tt (nlv N xb))
          by (psrc x₀ ne u₀)            = walk₂ P [] (srcZs N (RO.φ N k)) refl (src-img N x₀ ne (u₀ un)) (S x₀ (u₀ un) (λ l → nl (src-late← x₀ l)))
          by (plane xo y ly ee _)       = walk₂ P [] (lZs (RC N xo) k) refl (lane-img N xo y ly) (L xo y (unp₀ ee un) (lane-nl xo y ly nl))
          by (phand {c = c} xo y ly _ _ h) = walk₂ P (ix 0 ∷ []) (lZs (RC N xo) c ++ ix 0 ∷ []) refl (hand-img N xo y h) (L xo y tt (end-nl N xo y ly))

      j-own-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
      j-own-seat N = under-row N (Seated Ψ ρ N) (SR.own-seat N) (λ xo y → RL′.own-seat (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y))

      ----------------------------------------------------------------------
      -- SEEN FROM UNDER A LANE'S ROW (`lane-see`): the row as the joiner
      -- images it, and a hand-off's.
      row-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → Unpinned e → ¬ Late′ N y → ∀ {b u u*} → SFair N xo b u u*
              → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) b u u*
      row-see N {y = y} xo z lz un nl {b} {u} {u*} F l ls =
        walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* b u u*) (lZs (RC N xo) y) (lane-img N xo z lz) (lane-see N xo z un (lane-nl xo z lz nl) F l ls)

      hand-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → ∀ {b u u*} → SFair N xo b u u*
               → ∀ l ls l* ls* → Fair Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) b u u*
      hand-see N {c = c} xo z lz h {b} {u} {u*} F l ls =
        walk-r (λ w* → Fair Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) w* b u u*) (lZs (RC N xo) c ++ ix 0 ∷ []) (hand-img N xo z h)
          (lane-see N xo z tt (end-nl N xo z lz) F (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- A LANE'S OTHER ROWS, seen from under one, and from under a hand-off.
      row-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → Unpinned e → ¬ Late′ N y
              → ∀ l ls l* ls* → LParts N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      row-own N {y = y} xo z lz un nl l ls =
        walk-r (λ w* → LParts N xo (y ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ y)) (lZs (RC N xo) y) (lane-img N xo z lz)
          (RL′.fair-below (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) un (lane-nl xo z lz nl) l ls)

      hand-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
               → ∀ l ls l* ls* → LParts N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
      hand-own N {c = c} xo z lz h l ls =
        walk-r (λ w* → LParts N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ c)) (lZs (RC N xo) c ++ ix 0 ∷ []) (hand-img N xo z h)
          (RL′.fair-below (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) tt (end-nl N xo z lz) (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- And seated there.
      row-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → Unpinned e → ¬ Late′ N y
               → ∀ l ls l* ls* → Seated Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
      row-seat N {y = y} xo z lz un nl l ls =
        walk-r (Seated Ψ ρ N (y ⊕ˡ (l ∷ ls))) (lZs (RC N xo) y) (lane-img N xo z lz)
          (RL′.own-seat (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) un (lane-nl xo z lz nl) l ls)

      hand-seat : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
                → ∀ l ls l* ls* → Seated Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      hand-seat N {c = c} xo z lz h l ls =
        walk-r (Seated Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls))) (lZs (RC N xo) c ++ ix 0 ∷ []) (hand-img N xo z h)
          (RL′.own-seat (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) tt (end-nl N xo z lz) (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- A LANE SEEN FROM UNDER A ROW OF ANOTHER PART: each another part's
      -- from the other.

      LGood : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
      LGood N xo w w* = Good Ψ ρ N (RS N xo) (laneX (RS* N xo)) w w*

      src-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b e} (xo : oM N q (out a)) → oM N b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late N b
               → ∀ l ls l* ls* → LGood N xo (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*))
      src-good N xo x nv un nl l ls l* ls* =
        good (SrcClear.rows (SO.src-clear N xo) (l ∷ ls) (l* ∷ ls*) x un nv nl) (src-back N xo x nv un nl l ls l* ls*)
          (abroad (SR.own-seat N x un nl l ls l* ls*))

      mark-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} (xo : oM N q (out a)) → oM N b (out a′)
                → ∀ l ls l* ls* → LGood N xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      mark-good N {b = b} xo xb l ls l* ls* =
        good (subst (λ z → SFair N xo asRow ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark N xb))
               (SrcClear.marks (SO.src-clear N xo) (l ∷ ls) (l* ∷ ls*) xb))
          (mark-back N xo xb l ls l* ls*)
          (abroad (subst (λ z → Seated Ψ ρ N ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*))) (sym (mark-img N xb))
            (SR.own-seat N xb tt (nlv N xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))))

      -- A lane queued under another's end, from under any row of that
      -- lane's and from under a hand-off of its.
      under-good-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ y e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo xo′
                     → RT N xo′ y e → RS N xo′ ≺ y → (e ≡ end → ¬ Hand N y) → Unpinned e → ¬ Late′ N y
                     → ∀ l ls l* ls* → LGood N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))
      under-good-row N xo xo′ (under⁺ {xo₁ = xo₁} B U) y ly nh un nl l ls l* ls* = step-good N B (under-good-row N xo₁ xo′ U y ly nh un nl l ls l* ls*)
      under-good-row N xo xo′ (under₁ B@(mkBehind c yc lc hc e ls₀* e*)) y ly nh un nl l ls l* ls* =
        good (lr-of N xo′ (Clear.lane (behind-fair N B)) y ly un nl (kept-row N xo′ y nh) (l ∷ ls) (l* ∷ ls*))
          (subst₂ (Fair Ψ ρ N _ _ asRow) (sym e) (sym (trans e* (lφ-ext (RC N xo′) c (ix 1 ∷ ls₀*))))
            (proj₁ (row-own N xo′ y ly un nl l ls l* ls*) (ix 1 ∷ []) (sub (readerR (RS* N xo′)) ∷ (proj₁ (lzs-sub (RC N xo′) c) ++ (ix 1 ∷ ls₀*)))
              (rt-tab N xo′ yc) tt (end-nl N xo′ yc lc) (not-hand N xo′ y nh yc hc)))
          (abroad (row-seat N xo′ y ly un nl l ls l* ls*))

      under-good-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo xo′
                      → RT N xo′ c end → RS N xo′ ≺ c → Hand N c
                      → ∀ l ls l* ls* → LGood N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      under-good-hand N xo xo′ (under⁺ {xo₁ = xo₁} B U) y ly h l ls l* ls* = step-good N B (under-good-hand N xo₁ xo′ U y ly h l ls l* ls*)
      under-good-hand N {c = c} xo xo′ (under₁ B@(mkBehind c₀ yc lc _ e ls₀* e*)) y ly h l ls l* ls* =
        good (fair-ext {u = c ⊕ [ ix 0 ]} (l ∷ ls) (l* ∷ ls*) (clear-hand N xo′ (behind-fair N B) y ly h)) (dec (c₀ ≟ᵖ c) at-c off-c)
          (abroad (hand-seat N xo′ y ly h l ls l* ls*))
        where
          FW : Pos → Pos → Set₁
          FW = Fair Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow
          at-c : c₀ ≡ c → LRow N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          at-c refl = subst₂ FW (sym e) (sym e*)
            (subst (λ z → Fair Ψ ρ N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*)) asRow (c ⊕ [ ix 1 ]) (lφ (RC N xo′) c ⊕ˡ (ix 1 ∷ ls₀*))) (sym (hand-φ N xo′ y h))
              (end-sib N xo′ y ly {0} {1} (λ ()) (l ∷ ls) (l* ∷ ls*) [] ls₀*))
          off-c : ¬ c₀ ≡ c → LRow N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          off-c ne = subst₂ FW (sym e) (sym (trans e* (lφ-ext (RC N xo′) c₀ (ix 1 ∷ ls₀*))))
            (proj₁ (hand-own N xo′ y ly h l ls l* ls*) (ix 1 ∷ []) (sub (readerR (RS* N xo′)) ∷ (proj₁ (lzs-sub (RC N xo′) c₀) ++ (ix 1 ∷ ls₀*)))
              (rt-tab N xo′ yc) tt (end-nl N xo′ yc lc) ne)

      -- A lane seen from under another's row, but one the row's lane is
      -- seated under.
      row-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ y e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
               → RT N xo′ y e → RS N xo′ ≺ y → (e ≡ end → ¬ Hand N y) → Unpinned e → ¬ Late′ N y
               → Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)))
      row-good N {y = y} xo xo′ ne z lz nh un nl = by (lanes-back N xo xo′ ne) (SO.lanes-hang N xo xo′ ne)
        where
          by : LRow N xo (RS N xo′) (laneX (RS* N xo′)) ⊎ Under N xo xo′ ⊎ Under N xo′ xo
             → Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo
             → Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)))
          by _ (inj₂ U)               = inj₁ U
          by (inj₂ (inj₂ U)) _        = inj₁ U
          by (inj₂ (inj₁ U)) _        = inj₂ (under-good-row N xo xo′ U z lz nh un nl)
          by (inj₁ F) (inj₁ C)        = inj₂ λ l ls l* ls* →
            good (lr-of N xo′ (Clear.lane C) z lz un nl (kept-row N xo′ z nh) (l ∷ ls) (l* ∷ ls*)) (row-see N xo′ z lz un nl F l ls l* ls*)
                 (abroad (row-seat N xo′ z lz un nl l ls l* ls*))

      hand-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                → RT N xo′ c end → RS N xo′ ≺ c → Hand N c
                → Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)))
      hand-good N {c = c} xo xo′ ne z lz h = by (lanes-back N xo xo′ ne) (SO.lanes-hang N xo xo′ ne)
        where
          by : LRow N xo (RS N xo′) (laneX (RS* N xo′)) ⊎ Under N xo xo′ ⊎ Under N xo′ xo
             → Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo
             → Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)))
          by _ (inj₂ U)               = inj₁ U
          by (inj₂ (inj₂ U)) _        = inj₁ U
          by (inj₂ (inj₁ U)) _        = inj₂ (under-good-hand N xo xo′ U z lz h)
          by (inj₁ F) (inj₁ C)        = inj₂ λ l ls l* ls* →
            good (fair-ext {u = c ⊕ [ ix 0 ]} (l ∷ ls) (l* ∷ ls*) (clear-hand N xo′ C z lz h))
                 (hand-see N xo′ z lz h F l ls l* ls*)
                 (abroad (hand-seat N xo′ z lz h l ls l* ls*))

      ----------------------------------------------------------------------
      -- ANOTHER PART'S (`fair-apart`).
      j-fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good Ψ ρ N p p* w w* → JParts N w w* (λ _ → ⊤)
      j-fair-apart N G =
        lanes-asm N (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) (λ _ _ → tt) (λ _ _ → tt)
          (λ xo → RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (good (seat-fair N xo (there′ G)) (seat-back N xo G) (beyond G)))
        where SP = SR.fair-apart N (good (fair-src N (there′ G)) (fair-ext {u = p} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (back G)) (beyond G))

      ----------------------------------------------------------------------
      -- UNDER A ROW (`fair-below`).

      -- Under a value's marker: the source's other rows, and every lane.
      fb-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {b a} → oM N b (out a) → ∀ l ls l* ls*
              → JParts N ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b ⊕ [ ix 0 ])
      fb-mark N {b} xb l ls l* ls* = lanes-asm N SP kb ks (λ xo → RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (mark-good N xo xb l ls l* ls*))
        where
          w = (b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)
          SP₀ = SR.fair-below N xb tt (nlv N xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)
          SP : SParts N w (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b)
          SP = subst (λ z → SParts N w (z ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b)) (sym (mark-img N xb))
                 (proj₁ SP₀ , (λ zs zs* x pu kk → proj₂ SP₀ zs zs* x pu kk))
          kb : ∀ {k} (B : Base N k) → ¬ k ≡ b ⊕ [ ix 0 ] → ¬ bse B ≡ b
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img kd) ne refl =
            ne (trans at (cong (b ⊕ˡ_) (base-one N x₁ xb kd (inj₂ (refl , refl , _ , refl)))))
          ks : ∀ {k l′} → SrcPut N k l′ → ¬ k ≡ b ⊕ [ ix 0 ] → ¬ k ≡ b
          ks (_ , x₁ , _) _ refl = skip-out (RO.func x₁ xb)

      -- Under any other source row, no lane's subscription under it; its
      -- image the source's, down any walk.
      fb-src-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e} → oM N c e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late N c
                → ∀ l ls h t → JParts N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) (λ k → ¬ k ≡ c)
      fb-src-at N {c} x₀ nv un nl₀ l ls h t =
        lanes-asm N (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) kb (λ _ ne → ne)
          (λ xo → RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (src-good N xo x₀ nv un nl₀ l ls h t))
        where
          SP = SR.fair-below N x₀ un nl₀ l ls h t
          kb : ∀ {k} (B : Base N k) → ¬ k ≡ c → ¬ bse B ≡ c
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img (inj₁ (refl , _))) ne = λ e → ne (trans at e)
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img (inj₂ (_ , _ , _ , refl))) _ refl = nv (RO.func x₀ x₁)

      fb-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e} → oM N c e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late N c
             → ∀ l ls l* ls* → JParts N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
      fb-src N {c} x₀ nv un nl₀ l ls =
        walk-r (λ w* → JParts N (c ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ c)) (srcZs N (RO.φ N c)) (src-img N x₀ nv un) (fb-src-at N x₀ nv un nl₀ l ls)

      -- Under a lane: its own rows but one by its record; what is fair to
      -- it, as it orders the row; another seated under its end, another
      -- part's.
      module OnLane (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) {w w* y : Pos} {Keep : Pos → Set}
        (FC : ∀ {b u u*} → SFair N xo b u u* → Fair Ψ ρ N w w* b u u*) (LPy : LParts N xo w w* (λ k → ¬ k ≡ y))
        (KR : ∀ {k e₀} → RT N xo k e₀ → (e₀ ≡ end → ¬ Hand N k) → Keep k → ¬ k ≡ y)
        (KP : ∀ {k e₀ l} → RT N xo k e₀ → lPut (RC N xo) k l → Keep k → ¬ k ≡ y)
        (KH : ∀ {c} → RT N xo c end → Hand N c → Keep (c ⊕ [ ix 0 ]) → ¬ c ≡ y)
        (UT : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → Under N xo′ xo → LGood N xo′ w w*) where

        -- Another lane's rows, but its ends handed off; and those handed off.
        LA : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → Under N xo′ xo → LParts N xo′ w w* (λ _ → ⊤)
        LA xo′ U = RL′.fair-apart (RC N xo′) N ⦃ rc-ok N xo′ ⦄ (UT xo′ U)

        LPo : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q → LParts N xo′ w w* (LKeep N xo′)
        LPo xo′ ne = from (SO.lanes-hang N xo xo′ ne)
          where
            from : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → LParts N xo′ w w* (LKeep N xo′)
            from (inj₁ C) = Clear.lane (clear-map N xo′ (λ F → FC F) C)
            from (inj₂ U) = (λ zs zs* x un nl _ → proj₁ (LA xo′ U) zs zs* x un nl tt) , (λ zs zs* x pl _ → proj₂ (LA xo′ U) zs zs* x pl tt)

        HRo : ∀ {q′ a′ c} (xo′ : oM N q′ (out a′)) → RT N xo′ c end → RS N xo′ ≺ c → Hand N c → ¬ q′ ≡ q
            → ∀ zs zs* → Fair Ψ ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
        HRo {c = c} xo′ y′ ly′ h ne = from (SO.lanes-hang N xo xo′ ne)
          where
            from : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo
                 → ∀ zs zs* → Fair Ψ ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
            from (inj₁ C) zs zs* = FC (fair-ext {u = c ⊕ [ ix 0 ]} zs zs* (clear-hand N xo′ C y′ ly′ h))
            from (inj₂ U) = hr-of N xo′ (LA xo′ U) y′ ly′ h tt

        -- The source's rows and puts.
        sbh : ∀ {k} → Base N k → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
        sbh {k} B _ zs zs* = FC (fair-ext {u = k} zs zs* (outer-fair N xo B))

        spth : ∀ {k l} → SrcPut N k l → ∀ zs zs* → Fair Ψ ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        spth {k} (l′ , x₁ , pu , eq , _) zs zs* =
          subst (λ z → Fair Ψ ρ N w w* asPut (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (trans eq (srcAt-ˡ N l′)))
            (subst (Fair Ψ ρ N w w* asPut (k ⊕ˡ zs)) (⊕ˡ-++ l′ (srcZs N l′) zs*) (FC (SrcClear.puts (SO.src-clear N xo) zs (srcZs N l′ ++ zs*) x₁ (λ ()) pu)))

        lrh : ∀ {q′ a′ k e₀} (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → RS N xo′ ≺ k → Unpinned e₀ → ¬ Late′ N k
            → (e₀ ≡ end → ¬ Hand N k) → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* asRow (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
        lrh {q′} xo′ y′ ly′ un nl nh kk =
          dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in lr-of N xo LPy y″ ly″ un nl (KR y″ nh kk))
                        (λ ne → lr-of N xo′ (LPo xo′ ne) y′ ly′ un nl (kept-row N xo′ y′ nh))

        lpth : ∀ {q′ a′ k e₀ l′} (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → RS N xo′ ≺ k → Put′ N k l′
             → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
        lpth {q′} xo′ y′ ly′ pl kk =
          dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in lpt-of N xo LPy y″ (lput N xo y″ ly″ pl) (KP y″ (lane-put→ xo y″ ly″ pl) kk))
                        (λ ne → lpt-of N xo′ (LPo xo′ ne) y′ (lput N xo′ y′ ly′ pl) (kept-put N xo′ y′ ly′ pl))

        hrh : ∀ {q′ a′ c} (xo′ : oM N q′ (out a′)) → RT N xo′ c end → RS N xo′ ≺ c → Hand N c → Keep (c ⊕ [ ix 0 ])
            → ∀ zs zs* → Fair Ψ ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
        hrh {q′} {c = c} xo′ y′ ly′ h kk =
          dec (q′ ≟ᵖ q)
            (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in hr-of N xo LPy y″ ly″ h (KH y″ h kk))
            (HRo xo′ y′ ly′ h)

        on-lane : JParts N w w* Keep
        on-lane = Asm.parts N sbh (λ sp _ → spth sp) lrh lpth hrh

      fb-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → (e ≡ end → ¬ Hand N y) → Unpinned e → ¬ Late′ N y
              → ∀ l ls l* ls* → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      fb-lane N xo z lz nh un nl l ls l* ls* =
        OnLane.on-lane N xo (λ F → row-see N xo z lz un nl F l ls l* ls*) (row-own N xo z lz un nl l ls l* ls*)
          (λ _ _ ne → ne) (λ _ _ ne → ne) (λ yc h _ → not-hand N xo z nh yc h) (λ xo′ U → under-good-row N xo′ xo U z lz nh un nl l ls l* ls*)

      fb-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
              → ∀ l ls l* ls* → JParts N ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c ⊕ [ ix 0 ])
      fb-hand N xo z lz h l ls l* ls* =
        OnLane.on-lane N xo (λ F → hand-see N xo z lz h F l ls l* ls*) (hand-own N xo z lz h l ls l* ls*)
          (λ y nh _ eq → not-hand N xo y nh z h (sym eq)) (λ { y pu _ refl → lput-end (RC N xo) pu (rt-tab N xo z) }) (λ { _ _ ne refl → ne refl })
          (λ xo′ U → under-good-hand N xo′ xo U z lz h l ls l* ls*)

      j-fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ∀ l ls l* ls*
                   → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      j-fair-below N {y} x un nl = by (part (j→ x))
        where
          by : Part N y _ → ∀ l ls l* ls* → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
          by (pmark xb)               = fb-mark N xb
          by (psrc x₀ ne u₀)          = fb-src N x₀ ne (u₀ un) (λ l → nl (src-late← x₀ l))
          by (plane xo z lz ee nh)    = fb-lane N xo z lz nh (unp₀ ee un) nl
          by (phand xo z lz _ _ h)    = fb-hand N xo z lz h

      ----------------------------------------------------------------------
      -- WHAT MADE A PUT'S INSTANT (`put-roots`).
      j-put-roots : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → TR (Pd op N) y e′ → Put′ N y m → ∀ l ls l* ls*
                  → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
      j-put-roots N {y} {m = m} x un nl _ pl l ls l* ls* {t} {c} {r} {r*} e e* = by (part (j→ x))
        where
          by : Part N y _ → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
          by (pmark xb) = ⊥-elim (mark-put N xb pl)
          by (psrc x₀ ne u₀) = go (src-put N x₀ pl)
            where
              go : SrcPut N y m → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
              go (l′ , x₁ , pu , eq , _) =
                walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* asRoot r r*) (srcZs N (RO.φ N y)) (src-img N x₀ ne (u₀ un))
                  (λ h t′ → SR.put-roots N x₁ tt (λ lt → nl (src-late← x₁ lt)) x₁ pu l ls h t′ e
                    (trans (sym (trans (cong instantOf (trans eq (srcAt-ˡ N l′))) (inst-ˡ l′ (srcZs N l′)))) e*)) l* ls*
          by (plane xo z lz ee _) = go (lput N xo z lz pl)
            where
              go : LPut N xo y m → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
              go (l′ , pu , x₁ , eq) =
                walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* asRoot r r*) (lZs (RC N xo) y) (lane-img N xo z lz)
                  (λ h t′ → RL′.put-roots (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) (unp₀ ee un) (lane-nl xo z lz nl) (rt-tab N xo z) pu l ls h t′ e
                    (trans (sym (trans (cong instantOf eq) (inst-ˡ l′ (x₁ ∷ [])))) e*)) l* ls*
          by (phand xo z lz _ _ h) =
            roots (j-own-seat N x un nl l ls l* ls*) (trans (inst-ˡ y (l ∷ ls)) e)
              (trans (inst-ˡ (φ′ N y) (l* ∷ ls*)) (trans (cong instantOf (sym (hand-put N (handAt N xo z lz h) pl))) e*))

      ----------------------------------------------------------------------
      -- A PUT AGAINST A CREATOR (`put-to`, `put-from`).
      j-put-to : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo Ψ ρ N z z* → Fair Ψ ρ N p p* asRoot z z* → ∀ {k e l} → TR (Pd op N) k e → Put′ N k l
               → k ≺ z → l ≺ z* × ¬ l ⊑ z*
      j-put-to N {z} {z*} ec F {k} {_} {l} x pl lt = by (part (j→ x))
        where
          by : Part N k _ → l ≺ z* × ¬ l ⊑ z*
          by (pmark xb) = ⊥-elim (mark-put N xb pl)
          by (psrc x₀ _ _) = go (src-put N x₀ pl)
            where
              go : SrcPut N k l → l ≺ z* × ¬ l ⊑ z*
              go (l′ , x₁ , pu , eq , _) = subst (λ v → v ≺ z* × ¬ v ⊑ z*) (sym (trans eq (srcAt-ˡ N l′)))
                (past-dn {l′} {z*} (srcZs N l′) (SR.put-to N ec (fair-src N F) x₁ pu lt))
          by (plane xo y ly _ _) = go (lput N xo y ly pl)
            where
              go : LPut N xo k l → l ≺ z* × ¬ l ⊑ z*
              go (l′ , pu , x₁ , refl) = past-dn {l′} {z*} (x₁ ∷ []) (RL′.put-to (RC N xo) N ⦃ rc-ok N xo ⦄ ec (seat-fair N xo F) (rt-tab N xo y) pu lt)
          by (phand xo y ly _ _ h) = subst (λ v → v ≺ z* × ¬ v ⊑ z*) (sym (hand-put N (handAt N xo y ly h) pl)) (proj₁ (bh-btw T) lt , proj₂ (proj₂ (proj₂ T)))
            where T = tw-hand N F xo y ly h

      j-put-from : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ N p z → X) → EnvFrom X Ψ ρ N z z* → Fair Ψ ρ N p p* asRoot z z* → ∀ {k e l} → TR (Pd op N) k e → Put′ N k l
                 → l ≺ z* → Prior k z ⊎ X
      j-put-from N {X} {z} {z*} nw ec F {k} {_} {l} x pl lt = by (part (j→ x))
        where
          by : Part N k _ → Prior k z ⊎ X
          by (pmark xb) = ⊥-elim (mark-put N xb pl)
          by (psrc x₀ _ _) = go (src-put N x₀ pl)
            where
              go : SrcPut N k l → Prior k z ⊎ X
              go (l′ , x₁ , pu , eq , _) = SR.put-from N nw ec (fair-src N F) x₁ pu
                (≼-≺-≺ {l′} {l} {z*} (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N l′))) (⊑-⊕ˡ l′ (srcZs N l′)))) lt)
          by (plane xo y ly _ _) = go (lput N xo y ly pl)
            where
              go : LPut N xo k l → Prior k z ⊎ X
              go (l′ , pu , x₁ , refl) =
                RL′.put-from (RC N xo) N ⦃ rc-ok N xo ⦄ (λ w → nw (nest⁼ (seat-world N xo) w)) ec (seat-fair N xo F) (rt-tab N xo y) pu
                  (≼-≺-≺ {l′} {l′ ⊕ [ x₁ ]} {z*} (⊑-≼ (⊑-snoc⁺ l′)) lt)
          by (phand xo y ly _ _ h) = inj₁ (proj₂ (bh-btw T) (subst (_≺ z*) (hand-put N (handAt N xo y ly h) pl) lt) , proj₁ (proj₂ (proj₂ T)))
            where T = tw-hand N F xo y ly h

      ----------------------------------------------------------------------
      -- THE JOINER'S OWN ROWS AGAINST ITS PINS' CONNECTS (`pin-own`).

      pin-own-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l′ p′ y e} (xo : oM N q (out a)) → RT N xo k (pin r)
                   → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ → TR (LaneRec.tab* (RC N xo)) l′ (pin p′)
                   → RT N xo y e → Unpinned e → ¬ RL (RC N xo) y → ∀ {v} → φL (RC N xo) y ⊑ v → v ≺ p′ → y ≺ r
      pin-own-lane N {p′ = p′} {y} xo yk pu yr z un nl {v} le lt =
        RL′.pin-own (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) un nl (rt-tab N xo yk) pu yr (≼-≺-≺ {φL (RC N xo) y} {v} {p′} (⊑-≼ le) lt)

      j-pin-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → ∀ {k r l p′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′)
                → φ′ N y ≺ p′ → y ≺ r
      j-pin-own N {y} x un nl {k} {r} {l} {p′} xk pl yq lt = at (pin-at N xk pl yq)
        where
          at : PinAt N k r l p′ → y ≺ r
          at (mkPin {q} {a} xo yk lk′ _ _ _ _ l′ pu _ yr _) = by (part (j→ x))
            where
              Lr = RC N xo

              -- A row fair to the pin's lane.
              fr : SFair N xo asRow y (φ′ N y) → y ≺ r
              fr F = RL′.pin-fair Lr N ⦃ rc-ok N xo ⦄ F (rt-tab N xo yk) pu yr lt

              -- One of a lane seated under an end of the pin's.
              un-end : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → Under N xo′ xo → laneX (RS* N xo′) ≼ φ′ N y → y ≺ r
              un-end xo′ U le = ⊥-elim (under-pin N xo yk pu yr U (≼-≺-≺ {laneX (RS* N xo′)} {φ′ N y} {p′} le lt))

              by : Part N y _ → y ≺ r
              by (pmark xb)     = fr (outer-fair N xo (obase N x un nl (inj₂ (_ , _ , xb , refl))))
              by (psrc x₀ ne _) = fr (outer-fair N xo (obase N x un nl (inj₁ (_ , x₀ , ne))))
              by (plane {q′} xo′ z lz ee nh) = dec (q′ ≟ᵖ q) own other
                where
                  unz = unp₀ ee un
                  own : q′ ≡ q → y ≺ r
                  own eq = let (z′ , lz′) = sameL N xo xo′ eq z in
                    pin-own-lane N xo yk pu yr z′ unz (lane-nl xo z′ lz′ nl) (subst (φL Lr y ⊑_) (sym (lane-img N xo z′ lz′)) (⊑-⊕ˡ (φL Lr y) (lZs Lr y))) lt
                  other : ¬ q′ ≡ q → y ≺ r
                  other ne = hang (SO.lanes-hang N xo xo′ ne)
                    where
                      hang : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → y ≺ r
                      hang (inj₁ C) = fr (lr-of N xo′ (Clear.lane C) z lz unz nl (kept-row N xo′ z nh) [] [])
                      hang (inj₂ U) = un-end xo′ U
                        (subst (laneX (RS* N xo′) ≼_) (sym (lane-img N xo′ z lz))
                          (≼-trans {laneX (RS* N xo′)} {φL (RC N xo′) y} {φL (RC N xo′) y ⊕ˡ lZs (RC N xo′) y}
                            (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo′))) ⦃ rc-ok N xo′ ⦄ (rt-tab N xo′ z) unz (lane-nl xo′ z lz nl))
                            (⊑-≼ (⊑-⊕ˡ (φL (RC N xo′) y) (lZs (RC N xo′) y)))))
              by (phand {q′} {c = c} xo′ z lz _ _ h) = dec (q′ ≟ᵖ q) own other
                where
                  own : q′ ≡ q → y ≺ r
                  own eq = let (z′ , lz′) = sameL N xo xo′ eq z in
                    ⊥-elim (end-pin N xo z′ yk (pin-own-lane N xo yk pu yr z′ tt (end-nl N xo z′ lz′)
                      (subst (φL Lr c ⊑_) (sym (hand-img N xo z′ h)) (⊑-⊕ˡ (φL Lr c) (lZs Lr c ++ ix 0 ∷ []))) lt))
                  other : ¬ q′ ≡ q → y ≺ r
                  other ne = hang (SO.lanes-hang N xo xo′ ne)
                    where
                      hang : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo → y ≺ r
                      hang (inj₁ C) = fr (clear-hand N xo′ C z lz h)
                      hang (inj₂ U) = un-end xo′ U
                        (subst (laneX (RS* N xo′) ≼_) (sym (hand-img N xo′ z h))
                          (≼-trans {laneX (RS* N xo′)} {φL (RC N xo′) c} {φL (RC N xo′) c ⊕ˡ (lZs (RC N xo′) c ++ ix 0 ∷ [])}
                            (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo′))) ⦃ rc-ok N xo′ ⦄ (rt-tab N xo′ z) tt (end-nl N xo′ z lz))
                            (⊑-≼ (⊑-⊕ˡ (φL (RC N xo′) c) (lZs (RC N xo′) c ++ ix 0 ∷ [])))))

      ----------------------------------------------------------------------
      -- THE JOINER'S PAIRS SEEN AS CREATORS (`bcorr-env`): an outer pair is
      -- fair to each lane as the source's; a lane's to another's rows as one
      -- lane is another part of the other, or, the other queued under its
      -- end, as the lane's pairs are seen under its rows.

      JXj : ℕ → Pos → Pos → Set₁
      JXj N z z* = EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Pd op N)) (φ′ N) (Late′ N) z z*

      jx-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → OX N z z* → JXj N z z*
      jx-outer N {z} {z*} (mkOX ec bf) = ec , bdFair
        (λ (_ , x , un , nl) → under-row N (λ w w* → Fair Ψ ρ N w w* asRoot z z*) (λ x₀ u₀ nl₀ → BdFair.below bf (_ , x₀ , u₀ , nl₀))
          (λ xo y u₀ nl₀ → lane-see N xo y u₀ nl₀ (Hd.o-fair N bf xo)) x un nl)
        (λ F H → BdFair.ords bf (fair-src N F) H)
        (λ G → BdFair.apart bf (good (fair-src N (there′ G)) (fair-ext {u = p} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (back G)) (beyond G)))

      jx-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} (xo : oM N q (out a)) → LX N xo z z* → JXj N z z*
      jx-lane N {q} {a} {z} {z*} xo (mkLX ec bf) = ec , bdFair (λ (_ , x , un , nl) → at x un nl (part (j→ x)))
        (λ F H → BdFair.ords bf (seat-fair N xo F) H) (λ G → BdFair.apart bf (good (seat-fair N xo (there′ G)) (seat-back N xo G) (beyond G)))
        where
          At : Pos → Set₁
          At y = ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot z z*

          at : ∀ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Late′ N y → Part N y e → At y
          at x un nl (pmark xb) l ls l* ls* = BdFair.apart bf (mark-good N xo xb l ls l* ls*)
          at {y} x un nl (psrc x₀ ne u₀) l ls =
            walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* asRoot z z*) (srcZs N (RO.φ N y)) (src-img N x₀ ne (u₀ un))
              (λ h t → BdFair.apart bf (src-good N xo x₀ ne (u₀ un) (λ lt → nl (src-late← x₀ lt)) l ls h t))
          at {y} x un nl (plane {q′} xo′ y′ ly′ ee nh) = dec (q′ ≟ᵖ q) own other
            where
              u₀ = unp₀ ee un
              own : q′ ≡ q → At y
              own eq l ls = let (y″ , ly″) = sameL N xo xo′ eq y′ in
                walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* asRoot z z*) (lZs (RC N xo) y) (lane-img N xo y″ ly″)
                  (BdFair.below bf (_ , rt-tab N xo y″ , u₀ , lane-nl xo y″ ly″ nl) l ls)
              other : ¬ q′ ≡ q → At y
              other ne = by (row-good N xo xo′ ne y′ ly′ nh u₀ nl)
                where
                  by : Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))) → At y
                  by (inj₁ U) = row-see N xo′ y′ ly′ u₀ nl (queued-fair N xo xo′ U bf)
                  by (inj₂ G) l ls l* ls* = BdFair.apart bf (G l ls l* ls*)
          at {y} x un nl (phand {q′} {c = c} xo′ y′ ly′ _ _ h) = dec (q′ ≟ᵖ q) own other
            where
              own : q′ ≡ q → At y
              own eq l ls = let (y″ , ly″) = sameL N xo xo′ eq y′ in
                walk-r (λ w* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) w* asRoot z z*) (lZs (RC N xo) c ++ ix 0 ∷ []) (hand-img N xo y″ h)
                  (BdFair.below bf (_ , rt-tab N xo y″ , tt , end-nl N xo y″ ly″) (ix 0) (l ∷ ls))
              other : ¬ q′ ≡ q → At y
              other ne = by (hand-good N xo xo′ ne y′ ly′ h)
                where
                  by : Under N xo′ xo ⊎ (∀ l ls l* ls* → LGood N xo (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*))) → At y
                  by (inj₁ U) = hand-see N xo′ y′ ly′ h (queued-fair N xo xo′ U bf)
                  by (inj₂ G) l ls l* ls* = BdFair.apart bf (G l ls l* ls*)

      j-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
                                                     (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Pd op N)) (φ′ N) (Late′ N) z z*)
      j-bcorr-env N = fewer (PairBy.bcorrX H N _ (λ {z} {z*} → jx-outer N {z} {z*}) (λ {q} {a} {z} {z*} xo → jx-lane N {q} {a} {z} {z*} xo))
