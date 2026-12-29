{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S ROWS AMONG THE LANES (`GenFair`): whatever subscribes
-- under a live row of the joiner is seated, sees the joiner's other rows
-- as another part's, and what made each put's instant; and the joiner's
-- pins' connects against its own rows.
--
-- Each fact is a part's.  Under a row of the source's, the source's other
-- rows are its record's, and every lane is another part of what
-- subscribes there; under a lane's row, the lane's other rows are its
-- record's, and the rest are fair to the lane's subscription, which
-- orders every pair fair to it against its rows.  A lane seated under
-- another's end is the one the end's record sees, from under any other of
-- its rows, and from under the end's hand-off by the seating.

module simultaneous.JoinGenFair where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub; _⊕_; _≟ᵖ_; cascade)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; _≼_; out; end)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼)
open import denotation.Laws.Modulus using (≼-≺-≺; ≼-trans)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (asRow; asPut; asRoot; Ren; _⊕ˡ_; ⊑-⊕ˡ; ⊕ˡ-++; inst-ˡ)
open import simultaneous.PosDown using (walk-r; walk₂)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn; Fair; Good; good; there′; back; Seated; roots; fair-ext; abroad; beyond)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeCorr using (dec; skip-out; module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinGenPin using (module JoinGenPin)
open import simultaneous.JoinGenRest using (module JoinGenRest)
open import simultaneous.MergeOrd using (module MergeOrd)

module JoinGenFair {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenFair (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Clear; module Clear; module SrcClear; Under; under₁; under⁺; mkBehind; LKeep; step-good; lput-end; SFair; LParts; lZs; lφ-ext; lzs-sub; kept-row; kept-put; end-nl; lane-see; behind-see; behind-fair; end-sib; clear-map; clear-hand;
      srcZs; srcAt-ˡ; SrcPut; src-put; hand-put; Base; base; Kind; obase; base-one; outer-fair)
    open JoinGenRest.GenRest n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Ψ; JParts; LRow; Rests; module Rests; module Ordered)

    module By (Rs : Rests) where
      open Rests Rs
      open Ordered Rs using (φL; nlv; lane-img; hand-img; sameL; not-hand; handAt; fair-src; tw-hand; mark-put; LPut; lput; module Asm; bse; SParts; sb-of; spt-of; lr-of;
        lpt-of; hr-of; lanes-asm)
      open MergeOrd.SeatOrdBy n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (end-pin; under-pin)
      open JoinGenPin.GenPin n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (PinAt; mkPin; pin-at)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      -- A value's marker, imaged under its value's image.
      mark-img : ∀ {b a} → oM b (out a) → φ′ (b ⊕ [ ix 0 ]) ≡ RO.φ b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])
      mark-img xb = mg-φ-mark xb

      src-img : ∀ {b e} → oM b e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → φ′ b ≡ RO.φ b ⊕ˡ srcZs (RO.φ b)
      src-img {b} x ne un = trans (mg-φ-src x ne un) (srcAt-ˡ (RO.φ b))

      ----------------------------------------------------------------------
      -- UNDER ANY LIVE ROW: what holds under every live row of the source's
      -- and of each lane's.
      under-row : ∀ (P : Pos → Pos → Set₁)
                → (∀ {b e₀} → oM b e₀ → Unpinned e₀ → ¬ RO.Late b → ∀ l ls l* ls* → P (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*)))
                → (∀ {q a k e₀} (xo : oM q (out a)) → RT xo k e₀ → Unpinned e₀ → ¬ RL (RC xo) k → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φL (RC xo) k ⊕ˡ (l* ∷ ls*)))
                → ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φ′ k ⊕ˡ (l* ∷ ls*))
      under-row P S L {k} x un nl = by (part (j→ x))
        where
          by : Part k _ → ∀ l ls l* ls* → P (k ⊕ˡ (l ∷ ls)) (φ′ k ⊕ˡ (l* ∷ ls*))
          by (pmark xb)                 = walk₂ P (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mark-img xb) (S xb tt (nlv xb))
          by (psrc x₀ ne u₀)            = walk₂ P [] (srcZs (RO.φ k)) refl (src-img x₀ ne (u₀ un)) (S x₀ (u₀ un) (λ l → nl (src-late← x₀ l)))
          by (plane xo y ly ee _)       = walk₂ P [] (lZs (RC xo) k) refl (lane-img xo y ly) (L xo y (unp₀ ee un) (lane-nl xo y ly nl))
          by (phand {c = c} xo y ly _ _ h) = walk₂ P (ix 0 ∷ []) (lZs (RC xo) c ++ ix 0 ∷ []) refl (hand-img xo y h) (L xo y tt (end-nl xo y ly))

      j-own-seat : ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
      j-own-seat = under-row (Seated Ψ ρ) SR.own-seat (λ xo y → RL′.own-seat (RC xo) (rt-tab xo y))

      ----------------------------------------------------------------------
      -- SEEN FROM UNDER A LANE'S ROW (`lane-see`): the row as the joiner
      -- images it, and a hand-off's.
      row-see : ∀ {q a y e} (xo : oM q (out a)) → RT xo y e → RS xo ≺ y → Unpinned e → ¬ Late′ y → ∀ {b u u*} → SFair xo b u u*
              → ∀ l ls l* ls* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) b u u*
      row-see {y = y} xo z lz un nl {b} {u} {u*} F l ls =
        walk-r (λ w* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) w* b u u*) (lZs (RC xo) y) (lane-img xo z lz) (lane-see xo z un (lane-nl xo z lz nl) F l ls)

      hand-see : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → ∀ {b u u*} → SFair xo b u u*
               → ∀ l ls l* ls* → Fair Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) b u u*
      hand-see {c = c} xo z lz h {b} {u} {u*} F l ls =
        walk-r (λ w* → Fair Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) w* b u u*) (lZs (RC xo) c ++ ix 0 ∷ []) (hand-img xo z h)
          (lane-see xo z tt (end-nl xo z lz) F (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- A LANE'S OTHER ROWS, seen from under one, and from under a hand-off.
      row-own : ∀ {q a y e} (xo : oM q (out a)) → RT xo y e → RS xo ≺ y → Unpinned e → ¬ Late′ y
              → ∀ l ls l* ls* → LParts xo (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      row-own {y = y} xo z lz un nl l ls =
        walk-r (λ w* → LParts xo (y ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ y)) (lZs (RC xo) y) (lane-img xo z lz)
          (RL′.fair-below (RC xo) (rt-tab xo z) un (lane-nl xo z lz nl) l ls)

      hand-own : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
               → ∀ l ls l* ls* → LParts xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
      hand-own {c = c} xo z lz h l ls =
        walk-r (λ w* → LParts xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ c)) (lZs (RC xo) c ++ ix 0 ∷ []) (hand-img xo z h)
          (RL′.fair-below (RC xo) (rt-tab xo z) tt (end-nl xo z lz) (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- And seated there.
      row-seat : ∀ {q a y e} (xo : oM q (out a)) → RT xo y e → RS xo ≺ y → Unpinned e → ¬ Late′ y
               → ∀ l ls l* ls* → Seated Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
      row-seat {y = y} xo z lz un nl l ls =
        walk-r (Seated Ψ ρ (y ⊕ˡ (l ∷ ls))) (lZs (RC xo) y) (lane-img xo z lz)
          (RL′.own-seat (RC xo) (rt-tab xo z) un (lane-nl xo z lz nl) l ls)

      hand-seat : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
                → ∀ l ls l* ls* → Seated Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      hand-seat {c = c} xo z lz h l ls =
        walk-r (Seated Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls))) (lZs (RC xo) c ++ ix 0 ∷ []) (hand-img xo z h)
          (RL′.own-seat (RC xo) (rt-tab xo z) tt (end-nl xo z lz) (ix 0) (l ∷ ls))

      ----------------------------------------------------------------------
      -- A LANE SEEN FROM UNDER A ROW OF ANOTHER PART: each another part's
      -- from the other.

      LGood : ∀ {q a} → oM q (out a) → Pos → Pos → Set₁
      LGood xo w w* = Good Ψ ρ (RS xo) (laneX (RS* xo)) w w*

      src-good : ∀ {q a b e} (xo : oM q (out a)) → oM b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late b
               → ∀ l ls l* ls* → LGood xo (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*))
      src-good xo x nv un nl l ls l* ls* =
        good (SrcClear.rows (SO.src-clear xo) (l ∷ ls) (l* ∷ ls*) x un nv nl) (src-back xo x nv un nl l ls l* ls*)
          (abroad (SR.own-seat x un nl l ls l* ls*))

      mark-good : ∀ {q a b a′} (xo : oM q (out a)) → oM b (out a′)
                → ∀ l ls l* ls* → LGood xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      mark-good {b = b} xo xb l ls l* ls* =
        good (subst (λ z → SFair xo asRow ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark xb))
               (SrcClear.marks (SO.src-clear xo) (l ∷ ls) (l* ∷ ls*) xb))
          (mark-back xo xb l ls l* ls*)
          (abroad (subst (λ z → Seated Ψ ρ ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*))) (sym (mark-img xb))
            (SR.own-seat xb tt (nlv xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))))

      -- A lane queued under another's end, from under any row of that
      -- lane's and from under a hand-off of its.
      under-good-row : ∀ {q a q′ a′ y e} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → Under xo xo′
                     → RT xo′ y e → RS xo′ ≺ y → (e ≡ end → ¬ Hand y) → Unpinned e → ¬ Late′ y
                     → ∀ l ls l* ls* → LGood xo (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*))
      under-good-row xo xo′ (under⁺ {xo₁ = xo₁} B U) y ly nh un nl l ls l* ls* = step-good B (under-good-row xo₁ xo′ U y ly nh un nl l ls l* ls*)
      under-good-row xo xo′ (under₁ B@(mkBehind c yc lc hc e ls₀* e*)) y ly nh un nl l ls l* ls* =
        good (lr-of xo′ (Clear.lane (behind-fair B)) y ly un nl (kept-row xo′ y nh) (l ∷ ls) (l* ∷ ls*))
          (subst₂ (Fair Ψ ρ _ _ asRow) (sym e) (sym (trans e* (lφ-ext (RC xo′) c (ix 1 ∷ ls₀*))))
            (proj₁ (row-own xo′ y ly un nl l ls l* ls*) (ix 1 ∷ []) (sub (readerR (RS* xo′)) ∷ (proj₁ (lzs-sub (RC xo′) c) ++ (ix 1 ∷ ls₀*)))
              (rt-tab xo′ yc) tt (end-nl xo′ yc lc) (not-hand xo′ y nh yc hc)))
          (abroad (row-seat xo′ y ly un nl l ls l* ls*))

      under-good-hand : ∀ {q a q′ a′ c} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → Under xo xo′
                      → RT xo′ c end → RS xo′ ≺ c → Hand c
                      → ∀ l ls l* ls* → LGood xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      under-good-hand xo xo′ (under⁺ {xo₁ = xo₁} B U) y ly h l ls l* ls* = step-good B (under-good-hand xo₁ xo′ U y ly h l ls l* ls*)
      under-good-hand {c = c} xo xo′ (under₁ B@(mkBehind c₀ yc lc _ e ls₀* e*)) y ly h l ls l* ls* =
        good (fair-ext {u = c ⊕ [ ix 0 ]} (l ∷ ls) (l* ∷ ls*) (clear-hand xo′ (behind-fair B) y ly h)) (dec (c₀ ≟ᵖ c) at-c off-c)
          (abroad (hand-seat xo′ y ly h l ls l* ls*))
        where
          FW : Pos → Pos → Set₁
          FW = Fair Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow
          at-c : c₀ ≡ c → LRow xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          at-c refl = subst₂ FW (sym e) (sym e*)
            (subst (λ z → Fair Ψ ρ ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (z ⊕ˡ (l* ∷ ls*)) asRow (c ⊕ [ ix 1 ]) (lφ (RC xo′) c ⊕ˡ (ix 1 ∷ ls₀*))) (sym (hand-φ xo′ y h))
              (end-sib xo′ y ly {0} {1} (λ ()) (l ∷ ls) (l* ∷ ls*) [] ls₀*))
          off-c : ¬ c₀ ≡ c → LRow xo ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          off-c ne = subst₂ FW (sym e) (sym (trans e* (lφ-ext (RC xo′) c₀ (ix 1 ∷ ls₀*))))
            (proj₁ (hand-own xo′ y ly h l ls l* ls*) (ix 1 ∷ []) (sub (readerR (RS* xo′)) ∷ (proj₁ (lzs-sub (RC xo′) c₀) ++ (ix 1 ∷ ls₀*)))
              (rt-tab xo′ yc) tt (end-nl xo′ yc lc) ne)

      ----------------------------------------------------------------------
      -- ANOTHER PART'S (`fair-apart`).
      j-fair-apart : ∀ {w w*} → Good Ψ ρ p p* w w* → JParts w w* (λ _ → ⊤)
      j-fair-apart G =
        lanes-asm (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) (λ _ _ → tt) (λ _ _ → tt)
          (λ xo → RL′.fair-apart (RC xo) (good (seat-fair xo (there′ G)) (seat-back xo G) (beyond G)))
        where SP = SR.fair-apart (good (fair-src (there′ G)) (fair-ext {u = p} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (back G)) (beyond G))

      ----------------------------------------------------------------------
      -- UNDER A ROW (`fair-below`).

      -- Under a value's marker: the source's other rows, and every lane.
      fb-mark : ∀ {b a} → oM b (out a) → ∀ l ls l* ls*
              → JParts ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b ⊕ [ ix 0 ])
      fb-mark {b} xb l ls l* ls* = lanes-asm SP kb ks (λ xo → RL′.fair-apart (RC xo) (mark-good xo xb l ls l* ls*))
        where
          w = (b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)
          SP₀ = SR.fair-below xb tt (nlv xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)
          SP : SParts w (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b)
          SP = subst (λ z → SParts w (z ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ b)) (sym (mark-img xb))
                 (proj₁ SP₀ , (λ zs zs* x pu kk → proj₂ SP₀ zs zs* x pu kk))
          kb : ∀ {k} (B : Base k) → ¬ k ≡ b ⊕ [ ix 0 ] → ¬ bse B ≡ b
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img kd) ne refl =
            ne (trans at (cong (b ⊕ˡ_) (base-one x₁ xb kd (inj₂ (refl , refl , _ , refl)))))
          ks : ∀ {k l′} → SrcPut k l′ → ¬ k ≡ b ⊕ [ ix 0 ] → ¬ k ≡ b
          ks (_ , x₁ , _) _ refl = skip-out (RO.func x₁ xb)

      -- Under any other source row, no lane's subscription under it; its
      -- image the source's, down any walk.
      fb-src-at : ∀ {c e} → oM c e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late c
                → ∀ l ls h t → JParts (c ⊕ˡ (l ∷ ls)) (RO.φ c ⊕ˡ (h ∷ t)) (λ k → ¬ k ≡ c)
      fb-src-at {c} x₀ nv un nl₀ l ls h t =
        lanes-asm (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) kb (λ _ ne → ne)
          (λ xo → RL′.fair-apart (RC xo) (src-good xo x₀ nv un nl₀ l ls h t))
        where
          SP = SR.fair-below x₀ un nl₀ l ls h t
          kb : ∀ {k} (B : Base k) → ¬ k ≡ c → ¬ bse B ≡ c
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img (inj₁ (refl , _))) ne = λ e → ne (trans at e)
          kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img (inj₂ (_ , _ , _ , refl))) _ refl = nv (RO.func x₀ x₁)

      fb-src : ∀ {c e} → oM c e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ RO.Late c
             → ∀ l ls l* ls* → JParts (c ⊕ˡ (l ∷ ls)) (φ′ c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
      fb-src {c} x₀ nv un nl₀ l ls =
        walk-r (λ w* → JParts (c ⊕ˡ (l ∷ ls)) w* (λ k → ¬ k ≡ c)) (srcZs (RO.φ c)) (src-img x₀ nv un) (fb-src-at x₀ nv un nl₀ l ls)

      -- Under a lane: its own rows but one by its record; what is fair to
      -- it, as it orders the row; another seated under its end, another
      -- part's.
      module OnLane {q a} (xo : oM q (out a)) {w w* y : Pos} {Keep : Pos → Set}
        (FC : ∀ {b u u*} → SFair xo b u u* → Fair Ψ ρ w w* b u u*) (LPy : LParts xo w w* (λ k → ¬ k ≡ y))
        (KR : ∀ {k e₀} → RT xo k e₀ → (e₀ ≡ end → ¬ Hand k) → Keep k → ¬ k ≡ y)
        (KP : ∀ {k e₀ l} → RT xo k e₀ → lPut (RC xo) k l → Keep k → ¬ k ≡ y)
        (KH : ∀ {c} → RT xo c end → Hand c → Keep (c ⊕ [ ix 0 ]) → ¬ c ≡ y)
        (UT : ∀ {q′ a′} (xo′ : oM q′ (out a′)) → Under xo′ xo → LGood xo′ w w*) where

        -- Another lane's rows, but its ends handed off; and those handed off.
        LA : ∀ {q′ a′} (xo′ : oM q′ (out a′)) → Under xo′ xo → LParts xo′ w w* (λ _ → ⊤)
        LA xo′ U = RL′.fair-apart (RC xo′) (UT xo′ U)

        LPo : ∀ {q′ a′} (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q → LParts xo′ w w* (LKeep xo′)
        LPo xo′ ne = from (SO.lanes-hang xo xo′ ne)
          where
            from : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo → LParts xo′ w w* (LKeep xo′)
            from (inj₁ C) = Clear.lane (clear-map xo′ (λ F → FC F) C)
            from (inj₂ U) = (λ zs zs* x un nl _ → proj₁ (LA xo′ U) zs zs* x un nl tt) , (λ zs zs* x pl _ → proj₂ (LA xo′ U) zs zs* x pl tt)

        HRo : ∀ {q′ a′ c} (xo′ : oM q′ (out a′)) → RT xo′ c end → RS xo′ ≺ c → Hand c → ¬ q′ ≡ q
            → ∀ zs zs* → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
        HRo {c = c} xo′ y′ ly′ h ne = from (SO.lanes-hang xo xo′ ne)
          where
            from : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo
                 → ∀ zs zs* → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
            from (inj₁ C) zs zs* = FC (fair-ext {u = c ⊕ [ ix 0 ]} zs zs* (clear-hand xo′ C y′ ly′ h))
            from (inj₂ U) = hr-of xo′ (LA xo′ U) y′ ly′ h tt

        -- The source's rows and puts.
        sbh : ∀ {k} → Base k → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
        sbh {k} B _ zs zs* = FC (fair-ext {u = k} zs zs* (outer-fair xo B))

        spth : ∀ {k l} → SrcPut k l → ∀ zs zs* → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        spth {k} (l′ , x₁ , pu , eq , _) zs zs* =
          subst (λ z → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (trans eq (srcAt-ˡ l′)))
            (subst (Fair Ψ ρ w w* asPut (k ⊕ˡ zs)) (⊕ˡ-++ l′ (srcZs l′) zs*) (FC (SrcClear.puts (SO.src-clear xo) zs (srcZs l′ ++ zs*) x₁ (λ ()) pu)))

        lrh : ∀ {q′ a′ k e₀} (xo′ : oM q′ (out a′)) → RT xo′ k e₀ → RS xo′ ≺ k → Unpinned e₀ → ¬ Late′ k
            → (e₀ ≡ end → ¬ Hand k) → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
        lrh {q′} xo′ y′ ly′ un nl nh kk =
          dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL xo xo′ e₁ y′ in lr-of xo LPy y″ ly″ un nl (KR y″ nh kk))
                        (λ ne → lr-of xo′ (LPo xo′ ne) y′ ly′ un nl (kept-row xo′ y′ nh))

        lpth : ∀ {q′ a′ k e₀ l′} (xo′ : oM q′ (out a′)) → RT xo′ k e₀ → RS xo′ ≺ k → Put′ k l′
             → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
        lpth {q′} xo′ y′ ly′ pl kk =
          dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL xo xo′ e₁ y′ in lpt-of xo LPy y″ (lput xo y″ ly″ pl) (KP y″ (lane-put→ xo y″ ly″ pl) kk))
                        (λ ne → lpt-of xo′ (LPo xo′ ne) y′ (lput xo′ y′ ly′ pl) (kept-put xo′ y′ ly′ pl))

        hrh : ∀ {q′ a′ c} (xo′ : oM q′ (out a′)) → RT xo′ c end → RS xo′ ≺ c → Hand c → Keep (c ⊕ [ ix 0 ])
            → ∀ zs zs* → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
        hrh {q′} {c = c} xo′ y′ ly′ h kk =
          dec (q′ ≟ᵖ q)
            (λ e₁ → let (y″ , ly″) = sameL xo xo′ e₁ y′ in hr-of xo LPy y″ ly″ h (KH y″ h kk))
            (HRo xo′ y′ ly′ h)

        on-lane : JParts w w* Keep
        on-lane = Asm.parts sbh (λ sp _ → spth sp) lrh lpth hrh

      fb-lane : ∀ {q a y e} (xo : oM q (out a)) → RT xo y e → RS xo ≺ y → (e ≡ end → ¬ Hand y) → Unpinned e → ¬ Late′ y
              → ∀ l ls l* ls* → JParts (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      fb-lane xo z lz nh un nl l ls l* ls* =
        OnLane.on-lane xo (λ F → row-see xo z lz un nl F l ls l* ls*) (row-own xo z lz un nl l ls l* ls*)
          (λ _ _ ne → ne) (λ _ _ ne → ne) (λ yc h _ → not-hand xo z nh yc h) (λ xo′ U → under-good-row xo′ xo U z lz nh un nl l ls l* ls*)

      fb-hand : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
              → ∀ l ls l* ls* → JParts ((c ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c ⊕ [ ix 0 ])
      fb-hand xo z lz h l ls l* ls* =
        OnLane.on-lane xo (λ F → hand-see xo z lz h F l ls l* ls*) (hand-own xo z lz h l ls l* ls*)
          (λ y nh _ eq → not-hand xo y nh z h (sym eq)) (λ { y pu _ refl → lput-end (RC xo) pu (rt-tab xo z) }) (λ { _ _ ne refl → ne refl })
          (λ xo′ U → under-good-hand xo′ xo U z lz h l ls l* ls*)

      j-fair-below : ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ∀ l ls l* ls*
                   → JParts (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      j-fair-below {y} x un nl = by (part (j→ x))
        where
          by : Part y _ → ∀ l ls l* ls* → JParts (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
          by (pmark xb)               = fb-mark xb
          by (psrc x₀ ne u₀)          = fb-src x₀ ne (u₀ un) (λ l → nl (src-late← x₀ l))
          by (plane xo z lz ee nh)    = fb-lane xo z lz nh (unp₀ ee un) nl
          by (phand xo z lz _ _ h)    = fb-hand xo z lz h

      ----------------------------------------------------------------------
      -- WHAT MADE A PUT'S INSTANT (`put-roots`).
      j-put-roots : ∀ {y e e′ m} → TR (Pd op) y e → Unpinned e → ¬ Late′ y → TR (Pd op) y e′ → Put′ y m → ∀ l ls l* ls*
                  → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
      j-put-roots {y} {m = m} x un nl _ pl l ls l* ls* {t} {c} {r} {r*} e e* = by (part (j→ x))
        where
          by : Part y _ → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
          by (pmark xb) = ⊥-elim (mark-put xb pl)
          by (psrc x₀ ne u₀) = go (src-put x₀ pl)
            where
              go : SrcPut y m → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
              go (l′ , x₁ , pu , eq , _) =
                walk-r (λ w* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) w* asRoot r r*) (srcZs (RO.φ y)) (src-img x₀ ne (u₀ un))
                  (λ h t′ → SR.put-roots x₁ tt (λ lt → nl (src-late← x₁ lt)) x₁ pu l ls h t′ e
                    (trans (sym (trans (cong instantOf (trans eq (srcAt-ˡ l′))) (inst-ˡ l′ (srcZs l′)))) e*)) l* ls*
          by (plane xo z lz ee _) = go (lput xo z lz pl)
            where
              go : LPut xo y m → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) (φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
              go (l′ , pu , x₁ , eq) =
                walk-r (λ w* → Fair Ψ ρ (y ⊕ˡ (l ∷ ls)) w* asRoot r r*) (lZs (RC xo) y) (lane-img xo z lz)
                  (λ h t′ → RL′.put-roots (RC xo) (rt-tab xo z) (unp₀ ee un) (lane-nl xo z lz nl) (rt-tab xo z) pu l ls h t′ e
                    (trans (sym (trans (cong instantOf eq) (inst-ˡ l′ (x₁ ∷ [])))) e*)) l* ls*
          by (phand xo z lz _ _ h) =
            roots (j-own-seat x un nl l ls l* ls*) (trans (inst-ˡ y (l ∷ ls)) e)
              (trans (inst-ˡ (φ′ y) (l* ∷ ls*)) (trans (cong instantOf (sym (hand-put (handAt xo z lz h) pl))) e*))

      ----------------------------------------------------------------------
      -- THE JOINER'S OWN ROWS AGAINST ITS PINS' CONNECTS (`pin-own`).

      pin-own-lane : ∀ {q a k r l′ p′ y e} (xo : oM q (out a)) → RT xo k (pin r)
                   → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ → TR (LaneRec.tab* (RC xo)) l′ (pin p′)
                   → RT xo y e → Unpinned e → ¬ RL (RC xo) y → ∀ {v} → φL (RC xo) y ⊑ v → v ≺ p′ → y ≺ r
      pin-own-lane {p′ = p′} {y} xo yk pu yr z un nl {v} le lt =
        RL′.pin-own (RC xo) (rt-tab xo z) un nl (rt-tab xo yk) pu yr (≼-≺-≺ {φL (RC xo) y} {v} {p′} (⊑-≼ le) lt)

      j-pin-own : ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Late′ y → ∀ {k r l p′} → TR (Pd op) k (pin r) → Put′ k l → TR Q′ l (pin p′)
                → φ′ y ≺ p′ → y ≺ r
      j-pin-own {y} x un nl {k} {r} {l} {p′} xk pl yq lt = at (pin-at xk pl yq)
        where
          at : PinAt k r l p′ → y ≺ r
          at (mkPin {q} {a} xo yk lk′ _ _ _ _ l′ pu _ yr _) = by (part (j→ x))
            where
              Lr = RC xo

              -- A row fair to the pin's lane.
              fr : SFair xo asRow y (φ′ y) → y ≺ r
              fr F = RL′.pin-fair Lr F (rt-tab xo yk) pu yr lt

              -- One of a lane seated under an end of the pin's.
              un-end : ∀ {q′ a′} (xo′ : oM q′ (out a′)) → Under xo′ xo → laneX (RS* xo′) ≼ φ′ y → y ≺ r
              un-end xo′ U le = ⊥-elim (under-pin xo yk pu yr U (≼-≺-≺ {laneX (RS* xo′)} {φ′ y} {p′} le lt))

              by : Part y _ → y ≺ r
              by (pmark xb)     = fr (outer-fair xo (obase x un nl (inj₂ (_ , _ , xb , refl))))
              by (psrc x₀ ne _) = fr (outer-fair xo (obase x un nl (inj₁ (_ , x₀ , ne))))
              by (plane {q′} xo′ z lz ee nh) = dec (q′ ≟ᵖ q) own other
                where
                  unz = unp₀ ee un
                  own : q′ ≡ q → y ≺ r
                  own eq = let (z′ , lz′) = sameL xo xo′ eq z in
                    pin-own-lane xo yk pu yr z′ unz (lane-nl xo z′ lz′ nl) (subst (φL Lr y ⊑_) (sym (lane-img xo z′ lz′)) (⊑-⊕ˡ (φL Lr y) (lZs Lr y))) lt
                  other : ¬ q′ ≡ q → y ≺ r
                  other ne = hang (SO.lanes-hang xo xo′ ne)
                    where
                      hang : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo → y ≺ r
                      hang (inj₁ C) = fr (lr-of xo′ (Clear.lane C) z lz unz nl (kept-row xo′ z nh) [] [])
                      hang (inj₂ U) = un-end xo′ U
                        (subst (laneX (RS* xo′) ≼_) (sym (lane-img xo′ z lz))
                          (≼-trans {laneX (RS* xo′)} {φL (RC xo′) y} {φL (RC xo′) y ⊕ˡ lZs (RC xo′) y}
                            (Rel.after-φ (Out.rel (LaneRec.lane (RC xo′))) (rt-tab xo′ z) unz (lane-nl xo′ z lz nl))
                            (⊑-≼ (⊑-⊕ˡ (φL (RC xo′) y) (lZs (RC xo′) y)))))
              by (phand {q′} {c = c} xo′ z lz _ _ h) = dec (q′ ≟ᵖ q) own other
                where
                  own : q′ ≡ q → y ≺ r
                  own eq = let (z′ , lz′) = sameL xo xo′ eq z in
                    ⊥-elim (end-pin xo z′ yk (pin-own-lane xo yk pu yr z′ tt (end-nl xo z′ lz′)
                      (subst (φL Lr c ⊑_) (sym (hand-img xo z′ h)) (⊑-⊕ˡ (φL Lr c) (lZs Lr c ++ ix 0 ∷ []))) lt))
                  other : ¬ q′ ≡ q → y ≺ r
                  other ne = hang (SO.lanes-hang xo xo′ ne)
                    where
                      hang : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Under xo′ xo → y ≺ r
                      hang (inj₁ C) = fr (clear-hand xo′ C z lz h)
                      hang (inj₂ U) = un-end xo′ U
                        (subst (laneX (RS* xo′) ≼_) (sym (hand-img xo′ z h))
                          (≼-trans {laneX (RS* xo′)} {φL (RC xo′) c} {φL (RC xo′) c ⊕ˡ (lZs (RC xo′) c ++ ix 0 ∷ [])}
                            (Rel.after-φ (Out.rel (LaneRec.lane (RC xo′))) (rt-tab xo′ z) tt (end-nl xo′ z lz))
                            (⊑-≼ (⊑-⊕ˡ (φL (RC xo′) c) (lZs (RC xo′) c ++ ix 0 ∷ [])))))
