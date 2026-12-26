{-# OPTIONS --safe --guardedness #-}

-- WHAT A CHAINED SEATING OWES ITS JOINER'S HANGS AND ORDER
-- (`JoinGen.GenBase.Hold`, `JoinGenRest.GenRest.Rests`): each fact is the
-- source's record's at the value a chain begins at (`SeatChain.own-*`),
-- carried to a queued lane from under the end it waited on.
module simultaneous.SeatChainRest where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; out)
open import denotation.Laws.Modulus using (≺-trans; ≺-≼-≺; ≼-≺-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; inW; step; nest⁼; plain-ix; module InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonTree using (bdP)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.PosDown using (down; lvl-sub*)
open import simultaneous.RowOut using (row-out; pin-out)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableDen using (Admits; Aligned; AlignedAt; tab-at; w-mono⁼; dbd; dlist)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; World; at-hot; module SameBd)
open import simultaneous.TableFair using (BdFair; LinkedOn; lv-of; Fair; Good; good; there′; back; fair-to; fair-dn; fair-ext; Abroad; abroad; beyond)
open import simultaneous.TablePos using (asRow; asRoot; Ren; Tab; Tab*; wk; _⊕ˡ_; ⊑-⊕ˡ; Order; ord-down; Lvl; cut; twin-ext)
open import simultaneous.TableKit using (TR)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.SeatChain using (module SeatChain)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module SeatChainRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J
    open SeatUnder.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk plain hiding (RC; rc-ok; RS; RS*)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lzs-sub)
    open SeatChain.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk plain
    private
      module SR = RestAt (Out.rest Os)
      module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))
      Ψ = maps env

    -- The labels a value's lane is elaborated under, past its value's
    -- image; and those the source is, past the joiner's subscription.
    oZs : List Label → List Label
    oZs ls* = sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*

    spZs : List Label
    spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

    to-src : ∀ N {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p sp* b u u*
    to-src N = fair-dn {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} [] spZs

    good-src : ∀ N {w w*} → Good Ψ ρ N p p* w w* → Good Ψ ρ N p sp* w w*
    good-src N (good t b w) = good (to-src N t) (fair-ext {Ψ = Ψ} {ρ = ρ} {N = N} [] spZs b) w

    ----------------------------------------------------------------------
    -- WHAT IS FAIR TO THE JOINER is fair to each lane.

    own-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ ls* {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N (q ⊕ [ ix 1 ]) (own* N q ls*) b u u*
    own-fair N {q} xo ls* F = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} (λ {b} {u} {u*} G → at {b} {u} {u*} G) (at F) F
      where
        at : ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* (q ⊕ [ ix 1 ]) (own* N q ls*)
        at {b} {u} {u*} G = ord-down {b} {u} {u*} {q} {RO.φ N q} (ix 1 ∷ []) (oZs ls*) (SR.twin N (to-src N G) xo tt (nlv N xo))

    chain-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} {xo : oM N q (out a)} → Chain N xo → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → SFair N xo b u u*
    chain-fair N {xo = xo} (own ls* e e*) {b} {u} {u*} F = subst₂ (λ w w* → Fair Ψ ρ N w w* b u u*) (sym e) (sym e*) (own-fair N xo ls* F)
    chain-fair N (queued B C) F = behind-see N B (chain-fair N C F)

    own-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl q q* p p* → q ≺ p
             → ∀ {qv a} → oM N qv (out a) → ∀ ls* → Lvl q q* (qv ⊕ [ ix 1 ]) (own* N qv ls*)
    own-seen N {q} {q*} al′ ct qp {qv} xo ls* =
      down (cut (SR.seen N al′ (lvl-sub* ct qp* spZs) qp) xo tt (nlv N xo))
        (≺-≼-≺ {q} {p} {qv} qp (RO.after xo)) (≺-≼-≺ {q*} {sp*} {RO.φ N qv} (≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))) (RO.after-φ xo tt (nlv N xo)))
        (ix 1 ∷ []) (oZs ls*)
      where
        qp* : q* ≺ p*
        qp* = proj₁ ct qp

    chain-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl q q* p p* → q ≺ p
               → ∀ {qv a} {xo : oM N qv (out a)} → Chain N xo → Lvl q q* (RS N xo) (laneX (RS* N xo))
    chain-seen N {q} {q*} al′ ct qp {xo = xo} (own ls* e e*) = subst₂ (Lvl q q*) (sym e) (sym e*) (own-seen N al′ ct qp xo ls*)
    chain-seen N {q} {q*} al′ ct qp (queued {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) C) =
      subst₂ (Lvl q q*) (sym e) (sym (trans e* (lφ-ext R c (ix 1 ∷ ls*))))
        (down (cut (RL′.seen R N ⦃ rc-ok N xo₁ ⦄ al′ L qs) (rt-tab N xo₁ y) tt nl)
          (≺-trans {q} {RS N xo₁} {c} qs ly)
          (≺-≼-≺ {q*} {laneX (RS* N xo₁)} {φc} (proj₁ L qs) (Rel.after-φ (Out.rel (LaneRec.lane R)) ⦃ rc-ok N xo₁ ⦄ (rt-tab N xo₁ y) tt nl))
          (ix 1 ∷ []) (sub (readerR (RS* N xo₁)) ∷ (proj₁ (lzs-sub R c) ++ (ix 1 ∷ ls*))))
      where
        R = RC N xo₁
        φc = Rel.φ (Out.rel (LaneRec.lane R)) N c
        nl = end-nl N xo₁ y ly
        L = chain-seen N al′ ct qp C
        qs : q ≺ RS N xo₁
        qs = ≺-trans {q} {p} {RS N xo₁} qp (proj₁ (chain-after N C))

    -- Every lane is subscribed in the joiner's world, one behind another
    -- in that other's.
    row-world : ∀ N {A′} (o : Obs Timeline Γ A′) {w y e} → Admits (lw env) w → TR (Tab n o ρ w N) y e → World ρ N w (y ⊕ [ ix 1 ])
    row-world N o {w} aw x =
      w-mono⁼ (λ hh → let (_ , i , _ , r) = dlist (lw env) {N} hh in at-hot ρ i r)
        (inW (step (inW (InvAt.world (tab-at n o uρ (lw env) aw N) x)) plain-ix))

    behind-world : ∀ N {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁ → World ρ N (RS N xo₁) (RS N xo)
    behind-world N {xo₁ = xo₁} (mkBehind c y _ _ e _ _) =
      subst (World ρ N (RS N xo₁)) (sym e) (row-world N (f (LaneRec.a (RC N xo₁))) (LaneRec.adm (RC N xo₁)) (rt-tab N xo₁ y))

    chain-world : ∀ N {q a} {xo : oM N q (out a)} → Chain N xo → World ρ N p (RS N xo)
    chain-world N {xo = xo} (own _ e _) = subst (World ρ N p) (sym e) (row-world N s ad xo)
    chain-world N (queued B C) = nest⁼ (chain-world N C) (behind-world N B)

    -- A pin of the source's connecting past a lane's subscription leads
    -- nothing in its world: past the value the lane's chain begins at,
    -- whose child's world holds every lane queued behind.
    chain-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l′ p′} {xo : oM N q (out a)} → Chain N xo → oM N k (pin r) → RO.Put N k l′ → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ (pin p′)
              → laneX (RS* N xo) ≺ p′ → ∀ {y} → World ρ N (RS N xo) y → ¬ r ⊑ y
    chain-pin N {q} {p′ = p′} {xo = xo} (own ls* e e*) xk pu yl lt {y} w =
      pin-out n s uρ (lw env) ad {N} xo xk
        (SR.pin-own N xo tt (nlv N xo) xk pu yl (≼-≺-≺ {RO.φ N q} {own* N q ls*} {p′} (⊑-≼ (⊑-⊕ˡ (RO.φ N q) (oZs ls*))) (subst (_≺ p′) e* lt)))
        (subst (λ v → World ρ N v y) e w)
    chain-pin N {p′ = p′} {xo = xo} (queued {xo₁ = xo₁} B C) xk pu yl lt w =
      chain-pin N C xk pu yl (≺-trans {laneX (RS* N xo₁)} {laneX (RS* N xo)} {p′} (proj₂ (behind-past N B)) lt) (nest⁼ (behind-world N B) w)

    ----------------------------------------------------------------------
    -- A LANE'S SUBSCRIPTION, a row's to another part.

    LRow : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
    LRow N xo w w* = Fair Ψ ρ N w w* asRow (RS N xo) (laneX (RS* N xo))

    -- Along a chain: from the value it begins at, where the other part is
    -- fair to every lane.
    chain-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → (∀ {q a} (xo : oM N q (out a)) → Chain N xo → SFair N xo asRow w w*)
               → (∀ {q a} → oM N q (out a) → ∀ ls* → Fair Ψ ρ N w w* asRow (q ⊕ [ ix 1 ]) (own* N q ls*))
               → Abroad Ψ ρ N w w* → ∀ {q a} {xo : oM N q (out a)} → Chain N xo → LRow N xo w w*
    chain-back N {w} {w*} T₀ O₀ _ {xo = xo} (own ls* e e*) = subst₂ (Fair Ψ ρ N w w* asRow) (sym e) (sym e*) (O₀ xo ls*)
    chain-back N T₀ O₀ W (queued {xo₁ = xo₁} B C) = back (step-good N B (good (T₀ xo₁ C) (chain-back N T₀ O₀ W C) W))

    seat-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a w w*} {xo : oM N q (out a)} → Chain N xo → Good Ψ ρ N p p* w w* → LRow N xo w w*
    seat-back N C G = chain-back N (λ _ C′ → chain-fair N C′ (there′ G))
      (λ x ls* → proj₁ (SR.fair-apart N (good-src N G)) (ix 1 ∷ []) (oZs ls*) x tt (nlv N x) tt) (beyond G) C

    -- Under a source row, not its value's.
    own-below-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b e} → oM N q (out a) → ∀ ws* → oM N b e → Unpinned e → ¬ RO.Late N b → ¬ q ≡ b
                   → ∀ l ls l* ls* → Fair Ψ ρ N (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ]) (own* N q ws*)
    own-below-back N xo ws* xb un nl ne l ls l* ls* = proj₁ (SR.fair-below N xb un nl l ls l* ls*) (ix 1 ∷ []) (oZs ws*) xo tt (nlv N xo) ne

    src-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b e} {xo : oM N q (out a)} → Chain N xo → oM N b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late N b
             → ∀ l ls l* ls* → LRow N xo (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*))
    src-back N C xb nv un nl l ls l* ls* = chain-back N (λ _ C′ → SrcClear.rows (chain-src N C′) (l ∷ ls) (l* ∷ ls*) xb un nv nl)
      (λ x ws* → own-below-back N x ws* xb un nl (λ { refl → nv (RO.func xb x) }) l ls l* ls*) (abroad (SR.own-seat N xb un nl l ls l* ls*)) C

    -- Under a value's marker: another value's lane by the source's row,
    -- its own a child beside.
    own-mark-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} → oM N q (out a) → ∀ ws* → oM N b (out a′)
                  → ∀ l ls l* ls* → Fair Ψ ρ N ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* N b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ]) (own* N q ws*)
    own-mark-back N {q} {b = b} xo ws* xb l ls l* ls* = dec (q ≟ᵖ b)
      (λ { refl → own-sib (Out.rest Os) N xo tt (nlv N xo) 1 (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ws*) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)
                    (twin-ext [] ws* (l ∷ ls) (l* ∷ ls*) (sib-twin q (val* N q) {1} {0} (λ ()))) })
      (λ ne → own-below-back N xo ws* xb tt (nlv N xb) ne (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))

    mark-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} {xo : oM N q (out a)} → Chain N xo → oM N b (out a′)
              → ∀ l ls l* ls* → LRow N xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
    mark-back N {b = b} {xo = xo} C xb l ls l* ls* =
      subst (λ v → LRow N xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark N xb))
        (chain-back N (λ _ C′ → SrcClear.marks (chain-src N C′) (l ∷ ls) (l* ∷ ls*) xb) (λ x ws* → own-mark-back N x ws* xb l ls l* ls*)
          (abroad (SR.own-seat N xb tt (nlv N xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))) C)

    ----------------------------------------------------------------------
    -- THE HANGS.

    -- A source's boundary is fair to every lane.
    bd-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} {xo : oM N q (out a)} → BdFair Ψ ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z* → Chain N xo → SFair N xo asRoot z z*
    bd-lane N {z} {z*} {xo = xo} bf (own ls* e e*) =
      subst₂ (λ w w* → Fair Ψ ρ N w w* asRoot z z*) (sym e) (sym e*) (BdFair.below bf (_ , xo , tt , nlv N xo) (ix 1) [] (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*))
    bd-lane N bf (queued B C) = behind-see N B (bd-lane N bf C)

    -- No mark of the source's lies in a lane's world, nor one of a lane's
    -- in that of a lane queued under it.
    src-out : ∀ N {z q a} {xo : oM N q (out a)} → Mark (bdP n s ρ uρ (dbd (lw env)) p N) z → Chain N xo → ¬ World ρ N (RS N xo) z
    src-out N {z} {xo = xo} mk (own _ e _) w = row-out n s uρ (lw env) ad {N} mk xo (subst (λ v → World ρ N v z) e w)
    src-out N mk (queued B C) w = src-out N mk C (nest⁼ (behind-world N B) w)

    lane-out : ∀ N {z q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Under N xo′ xo
             → Mark (Rel.Bd (Out.rel (LaneRec.lane (RC N xo))) N) z → ¬ World ρ N (RS N xo′) z
    lane-out N {z} {xo = xo} (under₁ (mkBehind c y _ _ e _ _)) (b , g , bd , at) w =
      row-out n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) {N} (b , g , SameBd.to (Out.bd-pin (LaneRec.lane (RC N xo))) bd , at) (rt-tab N xo y)
        (subst (λ v → World ρ N v z) e w)
    lane-out N (under⁺ B U) mk w = lane-out N U mk (nest⁼ (behind-world N B) w)
