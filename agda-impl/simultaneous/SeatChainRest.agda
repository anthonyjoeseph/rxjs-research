{-# OPTIONS --safe --guardedness #-}

-- WHAT A CHAINED SEATING OWES ITS JOINER'S ORDER
-- (`JoinGenRest.GenRest.Rests`): each fact is the
-- source's record's at the value a chain begins at,
-- carried to a queued lane from under the end it waited on.
module simultaneous.SeatChainRest where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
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
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.PosDown using (down; lvl-sub*)
open import simultaneous.RowOut using (pin-out)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableDen using (Admits; Aligned; tab-at; dlist)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; World; at-hot)
open import simultaneous.TableFair using (LinkedOn; Fair; Good; good; there′; back; fair-to; fair-dn; fair-ext; Abroad; abroad; beyond)
open import simultaneous.TablePos using (asRow; Ren; Tab*; wk; _⊕ˡ_; ⊑-⊕ˡ; Order; ord-down; Lvl; cut; twin-ext)
open import simultaneous.TableKit using (TR)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.LaneEndSched using (laneX; readerR)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.SeatChain using (module SeatChain)
open import simultaneous.Budget using (Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module SeatChainRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  module Over (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J
    open SeatUnder.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk plain hiding (RC; RS; RS*)
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lzs-sub)
    open SeatChain.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk plain
    private
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))
      Ψ = maps env

    -- The labels a value's lane is elaborated under, past its value's
    -- image; and those the source is, past the joiner's subscription.
    oZs : List Label → List Label
    oZs ls* = sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ls*

    spZs : List Label
    spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

    to-src : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ p sp* b u u*
    to-src = fair-dn {Ψ = Ψ} {ρ = ρ} {p = p} {p* = p*} [] spZs

    good-src : ∀ {w w*} → Good Ψ ρ p p* w w* → Good Ψ ρ p sp* w w*
    good-src (good t b w) = good (to-src t) (fair-ext {Ψ = Ψ} {ρ = ρ} [] spZs b) w

    ----------------------------------------------------------------------
    -- WHAT IS FAIR TO THE JOINER is fair to each lane.

    own-fair : ∀ {q a} → oM q (out a) → ∀ ls* {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ (q ⊕ [ ix 1 ]) (own* q ls*) b u u*
    own-fair {q} xo ls* F = fair-to {Ψ = Ψ} {ρ = ρ} {p = p} {p* = p*} (λ {b} {u} {u*} G → at {b} {u} {u*} G) (at F) F
      where
        at : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Order b u u* (q ⊕ [ ix 1 ]) (own* q ls*)
        at {b} {u} {u*} G = ord-down {b} {u} {u*} {q} {RO.φ q} (ix 1 ∷ []) (oZs ls*) (SR.twin (to-src G) xo tt (nlv xo))

    chain-fair : ∀ {q a} {xo : oM q (out a)} → Chain xo → ∀ {b u u*} → Fair Ψ ρ p p* b u u* → SFair xo b u u*
    chain-fair {xo = xo} (own ls* e e*) {b} {u} {u*} F = subst₂ (λ w w* → Fair Ψ ρ w w* b u u*) (sym e) (sym e*) (own-fair xo ls* F)
    chain-fair (queued B C) F = behind-see B (chain-fair C F)

    own-seen : ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* p p* → q ≺ p
             → ∀ {qv a} → oM qv (out a) → ∀ ls* → Lvl q q* (qv ⊕ [ ix 1 ]) (own* qv ls*)
    own-seen {q} {q*} al′ ct qp {qv} xo ls* =
      down (cut (SR.seen al′ (lvl-sub* ct qp* spZs) qp) xo tt (nlv xo))
        (≺-≼-≺ {q} {p} {qv} qp (RO.after xo)) (≺-≼-≺ {q*} {sp*} {RO.φ qv} (≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))) (RO.after-φ xo tt (nlv xo)))
        (ix 1 ∷ []) (oZs ls*)
      where
        qp* : q* ≺ p*
        qp* = proj₁ ct qp

    chain-seen : ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* p p* → q ≺ p
               → ∀ {qv a} {xo : oM qv (out a)} → Chain xo → Lvl q q* (RS xo) (laneX (RS* xo))
    chain-seen {q} {q*} al′ ct qp {xo = xo} (own ls* e e*) = subst₂ (Lvl q q*) (sym e) (sym e*) (own-seen al′ ct qp xo ls*)
    chain-seen {q} {q*} al′ ct qp (queued {xo₁ = xo₁} (mkBehind c y ly _ e ls* e*) C) =
      subst₂ (Lvl q q*) (sym e) (sym (trans e* (lφ-ext R c (ix 1 ∷ ls*))))
        (down (cut (RL′.seen R al′ L qs) (rt-tab xo₁ y) tt nl)
          (≺-trans {q} {RS xo₁} {c} qs ly)
          (≺-≼-≺ {q*} {laneX (RS* xo₁)} {φc} (proj₁ L qs) (Rel.after-φ (Out.rel (LaneRec.lane R)) (rt-tab xo₁ y) tt nl))
          (ix 1 ∷ []) (sub (readerR (RS* xo₁)) ∷ (proj₁ (lzs-sub R c) ++ (ix 1 ∷ ls*))))
      where
        R = RC xo₁
        φc = Rel.φ (Out.rel (LaneRec.lane R)) c
        nl = end-nl xo₁ y ly
        L = chain-seen al′ ct qp C
        qs : q ≺ RS xo₁
        qs = ≺-trans {q} {p} {RS xo₁} qp (proj₁ (chain-after C))

    -- Every lane is subscribed in the joiner's world, one behind another
    -- in that other's.
    row-world : ∀ {A′} (o : Obs Timeline Γ A′) {w y e} → Admits (lw env) w → TR (Tab n o ρ w) y e → World ρ w (y ⊕ [ ix 1 ])
    row-world o {w} aw x =
      w-mono⁼ (λ hh → let (_ , i , _ , r) = dlist (lw env) hh in at-hot ρ i r)
        (inW (step (inW (InvAt.world (tab-at n o (lw env) aw) x)) plain-ix))

    behind-world : ∀ {q a q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁ → World ρ (RS xo₁) (RS xo)
    behind-world {xo₁ = xo₁} (mkBehind c y _ _ e _ _) =
      subst (World ρ (RS xo₁)) (sym e) (row-world (f (LaneRec.a (RC xo₁))) (LaneRec.adm (RC xo₁)) (rt-tab xo₁ y))

    chain-world : ∀ {q a} {xo : oM q (out a)} → Chain xo → World ρ p (RS xo)
    chain-world {xo = xo} (own _ e _) = subst (World ρ p) (sym e) (row-world s ad xo)
    chain-world (queued B C) = nest⁼ (chain-world C) (behind-world B)

    -- A pin of the source's connecting past a lane's subscription leads
    -- nothing in its world: past the value the lane's chain begins at,
    -- whose child's world holds every lane queued behind.
    chain-pin : ∀ {q a k r l′ p′} {xo : oM q (out a)} → Chain xo → oM k (pin r) → RO.Put k l′ → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′)
              → laneX (RS* xo) ≺ p′ → ∀ {y} → World ρ (RS xo) y → ¬ r ⊑ y
    chain-pin {q} {p′ = p′} {xo = xo} (own ls* e e*) xk pu yl lt {y} w =
      pin-out n s (lw env) ad xo xk
        (SR.pin-own xo tt (nlv xo) xk pu yl (≼-≺-≺ {RO.φ q} {own* q ls*} {p′} (⊑-≼ (⊑-⊕ˡ (RO.φ q) (oZs ls*))) (subst (_≺ p′) e* lt)))
        (subst (λ v → World ρ v y) e w)
    chain-pin {p′ = p′} {xo = xo} (queued {xo₁ = xo₁} B C) xk pu yl lt w =
      chain-pin C xk pu yl (≺-trans {laneX (RS* xo₁)} {laneX (RS* xo)} {p′} (proj₂ (behind-past B)) lt) (nest⁼ (behind-world B) w)

    ----------------------------------------------------------------------
    -- A LANE'S SUBSCRIPTION, a row's to another part.

    LRow : ∀ {q a} → oM q (out a) → Pos → Pos → Set₁
    LRow xo w w* = Fair Ψ ρ w w* asRow (RS xo) (laneX (RS* xo))

    -- Along a chain: from the value it begins at, where the other part is
    -- fair to every lane.
    chain-back : ∀ {w w*} → (∀ {q a} (xo : oM q (out a)) → Chain xo → SFair xo asRow w w*)
               → (∀ {q a} → oM q (out a) → ∀ ls* → Fair Ψ ρ w w* asRow (q ⊕ [ ix 1 ]) (own* q ls*))
               → Abroad Ψ ρ w w* → ∀ {q a} {xo : oM q (out a)} → Chain xo → LRow xo w w*
    chain-back {w} {w*} T₀ O₀ _ {xo = xo} (own ls* e e*) = subst₂ (Fair Ψ ρ w w* asRow) (sym e) (sym e*) (O₀ xo ls*)
    chain-back T₀ O₀ W (queued {xo₁ = xo₁} B C) = back (step-good B (good (T₀ xo₁ C) (chain-back T₀ O₀ W C) W))

    seat-back : ∀ {q a w w*} {xo : oM q (out a)} → Chain xo → Good Ψ ρ p p* w w* → LRow xo w w*
    seat-back C G = chain-back (λ _ C′ → chain-fair C′ (there′ G))
      (λ x ls* → proj₁ (SR.fair-apart (good-src G)) (ix 1 ∷ []) (oZs ls*) x tt (nlv x) tt) (beyond G) C

    -- Under a source row, not its value's.
    own-below-back : ∀ {q a b e} → oM q (out a) → ∀ ws* → oM b e → Unpinned e → ¬ RO.Late b → ¬ q ≡ b
                   → ∀ l ls l* ls* → Fair Ψ ρ (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ]) (own* q ws*)
    own-below-back xo ws* xb un nl ne l ls l* ls* = proj₁ (SR.fair-below xb un nl l ls l* ls*) (ix 1 ∷ []) (oZs ws*) xo tt (nlv xo) ne

    src-back : ∀ {q a b e} {xo : oM q (out a)} → Chain xo → oM b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late b
             → ∀ l ls l* ls* → LRow xo (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*))
    src-back C xb nv un nl l ls l* ls* = chain-back (λ _ C′ → SrcClear.rows (chain-src C′) (l ∷ ls) (l* ∷ ls*) xb un nv nl)
      (λ x ws* → own-below-back x ws* xb un nl (λ { refl → nv (RO.func xb x) }) l ls l* ls*) (abroad (SR.own-seat xb un nl l ls l* ls*)) C

    -- Under a value's marker: another value's lane by the source's row,
    -- its own a child beside.
    own-mark-back : ∀ {q a b a′} → oM q (out a) → ∀ ws* → oM b (out a′)
                  → ∀ l ls l* ls* → Fair Ψ ρ ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ]) (own* q ws*)
    own-mark-back {q} {b = b} xo ws* xb l ls l* ls* = dec (q ≟ᵖ b)
      (λ { refl → own-sib (Out.rest Os) xo tt (nlv xo) 1 (sub c₁) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ws*) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)
                    (twin-ext [] ws* (l ∷ ls) (l* ∷ ls*) (sib-twin q (val* q) {1} {0} (λ ())))})
      (λ ne → own-below-back xo ws* xb tt (nlv xb) ne (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))

    mark-back : ∀ {q a b a′} {xo : oM q (out a)} → Chain xo → oM b (out a′)
              → ∀ l ls l* ls* → LRow xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
    mark-back {b = b} {xo = xo} C xb l ls l* ls* =
      subst (λ v → LRow xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark xb))
        (chain-back (λ _ C′ → SrcClear.marks (chain-src C′) (l ∷ ls) (l* ∷ ls*) xb) (λ x ws* → own-mark-back x ws* xb l ls l* ls*)
          (abroad (SR.own-seat xb tt (nlv xb) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*))) C)
