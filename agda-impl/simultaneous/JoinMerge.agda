{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN SEATING AS A SEATED JOINER'S, over any joiner at it: the
-- merge, the switch and the exhaust.  Each value's lane is seated under
-- its own row, none is waited on and none handed off, so what the seated
-- joiner owes about lanes behind lanes is vacuous, and the rest is read
-- off the source's record by the lane's label path.

module simultaneous.JoinMerge where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≺_; _≼_; out; pin)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; inW; step; plain-ix; module InvAt)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.RowOut using (pin-out)
open import simultaneous.TablePos using (asRow; Ren; Tab*; wk; Order; Twin; twin-ext; ord-down; _⊕ˡ_; ⊑-⊕ˡ; Lvl; cut)
open import simultaneous.PosDown using (down; lvl-sub*)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.LaneEndSched using (laneX; laneXt)
open import simultaneous.TableDen using (Aligned; Admits; dlist; tab-at)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableFair using (LinkedOn; Fair; Good; good; fair-to; fair-dn; fair-ext)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; Out; RestAt; World; at-hot)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinGenRest using (module JoinGenRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

module JoinMerge {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module Base (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open Parts Os Ls using (module LaneRec)
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk using (oM; oM*; LM; LM*; RC; mergeSeat; mergePlain; mergeJ; st*; val*; st*-val; each-row; mg-val←; each-func; Joiner; module Joiner; module Joins)

    module _ (J : Joiner) where
      open Joins J using (φ′; mg-φ-mark; mark-late)
      open Joiner J using (Runs; Off; Runs*; Off*)
      open MergeSeats.MergeSeat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk J using (mergeOrd; LFair; LS; lx-eq; lane-good)

      -- A value's elaborated lane, read at its schedule's subscription.
      st-sv : ∀ {q a} → oM q (out a) → st* q ≡ val* q ⊕ [ ix 1 ]
      st-sv xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ ρι ρ* env p p* ad ad* xo))

      -- Where the core has a value, the source has one: the core's lane is
      -- that value's, seated one label under its image.
      plain-seat : ∀ {q* a*} → oM* q* (out a*)
                 → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → a ≡ a* × st* q ≡ q* ⊕ [ ix 1 ] × q* ≡ val* q
      plain-seat xo* with mg-val← xo*
      ... | q , a , xo , refl = q , a , xo , each-func (each-row xo) xo* , st-sv xo , refl

      ----------------------------------------------------------------------
      -- WHAT THE PLAIN SEATING OWES ITS ORDER (`JoinGenRest.GenRest.Rests`):
      -- each lane is subscribed one label path down from its value's row, so
      -- the source's record orders it as it does the value.
      private
        module RO = Rel (Out.rel Os)
        module SR = RestAt (Out.rest Os)

      private
        Ψ = maps env

        nlv : ∀ {q a} → oM q (out a) → ¬ RO.Late q
        nlv xo = nl-ev RO.corr xo (λ ())

        -- The source's elaborated subscription, under the join's.
        spZs : List Label
        spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

        to-src : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ p sp* b u u*
        to-src = fair-dn {Ψ = Ψ} {ρ = ρ} {p = p} {p* = p*} [] spZs

        good-src : ∀ {w w*} → Good Ψ ρ p p* w w* → Good Ψ ρ p sp* w w*
        good-src (good there′ back beyond) = good (to-src there′) (fair-ext {Ψ = Ψ} {ρ = ρ} [] spZs back) beyond

      seat-fair : ∀ {q a} (xo : oM q (out a)) {b u u*} → Fair Ψ ρ p p* b u u* → LFair q b u u*
      seat-fair {q} xo F = fair-to {Ψ = Ψ} {ρ = ρ} {p = p} {p* = p*} (λ {b} {u} {u*} G → ord {b} {u} {u*} G) (ord F) F
        where
          ord : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Order b u u* (q ⊕ [ ix 1 ]) (laneX (st* q))
          ord {b} {u} {u*} G = subst (Order b u u* (q ⊕ [ ix 1 ])) (lx-eq xo)
            (ord-down {b} {u} {u*} {q} {RO.φ q} (ix 1 ∷ []) (sub c₁ ∷ LS (st* q)) (SR.twin (to-src G) xo tt (nlv xo)))

      seat-seen : ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* p p* → q ≺ p
                → ∀ {qv a} → oM qv (out a) → Lvl q q* (qv ⊕ [ ix 1 ]) (laneX (st* qv))
      seat-seen {q} {q*} al′ ct qp {qv} xo =
        subst (Lvl q q* (qv ⊕ [ ix 1 ])) (lx-eq xo)
          (down (cut (SR.seen al′ (lvl-sub* ct qp* spZs) qp) xo tt (nlv xo))
            (≺-≼-≺ {q} {p} {qv} qp (RO.after xo)) (≺-≼-≺ {q*} {sp*} {RO.φ qv} (≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))) (RO.after-φ xo tt (nlv xo)))
            (ix 1 ∷ []) (sub c₁ ∷ LS (st* qv)))
        where
          qp* : q* ≺ p*
          qp* = proj₁ ct qp

      seat-world : ∀ {q a} → oM q (out a) → World ρ p (q ⊕ [ ix 1 ])
      seat-world xo =
        w-mono⁼ (λ hh → let (_ , i , _ , r) = dlist (lw env) hh in at-hot ρ i r)
          (inW (step (inW (InvAt.world (tab-at n s (lw env) ad) xo)) plain-ix))

      -- A pin of the source's connecting past a lane's subscription, past
      -- its value.
      seat-pin : ∀ {q a k r l′ p′} → oM q (out a) → oM k (pin r) → RO.Put k l′ → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′)
               → laneX (st* q) ≺ p′ → ∀ {y} → World ρ (q ⊕ [ ix 1 ]) y → ¬ r ⊑ y
      seat-pin {q} {p′ = p′} xo xk pu yl lt =
        pin-out n s (lw env) ad xo xk (SR.pin-own xo tt (nlv xo) xk pu yl
          (≼-≺-≺ {RO.φ q} {laneX (st* q)} {p′} (subst (RO.φ q ≼_) (lx-eq xo) (⊑-≼ (⊑-⊕ˡ (RO.φ q) (sub c₁ ∷ LS (st* q))))) lt))

      LRow : Pos → Pos → Pos → Set₁
      LRow q w w* = Fair Ψ ρ w w* asRow (q ⊕ [ ix 1 ]) (laneX (st* q))

      seat-back : ∀ {q a w w*} → oM q (out a) → Good Ψ ρ p p* w w* → LRow q w w*
      seat-back {q} {w = w} {w*} xo G =
        subst (Fair Ψ ρ w w* asRow (q ⊕ [ ix 1 ])) (lx-eq xo)
          (proj₁ (SR.fair-apart (good-src G)) (ix 1 ∷ []) (sub c₁ ∷ LS (st* q)) xo tt (nlv xo) tt)

      -- A row of the source's other than the value.
      below-back : ∀ {q a b e} → oM q (out a) → oM b e → Unpinned e → ¬ RO.Late b → ¬ q ≡ b
                 → ∀ l ls l* ls* → LRow q (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*))
      below-back {q} {b = b} xo xb un nl ne l ls l* ls* =
        subst (Fair Ψ ρ (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ])) (lx-eq xo)
          (proj₁ (SR.fair-below xb un nl l ls l* ls*) (ix 1 ∷ []) (sub c₁ ∷ LS (st* q)) xo tt (nlv xo) ne)

      src-back : ∀ {q a b e} → oM q (out a) → oM b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late b
               → ∀ l ls l* ls* → LRow q (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*))
      src-back xo xb nv un nl = below-back xo xb un nl (λ { refl → nv (RO.func xb xo) })

      -- The value's own marker: its lane's elder sibling.
      own-back : ∀ {q a} → oM q (out a)
               → ∀ l ls l* ls* → LRow q ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* q ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      own-back {q} xo l ls l* ls* =
        subst (Fair Ψ ρ ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ])) (lx-eq xo)
          (own-sib (Out.rest Os) xo tt (nlv xo) 1 (sub c₁) (LS (st* q)) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*) tw)
        where
          v = val* q
          tw : Twin (q ⊕ [ ix 1 ]) (RO.φ q ⊕ˡ (sub c₁ ∷ LS (st* q))) ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          tw = subst (λ w → Twin (q ⊕ [ ix 1 ]) w ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)))
                 (trans (sym (cong laneX (st-sv xo))) (sym (lx-eq xo)))
                 (twin-ext [] (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])) (l ∷ ls) (l* ∷ ls*) (sib-twin q v {1} {0} (λ ())))

      mark-back : ∀ {q a b a′} → oM q (out a) → oM b (out a′)
                → ∀ l ls l* ls* → LRow q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      mark-back {q} {b = b} xo xb l ls l* ls* =
        subst (λ w → LRow q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (w ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark xb)) (by (q ≟ᵖ b))
        where
          by : Dec (q ≡ b) → LRow q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          by (yesᵈ refl) = own-back xo l ls l* ls*
          by (noᵈ ne)    = below-back xo xb tt (nlv xb) ne (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)

      rests : JoinGenRest.GenRest.Rests n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk mergeSeat J mergeOrd
      rests = record
        { seat-fair = seat-fair ; seat-seen = seat-seen ; seat-world = λ xo → seat-world xo ; seat-back = seat-back
        ; src-back = src-back ; mark-back = mark-back
        ; lanes-back = λ xo xo′ ne → inj₁ (Good.there′ (lane-good xo xo′ ne))
        ; pin-off = seat-pin }
