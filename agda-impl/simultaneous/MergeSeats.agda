{-# OPTIONS --guardedness #-}

-- THE PLAIN MERGE'S SEATING, ORDERED, AND ITS PARTS: `MergeParts` over
-- the seating each lane has under its value's row, and where the merge
-- ends as its image does.
module simultaneous.MergeSeats where

open import Data.Bool using (Bool; true)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; ⊑-snoc; ⊑-snoc⁺; plain-ix; inW; Hots; module InvAt)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ticks; ≺-≼-≺; ≼-≺-≺; ≺-ext)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; Mode; Ren; _⊕ˡ_; ⊑-⊕ˡ; inst-ˡ; Twin; Ahead; twin-sym; twin-ext; under-past; ⊑-cmp)
open import simultaneous.TableDen using (Admits; Aligned; admits-row; den; dlist; row-free; tab-at; under-w)
open import simultaneous.TableFair using (leading; LinkedOn; lv-of; Parts; Fair; good; Good; fresh-ext)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; rel-twin; rel-pre)
open import simultaneous.LaneEndSched using (laneXt; laneX)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec; flip⇔; ⇔-subst; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)

module MergeSeats {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- THE MERGE'S SEATING, ORDERED: each lane subscribes under its value's
  -- row, so the source's other rows are fair to it (`below`), and through
  -- it another lane's rows (`lane-fair`); its value's marker lies before
  -- the lane's subscription, and its image before the lane's elaborated
  -- subscription (`mark-twin`).
  module MergeSeat {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
    open Joins J
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lZs; lφ-ˡ)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J using (SeatOrd; module SeatOrd; LParts; src-after; src-parts; src-fresh; lane-fresh)
    open Seating mergeSeat using (RT; RT*)

    LS : Pos → List Label
    LS st = ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ laneXt st

    LFair : ℕ → Pos → Mode → Pos → Pos → Set₁
    LFair N q = Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q))

    -- A value's lane subscribes under its row's image.
    lx-eq : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → RO.φ N q ⊕ˡ (sub c₁ ∷ LS (st* N q)) ≡ laneX (st* N q)
    lx-eq N {q} xo = subst (λ z → RO.φ N q ⊕ˡ (sub c₁ ∷ LS z) ≡ laneX z) (sym (st*-val (proj₁ (mg-valAt N xo)))) refl

    -- The source's other rows, and its puts, fair to a value's lane.
    below : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (λ k → ¬ k ≡ q)
    below N {q} xo =
      subst (λ z → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) z (λ k → ¬ k ≡ q)) (lx-eq N xo)
        (RestAt.fair-below (Out.rest Os) N xo tt (nl-ev (RO.corr N) xo (λ ())) (ix 1) [] (sub c₁) (LS (st* N q)))

    -- Two lanes' subscriptions, each another part's from the other.
    lane-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ¬ q′ ≡ q
              → Good (maps env) ρ N (q′ ⊕ [ ix 1 ]) (laneX (st* N q′)) (q ⊕ [ ix 1 ]) (laneX (st* N q))
    lane-good N xo xo′ ne = good (seen xo′ xo (λ e → ne (sym e))) (seen xo xo′ ne) (fresh-ext (ix 1 ∷ []) (src-fresh xo))
      where
        seen : ∀ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ¬ q′ ≡ q
             → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) asRow (q′ ⊕ [ ix 1 ]) (laneX (st* N q′))
        seen {q} {q′ = q′} x x′ n =
          subst (Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) asRow (q′ ⊕ [ ix 1 ])) (lx-eq N x′)
            (proj₁ (below N x) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q′)) x′ tt (nl-ev (RO.corr N) x′ (λ ())) n)

    -- Another lane's row fair to a value's lane.
    lane-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ k′ e′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
              → LM a′ (q′ ⊕ [ ix 1 ]) N k′ e′ → (q′ ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′ → ¬ RL (RC N xo′) k′ → LFair N q asRow k′ (φ′ N k′)
    lane-fair N {q} {k′ = k′} xo xo′ ne y′ ly′ un′ nl′ =
      subst (LFair N q asRow k′) (trans (sym (lφ-ˡ (RC N xo′) k′)) (sym (lane-φ xo′ y′ ly′)))
        (proj₁ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ (lane-good N xo xo′ ne))
          [] (lZs (RC N xo′) k′) y′ un′ nl′ tt)

    -- A value's marker against its own lane's rows.
    mark-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N xo) k
              → Twin (q ⊕ [ ix 0 ]) (φ′ N (q ⊕ [ ix 0 ])) k (φ′ N k)
    mark-twin N {q} {k = k} xo y ly un nl =
      subst (λ z → Twin (q ⊕ [ ix 0 ]) z k (φ′ N k)) (sym (mg-φ-mark N xo))
        ( mk⇔ (λ _ → past {v ⊕ [ ix 0 ]} (ticks v 0)) (λ _ → ≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)
        , ⇔-subst i-s refl i-s* i-φ (flip⇔ (Corr.home (Rel.corr RL′ N ⦃ rc-ok N xo ⦄) y un nl))
        , (λ w → ≺-absurd {k} {q ⊕ [ ix 1 ]} (under-past (sib-row q ix01) (ticks q 0) w) ly)
        , (λ w → ≺-irrefl {k} (≼-≺-≺ {k} {q ⊕ [ ix 0 ]} {k} (⊑-≼ w) (≺-trans {q ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (ticks q 0) ly)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (under-past (sib-row v ix01) (ticks v 0) w)))
        , (λ w → ≺-irrefl {φ′ N k} (past {φ′ N k} (≼-≺-≺ {φ′ N k} {v ⊕ [ ix 0 ]} {v ⊕ [ ix 1 ]} (⊑-≼ w) (ticks v 0)))) )
      where
        v = val* N q
        sv : st* N q ≡ v ⊕ [ ix 1 ]
        sv = st*-val (proj₁ (mg-valAt N xo))
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        past : ∀ {z} → z ≺ (v ⊕ [ ix 1 ]) → z ≺ φ′ N k
        past {z} h = subst (z ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
          (≺-≼-≺ {z} {φL k} (≺-≼-≺ {z} {laneX (v ⊕ [ ix 1 ])}
             (≺-≼-≺ {z} {v ⊕ [ ix 1 ]} h (⊑-≼ (⊑-⊕ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])))))
             (subst (λ z → laneX z ≼ φL k) sv (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ y un nl)))
           (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        i-s : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf (q ⊕ [ ix 0 ])
        i-s = trans (inst-⊕ q [ ix 1 ]) (sym (inst-⊕ q [ ix 0 ]))
        i-s* : instantOf (laneX (st* N q)) ≡ instantOf (v ⊕ [ ix 0 ])
        i-s* = trans (cong (λ z → instantOf (laneX z)) sv) (trans (inst-ˡ (v ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ]))) (trans (inst-⊕ v [ ix 1 ]) (sym (inst-⊕ v [ ix 0 ]))))
        i-φ : instantOf (φL k) ≡ instantOf (φ′ N k)
        i-φ = sym (trans (cong instantOf (lane-φ xo y ly)) (trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))))

    -- A lane's subscription lies after the merge's, in its instant as
    -- its value's.
    mg-sub-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → p ≺ (q ⊕ [ ix 1 ]) × c₁ ≺ laneX (st* N q)
    mg-sub-after N {q} xo = ≼-≺-≺ {p} {q} {q ⊕ [ ix 1 ]} (RO.after xo) (≺-ext q [])
                          , subst (c₁ ≺_) (lx-eq N xo) (src-after N xo tt (nl-ev (RO.corr N) xo (λ ())) (sub c₁ ∷ LS (st* N q)))

    mg-sub-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a))
                → (instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p ⇔ instantOf (laneX (st* N q)) ≡ instantOf c₁)
    mg-sub-inst N {q} xo = mk⇔ to′ from′
      where
        HS = Corr.home (RO.corr N) xo tt (nl-ev (RO.corr N) xo (λ ()))
        i-S* : instantOf (laneX (st* N q)) ≡ instantOf (RO.φ N q)
        i-S* = trans (inst-ˡ (st* N q) (ix 0 ∷ ix 1 ∷ laneXt (st* N q))) (trans (cong instantOf (st*-val (proj₁ (mg-valAt N xo))))
                 (trans (inst-⊕ (val* N q) [ ix 1 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))))
        to′ : instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p → instantOf (laneX (st* N q)) ≡ instantOf c₁
        to′ e = trans i-S* (trans (Equivalence.from HS (trans (sym (inst-⊕ q [ ix 1 ])) e)) (sym ic₁))
        from′ : instantOf (laneX (st* N q)) ≡ instantOf c₁ → instantOf (q ⊕ [ ix 1 ]) ≡ instantOf p
        from′ e = trans (inst-⊕ q [ ix 1 ]) (Equivalence.to HS (trans (sym i-S*) (trans e ic₁)))

    -- Another lane's rows and puts, fair to a value's lane.
    lanes-fair₁ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                → LParts N xo′ (q ⊕ [ ix 1 ]) (laneX (st* N q)) (λ _ → ⊤)
    lanes-fair₁ N {q} {q′ = q′} xo xo′ ne =
      RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ (lane-good N xo xo′ ne)

    -- A lane pin's connect bounds the other lanes' values imaged before
    -- its elaborated pin: each is fair to the pin's lane.
    pin-past-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → (∀ {u u*} → LFair N q asRow u u* → u* ≺ p′ → u ≺ r)
               → oM N q₀ (out a₀) → ¬ q₀ ≡ q → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-past-x N xo fc xo₀ ne y₀ ly₀ lt =
      fc (lane-fair N xo xo₀ ne y₀ ly₀ tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo₀))) N ⦃ rc-ok N xo₀ ⦄) y₀ (λ ()))) lt


    mg-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → RT N xo k (pin r) → RS N xo ≺ k → lPut (RC N xo) k l
                → RT* N xo l (pin p′) → (∀ {u u*} → LFair N q asRow u u* → u* ≺ p′ → u ≺ r)
                → (xo₀ : oM N q₀ (out a₀)) → ¬ q₀ ≡ q → RT N xo₀ k₀ (out b) → RS N xo₀ ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    mg-pin-past N xo _ _ _ _ fc xo₀ ne y₀ ly₀ lt = pin-past-x N xo fc xo₀ ne y₀ ly₀ lt

    mg-hand-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′} → HandAt N k → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → ¬ k′ ≡ k
                 → Twin k (φ′ N k) k′ (φ′ N k′)
    mg-hand-twin N (_ , _ , _ , _ , _ , _ , () , _) _ _ _ _

    -- A value's marker is imaged in its elaborated lane's subscription's
    -- instant.
    mg-seat-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → instantOf (φ′ N (q ⊕ [ ix 0 ])) ≡ instantOf (st* N q)
    mg-seat-img N {q} xo =
      trans (cong instantOf (mg-φ-mark N xo))
        (trans (inst-⊕ (val* N q) [ ix 0 ]) (trans (sym (inst-⊕ (val* N q) [ ix 1 ])) (cong instantOf (sym (st*-val (proj₁ (mg-valAt N xo)))))))

    -- A lane's parts all kept are kept under any predicate.
    keep-all : ∀ {N q a w w* K} {xo : oM N q (out a)} → LParts N xo w w* (λ _ → ⊤) → LParts N xo w w* K
    keep-all (r , u) = (λ zs zs* x un nl _ → r zs zs* x un nl tt) , (λ zs zs* x pu _ → u zs zs* x pu tt)

    -- A source row a value's lane subscribes under is the value's.
    src-under : ∀ N {q a b e} → oM N q (out a) → oM N b e → b ⊑ (q ⊕ [ ix 1 ]) → b ≡ q
    src-under N {q} {b = b} {e} xo x bu = go (⊑-snoc q bu)
      where
        go : b ⊑ q ⊎ b ≡ q ⊕ [ ix 1 ] → b ≡ q
        go (inj₁ bq) = dec (b ≟ᵖ q) (λ eq → eq) (λ ne → ⊥-elim (rel-pre (Out.rel Os) x xo ne bq))
        go (inj₂ eq) = ⊥-elim (RO.flat xo (subst (λ z → oM N z e) eq x))

    -- Nor does any other source row lie over a row of a value's lane: it
    -- is in no world of the lane's, over no row of a hot, and it lies
    -- neither over nor under the lane's subscription.
    src-nlane : ∀ {N q a k e q′ e′} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N k e → oM N q′ e′ → ¬ q′ ≡ q → ¬ q′ ⊑ k
    src-nlane {N} {q} {a} {k} {q′ = q′} xo y x′ ne u =
      [ (λ fk → [ (λ v → ne (src-under N xo x′ v)) , (λ v → rel-pre (Out.rel Os) xo x′ (λ e → ne (sym e)) (⊑-trans (⊑-snoc⁺ q) v)) ]′ (⊑-cmp u fk))
      , [ (λ w → InvAt.under (tab-at n s uρ (lw env) ad N) xo x′ plain-ix w (⊑-refl q′)) , hot ]′ ]′
      (under-w (inW (InvAt.world (tab-at n (f a) uρ (lw env) (admits-row n s uρ (lw env) ad {N} xo) N) y)) u)
      where
        hot : (Σ Pos λ h → Σ Pos λ v → Hots (den (lw env) N) h × q′ ⊑ h × (h ⊕ [ sub v ]) ⊑ k) → ⊥
        hot (_ , _ , hh , le , _) = let (_ , i , _ , r) = dlist (lw env) {N} hh in row-free n s uρ (lw env) ad N x′ i r le

    below-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a))
                → Parts (maps env) ρ (Out.rel Os) N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (λ k → ¬ k ⊑ (q ⊕ [ ix 1 ]))
    below-under N {q} xo =
        (λ zs zs* x u nl nk → proj₁ (below N xo) zs zs* x u nl (λ e → nk (subst (_⊑ (q ⊕ [ ix 1 ])) (sym e) (⊑-snoc⁺ q))))
      , (λ zs zs* x pu nk → proj₂ (below N xo) zs zs* x pu (λ e → nk (subst (_⊑ (q ⊕ [ ix 1 ])) (sym e) (⊑-snoc⁺ q))))

    mergeOrd : SeatOrd
    SeatOrd.src-fair       mergeOrd N xo = src-parts (below-under N xo)
    SeatOrd.root-out       mergeOrd N {q} {a} xo x bu = a , RO.func x (subst (λ z → oM N z (out a)) (sym (src-under N xo x bu)) xo)
    SeatOrd.mark-twin      mergeOrd N {q} {k = k} xo xb bu y ly un nl =
      subst (λ z → Twin (z ⊕ [ ix 0 ]) (φ′ N (z ⊕ [ ix 0 ])) k (φ′ N k)) (sym (src-under N xo xb bu)) (mark-twin N xo y ly un nl)
    SeatOrd.mark-sub       mergeOrd N {q} xo xb bu = subst (λ z → (z ⊕ [ ix 0 ]) ≺ (q ⊕ [ ix 1 ])) (sym (src-under N xo xb bu)) (ticks q 0)
    SeatOrd.lanes-hang     mergeOrd N xo xo′ ne = inj₁ (keep-all (lanes-fair₁ N xo xo′ ne))
    SeatOrd.sub-after      mergeOrd = mg-sub-after
    SeatOrd.sub-inst       mergeOrd = mg-sub-inst
    SeatOrd.hand-twin      mergeOrd = mg-hand-twin
    SeatOrd.pin-past       mergeOrd = mg-pin-past
    SeatOrd.hand-lane-twin mergeOrd = λ { N (_ , _ , _ , _ , _ , _ , () , _) }
    SeatOrd.seat-img       mergeOrd = mg-seat-img

  -- THE PLAIN MERGE'S PARTS, ORDERED.
  module PartsBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; LnM; mergeSeat)
    open MergeCorr.Joiners.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (Put′; module MJ; part)
    open MergeSeat Os Ls Lc al lk J public
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd public

    put-two : ∀ N {k l} → PutSplit N k l
            → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
            ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × LnM N q a k e′ × Put′ N k l)
    put-two N (inj₁ s)        = inj₁ s
    put-two N (inj₂ (inj₁ s)) = inj₂ s
    put-two N (inj₂ (inj₂ ((_ , _ , _ , _ , _ , _ , () , _) , _)))

    mg-put-split : ∀ N {k e l} → MJ.Jc N k e → Put′ N k l
                 → (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
                 ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → oM N q (out a) × LnM N q a k e′ × Put′ N k l)
    mg-put-split N j pl = put-two N (part-put N (part j) pl)

  -- THE PLAIN MERGE'S END, decided as its image's.
  module PartsOrd {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open MergeCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    open PartsBy Os Ls Lc al lk mergeJ
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat mergeJ using (src-fresh)

    lane-of-val* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} → oM N q (out a) → LM* a (val* N q ⊕ [ ix 1 ]) N l e′ → LM* a (st* N q) N l e′
    lane-of-val* N {q} {a} {l} {e′} xo y = subst (λ z → LM* a z N l e′) (sym (st*-val (proj₁ (mg-valAt N xo)))) y

    lend-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N c end → Σ (Ev B) λ e → TR (Pd (mergeᶠ nothing) N) c e × Unpinned e
    lend-row N {c = c} xo y =
      dec (done? N c) (λ d → end , j← (Joining.lend xo tt (y , lane-past N xo y) (λ ()) (λ ()) d) tt , tt)
                      (λ nd → skip , j← (Joining.lpass xo tt (y , lane-past N xo y) (λ ()) (λ ()) nd) tt , tt)

    -- A value orders against a source row as its image does.
    vo-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e₀} → oM N c e₀ → (∀ {a′} → ¬ e₀ ≡ out a′) → Unpinned e₀ → ¬ RO.Late N c
           → ∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c)
    vo-src N {c} x ne u nl {q} {a} xo =
      mk⇔ (λ lt → subst (val* N q ≺_) (sym φc) (Equivalence.to tw lt)) (λ lt → Equivalence.from tw (subst (val* N q ≺_) φc lt))
      where
        φc : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
        φc = trans (mg-φ-src N x ne u) (srcAt-ˡ N (RO.φ N c))
        tw : (q ≺ c ⇔ val* N q ≺ (RO.φ N c ⊕ˡ srcZs N (RO.φ N c)))
        tw = proj₁ (twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (srcZs N (RO.φ N c))
                      (rel-twin (Out.rest Os) N xo x tt u (nl-ev (RO.corr N) xo (λ ())) nl
                        (λ eq → ne (RO.func x (subst (λ z → oM N z (out a)) eq xo)))))

    -- Two values order as their images.
    val-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → ¬ q ≡ q′ → Twin q (val* N q) q′ (val* N q′)
    val-twin N xo xo′ ne =
      twin-ext [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])
        (rel-twin (Out.rest Os) N xo xo′ tt tt (nl-ev (RO.corr N) xo (λ ())) (nl-ev (RO.corr N) xo′ (λ ())) ne)

    val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
    val≺ N {q} {q′ = q′} xo xo′ = dec (q ≟ᵖ q′) same-v (λ ne → proj₁ (val-twin N xo xo′ ne))
      where
        same-v : q ≡ q′ → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
        same-v refl = mk⇔ (λ lt → ⊥-elim (≺-irrefl {q} lt)) (λ lt → ⊥-elim (≺-irrefl {val* N q} lt))

    val-inj : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → val* N q ≡ val* N q′ → q ≡ q′
    val-inj N {q} {q′ = q′} xo xo′ eq = dec (q ≟ᵖ q′) (λ e → e) (λ ne → ⊥-elim (v-apart (val-twin N xo xo′ ne)))
      where
        v-apart : Twin q (val* N q) q′ (val* N q′) → ⊥
        v-apart (_ , _ , _ , _ , na , _) = na (subst (val* N q ⊑_) eq (⊑-refl (val* N q)))

    -- Another value is fair to a lane (`below`).
    val-fair-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) → oM N q′ (out a′) → ¬ q′ ≡ q
                  → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) asRow q′ (val* N q′)
    val-fair-lane N xo x′ ne = proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (RO.corr N) x′ (λ ())) ne

    -- A lane's shown row, another value, and their images.
    row-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
             → oM N q₂ (out a₂) → ¬ q₂ ≡ q → Twin k (lφ (RC N xo) k) q₂ (val* N q₂)
    row-twin N {q} {k = k} {q₂ = q₂} xo y un nl xo₂ ne =
      twin-sym (subst (Twin q₂ (val* N q₂) k) (sym (lφ-ˡ (RC N xo) k)) (twin-ext [] [] [] (lZs (RC N xo) k)
        (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
           (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev (RO.corr N) xo₂ (λ ())) ne) (inj₂ (leading (src-fresh xo₂))) y un nl)))

    row< : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
         → oM N q₂ (out a₂) → ¬ q₂ ≡ q → (k ≺ q₂ ⇔ lφ (RC N xo) k ≺ val* N q₂)
    row< N xo y un nl xo₂ ne = proj₁ (row-twin N xo y un nl xo₂ ne)

    -- A lane's put, another value, and its image.
    val-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e l′ q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
              → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ → oM N q₂ (out a₂) → ¬ q₂ ≡ q → Ahead k l′ q₂ (val* N q₂)
    val-ahead N xo y P xo₂ ne =
      RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
        (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo₂ tt (nl-ev (RO.corr N) xo₂ (λ ())) ne) (src-nlane xo y xo₂ ne) y P

    -- Another value before a lane's shown row exactly where its image is
    -- before the row's.
    row> : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → Unpinned e → ¬ RL (RC N xo) k
         → oM N q₂ (out a₂) → ¬ q₂ ≡ q → (q₂ ≺ k ⇔ val* N q₂ ≺ lφ (RC N xo) k)
    row> N xo y un nl xo₂ ne = proj₁ (twin-sym (row-twin N xo y un nl xo₂ ne))

    -- A value orders against a lane's row as its image does: its own
    -- lane's past both, another's as the lane's record orders them.
    vo-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q₁ a₁ c} (xo₁ : oM N q₁ (out a₁)) → LM a₁ (q₁ ⊕ [ ix 1 ]) N c end → (q₁ ⊕ [ ix 1 ]) ≺ c
            → ∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c)
    vo-lane N {q₁} {c = c} xo₁ y ly {q} xo = dec (q ≟ᵖ q₁) own-l other-l
      where
        own-l : q ≡ q₁ → (q ≺ c ⇔ val* N q ≺ φ′ N c)
        own-l refl =
          mk⇔ (λ _ → ≺-trans {val* N q} {st* N q} {φ′ N c} (subst (val* N q ≺_) (sym (st*-val (proj₁ (mg-valAt N xo₁)))) (≺-ext (val* N q) []))
                       (subst (st* N q ≺_) (sym (lane-φ xo₁ y ly)) (lane-past* N xo₁ (lane-end* N xo₁ y))))
              (λ _ → ≺-trans {q} {q ⊕ [ ix 1 ]} {c} (≺-ext q []) ly)
        other-l : ¬ q ≡ q₁ → (q ≺ c ⇔ val* N q ≺ φ′ N c)
        other-l ne = proj₁ (twin-lane N xo₁ y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo₁))) N ⦃ rc-ok N xo₁ ⦄
                     (proj₁ (below N xo₁) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) xo tt (nl-ev (RO.corr N) xo (λ ())) ne)
                     (inj₂ (leading (src-fresh xo))) y tt (nl-ev (lane-corr (RC N xo₁) ⦃ rc-ok N xo₁ ⦄) y (λ ()))))

    -- A JOIN ON THE MERGE'S SEATING ENDS AS ITS IMAGE DOES, whatever its
    -- joiner, where a value's lane is cut off exactly where its image's
    -- is: the merge's order facts carry every part, and the joiner enters
    -- only through which lanes run and where each is cut off.
    module DoneBy (J : Joiner)
                  (off→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → oM N q′ (out a′) → (q′ ≺ c ⇔ val* N q′ ≺ φ′ N c))
                        → oM N q (out a) → Joiner.Off J N q c → Joiner.Off* J N (val* N q) (φ′ N c))
                  (off← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} → (∀ {q′ a′} → oM N q′ (out a′) → (q′ ≺ c ⇔ val* N q′ ≺ φ′ N c))
                        → oM N q (out a) → Joiner.Off* J N (val* N q) (φ′ N c) → Joiner.Off J N q c) where
      module DJ = Joins J

      -- A JOIN ENDS AS ITS IMAGE DOES, at a merge row each value orders
      -- against as its image does: the outer's end by its image's, each
      -- lane's by its image's (`lane-end*`, `Corr.shown←`), placed alike by
      -- the parts' order (`≼-img`).
      done-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {c e} → TR (Pd (mergeᶠ nothing) N) c e → Unpinned e → ¬ Late′ N c
              → (∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ φ′ N c))
              → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (φ′ N c)
      done-at N {c} x un nl vo = mk⇔ to from
        where
          ord : ∀ {k} → (Σ (Ev B) λ e′ → TR (Pd (mergeᶠ nothing) N) k e′ × Unpinned e′) → ¬ Late′ N k → (k ≼ c ⇔ φ′ N k ≼ φ′ N c)
          ord (_ , x₀ , un₀) nl₀ = ≼-img N x₀ x un₀ un nl₀ nl

          img-lane : ∀ {q a} (xo : oM N q (out a)) → Ended (LnM N q a) c → Ended (LnM* N (val* N q) a) (φ′ N c)
          img-lane xo (c₀ , (y , ly) , le) =
            lφ (RC N xo) c₀ , mg-lane-at* N xo (lane-end* N xo y)
            , subst (_≼ φ′ N c) (lane-φ xo y ly) (Equivalence.to (ord (lend-row N xo y) (lane-end-late xo y ly)) le)

          lane-of : ∀ {q* a*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → oM* N q* (out a*) → DJ.Runs* N q* → q* ≺ φ′ N c
                  → ¬ DJ.Off* N q* (φ′ N c)
                  → (∀ {q a} → oM N q (out a) → DJ.Runs N q → q ≺ c → ¬ DJ.Off N q c → Ended (LnM N q a) c) → Ended (LnM* N q* a*) (φ′ N c)
          lane-of (q , a , xo , refl) xo* r* lt* nc* ls =
            subst (λ a′ → Ended (LnM* N (val* N q) a′) (φ′ N c)) (sym (each-func xo* (each-row xo)))
              (img-lane xo (ls xo (DJ.runs← N xo r*) (Equivalence.from (vo xo) lt*) (λ cu → nc* (off→ N vo xo cu))))

          to : DJ.MJ.J.Done N c → DJ.MJ*.J.Done N (φ′ N c)
          to ((c₀ , x₀ , le) , ls) =
            (srcφ N c₀ , each-end N (s*-end x₀) , subst (_≼ φ′ N c) (mg-φ-src N x₀ (λ ()) tt) (Equivalence.to (ord (oend-row N x₀) (end-late x₀)) le))
            , (λ xo* r* lt* nc* → lane-of (mg-val← N xo*) xo* r* lt* nc* ls)

          lane-from : ∀ {q a l₀} (xo : oM N q (out a)) → l₀ ≼ φ′ N c
                    → (Σ Pos λ k → Σ (Ev B) λ e₀ → l₀ ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e₀ × Unpinned e₀ × ¬ RL (RC N xo) k × Matches e₀ end)
                    → Ended (LnM N q a) c
          lane-from {q} {a} xo le* (k , e₀ , eq , yk , un₀ , _ , mt) =
            k , (y , ly) , Equivalence.from (ord (lend-row N xo y) (lane-end-late xo y ly)) (subst (_≼ φ′ N c) (trans eq (sym (lane-φ xo y ly))) le*)
            where
              y = subst (LM a (q ⊕ [ ix 1 ]) N k) (ends un₀ mt) yk
              ly = lane-past N xo y

          lane-back : ∀ {q a} (xo : oM N q (out a)) → Ended (LnM* N (val* N q) a) (φ′ N c) → Ended (LnM N q a) c
          lane-back xo (l₀ , (y* , _) , le*) = lane-from xo le* (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-of-val* N xo y*) tt)

          o-back : ∀ {l₀} → l₀ ≼ φ′ N c → (Σ Pos λ c₀ → oM N c₀ end × l₀ ≡ srcφ N c₀) → Ended (oM N) c
          o-back le* (c₀ , x₀ , eq) =
            c₀ , x₀ , Equivalence.from (ord (oend-row N x₀) (end-late x₀)) (subst (_≼ φ′ N c) (trans eq (sym (mg-φ-src N x₀ (λ ()) tt))) le*)

          from : DJ.MJ*.J.Done N (φ′ N c) → DJ.MJ.J.Done N c
          from ((l₀ , x₀* , le*) , ls*) =
            o-back le* (each-end← N x₀*)
            , (λ xo r lt nc → lane-back xo (ls* (each-row xo) (DJ.runs→ N xo r) (Equivalence.to (vo xo) lt) (λ cu* → nc (off← N vo xo cu*))))

      done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (srcφ N c)
      done-src N {c} x =
        subst (λ z → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N z) (mg-φ-src N x (λ ()) tt)
          (done-at N (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (end-late x)
             (λ {q} {a} → vo-src N x (λ ()) tt (nl-ev (RO.corr N) x (λ ())) {q} {a}))
        where r = oend-row N x

      done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N (lφ (RC N xo) c)
      done-lane N {c = c} xo y ly =
        subst (λ z → DJ.MJ.J.Done N c ⇔ DJ.MJ*.J.Done N z) (lane-φ xo y ly)
          (done-at N (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) (lane-end-late xo y ly) (λ {q′} {a′} → vo-lane N xo y ly {q′} {a′}))
        where r = lend-row N xo y

    open DoneBy mergeJ (λ _ _ _ ()) (λ _ _ _ ()) using (done-src; done-lane) public
