{-# OPTIONS --guardedness #-}

-- A SEATED JOINER'S ORDER FACTS (`GenRest.Ordered`), over any seated joiner
-- whose pair `JoinGen` gives, given what its seating owes beyond
-- (`GenRest.Rests`): each row is a source row, a lane row or a hand-off
-- one label under a lane's end, and each fact is its part's carried down
-- to the row's image.
--
-- A lane's facts are its record's, read at the lane's subscription: a pair
-- fair to the joiner is fair to each lane (`Rests.seat-fair`), and one cut
-- before the joiner is cut before each lane alike (`Rests.seat-seen`).
-- Which rows are fair to a lane is its seating's order (`SeatOrd`): a
-- source row not over the lane's subscription, a marker over it by the
-- marker's twin; another lane's rows, or, the lane queued under the
-- other's end, the end through its own record's mark.
--
-- The facts are stated over the joiner's own maps, so a consumer whose
-- record holds exactly them takes each as its field.

module simultaneous.JoinGenRest where

open import Data.Bool using (T; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; sub; last; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; _≼_; Ev; out; skip; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-refl)
open import denotation.Laws.BoundedInv using (first-child)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.TableEnv using (LinkedOn; lv-of; RestAt; AlignedAt; alignedAt-r*; Ren; Maps; EnvR; maps; lw; lw*; Admits; Aligned;
  Linked; Alike; Placed; hotMap; shownᵇ; Fair; fair; Order; Ahead; Twin; EnvCut; BdFair; LaneFair; LaneFree; Out; _⊕ˡ_; rel-twin; rel-pre; ord-back;
  apart-ext; Lvl; alike; cut; cut-put; ⊑-⊕ˡ; fair-to; ord-down; ahead-up; twin-ext; twin-sym; fair-dn; linked-l*; linked-r*; tab-func; lt-up; before-lane; lane-of-ext; row-free)
  renaming (LaneAt to EnvLaneAt)
open import simultaneous.LaneEndSched using (readerR; laneX)
open import simultaneous.JoinHang using (sib-apart; cons-of)
open import simultaneous.JoinRest using (lvl-wk; lvl-sub*; pl-sub*; pa-ext; down)
open import simultaneous.MergeParts using (⊕ˡ-++; below-mark)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec; skip-out)
open import simultaneous.JoinGen using (module JoinGen)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.Modulus using (ticks)

-- A twin pair is ahead of each other.
tw-ah : ∀ {u u* y y*} → Twin u u* y y* → Ahead u u* y y*
tw-ah (o , _ , _ , b , c , d) = o , c , d , b

-- A pair fair as a row is fair as a placement.
fair-tf : ∀ {Γ} {Ψ : Maps Γ} {ρ N f f* u u*} → Fair Ψ ρ N f f* true u u* → Fair Ψ ρ N f f* false u u*
fair-tf {u* = u*} (fair o td al _ _ _ _) = fair (tw-ah o) (u* , td , ≼-refl {u*}) (λ i r un nl nu → tw-ah (al i r un nl nu)) (λ ()) (λ ()) (λ ()) (λ ())

end-out : ∀ {X : Set} {a : X} → _≡_ {A = Ev X} end (out a) → ⊥
end-out ()

out-inj : ∀ {X : Set} {a a′ : X} → _≡_ {A = Ev X} (out a) (out a′) → a ≡ a′
out-inj refl = refl

pin-inj : ∀ {X : Set} {x y : Pos} → _≡_ {A = Ev X} (pin x) (pin y) → x ≡ y
pin-inj refl = refl

module JoinGenRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenRest {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (lput-xr; lput-x; SFair; LParts; RootMark; lZs; lφ-ˡ; lp-row; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; hand-put; part-put; PutSplit; lput-end; Base; base; Kind; obase; base-one; not-base; val-img; outer-fair; twin-x; lanes-fair)
    open JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (module Pairs)
    open Pairs Hd using (LX; module PairBy)
    module SO = MergeParts.SeatOrdOf.SeatOrd SO

    Ψ : Maps Γ
    Ψ = maps env

    -- The joiner's rows and puts, and their descendants, fair to a pair:
    -- `Parts` at the joiner's own maps.
    JParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
    JParts N w w* Keep =
        (∀ {k e} zs zs* → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Keep k → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
      × (∀ {k e l} zs zs* → TR (Pd op N) k e → Put′ N k l → Keep k → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))

    -- A pair fair to the joiner seen as another part's.
    JXj : ℕ → Pos → Pos → Set₁
    JXj N z z* = EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Pd op N)) (φ′ N) (Late′ N) z z*

    -- WHAT THE SEATING OWES ITS ORDER: a pair fair to the joiner fair to
    -- each lane, one cut before it cut before each lane alike.
    SeatFair : Set₁
    SeatFair = ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) {b u u*} → Fair Ψ ρ N p p* b u u* → SFair N xo b u u*

    SeatSeen : Set₁
    SeatSeen = ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl true q q* p p* → q ≺ p
             → ∀ {qv a} (xo : oM N qv (out a)) → Lvl true q q* (RS N xo) (laneX (RS* N xo))

    UnderBd : Set₁
    UnderBd = ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
            → LX N xo z z* → ¬ z ⊑ RS N xo′ → SFair N xo′ true z z*

    record Rests : Set₁ where
      field
        seat-fair : SeatFair
        seat-seen : SeatSeen

    module Ordered (Rs : Rests) where
      open Rests Rs
      module SR = RestAt (Out.rest Os)
      module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

      φL : ∀ {N} → LaneRec N → Pos → Pos
      φL {N} L = Rel.φ (Out.rel (LaneRec.lane L)) N

      nlv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ RO.Late N q
      nlv N xo = nl-ev (RO.corr N) xo (λ ())

      -- A lane row's image is the lane's, read one path down; a hand-off's
      -- one label under its end's.
      lane-img : ∀ N {q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → φ′ N k ≡ φL (RC N xo) k ⊕ˡ lZs (RC N xo) k
      lane-img N {k = k} xo y ly = trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)

      hand-img : ∀ N {q a c} (xo : oM N q (out a)) → RT N xo c end → Hand N c
               → φ′ N (c ⊕ [ ix 0 ]) ≡ φL (RC N xo) c ⊕ˡ (lZs (RC N xo) c ++ ix 0 ∷ [])
      hand-img N {c = c} xo y h =
        trans (hand-φ N xo y h) (trans (cong (_⊕ [ ix 0 ]) (lφ-ˡ (RC N xo) c)) (sym (⊕ˡ-++ (φL (RC N xo) c) (lZs (RC N xo) c) (ix 0 ∷ []))))

      end-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ¬ RL (RC N xo) c
      end-nl N xo y ly = lane-nl xo y ly (lane-end-late xo y ly)

      -- A row of a value's lane, read at another proof of the value.
      sameL : ∀ N {q q′ a a′ k e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → q′ ≡ q → RT N xo′ k e → Σ (RT N xo k e) λ _ → RS N xo ≺ k
      sameL N xo xo′ refl y′ with o-func xo xo′
      ... | refl = rt-irr N xo′ xo y′ , lane-past N xo (rt-irr N xo′ xo y′)

      -- A row not handed off at an end is no end handed off.
      not-hand : ∀ N {q a k e₀ c} (xo : oM N q (out a)) → RT N xo k e₀ → (e₀ ≡ end → ¬ Hand N k) → RT N xo c end → Hand N c → ¬ c ≡ k
      not-hand N xo y nh yc h refl = nh (tab-func n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) (rt-tab N xo y) (rt-tab N xo yc)) h

      handAt : ∀ N {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → HandAt N (c ⊕ [ ix 0 ])
      handAt N xo y ly h = _ , _ , xo , _ , y , ly , h , refl

      ----------------------------------------------------------------------
      -- FAIRNESS CARRIED TO THE PARTS.

      fair-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p sp* b u u*
      fair-src N = fair-dn {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (λ ())

      -- THE LANES A SHOWN LANE ROW'S DESCENDANTS LIE UNDER: each under its
      -- image, its reader seen from a pair fair to the lane as another
      -- part's.  A lane queued under another's end subscribes under no lane
      -- of a reader the other's pair lies in.
      jg-row-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e l ls h t} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y
                → T (shownᵇ e) → ¬ Late′ N y → EnvLaneAt Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φL (RC N xo) y ⊕ˡ (h ∷ t))
      jg-row-at N {l = l} {ls} {h} {t} xo y _ sh _ =
        lane-of-ext {Ψ = Ψ} {ρ = ρ} {N = N} (RL′.cuts (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) sh)
          (λ i r → row-free n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N (rt-tab N xo y) i r) (l ∷ ls) (h ∷ t)

      postulate
        jg-row-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e l ls h t} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y
                    → T (shownᵇ e) → ¬ Late′ N y → ∀ {u u*} → SFair N xo true u u* → LaneFair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φL (RC N xo) y ⊕ˡ (h ∷ t)) u u*

      ----------------------------------------------------------------------
      -- ORDER AGAINST A FAIR PAIR (`twin`, `put-ahead`).

      tw-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* k} → Fair Ψ ρ N p p* b u u* → Base N k → Order b u u* k (φ′ N k)
      tw-base N {b} {u} {u*} F (base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
        subst₂ (Order b u u*) (sym at) (sym img) (ord-down {b} {u} {u*} {b₀} {RO.φ N b₀} zs zs* (SR.twin N (fair-src N F) x₀ u₀ nl₀))

      tw-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* q a k e} → Fair Ψ ρ N p p* b u u* → (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k
              → Unpinned e → ¬ RL (RC N xo) k → Order b u u* k (φ′ N k)
      tw-lane N {b} {u} {u*} {k = k} F xo y ly un nl =
        subst (Order b u u* k) (sym (lane-img N xo y ly))
          (ord-down {b} {u} {u*} {k} {φL (RC N xo) k} [] (lZs (RC N xo) k) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (seat-fair N xo F) (rt-tab N xo y) un nl))

      tw-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* q a c} → Fair Ψ ρ N p p* b u u* → (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
              → Order b u u* (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
      tw-hand N {b} {u} {u*} {c = c} F xo y ly h =
        subst (Order b u u* (c ⊕ [ ix 0 ])) (sym (hand-img N xo y h))
          (ord-down {b} {u} {u*} {c} {φL (RC N xo) c} (ix 0 ∷ []) (lZs (RC N xo) c ++ ix 0 ∷ [])
            (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (seat-fair N xo F) (rt-tab N xo y) tt (end-nl N xo y ly)))

      tw-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* k e} → Fair Ψ ρ N p p* b u u* → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Order b u u* k (φ′ N k)
      tw-part N F x un nl (pmark xo)              = tw-base N F (obase N x un nl (inj₂ (_ , _ , xo , refl)))
      tw-part N F x un nl (psrc x₀ ne _)          = tw-base N F (obase N x un nl (inj₁ (_ , x₀ , ne)))
      tw-part N F x un nl (plane xo y ly ee _)    = tw-lane N F xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
      tw-part N F x un nl (phand xo y ly _ _ h)   = tw-hand N F xo y ly h

      j-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Order b u u* k (φ′ N k)
      j-twin N F x un nl = tw-part N F x un nl (part (j→ x))

      -- No marker is put.
      mark-put : ∀ N {q a l} → oM N q (out a) → Put′ N (q ⊕ [ ix 0 ]) l → ⊥
      mark-put N xo pl = RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl)))

      -- A lane's put, the lane's own one label down.
      LPut : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
      LPut N xo k l = Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]

      lput : ∀ N {q a k e l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → Put′ N k l → LPut N xo k l
      lput N {k = k} xo y ly pl = lput-x {N} {RC N xo} {k} (lane-put→ xo y ly pl)

      ah-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k l} → Fair Ψ ρ N p p* true u u* → SrcPut N k l → Ahead k l u u*
      ah-src N {u} {u*} {k} F (l′ , x₀ , pu , eq , _) =
        subst (λ z → Ahead k z u u*) (sym (trans eq (srcAt-ˡ N l′))) (ahead-up (srcZs N l′) (SR.put-ahead N (fair-src N F) x₀ pu))

      ah-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* q a k e l} → Fair Ψ ρ N p p* true u u* → (xo : oM N q (out a)) → RT N xo k e → LPut N xo k l
              → Ahead k l u u*
      ah-lane N F xo y (l′ , pu , x , refl) = ahead-up (x ∷ []) (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ (seat-fair N xo F) (rt-tab N xo y) pu)

      ah-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k e l} → Fair Ψ ρ N p p* true u u* → Part N k e → Put′ N k l → Ahead k l u u*
      ah-part N F (pmark xo) pl               = ⊥-elim (mark-put N xo pl)
      ah-part N F (psrc x₀ ne _) pl           = ah-src N F (src-put N x₀ pl)
      ah-part N F (plane xo y ly ee _) pl     = ah-lane N F xo y (lput N xo y ly pl)
      ah-part N {u} {u*} {k} F (phand xo y ly _ _ h) pl =
        subst (λ z → Ahead k z u u*) (sym (hand-put N (handAt N xo y ly h) pl)) (tw-ah (twin-sym (tw-hand N F xo y ly h)))

      j-put-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k e l} → TR (Pd op N) k e → Put′ N k l → Ahead k l u u*
      j-put-ahead N F x pl = ah-part N F (part (j→ x)) pl

      ----------------------------------------------------------------------
      -- ROWS FAIR TO A PAIR (`fair-apart`, `fair-below`, `fair-mark`).

      module Asm (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {w w* : Pos} {Keep : Pos → Set}
        (SB  : ∀ {k} → Base N k → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
        (SPt : ∀ {k l} → SrcPut N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))
        (LR  : ∀ {q a k e₀} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Unpinned e₀ → ¬ Late′ N k → (e₀ ≡ end → ¬ Hand N k) → Keep k
             → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
        (LPt : ∀ {q a k e₀ l} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l → Keep k
             → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))
        (HR  : ∀ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → Keep (c ⊕ [ ix 0 ])
             → ∀ zs zs* → Fair Ψ ρ N w w* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)) where

        row : ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Keep k → ∀ zs zs*
            → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
        row x un nl (pmark xo)             = SB (obase N x un nl (inj₂ (_ , _ , xo , refl)))
        row x un nl (psrc x₀ ne _)         = SB (obase N x un nl (inj₁ (_ , x₀ , ne)))
        row x un nl (plane xo y ly ee nh)  = LR xo y ly (unp₀ ee un) nl nh
        row x un nl (phand xo y ly _ _ h)  = HR xo y ly h

        put : ∀ {k e l} → Part N k e → Put′ N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
        put (pmark xo) pl               = ⊥-elim (mark-put N xo pl)
        put (psrc x₀ ne _) pl           = SPt (src-put N x₀ pl)
        put (plane xo y ly ee _) pl     = LPt xo y ly pl
        put {k} (phand xo y ly _ _ h) pl kk zs zs* =
          subst (λ z → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (hand-put N (handAt N xo y ly h) pl)) (fair-tf (HR xo y ly h kk zs zs*))

        parts : JParts N w w* Keep
        parts = (λ zs zs* x un nl kk → row x un nl (part (j→ x)) kk zs zs*) , (λ zs zs* x pl kk → put (part (j→ x)) pl kk zs zs*)

      bse : ∀ {N k} → Base N k → Pos
      bse (base b₀ _ _ _ _ _ _ _ _ _) = b₀

      -- The hooks read off the source's parts and a lane's.
      SParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
      SParts N w w* K =
          (∀ {k e} zs zs* → oM N k e → Unpinned e → ¬ RO.Late N k → K k → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*))
        × (∀ {k l} zs zs* → oM N k skip → RO.Put N k l → K k → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))

      sb-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → ∀ {k} (B : Base N k) → K (bse B) → ∀ zs zs*
            → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
      sb-of N {w} {w*} SP (base b₀ e₀ x₀ u₀ nl₀ ys ys* at img kd) kb zs zs* =
        subst₂ (Fair Ψ ρ N w w* true) (trans (⊕ˡ-++ b₀ ys zs) (cong (_⊕ˡ zs) (sym at))) (trans (⊕ˡ-++ _ ys* zs*) (cong (_⊕ˡ zs*) (sym img)))
          (proj₁ SP (ys ++ zs) (ys* ++ zs*) x₀ u₀ nl₀ kb)

      spt-of : ∀ N {w w* K} → SParts N w w* K → ∀ {k l} → SrcPut N k l → K k → ∀ zs zs*
             → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
      spt-of N {w} {w*} SP {k} (l′ , x₁ , pu , eq , _) kk zs zs* =
        subst (λ z → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (trans eq (srcAt-ˡ N l′)))
          (subst (Fair Ψ ρ N w w* false (k ⊕ˡ zs)) (⊕ˡ-++ l′ (srcZs N l′) zs*) (proj₂ SP zs (srcZs N l′ ++ zs*) x₁ pu kk))

      lr-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* q a K} (xo : oM N q (out a)) → LParts N xo w w* K
            → ∀ {k e} → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k → K k → ∀ zs zs*
            → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
      lr-of N {w} {w*} xo LP {k} y ly un nl kk zs zs* =
        subst (λ z → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (lane-img N xo y ly))
          (subst (Fair Ψ ρ N w w* true (k ⊕ˡ zs)) (⊕ˡ-++ _ (lZs (RC N xo) k) zs*)
            (proj₁ LP zs (lZs (RC N xo) k ++ zs*) (rt-tab N xo y) un (lane-nl xo y ly nl) kk))

      lpt-of : ∀ N {w w* q a K} (xo : oM N q (out a)) → LParts N xo w w* K
             → ∀ {k e l} → RT N xo k e → LPut N xo k l → K k → ∀ zs zs*
             → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
      lpt-of N xo LP y (l′ , pu , x , refl) kk zs zs* = proj₂ LP zs (x ∷ zs*) (rt-tab N xo y) pu kk

      hr-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* q a K} (xo : oM N q (out a)) → LParts N xo w w* K
            → ∀ {c} → RT N xo c end → RS N xo ≺ c → Hand N c → K c → ∀ zs zs*
            → Fair Ψ ρ N w w* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
      hr-of N {w} {w*} xo LP {c} y ly h kk zs zs* =
        subst (λ z → Fair Ψ ρ N w w* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (hand-img N xo y h))
          (subst (Fair Ψ ρ N w w* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs)) (⊕ˡ-++ (φL (RC N xo) c) (lZs (RC N xo) c ++ ix 0 ∷ []) zs*)
            (proj₁ LP (ix 0 ∷ zs) ((lZs (RC N xo) c ++ ix 0 ∷ []) ++ zs*) (rt-tab N xo y) tt (end-nl N xo y ly) kk))

      -- A lane's parts, fair to every pair: all kept.
      LAll : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set₁
      LAll N xo w w* = LParts N xo w w* (λ _ → ⊤)

      -- Fair to the joiner: fair to each part.
      lanes-asm : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → SParts N w w* K → (∀ {k} (B : Base N k) → K k → K (bse B))
                → (∀ {q a} (xo : oM N q (out a)) → LAll N xo w w*) → JParts N w w* K
      lanes-asm N SP kb LP = Asm.parts N (λ B kk → sb-of N SP B (kb B kk)) (λ sp kk → spt-of N SP sp kk)
        (λ xo y ly un nl _ _ → lr-of N xo (LP xo) y ly un nl tt) (λ xo y ly pl _ → lpt-of N xo (LP xo) y (lput N xo y ly pl) tt)
        (λ xo y ly h _ → hr-of N xo (LP xo) y ly h tt)

      j-fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair Ψ ρ N p p* true w w* → JParts N w w* (λ _ → ⊤)
      j-fair-apart N F = lanes-asm N (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) (λ _ _ → tt)
        (λ xo → RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (seat-fair N xo F))
        where SP = SR.fair-apart N (fair-src N F)

      -- A source end lies over no lane's subscription: only values do.
      end-not-root : ∀ N {q a c} (xo : oM N q (out a)) → oM N c end → ¬ c ⊑ RS N xo
      end-not-root N xo x₀ cu = end-out (proj₂ (SO.root-out N xo x₀ cu))

      -- Under the source's end: the source's other rows, and every lane,
      -- its subscription over no end.
      fb-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* c} → oM N c end → ¬ Late′ N c
             → JParts N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
      fb-src N {l} {ls} {l*} {ls*} {c} x₀ nl = go (cons-of (srcZs N (RO.φ N c)) l* ls*)
        where
          nl₀ : ¬ RO.Late N c
          nl₀ lt = nl (src-late← x₀ lt)
          img : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
          img = trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))
          not-c : ∀ {q a} → oM N q (out a) → ¬ q ≡ c
          not-c xo refl = end-out (RO.func x₀ xo)
          go : (Σ Label λ h → Σ (List Label) λ t → srcZs N (RO.φ N c) ++ (l* ∷ ls*) ≡ h ∷ t)
             → JParts N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
          go (h , t , eq) = subst (λ z → JParts N (c ⊕ˡ (l ∷ ls)) z (λ k → ¬ k ≡ c)) w*-eq
            (lanes-asm N (proj₁ SP , (λ zs zs* x pu kk → proj₂ SP zs zs* x pu kk)) kb LP)
            where
              SP = SR.fair-below N {l = l} {ls = ls} {l* = h} {ls* = t} x₀ tt nl₀
              w*-eq : RO.φ N c ⊕ˡ (h ∷ t) ≡ φ′ N c ⊕ˡ (l* ∷ ls*)
              w*-eq = trans (cong (RO.φ N c ⊕ˡ_) (sym eq)) (trans (⊕ˡ-++ _ (srcZs N (RO.φ N c)) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym img)))
              LP : ∀ {q a} (xo : oM N q (out a)) → LAll N xo (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t))
              LP xo = RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₁ (SO.src-fair N xo) (l ∷ ls) (h ∷ t) x₀ tt nl₀ (end-not-root N xo x₀))
              kb : ∀ {k} (B : Base N k) → ¬ k ≡ c → ¬ bse B ≡ c
              kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₁ (refl , _))) ne = λ e → ne (trans at e)
              kb (base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₂ (_ , _ , _ , refl))) _ = not-c x₁

      lk-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → Base N k → Linked k (φ′ N k)
      lk-base N (base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
        subst₂ Linked (sym at) (sym img) (linked-r* (linked-l* (SR.linked N x₀ u₀ nl₀) zs) zs*)

      lk-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
              → Linked (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
      lk-hand N {c = c} xo y ly h =
        subst (Linked (c ⊕ [ ix 0 ])) (sym (hand-img N xo y h))
          (linked-r* (linked-l* (RL′.linked (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (end-nl N xo y ly)) (ix 0 ∷ [])) (lZs (RC N xo) c ++ ix 0 ∷ []))

      sh-un : ∀ {e : Ev B} → T (shownᵇ e) → Unpinned e
      sh-un {out _} _ = tt
      sh-un {end} _   = tt
      sh-un {skip} ()
      sh-un {pin _} ()

      -- A lane's shown row: its own lane's other rows by the lane's; the
      -- source's, another lane's and their hand-offs fair to the lane, so,
      -- through the lane's twin, to the pair under its row; a marker or a
      -- hand-off over the lane's subscription by its own mark, twin to the
      -- row.
      fb-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → (e ≡ end → ¬ Hand N y)
              → T (shownᵇ e) → ¬ Late′ N y → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      fb-lane N {l} {ls} {l*} {ls*} {q} {a} {y} {e} xo z lz nhy sh nl = go (cons-of (lZs (RC N xo) y) l* ls*)
        where
          nlL : ¬ RL (RC N xo) y
          nlL = lane-nl xo z lz nl
          w : Pos
          w = y ⊕ˡ (l ∷ ls)
          go : (Σ Label λ h → Σ (List Label) λ t → lZs (RC N xo) y ++ (l* ∷ ls*) ≡ h ∷ t)
             → JParts N w (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
          go (h , t , eq) = subst (λ v → JParts N w v (λ k → ¬ k ≡ y)) w*-eq
            (Asm.parts N {w} {W*} {λ k → ¬ k ≡ y} sbh (λ sp _ → spt-of N SPl sp (nq sp)) lrh lpth hrh)
            where
              W* : Pos
              W* = φL (RC N xo) y ⊕ˡ (h ∷ t)
              w*-eq : W* ≡ φ′ N y ⊕ˡ (l* ∷ ls*)
              w*-eq = trans (cong (φL (RC N xo) y ⊕ˡ_) (sym eq))
                        (trans (⊕ˡ-++ _ (lZs (RC N xo) y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (lane-img N xo z lz))))

              cw : ∀ {b u u*} → SFair N xo b u u* → Order b u u* w W*
              cw {b} {u} {u*} F = ord-down {b} {u} {u*} {y} {φL (RC N xo) y} (l ∷ ls) (h ∷ t) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F (rt-tab N xo z) (sh-un sh) nlL)

              fc : ∀ {b u u*} → SFair N xo b u u* → Fair Ψ ρ N w W* b u u*
              fc = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {q = w} {q* = W*} (λ {b} {u} {u*} F → cw {b} {u} {u*} F)
                     (λ _ → jg-row-at N {l = l} {ls} {h} {t} xo z lz sh nl) (λ F → jg-row-fair N {l = l} {ls} {h} {t} xo z lz sh nl F)

              SF = SO.src-fair N xo
              SPl : SParts N w W* (λ k → ¬ k ⊑ RS N xo)
              SPl = (λ zs zs* x un nl′ kk → fc (proj₁ SF zs zs* x un nl′ kk)) , (λ zs zs* x pl kk → fc (proj₂ SF zs zs* x pl kk))

              -- Another lane's rows fair to the pair, but an end handed off
              -- over this lane's subscription.
              LPo : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q → LParts N xo′ w W* (LKeep N xo xo′)
              LPo xo′ ne = from (lanes-fair N xo xo′ ne)
                where
                  from : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
                       → LParts N xo′ w W* (LKeep N xo xo′)
                  from (inj₁ L) = (λ zs zs* x un nl′ kk → fc (proj₁ L zs zs* x un nl′ kk)) , (λ zs zs* x pl kk → fc (proj₂ L zs zs* x pl kk))
                  from (inj₂ L) = (λ zs zs* x un nl′ _ → proj₁ LA zs zs* x un nl′ tt) , (λ zs zs* x pl _ → proj₂ LA zs zs* x pl tt)
                    where
                      LA = RL′.fair-apart (RC N xo′) N ⦃ rc-ok N xo′ ⦄ (proj₁ L (l ∷ ls) (h ∷ t) (rt-tab N xo z) (sh-un sh) nlL (kept-row N xo′ xo z nhy))

              LPy : LParts N xo w W* (λ k → ¬ k ≡ y)
              LPy = RL′.fair-below (RC N xo) N ⦃ rc-ok N xo ⦄ {l = l} {ls = ls} {l* = h} {ls* = t} (rt-tab N xo z) sh nlL

              nq : ∀ {k l′} → SrcPut N k l′ → ¬ k ⊑ RS N xo
              nq (_ , x₁ , _) ku = skip-out (proj₂ (SO.root-out N xo x₁ ku))

              mk : ∀ {k} (B : Base N k) → bse B ⊑ RS N xo → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
              mk (base _ _ x₀ _ _ _ _ _ _ (inj₁ (_ , _ , ne))) bu zs zs* = ⊥-elim (ne (proj₂ (SO.root-out N xo x₀ bu)))
              mk B@(base b _ x₀ _ _ _ ys* refl img (inj₂ (refl , refl , _ , refl))) bu zs zs* =
                SR.fair-mark N x₀ tt (nlv N x₀) (⊑-⊕ˡ b (ix 0 ∷ zs))
                  (subst (λ v → RO.φ N b ⊑ (v ⊕ˡ zs*)) (sym img) (⊑-trans (⊑-⊕ˡ (RO.φ N b) ys*) (⊑-⊕ˡ (RO.φ N b ⊕ˡ ys*) zs*)))
                  (linked-r* (linked-l* (lk-base N B) zs) zs*)
                  (subst (Twin ((b ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ zs*) w) (sym w*-eq)
                    (twin-ext zs zs* (l ∷ ls) (l* ∷ ls*) (SO.mark-twin N xo x₀ bu z lz (sh-un sh) nlL)))

              sbh : ∀ {k} → Base N k → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
              sbh B _ = dec (⊑? (bse B) (RS N xo)) (mk B) (λ nb → sb-of N SPl B nb)

              lrh : ∀ {q′ a′ k e₀} (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → RS N xo′ ≺ k → Unpinned e₀ → ¬ Late′ N k
                  → (e₀ ≡ end → ¬ Hand N k) → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
              lrh {q′} xo′ y′ ly′ un′ nl′ nh′ kk =
                dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in lr-of N xo LPy y″ ly″ un′ nl′ kk)
                              (λ ne → lr-of N xo′ (LPo xo′ ne) y′ ly′ un′ nl′ (kept-row N xo xo′ y′ nh′))

              lpth : ∀ {q′ a′ k e₀ l′} (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → RS N xo′ ≺ k → Put′ N k l′
                   → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* false (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
              lpth {q′} xo′ y′ ly′ pl kk =
                dec (q′ ≟ᵖ q) (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in lpt-of N xo LPy y″ (lput N xo y″ ly″ pl) kk)
                              (λ ne → lpt-of N xo′ (LPo xo′ ne) y′ (lput N xo′ y′ ly′ pl) (kept-put N xo xo′ y′ ly′ pl))

              -- A hand-off over this lane's subscription: by its end's mark,
              -- twin to the row.
              root-hand : ∀ {q′ a′ c} (xo′ : oM N q′ (out a′)) → RT N xo′ c end → RS N xo′ ≺ c → Hand N c → ¬ (c ⊕ [ ix 0 ]) ≡ y
                        → ∀ zs zs* → Fair Ψ ρ N w W* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
              root-hand {c = c} xo′ y′ ly′ h′ kk zs zs* =
                RL′.fair-mark (RC N xo′) N ⦃ rc-ok N xo′ ⦄ (rt-tab N xo′ y′) tt (end-nl N xo′ y′ ly′) (⊑-⊕ˡ c (ix 0 ∷ zs))
                  (subst (λ v → φL (RC N xo′) c ⊑ (v ⊕ˡ zs*)) (sym (hand-img N xo′ y′ h′))
                    (⊑-trans (⊑-⊕ˡ (φL (RC N xo′) c) (lZs (RC N xo′) c ++ ix 0 ∷ [])) (⊑-⊕ˡ _ zs*)))
                  (linked-r* (linked-l* (lk-hand N xo′ y′ ly′ h′) zs) zs*)
                  (subst (Twin ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*) w) (sym w*-eq)
                    (twin-ext zs zs* (l ∷ ls) (l* ∷ ls*)
                      (SO.hand-lane-twin N (handAt N xo′ y′ ly′ h′) xo z lz (sh-un sh) nlL (λ e₁ → kk (sym e₁)))))

              hrh : ∀ {q′ a′ c} (xo′ : oM N q′ (out a′)) → RT N xo′ c end → RS N xo′ ≺ c → Hand N c → ¬ (c ⊕ [ ix 0 ]) ≡ y
                  → ∀ zs zs* → Fair Ψ ρ N w W* true ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
              hrh {q′} {c = c} xo′ y′ ly′ h′ kk =
                dec (q′ ≟ᵖ q)
                  (λ e₁ → let (y″ , ly″) = sameL N xo xo′ e₁ y′ in hr-of N xo LPy y″ ly″ h′ (not-hand N xo z nhy y″ h′))
                  (λ ne → dec (⊑? c (RS N xo)) (λ _ → root-hand xo′ y′ ly′ h′ kk)
                                (λ nc → hr-of N xo′ (LPo xo′ ne) y′ ly′ h′ (λ (cu , _ , _) → nc cu)))

      fb : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* y e} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y
         → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      fb N (Joining.val _) ()
      fb N (Joining.step _) ()
      fb N (Joining.opin _) ()
      fb N {l = l} {ls} {l*} {ls*} (Joining.oend x₀ _) _ nl = fb-src N {l = l} {ls} {l*} {ls*} x₀ nl
      fb N (Joining.opass _ _) ()
      fb N {l = l} {ls} {l*} {ls*} (Joining.lane xo _ yl _ wk) sh nl =
        fb-lane N {l = l} {ls} {l*} {ls*} xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (λ { refl _ → wk }) sh nl
      fb N {l = l} {ls} {l*} {ls*} (Joining.lend xo _ yl _ nh _) sh nl =
        fb-lane N {l = l} {ls} {l*} {ls*} xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (λ _ → nh) sh nl
      fb N (Joining.lpass _ _ _ _ _ _) ()
      fb N (Joining.hand _ _ _ _ _) ()
      fb N (Joining.left _ _ _ _ _) ()
      fb N (Joining.run () _)
      fb N (Joining.rend () _ _)
      fb N (Joining.rpass () _ _)
      fb N (Joining.rhand () _)

      j-fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y
                   → JParts N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      j-fair-below N {l = l} {ls} {l*} {ls*} x = fb N {l = l} {ls} {l*} {ls*} (j→ x)

      fm-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e u u* w w*} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → T (shownᵇ e) → ¬ Late′ N y
              → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
      fm-lane N {y = y} xo z lz sh nl yu yu* lk′ tw =
        RL′.fair-mark (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo z) sh (lane-nl xo z lz nl) yu
          (⊑-trans (subst (φL (RC N xo) y ⊑_) (sym (lane-img N xo z lz)) (⊑-⊕ˡ (φL (RC N xo) y) (lZs (RC N xo) y))) yu*) lk′ tw

      fm : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w*
         → Fair Ψ ρ N w w* true u u*
      fm N (Joining.val _) ()
      fm N (Joining.step _) ()
      fm N (Joining.opin _) ()
      fm N {y = c} (Joining.oend x₀ _) _ nl yu yu* lk′ tw =
        SR.fair-mark N x₀ tt (λ lt → nl (src-late← x₀ lt)) yu
          (⊑-trans (subst (RO.φ N c ⊑_) (sym img) (⊑-⊕ˡ (RO.φ N c) (srcZs N (RO.φ N c)))) yu*) lk′ tw
        where
          img : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
          img = trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))
      fm N (Joining.opass _ _) ()
      fm N (Joining.lane xo _ yl _ _) sh nl yu yu* lk′ tw = fm-lane N xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) sh nl yu yu* lk′ tw
      fm N (Joining.lend xo _ yl _ _ _) sh nl yu yu* lk′ tw = fm-lane N xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) sh nl yu yu* lk′ tw
      fm N (Joining.lpass _ _ _ _ _ _) ()
      fm N (Joining.hand _ _ _ _ _) ()
      fm N (Joining.left _ _ _ _ _) ()
      fm N (Joining.run () _)
      fm N (Joining.rend () _ _)
      fm N (Joining.rpass () _ _)
      fm N (Joining.rhand () _)

      j-fair-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u*
                  → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
      j-fair-mark N x = fm N (j→ x)

      ----------------------------------------------------------------------
      -- A PAIR BEFORE THE JOINER CUTS ITS ROWS ALIKE (`seen`): the source's
      -- rows as the source's, each lane's as its record's, cut before the
      -- lane's subscription alike (`Rests.seat-seen`).
      module Seen (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {q q*} (al′ : AlignedAt Ψ ρ N q q*) (ct : Lvl true q q* p p*) (qp : q ≺ p) where
        spZs : List Label
        spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

        qp* : q* ≺ p*
        qp* = proj₁ ct qp

        qs* : q* ≺ sp*
        qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))

        cs : Lvl true q q* p sp*
        cs = lvl-sub* ct qp* spZs

        seen-src : ∀ {k e₀} → oM N k e₀ → Unpinned e₀ → ¬ RO.Late N k → ∀ zs zs* → Lvl (shownᵇ e₀) q q* (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
        seen-src {k} x u nl zs zs* =
          down (cut (SR.seen N al′ cs qp) x u nl) (≺-≼-≺ {q} {p} {k} qp (RO.after x)) (≺-≼-≺ {q*} {sp*} {RO.φ N k} qs* (RO.after-φ x u nl)) zs zs*

        srow : ∀ {k e₀} → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → ¬ Late′ N k → Lvl (shownᵇ e₀) q q* k (φ′ N k)
        srow {k} {e₀} x ne u nl =
          subst (Lvl (shownᵇ e₀) q q* k) (sym (trans (mg-φ-src N x ne u) (srcAt-ˡ N (RO.φ N k))))
            (seen-src x u (λ l → nl (src-late← x l)) [] (srcZs N (RO.φ N k)))

        -- A value's lane subscribed past the pair.
        ql : ∀ {qv a} (xo : oM N qv (out a)) → q ≺ RS N xo
        ql xo = ≺-trans {q} {p} {RS N xo} qp (proj₁ (SO.sub-after N xo))

        qX : ∀ {qv a} (xo : oM N qv (out a)) → q* ≺ laneX (RS* N xo)
        qX xo = proj₁ (seat-seen N al′ ct qp xo) (ql xo)

        AL : ∀ {qv a} (xo : oM N qv (out a)) → Alike _ _ q q*
        AL xo = RL′.seen (RC N xo) N ⦃ rc-ok N xo ⦄ al′ (seat-seen N al′ ct qp xo) (ql xo)

        lrow : ∀ {qv a k e} (xo : oM N qv (out a)) → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ Late′ N k
             → Lvl (shownᵇ e) q q* k (φ′ N k)
        lrow {k = k} {e} xo y ly un nl =
          subst (Lvl (shownᵇ e) q q* k) (sym (lane-img N xo y ly))
            (down (cut (AL xo) (rt-tab N xo y) un (lane-nl xo y ly nl)) (≺-trans {q} {RS N xo} {k} (ql xo) ly)
                  (≺-≼-≺ {q*} {laneX (RS* N xo)} {φL (RC N xo) k} (qX xo)
                    (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) un (lane-nl xo y ly nl)))
                  [] (lZs (RC N xo) k))

        hrow : ∀ {qv a c} (xo : oM N qv (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → Lvl false q q* (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
        hrow {c = c} xo y ly h =
          subst (Lvl false q q* (c ⊕ [ ix 0 ])) (sym (hand-img N xo y h))
            (lvl-wk (λ ()) (down (cut (AL xo) (rt-tab N xo y) tt (end-nl N xo y ly)) (≺-trans {q} {RS N xo} {c} (ql xo) ly)
                  (≺-≼-≺ {q*} {laneX (RS* N xo)} {φL (RC N xo) c} (qX xo)
                    (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (end-nl N xo y ly)))
                  (ix 0 ∷ []) (lZs (RC N xo) c ++ ix 0 ∷ [])))

        row : ∀ {k e} → MJ.Jc N k e → Unpinned e → ¬ Late′ N k → Lvl (shownᵇ e) q q* k (φ′ N k)
        row (Joining.val {q = qv} xo) _ _ =
          subst (Lvl false q q* (qv ⊕ [ ix 0 ])) (sym (mg-φ-mark N xo))
            (lvl-wk (λ ()) (seen-src xo tt (nlv N xo) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])))
        row (Joining.step x) un nl          = srow x (λ ()) un nl
        row (Joining.opin x) () _
        row (Joining.oend x _) _ nl         = srow x (λ ()) tt nl
        row (Joining.opass x _) _ nl        = lvl-wk (λ ()) (srow x (λ ()) tt nl)
        row (Joining.lane xo _ yl _ _) un nl      = lrow xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) un nl
        row (Joining.lend xo _ yl _ _ _) _ nl     = lrow xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) tt nl
        row (Joining.lpass xo _ yl _ _ _) _ nl    = lvl-wk (λ ()) (lrow xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) tt nl)
        row (Joining.hand xo _ yl _ h) _ _        = hrow xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) h
        row (Joining.left _ _ _ _ _) () _
        row (Joining.run () _) _ _
        row (Joining.rend () _ _) _ _
        row (Joining.rpass () _ _) _ _
        row (Joining.rhand () _) _ _

        sput : ∀ {k l} → SrcPut N k l → Placed q q* k l
        sput {k} (l′ , x₁ , pu , eq , r) =
          subst (Placed q q* k) (sym (trans eq (srcAt-ˡ N l′)))
            (pl-sub* (cut-put (SR.seen N al′ cs qp) x₁ (pu , r)) (≺-≼-≺ {q*} {sp*} {l′} qs* (RO.after* (proj₂ r))) (srcZs N l′))

        lput′ : ∀ {qv a k e l} (xo : oM N qv (out a)) → RT N xo k e → RS N xo ≺ k → Put′ N k l → Placed q q* k l
        lput′ {k = k} {l = l} xo y ly pl = go (lput-xr {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
          where
            Rc = RC N xo
            go : (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ × Σ _ (TR (LaneRec.tab* Rc) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ])
               → Placed q q* k l
            go (l′ , pu , r , x , refl) =
              pl-sub* (cut-put (AL xo) (rt-tab N xo y) (pu , r))
                (≺-≼-≺ {q*} {laneX (RS* N xo)} {l′} (qX xo) (Rel.after* (Out.rel (LaneRec.lane Rc)) (proj₂ r))) (x ∷ [])

        put : ∀ {k e l} → Part N k e → Put′ N k l → Placed q q* k l
        put (pmark xo) pl              = ⊥-elim (mark-put N xo pl)
        put (psrc x₀ _ _) pl           = sput (src-put N x₀ pl)
        put (plane xo y ly _ _) pl     = lput′ xo y ly pl
        put {k} (phand xo y ly _ _ h) pl = subst (Placed q q* k) (sym (hand-put N (handAt N xo y ly h) pl)) (to , nq , nq*)
          where
            L = hrow xo y ly h
            to = proj₁ L
            nq = proj₁ (proj₂ (proj₂ (proj₂ L)))
            nq* = proj₂ (proj₂ (proj₂ (proj₂ L)))

      j-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl true q q* p p* → q ≺ p
             → Alike (hotMap (φ′ N) (λ k l → Put′ N k l × Σ _ λ e′ → TR (Q′ N) l e′) (Late′ N) ⊤) (TR (Pd op N)) q q*
      j-seen N al′ ct qp = alike (λ x un nl → Seen.row N al′ ct qp (j→ x) un nl) (λ x pl → Seen.put N al′ ct qp (part (j→ x)) (proj₁ pl))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (pd-after {op} {N} x) eq))

      ----------------------------------------------------------------------
      -- EACH ROW AS ITS PART'S: linked to its image, a shown one cutting
      -- every hot alike, two apart as their images.

      lk-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Linked k (φ′ N k)
      lk-part N x un nl (pmark xo)         = lk-base N (obase N x un nl (inj₂ (_ , _ , xo , refl)))
      lk-part N x un nl (psrc x₀ ne _)     = lk-base N (obase N x un nl (inj₁ (_ , x₀ , ne)))
      lk-part N {k} x un nl (plane xo y ly ee _) =
        subst (Linked k) (sym (lane-img N xo y ly))
          (linked-r* (RL′.linked (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) (unp₀ ee un) (lane-nl xo y ly nl)) (lZs (RC N xo) k))
      lk-part N x un nl (phand xo y ly _ _ h) = lk-hand N xo y ly h

      j-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Linked k (φ′ N k)
      j-linked N x un nl = lk-part N x un nl (part (j→ x))

      cuts-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Lane N q a k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
      cuts-lane N {k = k} xo yl sh =
        subst (AlignedAt Ψ ρ N k) (sym (lane-img N xo y ly)) (alignedAt-r* {Ψ = Ψ} {ρ = ρ} (RL′.cuts (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) sh) (lZs (RC N xo) k))
        where
          y = proj₁ (lane→ N xo yl)
          ly = proj₂ (lane→ N xo yl)

      cuts-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → MJ.Jc N k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
      cuts-at N (Joining.val _) ()
      cuts-at N (Joining.step _) ()
      cuts-at N (Joining.opin _) ()
      cuts-at N {c} (Joining.oend x₀ _) _ =
        subst (AlignedAt Ψ ρ N c) (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))))
          (alignedAt-r* {Ψ = Ψ} {ρ = ρ} (SR.cuts N x₀ tt) (srcZs N (RO.φ N c)))
      cuts-at N (Joining.opass _ _) ()
      cuts-at N (Joining.lane xo _ yl _ _) sh = cuts-lane N xo yl sh
      cuts-at N (Joining.lend xo _ yl _ _ _) _ = cuts-lane N xo yl tt
      cuts-at N (Joining.lpass _ _ _ _ _ _) ()
      cuts-at N (Joining.hand _ _ _ _ _) ()
      cuts-at N (Joining.left _ _ _ _ _) ()
      cuts-at N (Joining.run () _)
      cuts-at N (Joining.rend () _ _)
      cuts-at N (Joining.rpass () _ _)
      cuts-at N (Joining.rhand () _)

      j-cuts : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
      j-cuts N x = cuts-at N (j→ x)

      -- Two rows' images ordered as the rows.
      tw-bb : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → Base N k → Base N k′ → ¬ k ≡ k′ → Twin k (φ′ N k) k′ (φ′ N k′)
      tw-bb N (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) ne =
        dec (b ≟ᵖ b′)
          (λ { refl → ⊥-elim (ne (trans at (trans (cong (b ⊕ˡ_) (base-one N x x′ kd kd′)) (sym at′)))) })
          (λ nb → subst₂ (λ z z′ → Twin _ z _ z′) (sym img) (sym img′)
                    (subst₂ (λ z z′ → Twin z (RO.φ N b ⊕ˡ zs*) z′ (RO.φ N b′ ⊕ˡ zs*′)) (sym at) (sym at′)
                      (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) N x x′ u u′ nl nl′ nb))))

      jtw : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
          → Pair N k k′ e e′ → Twin k (φ′ N k) k′ (φ′ N k′)
      jtw N {k} {k′} x x′ un un′ nl nl′ ne (same xo y ly ee y′ ly′ ee′) =
        subst₂ (λ z z′ → Twin k z k′ z′) (sym (lane-img N xo y ly)) (sym (lane-img N xo y′ ly′))
          (twin-ext [] (lZs (RC N xo) k) [] (lZs (RC N xo) k′)
            (rel-twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) (rt-tab N xo y′) (unp₀ ee un) (unp₀ ee′ un′)
              (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) ne))
      jtw N x x′ un un′ nl nl′ ne (outer o o′)      = tw-bb N (obase N x un nl o) (obase N x′ un′ nl′ o′) ne
      jtw N x x′ un un′ nl nl′ ne (apart ap)        = twin-x N x x′ un un′ nl nl′ ap
      jtw N x x′ un un′ nl nl′ ne (handed (inj₁ ha)) = SO.hand-twin N ha x′ un′ nl′ (λ e₁ → ne (sym e₁))
      jtw N x x′ un un′ nl nl′ ne (handed (inj₂ ha)) = twin-sym (SO.hand-twin N ha x un nl ne)

      j-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
              → ¬ φ′ N k ⊑ φ′ N k′
      j-apart N x x′ un un′ nl nl′ ne =
        proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (jtw N x x′ un un′ nl nl′ ne (pair (part (j→ x)) (part (j→ x′))))))))

      ----------------------------------------------------------------------
      -- A PUT BEFORE A LATER ROW (`put-apart`): apart from the row's image
      -- or on it, as the put's part places it against the row's part.

      module LCo = LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
      module EA = MergeEach.Each n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

      spa-sp : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
             → Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → ¬ l′ ⊑ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′
             → ¬ srcAt N l′ ⊑ (RO.φ N b′ ⊕ˡ zs*′) ⊎ srcAt N l′ ≡ RO.φ N b′ ⊕ˡ zs*′
      spa-sp N {l′ = l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb (inj₁ na) =
        inj₁ (subst (λ z → ¬ z ⊑ (RO.φ N b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ N l′))
               (pa-ext (srcZs N l′) zs*′ (Corr.put-before (RO.corr N) x₀ pu x′ u′ nl′ kb) na))
      spa-sp N x₀ pu x′ u′ nl′ (inj₁ (_ , refl , _)) kb (inj₂ refl) = inj₂ (srcAt-ˡ N _)
      spa-sp N {b′ = b′} x₀ pu x′ u′ nl′ (inj₂ (_ , refl , a , refl)) kb (inj₂ refl) =
        inj₁ (subst (λ z → ¬ z ⊑ (RO.φ N b′ ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (EA.src-val N (proj₂ (val-img N x′))))
               (apart-ext [] (ix 0 ∷ ix 0 ∷ []) (sib-apart w) (lt-up (ticks w 0))))
        where w = RO.φ N b′ ⊕ [ sub c₁ ]

      spa-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′} → SrcPut N k l → Base N k′ → k ≺ k′ → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
      spa-base N {k} (l′ , x₀ , pu , refl , _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
        subst (λ w → ¬ srcAt N l′ ⊑ w ⊎ srcAt N l′ ≡ w) (sym img′) (spa-sp N x₀ pu x′ u′ nl′ kd′ kb (SR.put-apart N x₀ pu x′ u′ nl′ kb))
        where
          nb = not-base N x₀ x′ kd′ at′ lt
          kb : k ≺ b′
          kb = ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)

      -- A source put against a later lane row: fair to the lane, the put
      -- on a skip, so over no lane's subscription.
      spa-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l q a k′ e′} → SrcPut N k l → (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′
               → ¬ RL (RC N xo) k′ → ¬ l ⊑ φ′ N k′
      spa-lane N {k} {q = q} {a} {k′} (l′ , x₀ , pu , refl , _) xo y ly un nl =
        subst₂ (λ z w → ¬ z ⊑ w) (sym (srcAt-ˡ N l′)) (sym (lane-img N xo y ly))
          (apart-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))
        where
          ah : Ahead k (l′ ⊕ˡ srcZs N l′) k′ (φL (RC N xo) k′)
          ah = RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₂ (SO.src-fair N xo) [] (srcZs N l′) x₀ pu (λ ku → skip-out (proj₂ (SO.root-out N xo x₀ ku))))
                 (rt-tab N xo y) un nl

      -- A lane's put against a row fair to the lane.
      lpa-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
               → SFair N xo true k′ (φ′ N k′) → ¬ l ⊑ φ′ N k′
      lpa-fair N {k = k} {l = l} {k′ = k′} xo y ly pl F = go (lput N xo y ly pl)
        where
          go : LPut N xo k l → ¬ l ⊑ φ′ N k′
          go (l′ , pu , x , refl) = proj₁ (proj₂ (ahead-up (x ∷ []) (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ {k′} {φ′ N k′} F {k} {_} {l′} (rt-tab N xo y) pu)))

      lpa-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
                → Base N k′ → k ≺ k′ → ¬ l ⊑ φ′ N k′
      lpa-outer N {k = k} {k′ = k′} xo y ly pl B lt = go (outer-fair N xo B)
        where
          go : SFair N xo true k′ (φ′ N k′) ⊎ RootMark N xo k′ → ¬ _ ⊑ φ′ N k′
          go (inj₁ F)    = lpa-fair N xo y ly pl F
          go (inj₂ (b , _ , xb , bu , refl)) =
            ⊥-elim (≺-irrefl {k} (≺-trans {k} {b ⊕ [ ix 0 ]} {k} lt (≺-trans {b ⊕ [ ix 0 ]} {RS N xo} {k} (SO.mark-sub N xo xb bu) ly)))

      -- A lane's put against a later row of another lane: one of the two
      -- lanes fair to the other.
      lpa-lanes : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l q′ a′ k′ e₀′ e′} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
                → (xo′ : oM N q′ (out a′)) → RT N xo′ k′ e₀′ → RS N xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → (e₀′ ≡ end → ¬ Hand N k′)
                → Unpinned e′ → ¬ Late′ N k′ → ¬ q′ ≡ q → ¬ l ⊑ φ′ N k′
      lpa-lanes N {k = k} {l = l} {k′ = k′} xo y ly pl xo′ y′ ly′ ee′ nh′ un′ nl′ ne = go (lanes-fair N xo xo′ ne)
        where
          go : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
             → ¬ l ⊑ φ′ N k′
          go (inj₁ L) = lpa-fair N xo y ly pl (lp-row N xo′ L y′ ly′ ee′ un′ nl′ (kept-row N xo xo′ y′ nh′))
          go (inj₂ L) = subst (λ v → ¬ l ⊑ v) (sym (lane-img N xo′ y′ ly′))
                          (apart-ext [] (lZs (RC N xo′) k′) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))
            where
              ah : Ahead k l k′ (φL (RC N xo′) k′)
              ah = RL′.twin (RC N xo′) N ⦃ rc-ok N xo′ ⦄ (lp-put N xo L y ly pl (kept-put N xo′ xo y ly pl)) (rt-tab N xo′ y′) (unp₀ ee′ un′)
                     (lane-nl xo′ y′ ly′ nl′)

      -- A lane's put against a later row of the lane: the lane's own,
      -- read one label down.
      lane-bf : ∀ N (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l′ k′ e′} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
              → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
              → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′ → l′ ≼ φL Rc k′
      lane-bf N Rc x (inj₁ refl) pu x′ un′ nl′ lt       = Corr.put-before (Rel.corr (Out.rel (LaneRec.lane Rc)) N) x pu x′ un′ nl′ lt
      lane-bf N Rc x (inj₂ (_ , refl)) pu x′ un′ nl′ lt = Corr.pin-before (Rel.corr (Out.rel (LaneRec.lane Rc)) N) x pu x′ un′ nl′ lt

      lpa-end : ∀ N (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k′ e*} → TR (LaneRec.tab* Rc) (φL Rc k′) e* → ¬ e* ≡ end → ∀ b → endAt (LaneRec.tab Rc) k′ ≡ b
              → φL Rc k′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-end N Rc {k′} yr ne true h  =
        ⊥-elim (ne (Rel.func* (Out.rel (LaneRec.lane Rc)) yr (corr-end (Rel.corr (Out.rel (LaneRec.lane Rc)) N) (endAt-E (LaneRec.tab Rc) h))))
      lpa-end N Rc {k′} yr ne false h = trans (sym (LCo.out-F Rc h)) (lφ-ˡ Rc k′)

      lpa-sp : ∀ N (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l l′ k′ e′ e*} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
             → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ → TR (LaneRec.tab* Rc) l′ e* → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] → ¬ e* ≡ end)
             → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′ → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′
             → ¬ l′ ⊑ Rel.φ (Out.rel (LaneRec.lane Rc)) N k′ ⊎ l′ ≡ Rel.φ (Out.rel (LaneRec.lane Rc)) N k′
             → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
             → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₁ refl) =
        inj₁ (pa-ext (sub (readerR (LaneRec.stE Rc)) ∷ []) (lZs Rc k′) (lane-bf N Rc x es pu x′ un′ nl′ lt) na)
      lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₂ refl) =
        inj₁ (pa-ext (ix 0 ∷ []) (lZs Rc k′) (lane-bf N Rc x es pu x′ un′ nl′ lt) na)
      lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₁ refl) =
        inj₂ (lpa-end N Rc yr (nd refl) (endAt (LaneRec.tab Rc) k′) refl)
      lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₂ refl) =
        inj₁ (subst (λ zs → ¬ (φL Rc k′ ⊕ [ ix 0 ]) ⊑ (φL Rc k′ ⊕ˡ zs)) (sym (proj₂ (LCo.lzs-sub Rc k′)))
               (apart-ext [] (proj₁ (LCo.lzs-sub Rc k′)) (sib-row (φL Rc k′) (λ ())) (sib-row (φL Rc k′) (λ ()))))

      lpa-in : ∀ N (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l k′ e′} → TR (LaneRec.tab Rc) k e → lPut Rc k l → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
             → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′ → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-in N Rc x ((l′ , pu , _ , ex , e* , yr , nd , _) , _ , sp) x′ un′ nl′ lt =
        lpa-sp N Rc x (sp x) pu yr nd x′ un′ nl′ lt (RL′.put-apart Rc N x pu x′ un′ nl′ lt) ex

      -- A lane's put against its own later hand-off: the lane's own put
      -- against the end, one label under the end's image.
      lpa-hsp : ∀ N (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l l′ c e*} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
              → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ → TR (LaneRec.tab* Rc) l′ e* → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] → ¬ e* ≡ end)
              → TR (LaneRec.tab Rc) c end → k ≺ c → ¬ l′ ⊑ φL Rc c ⊎ l′ ≡ φL Rc c
              → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
              → ¬ l ⊑ (φL Rc c ⊕ˡ (lZs Rc c ++ ix 0 ∷ []))
      lpa-hsp N Rc {c = c} x es pu yr nd yc lt (inj₁ na) (inj₁ refl) =
        pa-ext (sub (readerR (LaneRec.stE Rc)) ∷ []) (lZs Rc c ++ ix 0 ∷ [])
          (lane-bf N Rc x es pu yc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane Rc)) N) yc (λ ())) lt) na
      lpa-hsp N Rc {c = c} x es pu yr nd yc lt (inj₁ na) (inj₂ refl) =
        pa-ext (ix 0 ∷ []) (lZs Rc c ++ ix 0 ∷ [])
          (lane-bf N Rc x es pu yc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane Rc)) N) yc (λ ())) lt) na
      lpa-hsp N Rc x es pu yr nd yc lt (inj₂ refl) (inj₁ refl) =
        ⊥-elim (nd refl (Rel.func* (Out.rel (LaneRec.lane Rc)) yr (corr-end (Rel.corr (Out.rel (LaneRec.lane Rc)) N) yc)))
      lpa-hsp N Rc {c = c} x es pu yr nd yc lt (inj₂ refl) (inj₂ refl) =
        subst (λ zs → ¬ (φL Rc c ⊕ [ ix 0 ]) ⊑ (φL Rc c ⊕ˡ (zs ++ ix 0 ∷ []))) (sym (proj₂ (LCo.lzs-sub Rc c)))
          (apart-ext [] (proj₁ (LCo.lzs-sub Rc c) ++ ix 0 ∷ []) (sib-row (φL Rc c) (λ ())) (sib-row (φL Rc c) (λ ())))

      -- A put before a hand-off: apart from the hand-off's image, one
      -- label under its end's.  A source's put and another lane's are
      -- apart from the end as from any later lane row; the lane's own is
      -- before its end; a lane seated under the end puts no row before
      -- the hand-off (`first-child`); another hand-off is its twin.
      pa-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
              → HandAt N k′ → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
      pa-hand N {k} {k′ = k′} x pl x′ un′ nl′ lt (q , a , xo , c , y , ly , h , refl) = by (part-put N (part (j→ x)) pl)
        where
          img = hand-img N xo y h
          nlc = end-nl N xo y ly

          ahead : ∀ {l} → Ahead k l c (φL (RC N xo) c) → ¬ l ⊑ φ′ N k′
          ahead {l} ah = subst (λ w → ¬ l ⊑ w) (sym img)
            (apart-ext [] (lZs (RC N xo) c ++ ix 0 ∷ []) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))

          kc : k ≺ c ⊎ k ≡ c → ∀ {l} → lPut (RC N xo) k l → k ≺ c
          kc (inj₁ kl) _ = kl
          kc (inj₂ refl) lp = ⊥-elim (lput-end (RC N xo) lp (rt-tab N xo y))

          own : ∀ {e₁ l} → RT N xo k e₁ → lPut (RC N xo) k l → ¬ l ⊑ φ′ N k′
          own y₁ lp@((l′ , pu , _ , ex , e* , yr , nd , _) , _ , sp) =
            subst (λ w → ¬ _ ⊑ w) (sym img)
              (lpa-hsp N (RC N xo) ⦃ rc-ok N xo ⦄ (rt-tab N xo y₁) (sp (rt-tab N xo y₁)) pu yr nd (rt-tab N xo y) kl
                 (RL′.put-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y₁) pu (rt-tab N xo y) tt nlc kl) ex)
            where kl = kc (below-mark lt) lp

          other : ∀ {q₁ a₁ e₁ l} (xo₁ : oM N q₁ (out a₁)) → RT N xo₁ k e₁ → RS N xo₁ ≺ k → Put′ N k l → ¬ q₁ ≡ q → ¬ l ⊑ φ′ N k′
          other {l = l} xo₁ y₁ ly₁ pl₁ ne = go (lanes-fair N xo xo₁ ne)
            where
              go : LParts N xo₁ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo₁) ⊎ LParts N xo (RS N xo₁) (laneX (RS* N xo₁)) (LKeep N xo₁ xo)
                 → ¬ l ⊑ φ′ N k′
              go (inj₁ L) = ahead (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (lp-put N xo₁ L y₁ ly₁ pl₁ (kept-put N xo xo₁ y₁ ly₁ pl₁)) (rt-tab N xo y) tt nlc)
              go (inj₂ L) = lpa-fair N xo₁ y₁ ly₁ pl₁
                (subst (SFair N xo₁ true k′) (sym img) (proj₁ L (ix 0 ∷ []) (lZs (RC N xo) c ++ ix 0 ∷ []) (rt-tab N xo y) tt nlc kp))
                where
                  kp : LKeep N xo₁ xo c
                  kp (cu , _ , _) = first-child c {k} (≼-≺-≺ {c} {RS N xo₁} {k} (⊑-≼ cu) ly₁) lt

          lane : ∀ {q₁ a₁ e₁ l} (xo₁ : oM N q₁ (out a₁)) → RT N xo₁ k e₁ → RS N xo₁ ≺ k → Put′ N k l → ¬ l ⊑ φ′ N k′
          lane {q₁} xo₁ y₁ ly₁ pl₁ =
            dec (q₁ ≟ᵖ q) (λ eq → own (proj₁ (sameL N xo xo₁ eq y₁)) (lane-put→ xo (proj₁ (sameL N xo xo₁ eq y₁)) (proj₂ (sameL N xo xo₁ eq y₁)) pl₁))
                          (other xo₁ y₁ ly₁ pl₁)

          by : ∀ {l} → PutSplit N k l → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
          by (inj₁ (_ , x₀ , pl₀)) with src-put N x₀ pl₀
          ... | (l′ , x₀′ , pu , refl , _) =
            inj₁ (ahead (subst (λ z → Ahead k z c (φL (RC N xo) c)) (sym (srcAt-ˡ N l′))
              (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₂ (SO.src-fair N xo) [] (srcZs N l′) x₀′ pu (λ ku → skip-out (proj₂ (SO.root-out N xo x₀′ ku))))
                 (rt-tab N xo y) tt nlc)))
          by (inj₂ (inj₁ (_ , _ , _ , xo₁ , (y₁ , ly₁) , pl₁))) = inj₁ (lane xo₁ y₁ ly₁ pl₁)
          by (inj₂ (inj₂ (hk , eq))) =
            inj₁ (subst (λ z → ¬ z ⊑ φ′ N k′) (sym eq)
                   (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (SO.hand-twin N hk x′ un′ nl′ (λ e₁ → ≺-irrefl {k} (subst (k ≺_) e₁ lt)))))))))

      pa-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
              → Pair N k k′ e e′ → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
      pa-pair N {l = l} {k′} x pl x′ un′ nl′ lt (same xo y ly _ y′ ly′ ee′) =
        subst (λ z → ¬ l ⊑ z ⊎ l ≡ z) (sym (lane-img N xo y′ ly′))
          (lpa-in N (RC N xo) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) (lane-put→ xo y ly pl) (rt-tab N xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      pa-pair N x pl x′ un′ nl′ lt (outer o o′) = spa-base N (outer-put N o pl) (obase N x′ un′ nl′ o′) lt
      pa-pair N x pl x′ un′ nl′ lt (apart (inj₁ (o , _ , _ , xo′ , _ , y′ , ly′ , ee′ , _))) =
        inj₁ (spa-lane N (outer-put N o pl) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))
      pa-pair N x pl x′ un′ nl′ lt (apart (inj₂ (inj₁ ((_ , _ , xo , _ , y , ly , _ , _) , o′)))) =
        inj₁ (lpa-outer N xo y ly pl (obase N x′ un′ nl′ o′) lt)
      pa-pair N x pl x′ un′ nl′ lt (apart (inj₂ (inj₂ (_ , _ , (_ , xo , _ , y , ly , _ , _) , (_ , xo′ , _ , y′ , ly′ , ee′ , nh′) , ne)))) =
        inj₁ (lpa-lanes N xo y ly pl xo′ y′ ly′ ee′ nh′ un′ nl′ (λ e → ne (sym e)))
      pa-pair N {k} {k′ = k′} x pl x′ un′ nl′ lt (handed (inj₁ ha)) =
        inj₁ (subst (λ z → ¬ z ⊑ φ′ N k′) (sym (hand-put N ha pl))
               (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (SO.hand-twin N ha x′ un′ nl′ (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))))))))
      pa-pair N x pl x′ un′ nl′ lt (handed (inj₂ ha)) = pa-hand N x pl x′ un′ nl′ lt ha

      j-put-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                  → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
      j-put-apart N x pl x′ un′ nl′ lt = pa-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      ----------------------------------------------------------------------
      -- A PIN'S PUT AGAINST A FAIR PAIR (`pin-fair`): every pin is a lane's,
      -- put where its lane puts it; the lane's own then.

      pf-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* q a k r l p′} → Fair Ψ ρ N p p* true u u* → (xo : oM N q (out a)) → Runs N q
              → RT N xo k (pin r) → RS N xo ≺ k → Kept N q k r → Put′ N k l → TR (Q′ N) l (pin p′)
              → u* ≺ p′ → u ≺ r
      pf-lane N {u} {u*} {q} {a} {k} {r} {l} {p′} F xo rn y ly kp pl yq h = go (lane-put→ xo y ly pl)
        where
          go : lPut (RC N xo) k l → u ≺ r
          go lp =
            RL′.pin-fair (RC N xo) N ⦃ rc-ok N xo ⦄ (seat-fair N xo F) {k} {r} {l′} {p₀} (rt-tab N xo y) pu yr′ (subst (u* ≺_) p≡ h)
            where
              Lp = proj₁ lp
              l′ = proj₁ Lp
              pu = proj₁ (proj₂ Lp)
              E = proj₂ (proj₂ (proj₂ (proj₂ Lp)))
              yr = proj₁ (proj₂ E)
              pn = proj₂ (proj₂ (proj₂ E))
              p₀ = proj₁ (pn (rt-tab N xo y))
              yr′ : TR (LaneRec.tab* (RC N xo)) l′ (pin p₀)
              yr′ = subst (TR (LaneRec.tab* (RC N xo)) l′) (proj₁ (proj₂ (pn (rt-tab N xo y)))) yr
              at : l ≡ l′ ⊕ [ ix 0 ]
              at = proj₂ (proj₂ (pn (rt-tab N xo y)))
              row : TR (Q′ N) l (pin p₀)
              row = subst (λ z → TR (Q′ N) z (pin p₀)) (sym at)
                      (pin-row* N xo rn y ly kp (subst (lPut (RC N xo) k) at lp) (rt*-of N xo y (LCo.lane-pin-row (RC N xo) yr′))
                        (λ F′ lt → RL′.pin-fair (RC N xo) N ⦃ rc-ok N xo ⦄ F′ {k} {r} {l′} {p₀} (rt-tab N xo y) pu yr′ lt))
              p≡ : p′ ≡ p₀
              p≡ = pin-inj (core-func {op} yq row)

      pf-jc : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k r l p′} → Fair Ψ ρ N p p* true u u* → TR (Pd op N) k (pin r) → MJ.Jc N k (pin r) → Put′ N k l
            → TR (Q′ N) l (pin p′) → u* ≺ p′ → u ≺ r
      pf-jc N F x (Joining.opin x₀) pl yq h            = ⊥-elim (no-opin x x₀)
      pf-jc N F x (Joining.lane xo rn yl nc _) pl yq h = pf-lane N F xo rn (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (inj₁ nc) pl yq h
      pf-jc N F x (Joining.left xo rn yl nr i) pl yq h = pf-lane N F xo rn (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (inj₂ (i , nr)) pl yq h
      pf-jc N F x (Joining.run () _) pl yq h

      j-pin-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k r l p′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′)
                 → u* ≺ p′ → u ≺ r
      j-pin-fair N F x = pf-jc N F x (j→ x)

      ----------------------------------------------------------------------
      -- THE JOINER'S PAIRS SEEN AS ANOTHER PART'S (`RestAt.bcorr-env`): its
      -- parts' pairs, each fair to every lane.  An outer pair is fair to a
      -- lane as the source's; a lane's to another's rows as one lane is
      -- fair to the other, or, the other queued under its end, as the
      -- lane's pairs are fair under its shown rows.

      -- A lane's pair fair under its shown rows, read under the join's
      -- images of them.
      lx-shown : ∀ N {q a z z*} (xo : oM N q (out a))
               → (∀ {y e l ls l* ls*} → TR (LaneRec.tab (RC N xo)) y e → T (shownᵇ e) → ¬ RL (RC N xo) y → ¬ z ⊑ y
                  → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φL (RC N xo) y ⊕ˡ (l* ∷ ls*)) true z z*)
               → ∀ {y e l ls l* ls*} → RT N xo y e → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
               → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
      lx-shown N {z = z} {z*} xo bf {y} {e} {l} {ls} {l*} {ls*} y′ sh nl nz lf = go (cons-of (lZs (RC N xo) y) l* ls*)
        where
          ly = lane-past N xo y′
          go : (Σ Label λ h → Σ (List Label) λ t → lZs (RC N xo) y ++ (l* ∷ ls*) ≡ h ∷ t)
             → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
          go (h , t , eq) = subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) v true z z*)
            (trans (cong (φL (RC N xo) y ⊕ˡ_) (sym eq))
              (trans (⊕ˡ-++ _ (lZs (RC N xo) y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (lane-img N xo y′ ly)))))
            (bf {y} {e} {l} {ls} {h} {t} (rt-tab N xo y′) sh (lane-nl xo y′ ly nl) nz lf)

      -- A lane queued under another's end: the other's pairs fair under
      -- the end, so to the queued lane's subscription.
      under-bd : UnderBd
      under-bd N {z = z} {z*} xo xo′ U@(c , tc , _ , (ls , eq) , (l* , ls* , eq*)) lx@(_ , _ , _ , bf , _) nz =
        subst₂ (λ w w* → Fair Ψ ρ N w w* true z z*) (sym eq) (sym eq*)
          (bf {c} {end} {ix 1} {ls} {l*} {ls*} tc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄) tc (λ ()))
            (λ zc → nz (subst (z ⊑_) (sym eq) (⊑-trans zc (⊑-⊕ˡ c (ix 1 ∷ ls)))))
            (subst (λ w → LaneFree ρ N w z) eq (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lx)))) xo′ U) nz)))

      lane-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* q a y e} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → T (shownᵇ e) → ¬ Late′ N y
               → ∀ {b u u*} → SFair N xo b u u* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) b u u*
      lane-sub N {l} {ls} {l*} {ls*} {q} {a} {y} xo z lz sh nl {b} {u} {u*} F = go (cons-of (lZs (RC N xo) y) l* ls*)
        where
          go : (Σ Label λ h → Σ (List Label) λ t → lZs (RC N xo) y ++ (l* ∷ ls*) ≡ h ∷ t)
             → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) b u u*
          go (h , t , eq) = subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) v b u u*)
            (trans (cong (φL (RC N xo) y ⊕ˡ_) (sym eq))
              (trans (⊕ˡ-++ _ (lZs (RC N xo) y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (lane-img N xo z lz)))))
            (fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {q = y ⊕ˡ (l ∷ ls)} {q* = φL (RC N xo) y ⊕ˡ (h ∷ t)}
              (λ {b′} {u′} {u*′} F′ → ord-down {b′} {u′} {u*′} {y} {φL (RC N xo) y} (l ∷ ls) (h ∷ t)
                (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F′ (rt-tab N xo z) (sh-un sh) (lane-nl xo z lz nl)))
              (λ _ → jg-row-at N {l = l} {ls} {h} {t} xo z lz sh nl) (λ F′ → jg-row-fair N {l = l} {ls} {h} {t} xo z lz sh nl F′) F)

      end-sub : ∀ N {l ls l* ls* c z z*} → oM N c end
              → (∀ {h t} → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*)
              → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) true z z*
      end-sub N {l} {ls} {l*} {ls*} {c} {z} {z*} x₀ F = go (cons-of (srcZs N (RO.φ N c)) l* ls*)
        where
          go : (Σ Label λ h → Σ (List Label) λ t → srcZs N (RO.φ N c) ++ (l* ∷ ls*) ≡ h ∷ t)
             → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) true z z*
          go (h , t , eq) = subst (λ v → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) v true z z*)
            (trans (cong (RO.φ N c ⊕ˡ_) (sym eq))
              (trans (⊕ˡ-++ _ (srcZs N (RO.φ N c)) (l* ∷ ls*))
                (cong (_⊕ˡ (l* ∷ ls*)) (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c)))))))
            (F {h} {t})

      -- A pair fair under each shown row: the source's end's, and a lane's.
      shown-fair : ∀ N {z z*} → (∀ {c l ls h t} → oM N c end → ¬ Late′ N c → ¬ z ⊑ c → LaneFree ρ N (c ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*)
                 → (∀ {q a y e l ls l* ls*} (xo : oM N q (out a)) → RT N xo y e → RS N xo ≺ y → (e ≡ end → ¬ Hand N y) → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                    → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*)
                 → ∀ {y e l ls l* ls*} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
                 → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
      shown-fair N en ln (Joining.val _) ()
      shown-fair N en ln (Joining.step _) ()
      shown-fair N en ln (Joining.opin _) ()
      shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.oend x₀ _) _ nl nz lf = end-sub N {l = l} {ls} {l*} {ls*} x₀ (λ {h} {t} → en {l = l} {ls = ls} {h = h} {t = t} x₀ nl nz lf)
      shown-fair N en ln (Joining.opass _ _) ()
      shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.lane xo _ yl _ wk) sh nl nz lf =
        ln {l = l} {ls} {l*} {ls*} xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (λ { refl _ → wk }) sh nl nz lf
      shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.lend xo _ yl _ nh _) sh nl nz lf =
        ln {l = l} {ls} {l*} {ls*} xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) (λ _ → nh) sh nl nz lf
      shown-fair N en ln (Joining.lpass _ _ _ _ _ _) ()
      shown-fair N en ln (Joining.hand _ _ _ _ _) ()
      shown-fair N en ln (Joining.left _ _ _ _ _) ()
      shown-fair N en ln (Joining.run () _)
      shown-fair N en ln (Joining.rend () _ _)
      shown-fair N en ln (Joining.rpass () _ _)
      shown-fair N en ln (Joining.rhand () _)

      OXg : ℕ → Pos → Pos → Set₁
      OXg = Pairs.OX Hd

      jx-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → OXg N z z* → JXj N z z*
      jx-outer N {z} {z*} (of , ec , f₁ , f₂ , f₃) =
          ec
        , (λ {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf → shown-fair N {z} {z*}
                         (λ {c} {l₀} {ls₀} {h} {t} x₀ nl′ nz′ lf′ → f₁ {c} {end} {l₀} {ls₀} {h} {t} x₀ tt (λ lt → nl′ (src-late← x₀ lt)) nz′ lf′)
                         (λ {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} xo y₀ ly _ sh′ nl′ nz′ lf′ → dec (⊑? z (RS N xo))
                            (λ u → proj₂ (proj₂ (proj₂ (of xo) u)) {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} y₀ ly sh′ nl′ nz′ lf′)
                            (λ nu → lane-sub N {l₀} {ls₀} {l₀*} {ls₀*} xo y₀ ly sh′ nl′ (proj₁ (of xo) nu)))
                         {y} {e} {l} {ls} {l*} {ls*} (j→ x) sh nl nz lf)
        , (λ F → f₂ (fair-src N F))
        , (λ F lf → f₃ (fair-src N F) lf)

      jx-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} (xo : oM N q (out a)) → LX N xo z z* → JXj N z z*
      jx-lane N {q} {a} {z} {z*} xo lx@(lo , _ , ec , own , sf , qu) =
          ec
        , (λ {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf → shown-fair N {z} {z*}
                         (λ {c} {l₀} {ls₀} {h} {t} x₀ nl′ _ lf′ → en {c} {l₀} {ls₀} {h} {t} x₀ nl′ lf′)
                         (λ {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} → ln {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*})
                         {y} {e} {l} {ls} {l*} {ls*} (j→ x) sh nl nz lf)
        , (λ F → proj₁ lo (seat-fair N xo F))
        , (λ F lf → sf (seat-fair N xo F) lf)
        where
          en : ∀ {c l ls h t} → oM N c end → ¬ Late′ N c → LaneFree ρ N (c ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*
          en {c} {l} {ls} {h} {t} x₀ nl lf =
            sf (proj₁ (SO.src-fair N xo) (l ∷ ls) (h ∷ t) x₀ tt (λ lt → nl (src-late← x₀ lt)) (end-not-root N xo x₀)) lf
          ln : ∀ {q′ a′ y e l ls l* ls*} (xo′ : oM N q′ (out a′)) → RT N xo′ y e → RS N xo′ ≺ y → (e ≡ end → ¬ Hand N y) → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
             → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
          ln {q′} {a′} {y} {e} {l} {ls} {l*} {ls*} xo′ y′ ly nh sh nl nz lf =
            dec (q′ ≟ᵖ q) (λ e₁ → lx-shown N xo (λ {y₁} {e₂} {l₁} {ls₁} {l*₁} {ls*₁} → own {y₁} {e₂} {l₁} {ls₁} {l*₁} {ls*₁}) {y} {e} {l} {ls} {l*} {ls*} (proj₁ (sameL N xo xo′ e₁ y′)) sh nl nz lf) (λ ne → other (SO.lanes-hang N xo xo′ ne))
            where
              other : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo
                    → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
              other (inj₁ L) = sf (lr-of N xo′ L y′ ly (sh-un sh) nl (kept-row N xo xo′ y′ nh) (l ∷ ls) (l* ∷ ls*)) lf
              other (inj₂ U) = dec (⊑? z (RS N xo′))
                (λ u → proj₂ (proj₂ (proj₁ (qu xo′ U) u)) {y} {e} {l} {ls} {l*} {ls*} y′ ly sh nl nz lf)
                (λ nu → lane-sub N {l = l} {ls} {l*} {ls*} xo′ y′ ly sh nl (under-bd N xo xo′ U lx nu))

      j-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N) (JXj N)
      j-bcorr-env N = PairBy.bcorrX H N (JXj N) (λ {z} {z*} → jx-outer N {z} {z*}) (λ {q} {a} {z} {z*} xo → jx-lane N {q} {a} {z} {z*} xo)
