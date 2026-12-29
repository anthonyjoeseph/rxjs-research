{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S ORDER FACTS (`GenRest.Ordered`), over any seated joiner
-- whose pair `JoinGen` gives, given what its seating owes beyond
-- (`GenRest.Rests`): each row is a source row, a lane row or a hand-off
-- one label under a lane's end, and each fact is its part's carried down
-- to the row's image.
--
-- A lane's facts are its record's, read at the lane's subscription: a pair
-- fair to the joiner is fair to each lane (`Rests.seat-fair`), and one cut
-- before the joiner is cut before each lane alike (`Rests.seat-seen`).
-- Which rows are fair to a lane is its seating's order (`SeatOrd`).
--
-- The facts are stated over the joiner's own maps, so a consumer whose
-- record holds exactly them takes each as its field.

module simultaneous.JoinGenRest where

open import Data.Bool using (T; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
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
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Side; Rel; Corr; nl-ev)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; asPut; Ren; Tab*; wk; Linked; Alike; Placed; hotMap; shownᵇ; Order; Ahead; Twin; _⊕ˡ_; ord-back; apart-ext; Lvl; alike; cut; cut-put; ⊑-⊕ˡ; ord-down; twin-ext; twin-sym; ⊕ˡ-++; linked-l*; linked-r*; lt-up)
open import simultaneous.TableDen using (Aligned; aligned-r*; Maps; Admits; tab-func)
open import simultaneous.TableFair using (LinkedOn; Fair; Good; fair-dn; fair-tf)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out; World; rel-twin; rel-pre)
open import simultaneous.LaneEndSched using (readerR; laneX)
open import simultaneous.SibFair using (sib-off)
open import simultaneous.PosDown using (as-ah; tw-as; as-sym; as-ext; Aside; lvl-sub*; pl-sub*; pa-ext; down; before-lane)
open import simultaneous.MergeParts using (below-mark)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.JoinGenPin using (module JoinGenPin)
open import denotation.Laws.Instants using (sib-row)
open import denotation.Laws.Modulus using (ticks)

end-out : ∀ {X : Set} {a : X} → _≡_ {A = Ev X} end (out a) → ⊥
end-out ()

module JoinGenRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenRest (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Clear; module Clear; module SrcClear; Under; lput-xr; lput-x; SFair; LParts; lZs; lφ-ˡ; lp-row; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; hand-put; part-put; PutSplit; lput-end; Base; base; Kind; obase; base-one; not-base; val-img; outer-fair; twin-x; lanes-fair; end-nl; hand-twin; clear-hand)
    open JoinGenPin.GenPin n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J using (PinAt; mkPin; pin-at)
    module SO = MergeParts.SeatOrdOf.SeatOrd SO

    Ψ : Maps Γ
    Ψ = maps env

    -- The joiner's rows and puts, and their descendants, fair to a pair:
    -- `Parts` at the joiner's own maps.
    JParts : Pos → Pos → (Pos → Set) → Set₁
    JParts w w* Keep =
        (∀ {k e} zs zs* → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Keep k → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*))
      × (∀ {k e l} zs zs* → TR (Pd op) k e → Put′ k l → Keep k → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))

    -- WHAT THE SEATING OWES ITS ORDER: a pair fair to the joiner fair to
    -- each lane, one cut before it cut before each lane alike; and each
    -- lane's subscription a row's to whatever sees the joiner as another
    -- part's, or subscribes under a row of the source's, a marker, or
    -- another lane, but the one of two queued under the other's end.
    SeatFair : Set₁
    SeatFair = ∀ {q a} (xo : oM q (out a)) {b u u*} → Fair Ψ ρ p p* b u u* → SFair xo b u u*

    SeatSeen : Set₁
    SeatSeen = ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* p p* → q ≺ p
             → ∀ {qv a} (xo : oM qv (out a)) → Lvl q q* (RS xo) (laneX (RS* xo))

    -- A lane's subscription a row's to a pair.
    LRow : ∀ {q a} → oM q (out a) → Pos → Pos → Set₁
    LRow xo w w* = Fair Ψ ρ w w* asRow (RS xo) (laneX (RS* xo))

    record Rests : Set₁ where
      field
        seat-fair  : SeatFair
        seat-seen  : SeatSeen
        seat-world : ∀ {q a} (xo : oM q (out a)) → World ρ p (RS xo)
        seat-back  : ∀ {q a w w*} (xo : oM q (out a)) → Good Ψ ρ p p* w w* → LRow xo w w*
        src-back   : ∀ {q a b e} (xo : oM q (out a)) → oM b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late b
                   → ∀ l ls l* ls* → LRow xo (b ⊕ˡ (l ∷ ls)) (RO.φ b ⊕ˡ (l* ∷ ls*))
        mark-back  : ∀ {q a b a′} (xo : oM q (out a)) → oM b (out a′)
                   → ∀ l ls l* ls* → LRow xo ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
        lanes-back : ∀ {q a q′ a′} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → ¬ q′ ≡ q
                   → LRow xo (RS xo′) (laneX (RS* xo′)) ⊎ Under xo xo′ ⊎ Under xo′ xo
        -- a pin of the source's connecting past a lane's subscription
        -- leads nothing in the lane's world
        pin-off    : ∀ {q a k r l′ p′} (xo : oM q (out a)) → oM k (pin r) → RO.Put k l′ → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′)
                   → laneX (RS* xo) ≺ p′ → ∀ {y} → World ρ (RS xo) y → ¬ r ⊑ y

    module Ordered (Rs : Rests) where
      open Rests Rs
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      φL : LaneRec → Pos → Pos
      φL L = Rel.φ (Out.rel (LaneRec.lane L))

      nlv : ∀ {q a} → oM q (out a) → ¬ RO.Late q
      nlv xo = nl-ev RO.corr xo (λ ())

      -- A lane row's image is the lane's, read one path down; a hand-off's
      -- one label under its end's.
      lane-img : ∀ {q a k e} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → φ′ k ≡ φL (RC xo) k ⊕ˡ lZs (RC xo) k
      lane-img {k = k} xo y ly = trans (lane-φ xo y ly) (lφ-ˡ (RC xo) k)

      hand-img : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → Hand c
               → φ′ (c ⊕ [ ix 0 ]) ≡ φL (RC xo) c ⊕ˡ (lZs (RC xo) c ++ ix 0 ∷ [])
      hand-img {c = c} xo y h =
        trans (hand-φ xo y h) (trans (cong (_⊕ [ ix 0 ]) (lφ-ˡ (RC xo) c)) (sym (⊕ˡ-++ (φL (RC xo) c) (lZs (RC xo) c) (ix 0 ∷ []))))

      -- A row of a value's lane, read at another proof of the value.
      sameL : ∀ {q q′ a a′ k e} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → q′ ≡ q → RT xo′ k e → Σ (RT xo k e) λ _ → RS xo ≺ k
      sameL xo xo′ refl y′ with o-func xo xo′
      ... | refl = rt-irr xo′ xo y′ , lane-past xo (rt-irr xo′ xo y′)

      -- A row not handed off at an end is no end handed off.
      not-hand : ∀ {q a k e₀ c} (xo : oM q (out a)) → RT xo k e₀ → (e₀ ≡ end → ¬ Hand k) → RT xo c end → Hand c → ¬ c ≡ k
      not-hand xo y nh yc h refl = nh (tab-func n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo)) (rt-tab xo y) (rt-tab xo yc)) h

      handAt : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → HandAt (c ⊕ [ ix 0 ])
      handAt xo y ly h = _ , _ , xo , _ , y , ly , h , refl

      ----------------------------------------------------------------------
      -- FAIRNESS CARRIED TO THE PARTS.

      fair-src : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → Fair Ψ ρ p sp* b u u*
      fair-src = fair-dn {Ψ = Ψ} {ρ = ρ} {p = p} {p* = p*} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ [])

      ----------------------------------------------------------------------
      -- ORDER AGAINST A FAIR PAIR (`twin`, `put-ahead`).

      tw-base : ∀ {b u u* k} → Fair Ψ ρ p p* b u u* → Base k → Order b u u* k (φ′ k)
      tw-base {b} {u} {u*} F (base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
        subst₂ (Order b u u*) (sym at) (sym img) (ord-down {b} {u} {u*} {b₀} {RO.φ b₀} zs zs* (SR.twin (fair-src F) x₀ u₀ nl₀))

      tw-lane : ∀ {b u u* q a k e} → Fair Ψ ρ p p* b u u* → (xo : oM q (out a)) → RT xo k e → RS xo ≺ k
              → Unpinned e → ¬ RL (RC xo) k → Order b u u* k (φ′ k)
      tw-lane {b} {u} {u*} {k = k} F xo y ly un nl =
        subst (Order b u u* k) (sym (lane-img xo y ly))
          (ord-down {b} {u} {u*} {k} {φL (RC xo) k} [] (lZs (RC xo) k) (RL′.twin (RC xo) (seat-fair xo F) (rt-tab xo y) un nl))

      tw-hand : ∀ {b u u* q a c} → Fair Ψ ρ p p* b u u* → (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
              → Order b u u* (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
      tw-hand {b} {u} {u*} {c = c} F xo y ly h =
        subst (Order b u u* (c ⊕ [ ix 0 ])) (sym (hand-img xo y h))
          (ord-down {b} {u} {u*} {c} {φL (RC xo) c} (ix 0 ∷ []) (lZs (RC xo) c ++ ix 0 ∷ [])
            (RL′.twin (RC xo) (seat-fair xo F) (rt-tab xo y) tt (end-nl xo y ly)))

      tw-part : ∀ {b u u* k e} → Fair Ψ ρ p p* b u u* → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Part k e → Order b u u* k (φ′ k)
      tw-part F x un nl (pmark xo)              = tw-base F (obase x un nl (inj₂ (_ , _ , xo , refl)))
      tw-part F x un nl (psrc x₀ ne _)          = tw-base F (obase x un nl (inj₁ (_ , x₀ , ne)))
      tw-part F x un nl (plane xo y ly ee _)    = tw-lane F xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
      tw-part F x un nl (phand xo y ly _ _ h)   = tw-hand F xo y ly h

      j-twin : ∀ {b u u*} → Fair Ψ ρ p p* b u u* → ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Order b u u* k (φ′ k)
      j-twin F x un nl = tw-part F x un nl (part (j→ x))

      -- No marker is put.
      mark-put : ∀ {q a l} → oM q (out a) → Put′ (q ⊕ [ ix 0 ]) l → ⊥
      mark-put xo pl = RO.flat xo (proj₁ (proj₂ (outer-put (inj₂ (_ , _ , xo , refl)) pl)))

      -- A lane's put, the lane's own one label down.
      LPut : ∀ {q a} → oM q (out a) → Pos → Pos → Set
      LPut xo k l = Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]

      lput : ∀ {q a k e l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → Put′ k l → LPut xo k l
      lput {k = k} xo y ly pl = lput-x {RC xo} {k} (lane-put→ xo y ly pl)

      ah-src : ∀ {u u* k l} → Fair Ψ ρ p p* asRow u u* → SrcPut k l → Aside k l u u*
      ah-src {u} {u*} {k} F (l′ , x₀ , pu , eq , _) =
        subst (λ z → Aside k z u u*) (sym (trans eq (srcAt-ˡ l′))) (as-ext {k} {l′} {u} {u*} [] (srcZs l′) [] [] (SR.put-ahead (fair-src F) x₀ pu))

      -- Against a pair fair to the lane.
      lane-ah : ∀ {u u* q a k e l} (xo : oM q (out a)) → SFair xo asRow u u* → RT xo k e → LPut xo k l → Aside k l u u*
      lane-ah {u} {u*} {k = k} xo F y (l′ , pu , x , refl) =
        as-ext {k} {l′} {u} {u*} [] (x ∷ []) [] [] (RL′.put-ahead (RC xo) F (rt-tab xo y) pu)

      ah-part : ∀ {u u* k e l} → Fair Ψ ρ p p* asRow u u* → Part k e → Put′ k l → Aside k l u u*
      ah-part F (pmark xo) pl               = ⊥-elim (mark-put xo pl)
      ah-part F (psrc x₀ ne _) pl           = ah-src F (src-put x₀ pl)
      ah-part F (plane xo y ly ee _) pl     = lane-ah xo (seat-fair xo F) y (lput xo y ly pl)
      ah-part {u} {u*} {k} F (phand xo y ly _ _ h) pl =
        subst (λ z → Aside k z u u*) (sym (hand-put (handAt xo y ly h) pl))
          (as-sym {u} {u*} {k} {φ′ k} (tw-as {u} {u*} {k} {φ′ k} (tw-hand F xo y ly h)))

      j-put-ahead : ∀ {u u*} → Fair Ψ ρ p p* asRow u u* → ∀ {k e l} → TR (Pd op) k e → Put′ k l → Aside k l u u*
      j-put-ahead F x pl = ah-part F (part (j→ x)) pl

      ----------------------------------------------------------------------
      -- ROWS FAIR TO A PAIR (`fair-apart`, `fair-below`), by part.

      module Asm {w w* : Pos} {Keep : Pos → Set}
        (SB  : ∀ {k} → Base k → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*))
        (SPt : ∀ {k l} → SrcPut k l → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))
        (LR  : ∀ {q a k e₀} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Unpinned e₀ → ¬ Late′ k → (e₀ ≡ end → ¬ Hand k) → Keep k
             → ∀ zs zs* → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*))
        (LPt : ∀ {q a k e₀ l} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l → Keep k
             → ∀ zs zs* → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))
        (HR  : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c → Keep (c ⊕ [ ix 0 ])
             → ∀ zs zs* → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ zs*)) where

        row : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Part k e → Keep k → ∀ zs zs*
            → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
        row x un nl (pmark xo)             = SB (obase x un nl (inj₂ (_ , _ , xo , refl)))
        row x un nl (psrc x₀ ne _)         = SB (obase x un nl (inj₁ (_ , x₀ , ne)))
        row x un nl (plane xo y ly ee nh)  = LR xo y ly (unp₀ ee un) nl nh
        row x un nl (phand xo y ly _ _ h)  = HR xo y ly h

        put : ∀ {k e l} → Part k e → Put′ k l → Keep k → ∀ zs zs* → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        put (pmark xo) pl               = ⊥-elim (mark-put xo pl)
        put (psrc x₀ ne _) pl           = SPt (src-put x₀ pl)
        put (plane xo y ly ee _) pl     = LPt xo y ly pl
        put {k} (phand xo y ly _ _ h) pl kk zs zs* =
          subst (λ z → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (hand-put (handAt xo y ly h) pl)) (fair-tf (HR xo y ly h kk zs zs*))

        parts : JParts w w* Keep
        parts = (λ zs zs* x un nl kk → row x un nl (part (j→ x)) kk zs zs*) , (λ zs zs* x pl kk → put (part (j→ x)) pl kk zs zs*)

      bse : ∀ {k} → Base k → Pos
      bse (base b₀ _ _ _ _ _ _ _ _ _) = b₀

      -- The hooks read off the source's parts and a lane's.
      SParts : Pos → Pos → (Pos → Set) → Set₁
      SParts w w* K =
          (∀ {k e} zs zs* → oM k e → Unpinned e → ¬ RO.Late k → K k → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (RO.φ k ⊕ˡ zs*))
        × (∀ {k l} zs zs* → oM k skip → RO.Put k l → K k → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))

      sb-of : ∀ {w w* K} → SParts w w* K → ∀ {k} (B : Base k) → K (bse B) → ∀ zs zs*
            → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
      sb-of {w} {w*} SP (base b₀ e₀ x₀ u₀ nl₀ ys ys* at img kd) kb zs zs* =
        subst₂ (Fair Ψ ρ w w* asRow) (trans (⊕ˡ-++ b₀ ys zs) (cong (_⊕ˡ zs) (sym at))) (trans (⊕ˡ-++ _ ys* zs*) (cong (_⊕ˡ zs*) (sym img)))
          (proj₁ SP (ys ++ zs) (ys* ++ zs*) x₀ u₀ nl₀ kb)

      spt-of : ∀ {w w* K} → SParts w w* K → ∀ {k l} → SrcPut k l → K k → ∀ zs zs*
             → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
      spt-of {w} {w*} SP {k} (l′ , x₁ , pu , eq , _) kk zs zs* =
        subst (λ z → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (trans eq (srcAt-ˡ l′)))
          (subst (Fair Ψ ρ w w* asPut (k ⊕ˡ zs)) (⊕ˡ-++ l′ (srcZs l′) zs*) (proj₂ SP zs (srcZs l′ ++ zs*) x₁ pu kk))

      lr-of : ∀ {w w* q a K} (xo : oM q (out a)) → LParts xo w w* K
            → ∀ {k e} → RT xo k e → RS xo ≺ k → Unpinned e → ¬ Late′ k → K k → ∀ zs zs*
            → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (φ′ k ⊕ˡ zs*)
      lr-of {w} {w*} xo LP {k} y ly un nl kk zs zs* =
        subst (λ z → Fair Ψ ρ w w* asRow (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (lane-img xo y ly))
          (subst (Fair Ψ ρ w w* asRow (k ⊕ˡ zs)) (⊕ˡ-++ _ (lZs (RC xo) k) zs*)
            (proj₁ LP zs (lZs (RC xo) k ++ zs*) (rt-tab xo y) un (lane-nl xo y ly nl) kk))

      lpt-of : ∀ {w w* q a K} (xo : oM q (out a)) → LParts xo w w* K
             → ∀ {k e l} → RT xo k e → LPut xo k l → K k → ∀ zs zs*
             → Fair Ψ ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
      lpt-of xo LP y (l′ , pu , x , refl) kk zs zs* = proj₂ LP zs (x ∷ zs*) (rt-tab xo y) pu kk

      hr-of : ∀ {w w* q a K} (xo : oM q (out a)) → LParts xo w w* K
            → ∀ {c} → RT xo c end → RS xo ≺ c → Hand c → K c → ∀ zs zs*
            → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ (c ⊕ [ ix 0 ]) ⊕ˡ zs*)
      hr-of {w} {w*} xo LP {c} y ly h kk zs zs* =
        subst (λ z → Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (hand-img xo y h))
          (subst (Fair Ψ ρ w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs)) (⊕ˡ-++ (φL (RC xo) c) (lZs (RC xo) c ++ ix 0 ∷ []) zs*)
            (proj₁ LP (ix 0 ∷ zs) ((lZs (RC xo) c ++ ix 0 ∷ []) ++ zs*) (rt-tab xo y) tt (end-nl xo y ly) kk))

      -- A lane's parts, fair to every pair: all kept.
      LAll : ∀ {q a} → oM q (out a) → Pos → Pos → Set₁
      LAll xo w w* = LParts xo w w* (λ _ → ⊤)

      -- Fair to the source and to every lane: fair to the joiner.
      lanes-asm : ∀ {w w* K Keep} → SParts w w* K → (∀ {k} (B : Base k) → Keep k → K (bse B)) → (∀ {k l} → SrcPut k l → Keep k → K k)
                → (∀ {q a} (xo : oM q (out a)) → LAll xo w w*) → JParts w w* Keep
      lanes-asm SP kb ks LP = Asm.parts (λ B kk → sb-of SP B (kb B kk)) (λ sp kk → spt-of SP sp (ks sp kk))
        (λ xo y ly un nl _ _ → lr-of xo (LP xo) y ly un nl tt) (λ xo y ly pl _ → lpt-of xo (LP xo) y (lput xo y ly pl) tt)
        (λ xo y ly h _ → hr-of xo (LP xo) y ly h tt)

      lk-base : ∀ {k} → Base k → Linked k (φ′ k)
      lk-base (base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
        subst₂ Linked (sym at) (sym img) (linked-r* (linked-l* (SR.linked x₀ u₀ nl₀) zs) zs*)

      lk-hand : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
              → Linked (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
      lk-hand {c = c} xo y ly h =
        subst (Linked (c ⊕ [ ix 0 ])) (sym (hand-img xo y h))
          (linked-r* (linked-l* (RL′.linked (RC xo) (rt-tab xo y) tt (end-nl xo y ly)) (ix 0 ∷ [])) (lZs (RC xo) c ++ ix 0 ∷ []))

      sh-un : ∀ {e : Ev B} → T (shownᵇ e) → Unpinned e
      sh-un {out _} _ = tt
      sh-un {end} _   = tt
      sh-un {skip} ()
      sh-un {pin _} ()

      ----------------------------------------------------------------------
      -- A PAIR BEFORE THE JOINER CUTS ITS ROWS ALIKE (`seen`): the source's
      -- rows as the source's, each lane's as its record's, cut before the
      -- lane's subscription alike (`Rests.seat-seen`).
      module Seen {q q*} (al′ : Aligned Ψ ρ q q*) (ct : Lvl q q* p p*) (qp : q ≺ p) where
        spZs : List Label
        spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

        qp* : q* ≺ p*
        qp* = proj₁ ct qp

        qs* : q* ≺ sp*
        qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))

        cs : Lvl q q* p sp*
        cs = lvl-sub* ct qp* spZs

        seen-src : ∀ {k e₀} → oM k e₀ → Unpinned e₀ → ¬ RO.Late k → ∀ zs zs* → Lvl q q* (k ⊕ˡ zs) (RO.φ k ⊕ˡ zs*)
        seen-src {k} x u nl zs zs* =
          down (cut (SR.seen al′ cs qp) x u nl) (≺-≼-≺ {q} {p} {k} qp (RO.after x)) (≺-≼-≺ {q*} {sp*} {RO.φ k} qs* (RO.after-φ x u nl)) zs zs*

        srow : ∀ {k e₀} → oM k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → ¬ Late′ k → Lvl q q* k (φ′ k)
        srow {k} {e₀} x ne u nl =
          subst (Lvl q q* k) (sym (trans (mg-φ-src x ne u) (srcAt-ˡ (RO.φ k))))
            (seen-src x u (λ l → nl (src-late← x l)) [] (srcZs (RO.φ k)))

        -- A value's lane subscribed past the pair.
        ql : ∀ {qv a} (xo : oM qv (out a)) → q ≺ RS xo
        ql xo = ≺-trans {q} {p} {RS xo} qp (proj₁ (SO.sub-after xo))

        qX : ∀ {qv a} (xo : oM qv (out a)) → q* ≺ laneX (RS* xo)
        qX xo = proj₁ (seat-seen al′ ct qp xo) (ql xo)

        AL : ∀ {qv a} (xo : oM qv (out a)) → Alike _ _ q q*
        AL xo = RL′.seen (RC xo) al′ (seat-seen al′ ct qp xo) (ql xo)

        lrow : ∀ {qv a k e} (xo : oM qv (out a)) → RT xo k e → RS xo ≺ k → Unpinned e → ¬ Late′ k
             → Lvl q q* k (φ′ k)
        lrow {k = k} {e} xo y ly un nl =
          subst (Lvl q q* k) (sym (lane-img xo y ly))
            (down (cut (AL xo) (rt-tab xo y) un (lane-nl xo y ly nl)) (≺-trans {q} {RS xo} {k} (ql xo) ly)
                  (≺-≼-≺ {q*} {laneX (RS* xo)} {φL (RC xo) k} (qX xo)
                    (Rel.after-φ (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo y) un (lane-nl xo y ly nl)))
                  [] (lZs (RC xo) k))

        hrow : ∀ {qv a c} (xo : oM qv (out a)) → RT xo c end → RS xo ≺ c → Hand c → Lvl q q* (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
        hrow {c = c} xo y ly h =
          subst (Lvl q q* (c ⊕ [ ix 0 ])) (sym (hand-img xo y h))
            ((down (cut (AL xo) (rt-tab xo y) tt (end-nl xo y ly)) (≺-trans {q} {RS xo} {c} (ql xo) ly)
                  (≺-≼-≺ {q*} {laneX (RS* xo)} {φL (RC xo) c} (qX xo)
                    (Rel.after-φ (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo y) tt (end-nl xo y ly)))
                  (ix 0 ∷ []) (lZs (RC xo) c ++ ix 0 ∷ [])))

        row : ∀ {k e} → MJ.Jc k e → Unpinned e → ¬ Late′ k → Lvl q q* k (φ′ k)
        row (Joining.val {q = qv} xo) _ _ =
          subst (Lvl q q* (qv ⊕ [ ix 0 ])) (sym (mg-φ-mark xo))
            ((seen-src xo tt (nlv xo) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])))
        row (Joining.step x) un nl          = srow x (λ ()) un nl
        row (Joining.opin x) () _
        row (Joining.oend x _) _ nl         = srow x (λ ()) tt nl
        row (Joining.opass x _) _ nl        = srow x (λ ()) tt nl
        row (Joining.lane xo _ yl _ _) un nl      = lrow xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) un nl
        row (Joining.lend xo _ yl _ _ _) _ nl     = lrow xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) tt nl
        row (Joining.lpass xo _ yl _ _ _) _ nl    = lrow xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) tt nl
        row (Joining.hand xo _ yl _ h) _ _        = hrow xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) h
        row (Joining.left _ _ _ _ _) () _
        row (Joining.run () _) _ _
        row (Joining.rend () _ _) _ _
        row (Joining.rpass () _ _) _ _
        row (Joining.rhand () _) _ _

        sput : ∀ {k l} → SrcPut k l → Placed q q* k l
        sput {k} (l′ , x₁ , pu , eq , r) =
          subst (Placed q q* k) (sym (trans eq (srcAt-ˡ l′)))
            (pl-sub* (cut-put (SR.seen al′ cs qp) x₁ (pu , r)) (≺-≼-≺ {q*} {sp*} {l′} qs* (RO.after* (proj₂ r))) (srcZs l′))

        lput′ : ∀ {qv a k e l} (xo : oM qv (out a)) → RT xo k e → RS xo ≺ k → Put′ k l → Placed q q* k l
        lput′ {k = k} {l = l} xo y ly pl = go (lput-xr {RC xo} {k} {l} (lane-put→ xo y ly pl))
          where
            Rc = RC xo
            go : (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane Rc)) k l′ × Σ _ (TR (LaneRec.tab* Rc) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ])
               → Placed q q* k l
            go (l′ , pu , r , x , refl) =
              pl-sub* (cut-put (AL xo) (rt-tab xo y) (pu , r))
                (≺-≼-≺ {q*} {laneX (RS* xo)} {l′} (qX xo) (Rel.after* (Out.rel (LaneRec.lane Rc)) (proj₂ r))) (x ∷ [])

        put : ∀ {k e l} → Part k e → Put′ k l → Placed q q* k l
        put (pmark xo) pl              = ⊥-elim (mark-put xo pl)
        put (psrc x₀ _ _) pl           = sput (src-put x₀ pl)
        put (plane xo y ly _ _) pl     = lput′ xo y ly pl
        put {k} (phand xo y ly _ _ h) pl = subst (Placed q q* k) (sym (hand-put (handAt xo y ly h) pl)) (to , nq , nq* , fr)
          where
            L = hrow xo y ly h
            to = proj₁ L
            nq = proj₁ (proj₂ (proj₂ (proj₂ L)))
            nq* = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ L))))
            fr = proj₁ (proj₂ L)

      j-seen : ∀ {q q*} → Aligned Ψ ρ q q* → Lvl q q* p p* → q ≺ p
             → Alike (hotMap φ′ (λ k l → Put′ k l × Σ _ λ e′ → TR Q′ l e′) Late′) (TR (Pd op)) q q*
      j-seen al′ ct qp = alike (λ x un nl → Seen.row al′ ct qp (j→ x) un nl) (λ x pl → Seen.put al′ ct qp (part (j→ x)) (proj₁ pl))
        (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Side.after (pd-side op) x) eq))

      ----------------------------------------------------------------------
      -- EACH ROW AS ITS PART'S: linked to its image, a shown one cutting
      -- every hot alike, two apart as their images.

      lk-part : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Part k e → Linked k (φ′ k)
      lk-part x un nl (pmark xo)         = lk-base (obase x un nl (inj₂ (_ , _ , xo , refl)))
      lk-part x un nl (psrc x₀ ne _)     = lk-base (obase x un nl (inj₁ (_ , x₀ , ne)))
      lk-part {k} x un nl (plane xo y ly ee _) =
        subst (Linked k) (sym (lane-img xo y ly))
          (linked-r* (RL′.linked (RC xo) (rt-tab xo y) (unp₀ ee un) (lane-nl xo y ly nl)) (lZs (RC xo) k))
      lk-part x un nl (phand xo y ly _ _ h) = lk-hand xo y ly h

      j-linked : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → Linked k (φ′ k)
      j-linked x un nl = lk-part x un nl (part (j→ x))

      cuts-lane : ∀ {q a k e} (xo : oM q (out a)) → Lane q a k e → T (shownᵇ e) → Aligned Ψ ρ k (φ′ k)
      cuts-lane {k = k} xo yl sh =
        subst (Aligned Ψ ρ k) (sym (lane-img xo y ly)) (aligned-r* {Ψ = Ψ} {ρ = ρ} (RL′.cuts (RC xo) (rt-tab xo y) sh) (lZs (RC xo) k))
        where
          y = proj₁ (lane→ xo yl)
          ly = proj₂ (lane→ xo yl)

      cuts-at : ∀ {k e} → MJ.Jc k e → T (shownᵇ e) → Aligned Ψ ρ k (φ′ k)
      cuts-at (Joining.val _) ()
      cuts-at (Joining.step _) ()
      cuts-at (Joining.opin _) ()
      cuts-at {c} (Joining.oend x₀ _) _ =
        subst (Aligned Ψ ρ c) (sym (trans (mg-φ-src x₀ (λ ()) tt) (srcAt-ˡ (RO.φ c))))
          (aligned-r* {Ψ = Ψ} {ρ = ρ} (SR.cuts x₀ tt) (srcZs (RO.φ c)))
      cuts-at (Joining.opass _ _) ()
      cuts-at (Joining.lane xo _ yl _ _) sh = cuts-lane xo yl sh
      cuts-at (Joining.lend xo _ yl _ _ _) _ = cuts-lane xo yl tt
      cuts-at (Joining.lpass _ _ _ _ _ _) ()
      cuts-at (Joining.hand _ _ _ _ _) ()
      cuts-at (Joining.left _ _ _ _ _) ()
      cuts-at (Joining.run () _)
      cuts-at (Joining.rend () _ _)
      cuts-at (Joining.rpass () _ _)
      cuts-at (Joining.rhand () _)

      j-cuts : ∀ {k e} → TR (Pd op) k e → T (shownᵇ e) → Aligned Ψ ρ k (φ′ k)
      j-cuts x = cuts-at (j→ x)

      -- Two rows' images ordered as the rows.
      tw-bb : ∀ {k k′} → Base k → Base k′ → ¬ k ≡ k′ → Twin k (φ′ k) k′ (φ′ k′)
      tw-bb (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) ne =
        dec (b ≟ᵖ b′)
          (λ { refl → ⊥-elim (ne (trans at (trans (cong (b ⊕ˡ_) (base-one x x′ kd kd′)) (sym at′)))) })
          (λ nb → subst₂ (λ z z′ → Twin _ z _ z′) (sym img) (sym img′)
                    (subst₂ (λ z z′ → Twin z (RO.φ b ⊕ˡ zs*) z′ (RO.φ b′ ⊕ˡ zs*′)) (sym at) (sym at′)
                      (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) x x′ u u′ nl nl′ nb))))

      jtw : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → ¬ k ≡ k′
          → Pair k k′ e e′ → Twin k (φ′ k) k′ (φ′ k′)
      jtw {k} {k′} x x′ un un′ nl nl′ ne (same xo y ly ee y′ ly′ ee′) =
        subst₂ (λ z z′ → Twin k z k′ z′) (sym (lane-img xo y ly)) (sym (lane-img xo y′ ly′))
          (twin-ext [] (lZs (RC xo) k) [] (lZs (RC xo) k′)
            (rel-twin (Out.rest (LaneRec.lane (RC xo))) (rt-tab xo y) (rt-tab xo y′) (unp₀ ee un) (unp₀ ee′ un′)
              (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) ne))
      jtw x x′ un un′ nl nl′ ne (outer o o′)      = tw-bb (obase x un nl o) (obase x′ un′ nl′ o′) ne
      jtw x x′ un un′ nl nl′ ne (apart ap)        = twin-x x x′ un un′ nl nl′ ap
      jtw x x′ un un′ nl nl′ ne (handed (inj₁ ha)) = hand-twin ha x′ un′ nl′ (λ e₁ → ne (sym e₁))
      jtw x x′ un un′ nl nl′ ne (handed (inj₂ ha)) = twin-sym (hand-twin ha x un nl ne)

      j-apart : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′ → ¬ k ≡ k′
              → ¬ φ′ k ⊑ φ′ k′
      j-apart x x′ un un′ nl nl′ ne =
        proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (jtw x x′ un un′ nl nl′ ne (pair (part (j→ x)) (part (j→ x′))))))))

      ----------------------------------------------------------------------
      -- A PUT BEFORE A LATER ROW (`put-apart`): apart from the row's image
      -- or on it, as the put's part places it against the row's part.

      module LCo = LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls
      module EA = MergeEach.Each n f s ρ ρι ρ* env p p* ad ad* Os Ls

      spa-sp : ∀ {k l′ b′ e₀′ zs′ zs*′} → oM k skip → RO.Put k l′ → oM b′ e₀′ → Unpinned e₀′ → ¬ RO.Late b′
             → Kind b′ e₀′ zs′ zs*′ → k ≺ b′ → ¬ l′ ⊑ RO.φ b′ ⊎ l′ ≡ RO.φ b′
             → ¬ srcAt l′ ⊑ (RO.φ b′ ⊕ˡ zs*′) ⊎ srcAt l′ ≡ RO.φ b′ ⊕ˡ zs*′
      spa-sp {l′ = l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb (inj₁ na) =
        inj₁ (subst (λ z → ¬ z ⊑ (RO.φ b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ l′))
               (pa-ext (srcZs l′) zs*′ (Corr.put-before RO.corr x₀ pu x′ u′ nl′ kb) na))
      spa-sp x₀ pu x′ u′ nl′ (inj₁ (_ , refl , _)) kb (inj₂ refl) = inj₂ (srcAt-ˡ _)
      spa-sp {b′ = b′} x₀ pu x′ u′ nl′ (inj₂ (_ , refl , a , refl)) kb (inj₂ refl) =
        inj₁ (subst (λ z → ¬ z ⊑ (RO.φ b′ ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (EA.src-val (proj₂ (val-img x′))))
               (apart-ext [] (ix 0 ∷ ix 0 ∷ []) (sib-off w (λ ())) (lt-up (ticks w 0))))
        where w = RO.φ b′ ⊕ [ sub c₁ ]

      spa-base : ∀ {k l k′} → SrcPut k l → Base k′ → k ≺ k′ → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
      spa-base {k} (l′ , x₀ , pu , refl , _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
        subst (λ w → ¬ srcAt l′ ⊑ w ⊎ srcAt l′ ≡ w) (sym img′) (spa-sp x₀ pu x′ u′ nl′ kd′ kb (SR.put-apart x₀ pu x′ u′ nl′ kb))
        where
          nb = not-base x₀ x′ kd′ at′ lt
          kb : k ≺ b′
          kb = ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)

      -- A source put against a later lane row: fair to the lane.
      spa-lane : ∀ {k l q a k′ e′} → SrcPut k l → (xo : oM q (out a)) → RT xo k′ e′ → RS xo ≺ k′ → Unpinned e′
               → ¬ RL (RC xo) k′ → ¬ l ⊑ φ′ k′
      spa-lane {k} {q = q} {a} {k′} (l′ , x₀ , pu , refl , _) xo y ly un nl =
        subst₂ (λ z w → ¬ z ⊑ w) (sym (srcAt-ˡ l′)) (sym (lane-img xo y ly))
          (apart-ext [] (lZs (RC xo) k′) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))
        where
          ah : Ahead k (l′ ⊕ˡ srcZs l′) k′ (φL (RC xo) k′)
          ah = RL′.twin (RC xo) (SrcClear.puts (SO.src-clear xo) [] (srcZs l′) x₀ (λ ()) pu)
                 (rt-tab xo y) un nl

      -- A lane's put against a row fair to the lane.
      lpa-fair : ∀ {q a k e₀ l k′} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
               → SFair xo asRow k′ (φ′ k′) → k ≺ k′ → ¬ l ⊑ φ′ k′
      lpa-fair xo y ly pl F _ = proj₁ (proj₂ (as-ah (lane-ah xo F y (lput xo y ly pl))))

      lpa-outer : ∀ {q a k e₀ l k′} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
                → Base k′ → k ≺ k′ → ¬ l ⊑ φ′ k′
      lpa-outer xo y ly pl B = lpa-fair xo y ly pl (outer-fair xo B)

      -- A lane's put against a later row of another lane: one of the two
      -- lanes fair to the other.
      lpa-lanes : ∀ {q a k e₀ l q′ a′ k′ e₀′ e′} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
                → (xo′ : oM q′ (out a′)) → RT xo′ k′ e₀′ → RS xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → (e₀′ ≡ end → ¬ Hand k′)
                → Unpinned e′ → ¬ Late′ k′ → ¬ q′ ≡ q → k ≺ k′ → ¬ l ⊑ φ′ k′
      lpa-lanes {k = k} {l = l} {k′ = k′} xo y ly pl xo′ y′ ly′ ee′ nh′ un′ nl′ ne lt = go (lanes-fair xo xo′ ne)
        where
          go : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′)) → ¬ l ⊑ φ′ k′
          go (inj₁ C) = lpa-fair xo y ly pl (lp-row xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row xo′ y′ nh′)) lt
          go (inj₂ C) = subst (λ v → ¬ l ⊑ v) (sym (lane-img xo′ y′ ly′))
                          (apart-ext [] (lZs (RC xo′) k′) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))
            where
              ah : Ahead k l k′ (φL (RC xo′) k′)
              ah = RL′.twin (RC xo′) (lp-put xo (Clear.lane C) y ly pl (kept-put xo y ly pl)) (rt-tab xo′ y′) (unp₀ ee′ un′)
                     (lane-nl xo′ y′ ly′ nl′)

      -- A lane's put against a later row of the lane: the lane's own,
      -- read one label down.
      lane-bf : ∀ (Rc : LaneRec) {k e l′ k′ e′} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
              → Rel.Put (Out.rel (LaneRec.lane Rc)) k l′ → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
              → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) k′ → k ≺ k′ → l′ ≼ φL Rc k′
      lane-bf Rc x (inj₁ refl) pu x′ un′ nl′ lt       = Corr.put-before (Rel.corr (Out.rel (LaneRec.lane Rc))) x pu x′ un′ nl′ lt
      lane-bf Rc x (inj₂ (_ , refl)) pu x′ un′ nl′ lt = Corr.pin-before (Rel.corr (Out.rel (LaneRec.lane Rc))) x pu x′ un′ nl′ lt

      lpa-end : ∀ (Rc : LaneRec) {k′ e*} → TR (LaneRec.tab* Rc) (φL Rc k′) e* → ¬ e* ≡ end → ∀ b → endAt (LaneRec.tab Rc) k′ ≡ b
              → φL Rc k′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-end Rc {k′} yr ne true h  =
        ⊥-elim (ne (Rel.func* (Out.rel (LaneRec.lane Rc)) yr (corr-end (Rel.corr (Out.rel (LaneRec.lane Rc))) (endAt-E (LaneRec.tab Rc) h))))
      lpa-end Rc {k′} yr ne false h = trans (sym (LCo.out-F Rc h)) (lφ-ˡ Rc k′)

      lpa-sp : ∀ (Rc : LaneRec) {k e l l′ k′ e′ e*} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
             → Rel.Put (Out.rel (LaneRec.lane Rc)) k l′ → TR (LaneRec.tab* Rc) l′ e* → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] → ¬ e* ≡ end)
             → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′ → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) k′ → k ≺ k′
             → ¬ l′ ⊑ Rel.φ (Out.rel (LaneRec.lane Rc)) k′ ⊎ l′ ≡ Rel.φ (Out.rel (LaneRec.lane Rc)) k′
             → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
             → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-sp Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₁ refl) =
        inj₁ (pa-ext (sub (readerR (LaneRec.stE Rc)) ∷ []) (lZs Rc k′) (lane-bf Rc x es pu x′ un′ nl′ lt) na)
      lpa-sp Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₂ refl) =
        inj₁ (pa-ext (ix 0 ∷ []) (lZs Rc k′) (lane-bf Rc x es pu x′ un′ nl′ lt) na)
      lpa-sp Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₁ refl) =
        inj₂ (lpa-end Rc yr (nd refl) (endAt (LaneRec.tab Rc) k′) refl)
      lpa-sp Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₂ refl) =
        inj₁ (subst (λ zs → ¬ (φL Rc k′ ⊕ [ ix 0 ]) ⊑ (φL Rc k′ ⊕ˡ zs)) (sym (proj₂ (LCo.lzs-sub Rc k′)))
               (apart-ext [] (proj₁ (LCo.lzs-sub Rc k′)) (sib-row (φL Rc k′) (λ ())) (sib-row (φL Rc k′) (λ ()))))

      lpa-in : ∀ (Rc : LaneRec) {k e l k′ e′} → TR (LaneRec.tab Rc) k e → lPut Rc k l → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
             → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) k′ → k ≺ k′ → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
      lpa-in Rc x ((l′ , pu , _ , ex , e* , yr , nd , _) , _ , sp) x′ un′ nl′ lt =
        lpa-sp Rc x (sp x) pu yr nd x′ un′ nl′ lt (RL′.put-apart Rc x pu x′ un′ nl′ lt) ex

      -- A lane's put against its own later hand-off: the lane's own put
      -- against the end, one label under the end's image.
      lpa-hsp : ∀ (Rc : LaneRec) {k e l l′ c e*} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
              → Rel.Put (Out.rel (LaneRec.lane Rc)) k l′ → TR (LaneRec.tab* Rc) l′ e* → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] → ¬ e* ≡ end)
              → TR (LaneRec.tab Rc) c end → k ≺ c → ¬ l′ ⊑ φL Rc c ⊎ l′ ≡ φL Rc c
              → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
              → ¬ l ⊑ (φL Rc c ⊕ˡ (lZs Rc c ++ ix 0 ∷ []))
      lpa-hsp Rc {c = c} x es pu yr nd yc lt (inj₁ na) (inj₁ refl) =
        pa-ext (sub (readerR (LaneRec.stE Rc)) ∷ []) (lZs Rc c ++ ix 0 ∷ [])
          (lane-bf Rc x es pu yc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane Rc))) yc (λ ())) lt) na
      lpa-hsp Rc {c = c} x es pu yr nd yc lt (inj₁ na) (inj₂ refl) =
        pa-ext (ix 0 ∷ []) (lZs Rc c ++ ix 0 ∷ [])
          (lane-bf Rc x es pu yc tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane Rc))) yc (λ ())) lt) na
      lpa-hsp Rc x es pu yr nd yc lt (inj₂ refl) (inj₁ refl) =
        ⊥-elim (nd refl (Rel.func* (Out.rel (LaneRec.lane Rc)) yr (corr-end (Rel.corr (Out.rel (LaneRec.lane Rc))) yc)))
      lpa-hsp Rc {c = c} x es pu yr nd yc lt (inj₂ refl) (inj₂ refl) =
        subst (λ zs → ¬ (φL Rc c ⊕ [ ix 0 ]) ⊑ (φL Rc c ⊕ˡ (zs ++ ix 0 ∷ []))) (sym (proj₂ (LCo.lzs-sub Rc c)))
          (apart-ext [] (proj₁ (LCo.lzs-sub Rc c) ++ ix 0 ∷ []) (sib-row (φL Rc c) (λ ())) (sib-row (φL Rc c) (λ ())))

      -- A put before a hand-off: apart from the hand-off's image, one
      -- label under its end's.  A source's put and another lane's are
      -- apart from the end as from any later lane row, or from the
      -- hand-off's row, whichever lane sees the other; the lane's own is
      -- before its end; another hand-off is its twin.
      pa-hand : ∀ {k e l k′ e′} → TR (Pd op) k e → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
              → HandAt k′ → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
      pa-hand {k} {k′ = k′} x pl x′ un′ nl′ lt (q , a , xo , c , y , ly , h , refl) = by (part-put (part (j→ x)) pl)
        where
          img = hand-img xo y h
          nlc = end-nl xo y ly

          ahead : ∀ {l} → Ahead k l c (φL (RC xo) c) → ¬ l ⊑ φ′ k′
          ahead {l} ah = subst (λ w → ¬ l ⊑ w) (sym img)
            (apart-ext [] (lZs (RC xo) c ++ ix 0 ∷ []) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))

          kc : k ≺ c ⊎ k ≡ c → ∀ {l} → lPut (RC xo) k l → k ≺ c
          kc (inj₁ kl) _ = kl
          kc (inj₂ refl) lp = ⊥-elim (lput-end (RC xo) lp (rt-tab xo y))

          own : ∀ {e₁ l} → RT xo k e₁ → lPut (RC xo) k l → ¬ l ⊑ φ′ k′
          own y₁ lp@((l′ , pu , _ , ex , e* , yr , nd , _) , _ , sp) =
            subst (λ w → ¬ _ ⊑ w) (sym img)
              (lpa-hsp (RC xo) (rt-tab xo y₁) (sp (rt-tab xo y₁)) pu yr nd (rt-tab xo y) kl
                 (RL′.put-apart (RC xo) (rt-tab xo y₁) pu (rt-tab xo y) tt nlc kl) ex)
            where kl = kc (below-mark lt) lp

          other : ∀ {q₁ a₁ e₁ l} (xo₁ : oM q₁ (out a₁)) → RT xo₁ k e₁ → RS xo₁ ≺ k → Put′ k l → ¬ q₁ ≡ q → ¬ l ⊑ φ′ k′
          other {l = l} xo₁ y₁ ly₁ pl₁ ne = go (lanes-fair xo xo₁ ne)
            where
              go : Clear xo₁ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo₁) (laneX (RS* xo₁)) → ¬ l ⊑ φ′ k′
              go (inj₁ C) = ahead (RL′.twin (RC xo) (lp-put xo₁ (Clear.lane C) y₁ ly₁ pl₁ (kept-put xo₁ y₁ ly₁ pl₁)) (rt-tab xo y) tt nlc)
              go (inj₂ C) = lpa-fair xo₁ y₁ ly₁ pl₁ (clear-hand xo C y ly h) lt

          lane : ∀ {q₁ a₁ e₁ l} (xo₁ : oM q₁ (out a₁)) → RT xo₁ k e₁ → RS xo₁ ≺ k → Put′ k l → ¬ l ⊑ φ′ k′
          lane {q₁} xo₁ y₁ ly₁ pl₁ =
            dec (q₁ ≟ᵖ q) (λ eq → own (proj₁ (sameL xo xo₁ eq y₁)) (lane-put→ xo (proj₁ (sameL xo xo₁ eq y₁)) (proj₂ (sameL xo xo₁ eq y₁)) pl₁))
                          (other xo₁ y₁ ly₁ pl₁)

          by : ∀ {l} → PutSplit k l → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
          by (inj₁ (_ , x₀ , pl₀)) with src-put x₀ pl₀
          ... | (l′ , x₀′ , pu , refl , _) =
            inj₁ (ahead (subst (λ z → Ahead k z c (φL (RC xo) c)) (sym (srcAt-ˡ l′))
              (RL′.twin (RC xo) (SrcClear.puts (SO.src-clear xo) [] (srcZs l′) x₀′ (λ ()) pu)
                 (rt-tab xo y) tt nlc)))
          by (inj₂ (inj₁ (_ , _ , _ , xo₁ , (y₁ , ly₁) , pl₁))) = inj₁ (lane xo₁ y₁ ly₁ pl₁)
          by (inj₂ (inj₂ (hk , eq))) =
            inj₁ (subst (λ z → ¬ z ⊑ φ′ k′) (sym eq)
                   (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (hand-twin hk x′ un′ nl′ (λ e₁ → ≺-irrefl {k} (subst (k ≺_) e₁ lt)))))))))

      pa-pair : ∀ {k e l k′ e′} → TR (Pd op) k e → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
              → Pair k k′ e e′ → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
      pa-pair {l = l} {k′} x pl x′ un′ nl′ lt (same xo y ly _ y′ ly′ ee′) =
        subst (λ z → ¬ l ⊑ z ⊎ l ≡ z) (sym (lane-img xo y′ ly′))
          (lpa-in (RC xo) (rt-tab xo y) (lane-put→ xo y ly pl) (rt-tab xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
      pa-pair x pl x′ un′ nl′ lt (outer o o′) = spa-base (outer-put o pl) (obase x′ un′ nl′ o′) lt
      pa-pair x pl x′ un′ nl′ lt (apart (inj₁ (o , _ , _ , xo′ , _ , y′ , ly′ , ee′ , _))) =
        inj₁ (spa-lane (outer-put o pl) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))
      pa-pair x pl x′ un′ nl′ lt (apart (inj₂ (inj₁ ((_ , _ , xo , _ , y , ly , _ , _) , o′)))) =
        inj₁ (lpa-outer xo y ly pl (obase x′ un′ nl′ o′) lt)
      pa-pair x pl x′ un′ nl′ lt (apart (inj₂ (inj₂ (_ , _ , (_ , xo , _ , y , ly , _ , _) , (_ , xo′ , _ , y′ , ly′ , ee′ , nh′) , ne)))) =
        inj₁ (lpa-lanes xo y ly pl xo′ y′ ly′ ee′ nh′ un′ nl′ (λ e → ne (sym e)) lt)
      pa-pair {k} {k′ = k′} x pl x′ un′ nl′ lt (handed (inj₁ ha)) =
        inj₁ (subst (λ z → ¬ z ⊑ φ′ k′) (sym (hand-put ha pl))
               (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (hand-twin ha x′ un′ nl′ (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))))))))
      pa-pair x pl x′ un′ nl′ lt (handed (inj₂ ha)) = pa-hand x pl x′ un′ nl′ lt ha

      j-put-apart : ∀ {k e l k′ e′} → TR (Pd op) k e → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                  → ¬ l ⊑ φ′ k′ ⊎ l ≡ φ′ k′
      j-put-apart x pl x′ un′ nl′ lt = pa-pair x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      ----------------------------------------------------------------------
      -- A PIN'S PUT AGAINST A FAIR PAIR (`pin-fair`): every pin is a lane's,
      -- put where its lane puts it; the lane's own then.

      j-pin-fair : ∀ {u u*} → Fair Ψ ρ p p* asRow u u* → ∀ {k r l p′} → TR (Pd op) k (pin r) → Put′ k l → TR Q′ l (pin p′)
                 → u* ≺ p′ → u ≺ r
      j-pin-fair {u} F {k} {r} {p′ = p′} x pl yq h = by (pin-at x pl yq)
        where
          by : ∀ {l} → PinAt k r l p′ → u ≺ r
          by (mkPin xo y _ _ _ _ _ _ pu _ yr _) = RL′.pin-fair (RC xo) (seat-fair xo F) (rt-tab xo y) pu yr h
