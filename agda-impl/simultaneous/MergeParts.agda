{-# OPTIONS --guardedness #-}

-- A JOINER'S PARTS IN ORDER, over any seating of its lanes
-- (`SeatParts`): two rows of different parts order as their parts lie
-- under the join, given how the seating orders its lanes (`SeatOrdOf`);
-- the join's images lie after its subscription, and its preimages strip
-- to their part's.
module simultaneous.MergeParts where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; is-just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _≟ⁱ_; ix; sub; last; _⊕_)
open import simultaneous.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import Relation.Nullary using (yes; no)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-≼; ⊑-snoc⁺; ⊑-trans; ⊕-identityʳ)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ticks; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-split; ≺-ext; ≼-or-≻)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
open import denotation.Laws.BoundedInv using (first-child)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TablePos using (asRow; asPut; Mode; Ren; Tab; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ; ⊑ˡ-up; inst-ˡ; Twin; Ahead; twin-sym; twin-ext; ord-ext; ord-back)
open import simultaneous.TableDen using (Admits; Aligned; tab-func; row-free)
open import simultaneous.TableFair using (leading; LinkedOn; lv-of; Parts; Fair; Fresh; mkFresh; fresh-ext; Free)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; RestAt; rel-twin; rel-pre)
open import simultaneous.LaneEndSched using (laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import simultaneous.TableFlat using (lastWith-∈)
open import denotation.Up using (up; up-⊕)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-concatMap⁺; ∈-map⁺)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import simultaneous.MergeHeld using (module MergeHeld; if-t)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec; skip-out; ⇔-subst; module MergeCorr)

-- Between a row and one at or after it of its instant, only that instant.
btw≼ : ∀ a x b → a ≺ x → x ≼ b → instantOf a ≡ instantOf b → instantOf x ≡ instantOf a
btw≼ a x b ax xb ab with instantOf x ≟ⁱ instantOf a
... | yes e = e
... | no ne = ⊥-elim (xb (instant-≺ b x (subst (_≺ⁱ instantOf x) ab (≺-instant a x ax (λ e → ne (sym e))))))

-- Before a position's first child: before the position, or it.
below-mark : ∀ {k c} → k ≺ (c ⊕ [ ix 0 ]) → k ≺ c ⊎ k ≡ c
below-mark {k} {c} lt with ≼-or-≻ k c
... | inj₁ le = ≼-split {k} {c} le
... | inj₂ gt = ⊥-elim (first-child c {k} gt lt)

module MergeParts {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- A SEATING'S ORDER: what orders its lanes against the joiner's other
  -- parts, each lane seen from its own subscription pair.  The source's
  -- rows but the one its subscription lies under are fair to a lane
  -- (`src-fair`); that one is a value (`root-out`), its marker twin to
  -- the lane's rows and before its subscription (`mark-twin`,
  -- `mark-sub`); of two lanes, one's rows are fair to the other's
  -- subscription but an end handed off over it, or that subscription is
  -- queued under the one's end (`lanes-hang`); a lane subscribes after
  -- the joiner, in its instant as the joiner's image is in its own
  -- (`sub-after`, `sub-inst`); a hand-off's row is twin to every other
  -- row and every lane row (`hand-twin`, `hand-lane-twin`); a lane's
  -- seat's row is imaged in its elaborated subscription's instant
  -- (`seat-img`); and a lane pin's connect bounds every other lane's
  -- value imaged before its elaborated pin (`pin-past`).
  --
  -- DEAD ROUTE: keeping every source row but the lane's value fails for a
  --   queued lane, whose chain's root value lies under its subscription
  --   and so is not apart from it.  Keeping every row of the other lane
  --   fails for a queued lane against the one it waited on, whose end
  --   lies under its subscription; keeping all but the lane's seat fails
  --   along a chain of two or more, the seat only the nearest such end.
  module SeatOrdOf {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok))
                   (Sg : Seating) (J : Seated.Joiner Sg) where
    open Seating Sg public
    open Seated Sg public using (RS; RS*; HandAt; module Joins)
    open Joins J public

    -- A value's lane.
    RC : ∀ N {q a} → oM N q (out a) → LaneRec N
    RC = RC′

    rc-ok : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → OkAt (LaneRec.Sl (RC N xo)) N
    rc-ok N xo = LaneRec.ok (RC′ N xo)

    -- A pair fair to a value's lane.
    SFair : ∀ N {q a} → oM N q (out a) → Mode → Pos → Pos → Set₁
    SFair N xo = Fair (maps env) ρ N (RS N xo) (laneX (RS* N xo))

    -- A lane's rows and puts fair to a pair, those kept, as its own record
    -- holds them.
    LParts : ∀ N {q a} → oM N q (out a) → Pos → Pos → (Pos → Set) → Set₁
    LParts N xo w w* K = Parts (maps env) ρ (Out.rel (LaneRec.lane (RC N xo))) N w w* K

    -- The source's rows and its puts on skips fair to a pair, those
    -- kept: a lane's order reads no put on a value.
    SrcParts : ℕ → Pos → Pos → (Pos → Set) → Set₁
    SrcParts N w w* K =
        (∀ {k e} zs zs* → oM N k e → Unpinned e → ¬ RO.Late N k → K k → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*))
      × (∀ {k l} zs zs* → oM N k skip → RO.Put N k l → K k → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*))

    src-parts : ∀ {N w w* K} → Parts (maps env) ρ (Out.rel Os) N w w* K → SrcParts N w w* K
    src-parts P = proj₁ P , (λ zs zs* x → proj₂ P zs zs* x)

    -- A lane's rows kept against another lane's subscription: all but an
    -- end it hands off that the subscription lies under.
    LKeep : ∀ N {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Pos → Set
    LKeep N xo xo′ k = ¬ (k ⊑ RS N xo × TR (LaneRec.tab (RC N xo′)) k end × Hand N k)

    -- A lane's subscription under another's end it hands off, as its
    -- image under the end's.
    Under : ∀ N {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set
    Under N xo xo′ =
      Σ Pos λ c → TR (LaneRec.tab (RC N xo′)) c end × Hand N c
      × (Σ (List Label) λ ls → RS N xo ≡ c ⊕ˡ (ix 1 ∷ ls))
      × (Σ Label λ l* → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ Rel.φ (Out.rel (LaneRec.lane (RC N xo′))) N c ⊕ˡ (l* ∷ ls*))

    -- A lane's rows fair to a subscription under its end, but the end.
    under-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo xo′
               → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′)
    under-fair N xo xo′ (c , tc , hc , (ls , eq) , (l* , ls* , eq*)) =
      subst₂ (λ w w* → LParts N xo′ w w* (LKeep N xo xo′)) (sym eq) (sym eq*)
        ( (λ zs zs* x u nl nk → proj₁ FL zs zs* x u nl (nc nk))
        , (λ zs zs* x pu nk → proj₂ FL zs zs* x pu (nc nk)) )
      where
        R′ = Out.rel (LaneRec.lane (RC N xo′))
        FL = RestAt.fair-below (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄
               tc tt (nl-ev (Rel.corr R′ N ⦃ rc-ok N xo′ ⦄) tc (λ ())) (ix 1) ls l* ls*
        nc : ∀ {k} → LKeep N xo xo′ k → ¬ k ≡ c
        nc nk refl = nk (subst (c ⊑_) (sym eq) (⊑-⊕ˡ c (ix 1 ∷ ls)) , tc , hc)

    -- A lane's put, the lane's own read one label down, its landing a
    -- row of the elaborated lane.
    lput-xr : ∀ {N} {R : LaneRec N} {k l} → lPut R k l
            → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ _ (TR (LaneRec.tab* R) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-xr ((l′ , pu , _ , inj₁ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e
    lput-xr ((l′ , pu , _ , inj₂ e , e* , r , _) , _) = l′ , pu , (e* , r) , _ , e

    lput-x : ∀ {N} {R : LaneRec N} {k l} → lPut R k l → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane R)) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]
    lput-x {N} {R} {k} {l} pl = proj₁ w , proj₁ (proj₂ w) , proj₂ (proj₂ (proj₂ w))
      where w = lput-xr {N} {R} {k} {l} pl

    -- `each` subscribes before the source's elaborated subscription, and
    -- every image lies under a source row's image.
    c₁-sp* : c₁ ≺ sp*
    c₁-sp* = ord-ext (ix 0 ∷ ix 0 ∷ ix 1 ∷ []) (last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ [])
                     (sib-row p* ix01) (ticks p* 0)

    src-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀} → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs → c₁ ≺ (RO.φ N b ⊕ˡ zs)
    src-after N {b} x u nl zs =
      ≺-≼-≺ {c₁} {RO.φ N b} {RO.φ N b ⊕ˡ zs} (≺-≼-≺ {c₁} {sp*} {RO.φ N b} c₁-sp* (RO.after-φ x u nl)) (⊑-≼ (⊑-⊕ˡ (RO.φ N b) zs))

    -- A source row leads no hot row, nor does a lane's.
    src-fresh : ∀ {N b e} → oM N b e → Fresh (maps env) ρ N b
    src-fresh {N} x = mkFresh λ i (_ , r , _) → row-free n s uρ (lw env) ad N x i r

    lane-fresh : ∀ {N q a k e} (xo : oM N q (out a)) → RT N xo k e → Fresh (maps env) ρ N k
    lane-fresh {N} xo y = mkFresh λ i (_ , r , _) → row-free n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N (rt-tab N xo y) i r

    record SeatOrd : Set₁ where
      field
        src-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → SrcParts N (RS N xo) (laneX (RS* N xo)) (λ k → ¬ k ⊑ RS N xo)
        root-out : ∀ N {q a b e} (xo : oM N q (out a)) → oM N b e → b ⊑ RS N xo → Σ A λ a′ → e ≡ out a′
        mark-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′ k e} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo
                  → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ RL (RC N xo) k
                  → Twin (b ⊕ [ ix 0 ]) (φ′ N (b ⊕ [ ix 0 ])) k (φ′ N k)
        mark-sub : ∀ N {q a b a′} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo → (b ⊕ [ ix 0 ]) ≺ RS N xo
        lanes-hang : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                   → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo
        sub-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → p ≺ RS N xo × c₁ ≺ laneX (RS* N xo)
        sub-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → (instantOf (RS N xo) ≡ instantOf p ⇔ instantOf (laneX (RS* N xo)) ≡ instantOf c₁)
        hand-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′} → HandAt N k → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → ¬ k′ ≡ k
                  → Twin k (φ′ N k) k′ (φ′ N k′)
        pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → RT N xo k (pin r) → RS N xo ≺ k → lPut (RC N xo) k l
                 → RT* N xo l (pin p′) → (∀ {u u*} → SFair N xo asRow u u* → u* ≺ p′ → u ≺ r)
                 → (xo₀ : oM N q₀ (out a₀)) → ¬ q₀ ≡ q → RT N xo₀ k₀ (out b) → RS N xo₀ ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
        hand-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a c e} → HandAt N k → (xo : oM N q (out a)) → RT N xo c e → RS N xo ≺ c → Unpinned e
                       → ¬ RL (RC N xo) c → ¬ c ≡ k → Twin k (φ′ N k) c (φ′ N c)
        seat-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → instantOf (φ′ N (LaneRec.seat (RC N xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* N xo)

  -- A JOINER'S PARTS, ORDERED, given its seating's order.
  module SeatParts {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                   (SO : SeatOrdOf.SeatOrd Os Ls Lc al lk Sg J) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open SeatOrdOf Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open SeatOrdOf Os Ls Lc al lk Sg J using (lput-xr; lput-x; src-after; SFair; LParts) public
    module SO = SeatOrd SO

    -- Of two lanes, one's rows fair to the other's subscription but an
    -- end handed off over it.
    lanes-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
               → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
    lanes-fair N xo xo′ ne = go (SO.lanes-hang N xo xo′ ne)
      where
        go : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ Under N xo′ xo
           → LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
        go (inj₁ L) = inj₁ L
        go (inj₂ U) = inj₂ (under-fair N xo′ xo U)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lZs; lφ-ˡ) public


    -- A joiner row lies under no later one.
    mg-pre : ∀ {N k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → k ≺ k′ → ¬ k ⊑ k′
    mg-pre {k = k} x x′ lt ([] , eq)     = ≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt)
    mg-pre {N} x x′ lt (_ ∷ _ , refl) = pd-flat {op} {N} x x′

    pin-not-outer : ∀ {N k r} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k (pin r) → OuterAt N k → ⊥
    pin-not-outer x o = pin-not-j x o (j→ x)

    ----------------------------------------------------------------------
    -- THE PARTS' ORDER AMONG THEMSELVES.  An outer row lies over its
    -- source row (`Base`): the row itself, read through the shared hot,
    -- or its value's marker, under its elaborated value; two outer rows
    -- order as their source rows do (`rel-twin`).  A lane's rows order
    -- against the rows fair to it as its record says (`RestAt.twin`,
    -- `RestAt.put-ahead`); which rows are fair to it is its seating's
    -- order (`SeatOrd`).

    -- Where `each` shows the shared hot's row at `l`, as labels under it.
    srcZs : ℕ → Pos → List Label
    srcZs N l = if outAt (Tab n s* ρ*s sp* N) l then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ []

    srcAt-ˡ : ∀ N l → srcAt N l ≡ l ⊕ˡ srcZs N l
    srcAt-ˡ N l = go (outAt (Tab n s* ρ*s sp* N) l)
      where
        go : ∀ b → (if b then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ]) ≡ l ⊕ˡ (if b then sub c₁ ∷ ix 0 ∷ [] else sub c₁ ∷ [])
        go true  = refl
        go false = refl

    -- A value's image read out of the shared hot.
    img-out : ∀ {N l e′} {Z : IE A → Set} → S* N l e′ → (Σ (IE A) λ v → e′ ≡ out v × Z v) → Σ (IE A) λ v → S* N l (out v)
    img-out y (v , refl , _) = v , y

    val-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ (IE A) λ v → S* N (RO.φ N q) (out v)
    val-img N xo with CO.row→ N xo tt
    ... | inj₁ ((_ , y , mt) , _) = img-out y (proj₁ mt tt)
    ... | inj₂ (() , _)

    -- An outer row's source row, and how the row and its image lie under it.
    Kind : ℕ → Pos → Ev A → List Label → List Label → Set
    Kind N b e₀ zs zs* = (zs ≡ [] × zs* ≡ srcZs N (RO.φ N b) × (∀ {a} → ¬ e₀ ≡ out a))
                       ⊎ (zs ≡ ix 0 ∷ [] × zs* ≡ sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [] × Σ A λ a → e₀ ≡ out a)

    data Base (N : ℕ) (k : Pos) : Set where
      base : ∀ b (e₀ : Ev A) → oM N b e₀ → Unpinned e₀ → ¬ RO.Late N b → ∀ zs zs* → k ≡ b ⊕ˡ zs → φ′ N k ≡ RO.φ N b ⊕ˡ zs*
           → Kind N b e₀ zs zs* → Base N k

    -- An outer row leads no hot row, its source row leading none.
    base-fresh : ∀ {N k} → Base N k → Fresh (maps env) ρ N k
    base-fresh {N} (base _ _ x _ _ zs _ at _ _) = subst (Fresh (maps env) ρ N) (sym at) (fresh-ext zs (src-fresh x))

    -- A merge row on a source row is unpinned as the source's.
    un-part : ∀ {N k e e₀} → Part N k e → Unpinned e → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀
    un-part (pmark xo) un x₀ ne         = ⊥-elim (RO.flat xo x₀)
    un-part (psrc x′ ne′ up) un x₀ ne   = subst Unpinned (RO.func x′ x₀) (up un)
    un-part (plane xo y ly ee _) un x₀ ne = ⊥-elim (held-apart xo y ly (inj₁ (_ , x₀ , ne)))
    un-part {N} (phand xo y _ _ _ h) un x₀ ne = ⊥-elim (hand-not-src N xo y h x₀)

    obase : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → OuterAt N k → Base N k
    obase N {k} x un nl (inj₁ (e₀ , x₀ , ne)) =
      base k e₀ x₀ u₀ (λ l → nl (src-late← x₀ l)) [] (srcZs N (RO.φ N k)) refl (trans (mg-φ-src N x₀ ne u₀) (srcAt-ˡ N (RO.φ N k)))
           (inj₁ (refl , refl , ne))
      where u₀ = un-part (part (j→ x)) un x₀ ne
    obase N x un nl (inj₂ (q , a , xo , refl)) =
      base q (out a) xo tt (nl-ev (RO.corr N) xo (λ ())) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []) refl (mg-φ-mark N xo)
           (inj₂ (refl , refl , a , refl))

    -- One source row is the base of one outer row.
    base-one : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀ e₀′ zs zs* zs′ zs*′} → oM N b e₀ → oM N b e₀′ → Kind N b e₀ zs zs* → Kind N b e₀′ zs′ zs*′ → zs ≡ zs′
    base-one N x x′ (inj₁ (refl , _ , _)) (inj₁ (refl , _ , _))    = refl
    base-one N x x′ (inj₁ (_ , _ , ne)) (inj₂ (_ , _ , _ , refl))   = ⊥-elim (ne (RO.func x x′))
    base-one N x x′ (inj₂ (_ , _ , _ , refl)) (inj₁ (_ , _ , ne))   = ⊥-elim (ne (RO.func x′ x))
    base-one N x x′ (inj₂ (refl , _ , _)) (inj₂ (refl , _ , _))    = refl

    one-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ b b′ e₀ e₀′ zs zs* zs′ zs*′} → b ≡ b′ → oM N b e₀ → oM N b′ e₀′ → Kind N b e₀ zs zs* → Kind N b′ e₀′ zs′ zs*′
             → k ≡ b ⊕ˡ zs → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ⊥
    one-base N {b = b} {zs′ = zs′} refl x x′ kd kd′ refl refl lt =
      ≺-irrefl {b ⊕ˡ zs′} (subst (λ z → (b ⊕ˡ z) ≺ (b ⊕ˡ zs′)) (base-one N x x′ kd kd′) lt)

    mono-b : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → Base N k → Base N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono-b N (base b e₀ x u nl zs zs* at img kd) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      dec (b ≟ᵖ b′)
        (λ eq → ⊥-elim (one-base N eq x x′ kd kd′ at at′ lt))
        (λ ne → subst₂ _≺_ (sym img) (sym img′)
                  (Equivalence.to (proj₁ (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) N x x′ u u′ nl nl′ ne))) (subst₂ _≺_ at at′ lt)))

    -- A position's instant is its source row's.
    ins : ∀ {y z} zs → y ≡ z ⊕ˡ zs → instantOf z ≡ instantOf y
    ins {z = z} zs eq = sym (trans (cong instantOf eq) (inst-ˡ z zs))

    inst-b : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → Base N k → Base N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-b N (base b e₀ x u nl zs zs* at img _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ _) =
      ⇔-subst (ins zs* img) (ins zs*′ img′) (ins zs at) (ins zs′ at′) (CO.inst N x x′ u u′ nl nl′)

    mono-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → OuterAt N k → OuterAt N k′ → φ′ N k ≺ φ′ N k′
    mono-o N x x′ un un′ nl nl′ lt o o′ = mono-b N (obase N x un nl o) (obase N x′ un′ nl′ o′) lt

    inst-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → OuterAt N k → OuterAt N k′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-o N x x′ un un′ nl nl′ o o′ = inst-b N (obase N x un nl o) (obase N x′ un′ nl′ o′)

    -- An outer row is held by no lane, and lies under no lane's end: its
    -- put is its source row's.
    outer-unheld : ∀ N {k} → OuterAt N k → holder (Seats N) k ≡ nothing
    outer-unheld N (inj₁ (_ , x , _))           = mg-unheld N x
    outer-unheld N (inj₂ (_ , _ , xo , refl)) = mg-mark-unheld N xo

    outer-ends : ∀ N {k} → OuterAt N k → ends-above k (Seats N) ≡ nothing
    outer-ends N (inj₁ (_ , x , _))           = src-end-above N x
    outer-ends N (inj₂ (_ , _ , xo , refl)) = mark-end-above N xo

    SrcPut : ℕ → Pos → Pos → Set
    SrcPut N k l = Σ Pos λ l′ → oM N k skip × RO.Put N k l′ × l ≡ srcAt N l′ × Σ _ (S* N l′)

    outer-put : ∀ N {k l} → OuterAt N k → Put′ N k l → SrcPut N k l
    outer-put N {k} {l} o pl = unh (subst (putAt N k l) (outer-unheld N o) pl) (outer-ends N o)
      where
        unh : putAt N k l nothing → ends-above k (Seats N) ≡ nothing → SrcPut N k l
        unh (inj₁ r) _                = r
        unh (inj₂ (ij , _)) en       = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- Any source row's put is the source's.
    src-put : ∀ N {k e l} → oM N k e → Put′ N k l → SrcPut N k l
    src-put N {k} {l = l} x pl = unh (subst (putAt N k l) (mg-unheld N x) pl) (src-end-above N x)
      where
        unh : putAt N k l nothing → ends-above k (Seats N) ≡ nothing → SrcPut N k l
        unh (inj₁ r) _          = r
        unh (inj₂ (ij , _)) en = ⊥-elim (subst (λ m → T (is-just m)) en ij)

    -- A source put before a later outer row's source row.
    not-base : ∀ N {k b′ e₀′ zs′ zs*′ k′} → oM N k skip → oM N b′ e₀′ → Kind N b′ e₀′ zs′ zs*′ → k′ ≡ b′ ⊕ˡ zs′ → k ≺ k′ → ¬ k ≡ b′
    not-base N {k} x₀ x′ (inj₁ (refl , _ , _)) refl lt refl      = ≺-irrefl {k} lt
    not-base N x₀ x′ (inj₂ (_ , _ , _ , refl)) _ _ refl = skip-out (RO.func x₀ x′)

    -- The shared hot's row shown by `each` lies at or before any outer
    -- row over it.
    at-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {b e₀ zs zs*} → oM N b e₀ → Kind N b e₀ zs zs* → srcAt N (RO.φ N b) ≼ (RO.φ N b ⊕ˡ zs*)
    at-img N {b} x (inj₁ (_ , refl , _)) =
      subst (_≼ (RO.φ N b ⊕ˡ srcZs N (RO.φ N b))) (sym (srcAt-ˡ N (RO.φ N b))) (≼-refl {RO.φ N b ⊕ˡ srcZs N (RO.φ N b)})
    at-img N {b} x (inj₂ (_ , refl , a , refl)) =
      subst (_≼ (RO.φ N b ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (src-val N (proj₂ (val-img N x))))
        (≺→≼ {w ⊕ [ ix 0 ]} {((w ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 0 ]}
          (≺-≼-≺ {w ⊕ [ ix 0 ]} {w ⊕ [ ix 1 ]} (ticks w 0) (⊑-≼ (⊑-⊕ˡ (w ⊕ [ ix 1 ]) (ix 0 ∷ ix 0 ∷ [])))))
      where w = RO.φ N b ⊕ [ sub c₁ ]

    put-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
            → Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
    put-img N {k} {l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb = pa (RestAt.put-apart (Out.rest Os) N x₀ pu x′ u′ nl′ kb)
      where
        le : ¬ l′ ⊑ RO.φ N b′ → l′ ≺ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        le na (inj₁ lt′) = subst (_≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ N l′))
                             (≺→≼ {l′ ⊕ˡ srcZs N l′} {RO.φ N b′ ⊕ˡ zs*′} (ord-ext (srcZs N l′) zs*′ na lt′))
        le na (inj₂ eq)  = ⊥-elim (na (subst (l′ ⊑_) eq (⊑-refl l′)))
        pa : ¬ l′ ⊑ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′ → srcAt N l′ ≼ (RO.φ N b′ ⊕ˡ zs*′)
        pa (inj₁ na) = le na (≼-split {l′} {RO.φ N b′} (CO.put-before N x₀ pu x′ u′ nl′ kb))
        pa (inj₂ eq) = subst (λ z → srcAt N z ≼ (RO.φ N b′ ⊕ˡ zs*′)) (sym eq) (at-img N x′ kd′)

    put-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′} → SrcPut N k l → Base N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-src N {k} (l′ , x₀ , pu , eq , _) (base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      subst₂ _≼_ (sym eq) (sym img′)
        (put-img N x₀ pu x′ u′ nl′ kd′
          (ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)))
      where nb = not-base N x₀ x′ kd′ at′ lt

    put-before-o : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → OuterAt N k → OuterAt N k′ → l ≼ φ′ N k′
    put-before-o N x pl x′ un′ nl′ lt o o′ = put-src N (outer-put N o pl) (obase N x′ un′ nl′ o′) lt


    -- A lane's twin carried to the joiner's image.
    twin-lane : ∀ N {u u* q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k
              → Twin u u* k (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k) → Twin u u* k (φ′ N k)
    twin-lane N {u} {u*} {k = k} xo y ly tw =
      subst (Twin u u* k) (trans (sym (lφ-ˡ (RC N xo) k)) (sym (lane-φ xo y ly))) (twin-ext [] [] [] (lZs (RC N xo) k) tw)

    -- A value's marker whose row a lane's subscription lies under.
    RootMark : ∀ N {q a} → oM N q (out a) → Pos → Set
    RootMark N xo k = Σ Pos λ b → Σ A λ a′ → oM N b (out a′) × b ⊑ RS N xo × k ≡ b ⊕ [ ix 0 ]

    -- An outer row fair to a value's lane, or the marker of the value its
    -- subscription lies under.
    outer-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k} (xo : oM N q (out a)) → Base N k → SFair N xo asRow k (φ′ N k) ⊎ RootMark N xo k
    outer-fair N {q} xo (base b e₀ x u nl zs zs* at img kd) =
      dec (⊑? b (RS N xo)) (λ bu → inj₂ (on-root bu x kd at))
                           (λ nb → inj₁ (subst₂ (SFair N xo asRow) (sym at) (sym img) (proj₁ (SO.src-fair N xo) zs zs* x u nl nb)))
      where
        on-root : ∀ {e₁ ys ys* k₀} → b ⊑ RS N xo → oM N b e₁ → Kind N b e₁ ys ys* → k₀ ≡ b ⊕ˡ ys → RootMark N xo k₀
        on-root bu x₁ (inj₁ (_ , _ , ne)) _ = ⊥-elim (ne (proj₂ (SO.root-out N xo x₁ bu)))
        on-root bu x₁ (inj₂ (refl , _ , a′ , refl)) at₁ = b , a′ , x₁ , bu , at₁

    outer-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a k′ e′} → Base N k → (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′
                    → ¬ RL (RC N xo) k′ → Twin k (φ′ N k) k′ (φ′ N k′)
    outer-lane-twin N {k} {q} {k′ = k′} B xo y ly un nl = ol (outer-fair N xo B)
      where
        ol : SFair N xo asRow k (φ′ N k) ⊎ RootMark N xo k → Twin k (φ′ N k) k′ (φ′ N k′)
        ol (inj₁ F)  = twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ F (inj₂ (leading (base-fresh B))) (rt-tab N xo y) un nl)
        ol (inj₂ (_ , _ , xb , bu , eq)) = subst (λ z → Twin z (φ′ N z) k′ (φ′ N k′)) (sym eq) (SO.mark-twin N xo xb bu y ly un nl)

    -- A lane's row and its put, fair as its lane's parts say.
    lp-lrow : ∀ N {q a w w* K k e} (xo : oM N q (out a)) → LParts N xo w w* K → RT N xo k e → RS N xo ≺ k → Unpinned e → ¬ RL (RC N xo) k
            → K k → Fair (maps env) ρ N w w* asRow k (φ′ N k)
    lp-lrow N {w = w} {w*} {k = k} xo L y ly un nl kk =
      subst (Fair (maps env) ρ N w w* asRow k) (trans (sym (lφ-ˡ (RC N xo) k)) (sym (lane-φ xo y ly)))
        (proj₁ L [] (lZs (RC N xo) k) (rt-tab N xo y) un nl kk)

    lp-row : ∀ N {q a w w* K k e₀ e} (xo : oM N q (out a)) → LParts N xo w w* K → RT N xo k e₀ → RS N xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
           → Unpinned e → ¬ Late′ N k → K k → Fair (maps env) ρ N w w* asRow k (φ′ N k)
    lp-row N xo L y ly ee un nl kk = lp-lrow N xo L y ly (unp₀ ee un) (lane-nl xo y ly nl) kk

    lp-put : ∀ N {q a w w* K k e₀ l} (xo : oM N q (out a)) → LParts N xo w w* K → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
           → K k → Fair (maps env) ρ N w w* asPut k l
    lp-put N {w = w} {w*} {k = k} {l = l} xo L y ly pl kk = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → Fair (maps env) ρ N w w* asPut k l
        go (l′ , pu , x , refl) = proj₂ L [] (x ∷ []) (rt-tab N xo y) pu kk

    -- A lane's row not handed off at an end is kept against every lane.
    kept-row : ∀ N {q a q′ a′ k e₀} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → (e₀ ≡ end → ¬ Hand N k)
             → LKeep N xo xo′ k
    kept-row N xo xo′ y nh (_ , te , h) =
      nh (tab-func n (f (LaneRec.a (RC N xo′))) uρ (lw env) (LaneRec.adm (RC N xo′)) (rt-tab N xo′ y) te) h

    -- A lane's row it puts is no end: kept against every lane.
    kept-put : ∀ N {q a q′ a′ k e₀ l} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RT N xo′ k e₀ → RS N xo′ ≺ k → Put′ N k l
             → LKeep N xo xo′ k
    kept-put N {k = k} xo xo′ y ly pl (_ , te , _) = go (lane-put→ xo′ y ly pl)
      where
        go : ∀ {l} → lPut (RC N xo′) k l → ⊥
        go (_ , ef , _) = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo′)) te)) ef) tt

    -- Two lanes' rows: one's fair to the other's lane.
    lane-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′ q a e₀ q′ a′ e₀′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′
                   → ¬ Late′ N k → ¬ Late′ N k′
                   → (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e) → (e₀ ≡ end → ¬ Hand N k)
                   → (xo′ : oM N q′ (out a′)) → RT N xo′ k′ e₀′ → RS N xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → (e₀′ ≡ end → ¬ Hand N k′)
                   → ¬ q′ ≡ q → Twin k (φ′ N k) k′ (φ′ N k′)
    lane-lane-twin N {k} {k′} x x′ un un′ nl nl′ xo y ly ee nh xo′ y′ ly′ ee′ nh′ ne = ll (lanes-fair N xo xo′ ne)
      where
        ll : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
           → Twin k (φ′ N k) k′ (φ′ N k′)
        ll (inj₁ L) = twin-sym (twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                        (lp-row N xo′ L y′ ly′ ee′ un′ nl′ (kept-row N xo xo′ y′ nh′)) (inj₂ (leading (lane-fresh xo′ y′))) (rt-tab N xo y) (unp₀ ee un) (lane-nl xo y ly nl)))
        ll (inj₂ L) = twin-lane N xo′ y′ ly′ (RestAt.twin (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄
                        (lp-row N xo L y ly ee un nl (kept-row N xo′ xo y nh)) (inj₂ (leading (lane-fresh xo y))) (rt-tab N xo′ y′) (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))

    twin-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → Twin k (φ′ N k) k′ (φ′ N k′)
    twin-x N x x′ un un′ nl nl′ (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′ , _)) =
      outer-lane-twin N (obase N x un nl o) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) =
      twin-sym (outer-lane-twin N (obase N x′ un′ nl′ o′) xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
    twin-x N x x′ un un′ nl nl′ (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , nh) , (a′ , xo′ , e₀′ , y′ , ly′ , ee′ , nh′) , ne))) =
      lane-lane-twin N x x′ un un′ nl nl′ xo y ly ee nh xo′ y′ ly′ ee′ nh′ (λ e → ne (sym e))

    mono-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
           → Apart N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-x N x x′ un un′ nl nl′ lt ap = Equivalence.to (proj₁ (twin-x N x x′ un un′ nl nl′ ap)) lt

    inst-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
           → Apart N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
    inst-x N x x′ un un′ nl nl′ ap = mk⇔ (Equivalence.from i) (Equivalence.to i)
      where i = proj₁ (proj₂ (twin-x N x x′ un un′ nl nl′ ap))

    ahead-put : ∀ {k l′ k′ w* x} → Ahead k l′ k′ w* → k ≺ k′ → (l′ ⊕ [ x ]) ≼ w*
    ahead-put {l′ = l′} {w* = w*} {x} (f , nu , _) lt = ≺→≼ {l′ ⊕ [ x ]} {w*} (ord-ext (x ∷ []) [] nu (Equivalence.to f lt))

    -- A lane's put before a later row fair to the lane.
    lane-put-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
               → SFair N xo asRow k′ (φ′ N k′) → k ≺ k′ → l ≼ φ′ N k′
    lane-put-x N {k = k} {l = l} {k′ = k′} xo y ly pl F lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
      where
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ φ′ N k′
        go (l′ , pu , x , refl) = ahead-put {k} {l′} {k′} {φ′ N k′} {x} (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ {k′} {φ′ N k′} F {k} {_} {l′} (λ u → ≺-irrefl {k} (≺-≼-≺ {k} {k′} {k} lt (⊑-≼ u))) (rt-tab N xo y) pu) lt

    -- A put fair to a lane, before a later row of the lane.
    put-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l k′ e′} (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
             → SFair N xo asPut k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ N k′
    put-lane N {k = k} {l} {k′} xo y ly un nl F nu lt =
      subst (l ≼_) (trans (sym (lφ-ˡ (RC N xo) k′)) (sym (lane-φ xo y ly)))
        (≺→≼ {l} {φL k′ ⊕ˡ lZs (RC N xo) k′} (ord-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)))
      where
        φL = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N
        ah : Ahead k l k′ (φL k′)
        ah = RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ F (inj₁ nu) (rt-tab N xo y) un nl

    -- A source put before a later lane row.
    src-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l k′ e′} (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
                 → SrcPut N k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ N k′
    src-lane-put N {q} {a} {k} {k′ = k′} xo y ly un nl (l′ , x₀ , pu , eq , _) nu lt =
      subst (_≼ φ′ N k′) (sym (trans eq (srcAt-ˡ N l′))) (put-lane N xo y ly un nl (proj₂ (SO.src-fair N xo) [] (srcZs N l′) x₀ pu nq) nu lt)
      where
        nq : ¬ k ⊑ RS N xo
        nq bu = skip-out (proj₂ (SO.root-out N xo x₀ bu))

    lane-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ e l k′ e′} → TR (Pd op N) k e → (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k
                → (¬ e₀ ≡ end → e₀ ≡ e) → Put′ N k l
                → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → OuterAt N k′ ⊎ (Σ Pos λ q′ → LaneAt N q′ k′ e′ × ¬ q ≡ q′) → l ≼ φ′ N k′
    lane-before N {q = q} {k = k} {l = l} {k′ = k′} x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′) = ob (outer-fair N xo (obase N x′ un′ nl′ o′))
      where
        ob : SFair N xo asRow k′ (φ′ N k′) ⊎ RootMark N xo k′ → l ≼ φ′ N k′
        ob (inj₁ F)  = lane-put-x N xo y ly pl F lt
        ob (inj₂ (b , _ , xb , bu , eq)) =
          ⊥-elim (≺-irrefl {k} (≺-trans {k} {b ⊕ [ ix 0 ]} {k} (subst (k ≺_) eq lt) (≺-trans {b ⊕ [ ix 0 ]} {RS N xo} {k} (SO.mark-sub N xo xb bu) ly)))
    lane-before N {k = k} {l = l} {k′ = k′} x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , (a′ , xo′ , e₀′ , y′ , ly′ , ee′ , nh′) , ne)) =
      lb (lanes-fair N xo xo′ (λ e → ne (sym e)))
      where
        lb : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
           → l ≼ φ′ N k′
        lb (inj₁ L) = lane-put-x N xo y ly pl (lp-row N xo′ L y′ ly′ ee′ un′ nl′ (kept-row N xo xo′ y′ nh′)) lt
        lb (inj₂ L) = put-lane N xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (lp-put N xo L y ly pl (kept-put N xo′ xo y ly pl)) (mg-pre x x′ lt) lt

    put-before-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → Apart N k k′ skip e′ → l ≼ φ′ N k′
    put-before-x N x pl x′ un′ nl′ lt (inj₁ (o , q′ , a′ , xo′ , e₀′ , y′ , ly′ , ee′ , _)) =
      src-lane-put N xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (outer-put N o pl) (mg-pre x x′ lt) lt
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) = lane-before N x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′)
    put-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , _) , L′ , ne))) =
      lane-before N x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    pin-before-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                 → Apart N k k′ (pin r) e′ → l ≼ φ′ N k′
    pin-before-x N x pl x′ un′ nl′ lt (inj₁ (o , _)) = ⊥-elim (pin-not-outer x o)
    pin-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₁ ((q , a , xo , e₀ , y , ly , ee , _) , o′))) = lane-before N x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′)
    pin-before-x N x pl x′ un′ nl′ lt (inj₂ (inj₂ (q , q′ , (a , xo , e₀ , y , ly , ee , _) , L′ , ne))) =
      lane-before N x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , L′ , ne))

    ----------------------------------------------------------------------
    -- THE JOINER'S IMAGES AFTER ITS SUBSCRIPTION: every image lies under
    -- a source row's image, or after a lane's elaborated subscription.

    base-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → Base N k → c₁ ≺ φ′ N k
    base-after N {k} (base b e₀ x u nl zs zs* at img kd) = subst (c₁ ≺_) (sym img) (src-after N x u nl zs*)

    lane-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) (y : RT N xo k e) (ly : RS N xo ≺ k) → Unpinned e
               → ¬ RL (RC N xo) k → c₁ ≺ φ′ N k
    lane-after N {q} {k = k} xo y ly un nl =
      subst (c₁ ≺_) (trans (sym (lφ-ˡ R k)) (sym (lane-φ xo y ly)))
        (≺-≼-≺ {c₁} {φL k} {φL k ⊕ˡ lZs R k}
          (≺-≼-≺ {c₁} {laneX (RS* N xo)} {φL k} (proj₂ (SO.sub-after N xo)) (Rel.after-φ (Out.rel (LaneRec.lane R)) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) un nl))
          (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
      where
        R = RC N xo
        φL = Rel.φ (Out.rel (LaneRec.lane R)) N

    part-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Part N k e → Unpinned e → ¬ Late′ N k → c₁ ≺ φ′ N k
    part-after N x (pmark xo)         un nl = base-after N (obase N x un nl (inj₂ (_ , _ , xo , refl)))
    part-after N x (psrc x₀ ne _)     un nl = base-after N (obase N x un nl (inj₁ (_ , x₀ , ne)))
    part-after N x (plane xo y ly ee _) un nl = lane-after N xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
    part-after N x (phand {c = c} xo y ly _ _ h) un nl =
      subst (c₁ ≺_) (sym (hand-φ N xo y h))
        (≺-≼-≺ {c₁} {lφ (RC N xo) c} {lφ (RC N xo) c ⊕ [ ix 0 ]}
          (subst (c₁ ≺_) (lane-φ xo y ly) (lane-after N xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly))))
          (⊑-≼ (⊑-⊕ˡ (lφ (RC N xo) c) (ix 0 ∷ []))))

    mg-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → c₁ ≼ φ′ N k
    mg-after-φ {N} {k} x un nl = ≺→≼ {c₁} {φ′ N k} (part-after N x (part (j→ x)) un nl)

    -- A put row is a source row, a lane's, or a hand-off put on its own
    -- image: no marker is put.
    PutSplit : ℕ → Pos → Pos → Set
    PutSplit N k l = (Σ (Ev A) λ e′ → oM N k e′ × Put′ N k l)
                   ⊎ (Σ Pos λ q → Σ A λ a → Σ (Ev B) λ e′ → Σ (oM N q (out a)) λ xo → (RT N xo k e′ × RS N xo ≺ k) × Put′ N k l)
                   ⊎ (HandAt N k × l ≡ φ′ N k)

    -- A hand-off's row is put only on its own image.
    hand-split : ∀ N {q a c l} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → Put′ N (c ⊕ [ ix 0 ]) l → PutSplit N (c ⊕ [ ix 0 ]) l
    hand-split N {c = c} {l} xo y ly h pl = hp (subst (putAt N (c ⊕ [ ix 0 ]) l) (hand-unheld N xo y h) pl)
      where
        hp : putAt N (c ⊕ [ ix 0 ]) l nothing → PutSplit N (c ⊕ [ ix 0 ]) l
        hp (inj₁ (_ , x₀ , _)) = ⊥-elim (hand-not-src N xo y h x₀)
        hp (inj₂ (_ , _ , eq)) = inj₂ (inj₂ ((_ , _ , xo , c , y , ly , h , refl) , eq))

    part-put : ∀ N {k e l} → Part N k e → Put′ N k l → PutSplit N k l
    part-put N (pmark xo) pl                     = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
    part-put N (psrc x₀ ne _) pl                 = inj₁ (_ , x₀ , pl)
    part-put N (plane {q} {a} xo y ly ee _) pl     = inj₂ (inj₁ (q , a , _ , xo , (y , ly) , pl))
    part-put N (phand xo y ly _ _ h) pl            = hand-split N xo y ly h pl

    -- A lane's put lands on no end of its lane.
    lput-end : ∀ {N} (R : LaneRec N) {c l} → lPut R c l → TR (LaneRec.tab R) c end → ⊥
    lput-end R (_ , ef , _) yc = subst T (trans (sym (endAt-I (LaneRec.tab R) yc)) ef) tt

    -- No row is put at a lane's end.
    end-unput : ∀ N {q a c l} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → PutSplit N c l → ⊥
    end-unput N xo y ly (inj₁ (_ , x₀ , _)) = nj (trans (sym (mg-unheld N x₀)) (mg-holder N xo y ly))
    end-unput N {c = c} {l} xo y ly (inj₂ (inj₁ (_ , _ , _ , xo′ , (y′ , ly′) , pl))) =
      lput-end (RC N xo) (subst (λ R → lPut R c l) (just-injective (trans (sym (mg-holder N xo′ y′ ly′)) (mg-holder N xo y ly))) (lane-put→ xo′ y′ ly′ pl))
        (rt-tab N xo y)
    end-unput N xo y ly (inj₂ (inj₂ ((_ , _ , xo₂ , _ , y₂ , _ , h₂ , refl) , _))) = nj (trans (sym (hand-unheld N xo₂ y₂ h₂)) (mg-holder N xo y ly))

    -- A hand-off's row: put on its own image, not late, no pin.
    hand-put : ∀ N {k l} → HandAt N k → Put′ N k l → l ≡ φ′ N k
    hand-put N {l = l} (_ , _ , xo , c , y , ly , h , refl) pl = hp (hand-split N xo y ly h pl)
      where
        hp : PutSplit N (c ⊕ [ ix 0 ]) l → l ≡ φ′ N (c ⊕ [ ix 0 ])
        hp (inj₁ (_ , x₀ , _)) = ⊥-elim (hand-not-src N xo y h x₀)
        hp (inj₂ (inj₁ (_ , _ , _ , xo′ , (y′ , ly′) , _))) = ⊥-elim (nj (trans (sym (hand-unheld N xo y h)) (mg-holder N xo′ y′ ly′)))
        hp (inj₂ (inj₂ (_ , eq))) = eq

    hand-at-late : ∀ {N k} → HandAt N k → ¬ Late′ N k
    hand-at-late (_ , _ , xo , _ , y , _ , h , refl) = hand-late xo y h

    hand-unpin : ∀ N {k r} → HandAt N k → TR (Pd op N) k (pin r) → ⊥
    hand-unpin N (_ , _ , xo , c , y , ly , h , refl) x = hp (part (j→ x))
      where
        hp : ∀ {r} → Part N (c ⊕ [ ix 0 ]) (pin r) → ⊥
        hp (psrc x₀ _ _)        = hand-not-src N xo y h x₀
        hp (plane xo′ y′ ly′ _ _) = nj (trans (sym (hand-unheld N xo y h)) (mg-holder N xo′ y′ ly′))

    -- A joiner row's put, before a later row of a lane.
    put-lane-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l q a c e₀} → TR (Pd op N) k e → Put′ N k l → (xo : oM N q (out a)) → RT N xo c e₀ → RS N xo ≺ c
                 → Unpinned e₀ → ¬ RL (RC N xo) c → ¬ k ⊑ c → k ≺ c → l ≼ φ′ N c
    put-lane-row N {k} {l = l} {q} {a} {c} x pl xo yc lyc un nl nu lt = by (part-put N (part (j→ x)) pl)
      where
        in-lane : ∀ {e′} → RT N xo k e′ → Put′ N k l → l ≼ φ′ N c
        in-lane {e′} y pl₀ = subst (l ≼_) (sym (lane-φ xo yc lyc)) (sk (proj₂ (proj₂ pu) (rt-tab N xo y)))
          where
            pu = lane-put→ xo y (lane-past N xo y) pl₀
            sk : e′ ≡ skip ⊎ Σ Pos (λ r → e′ ≡ pin r) → l ≼ lφ (RC N xo) c
            sk (inj₁ eq) = Corr.put-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (subst (TR (LaneRec.tab (RC N xo)) k) eq (rt-tab N xo y)) pu
                             (rt-tab N xo yc) un nl lt
            sk (inj₂ (r , eq)) = Corr.pin-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (subst (TR (LaneRec.tab (RC N xo)) k) eq (rt-tab N xo y)) pu
                                   (rt-tab N xo yc) un nl lt
        same-a : ∀ {a′ e′} → a′ ≡ a → (xo′ : oM N q (out a′)) → RT N xo′ k e′ → Put′ N k l → l ≼ φ′ N c
        same-a refl xo′ y′ pl₀ = in-lane (rt-irr N xo′ xo y′) pl₀
        same-q : ∀ {q′ a′ e′} → q′ ≡ q → (xo′ : oM N q′ (out a′)) → RT N xo′ k e′ → Put′ N k l → l ≼ φ′ N c
        same-q refl xo′ y′ pl₀ = same-a (o-func xo′ xo) xo′ y′ pl₀
        other : ∀ {q′ a′ e′} → ¬ q′ ≡ q → (xo′ : oM N q′ (out a′)) → RT N xo′ k e′ → RS N xo′ ≺ k → Put′ N k l → l ≼ φ′ N c
        other ne xo′ y′ ly′ pl₀ = lb (lanes-fair N xo xo′ ne)
          where
            lb : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
               → l ≼ φ′ N c
            lb (inj₁ L) = put-lane N xo yc lyc un nl (lp-put N xo′ L y′ ly′ pl₀ (kept-put N xo xo′ y′ ly′ pl₀)) nu lt
            lb (inj₂ L) = lane-put-x N xo′ y′ ly′ pl₀ (lp-lrow N xo L yc lyc un nl
                            (λ { (cu , _) → ≺-irrefl {c} (≼-≺-≺ {c} {RS N xo′} {c} (⊑-≼ cu) (≺-trans {RS N xo′} {k} {c} ly′ lt)) })) lt
        by : PutSplit N k l → l ≼ φ′ N c
        by (inj₁ (_ , x₀ , pl₀)) = src-lane-put N xo yc lyc un nl (src-put N x₀ pl₀) nu lt
        by (inj₂ (inj₁ (q′ , _ , _ , xo′ , (y′ , ly′) , pl₀))) = dec (q′ ≟ᵖ q) (λ eq → same-q eq xo′ y′ pl₀) (λ ne → other ne xo′ y′ ly′ pl₀)
        by (inj₂ (inj₂ (h , eq))) =
          subst (_≼ φ′ N c) (sym eq)
            (≺→≼ {φ′ N k} {φ′ N c} (Equivalence.to (proj₁ (SO.hand-lane-twin N h xo yc lyc un nl (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))) lt))

    -- A joiner row's put, before a later hand-off's row: before the end it
    -- hands off past.
    put-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → HandAt N k′ → k ≺ k′ → l ≼ φ′ N k′
    put-hand N {k} {l = l} x pl x′ (_ , _ , xo , c , y , ly , h , refl) lt = go (below-mark {k} {c} lt)
      where
        go : k ≺ c ⊎ k ≡ c → l ≼ φ′ N (c ⊕ [ ix 0 ])
        go (inj₁ kc) =
          subst (l ≼_) (sym (hand-φ N xo y h))
            (≼-trans {l} {φ′ N c} {lφ (RC N xo) c ⊕ [ ix 0 ]}
              (put-lane-row N x pl xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly)) (λ u → mg-pre x x′ lt (⊑-trans u (⊑-snoc⁺ c))) kc)
              (≺→≼ {φ′ N c} {lφ (RC N xo) c ⊕ [ ix 0 ]} (subst (λ z → z ≺ (lφ (RC N xo) c ⊕ [ ix 0 ])) (sym (lane-φ xo y ly)) (≺-ext (lφ (RC N xo) c) []))))
        go (inj₂ eq) = ⊥-elim (end-unput N xo y ly (subst (λ z → PutSplit N z l) eq (part-put N (part (j→ x)) pl)))

    ----------------------------------------------------------------------
    -- THE JOINER'S PREIMAGES: a row's image stripped to its part's.

    ups-4 : ∀ w a b c d → ups 4 ((((w ⊕ [ a ]) ⊕ [ b ]) ⊕ [ c ]) ⊕ [ d ]) ≡ w
    ups-4 w a b c d = trans (cong (ups 3) (up-⊕ _ d)) (trans (cong (ups 2) (up-⊕ _ c)) (trans (cong (ups 1) (up-⊕ _ b)) (up-⊕ w a)))

    lane-up : ∀ {N} (R : LaneRec N) k → up (lφ R k) ≡ Rel.φ (Out.rel (LaneRec.lane R)) N k ⊎ ups 4 (lφ R k) ≡ Rel.φ (Out.rel (LaneRec.lane R)) N k
    lane-up {N} R k = go (endAt (LaneRec.tab R) k)
      where
        φL = Rel.φ (Out.rel (LaneRec.lane R)) N k
        r = sub (readerR (LaneRec.stE R))
        go : ∀ b → up (if b then LaneRec.endImage R k else LaneRec.outImage R k) ≡ φL
                 ⊎ ups 4 (if b then LaneRec.endImage R k else LaneRec.outImage R k) ≡ φL
        go true  = inj₂ (ups-4 φL r (ix 1) (ix 0) last)
        go false = inj₁ (up-⊕ φL r)

    in-up : ∀ {X : Set} {B : Pos → List X} {k : X} {y z} → k ∈ B z → up y ≡ z ⊎ ups 4 y ≡ z → k ∈ B (up y) ⊎ k ∈ B (ups 4 y)
    in-up {B = B} {k} m (inj₁ e) = inj₁ (subst (λ w → k ∈ B w) (sym e) m)
    in-up {B = B} {k} m (inj₂ e) = inj₂ (subst (λ w → k ∈ B w) (sym e) m)

    in-up2 : ∀ {X : Set} {B : Pos → List X} {k : X} {y z} → k ∈ B z → up y ≡ z ⊎ ups 2 y ≡ z → k ∈ B (up y) ⊎ k ∈ B (ups 2 y)
    in-up2 {B = B} {k} m (inj₁ e) = inj₁ (subst (λ w → k ∈ B w) (sym e) m)
    in-up2 {B = B} {k} m (inj₂ e) = inj₂ (subst (λ w → k ∈ B w) (sym e) m)

    -- A hand-off's row stripped to its lane's end's image.
    hand-bk : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
            → (c ⊕ [ ix 0 ]) ∈ bk′ N (φ′ N (c ⊕ [ ix 0 ]))
    hand-bk N {c = c} xo y ly h =
      subst (λ z → (c ⊕ [ ix 0 ]) ∈ bk′ N z) (sym (hand-φ N xo y h))
        (∈-++⁺ˡ (∈-concatMap⁺ (lbk N l) (any-map (λ { refl → at }) (lastWith-∈ _ (Seats N) (mg-holder N xo y ly)))))
      where
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        l = lφ R c ⊕ [ ix 0 ]
        e5 : ups 5 l ≡ Rel.φ RL′ N c
        e5 = trans (cong (ups 4) (up-⊕ (lφ R c) (ix 0)))
               (trans (cong (ups 4) (if-t (endAt-I (LaneRec.tab R) (rt-tab N xo y))))
                      (ups-4 (Rel.φ RL′ N c) (sub (readerR (LaneRec.stE R))) (ix 1) (ix 0) last))
        m : c ∈ Rel.bk RL′ N (ups 5 l)
        m = subst (λ z → c ∈ Rel.bk RL′ N z) (sym e5) (Rel.in-bk RL′ ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (lane-nl xo y ly (lane-end-late xo y ly)))
        at : (c ⊕ [ ix 0 ]) ∈ lbk N l R
        at = ∈-++⁺ʳ (Rel.bk RL′ N (up l)) (∈-++⁺ʳ (Rel.bk RL′ N (ups 4 l)) (∈-map⁺ (λ k → k ⊕ [ ix 0 ]) m))

    part-bk : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Part N k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    part-bk N {k} x (pmark {q} xo) un nl =
      subst (λ z → (q ⊕ [ ix 0 ]) ∈ bk′ N z) (sym (mg-φ-mark N xo))
        (bk-mark N (subst (λ z → q ∈ RO.bk N z) (sym (ups-4 (RO.φ N q) (sub c₁) (ix 1) (ix 0) (ix 0)))
                     (RO.in-bk xo tt (nl-ev (RO.corr N) xo (λ ())))))
    part-bk N {k} x (psrc x₀ ne uf) un nl =
      subst (λ z → k ∈ bk′ N z) (sym (mg-φ-src N x₀ ne (uf un)))
        (bk-src N (in-up2 {B = RO.bk N} (RO.in-bk x₀ (uf un) (λ l → nl (src-late← x₀ l))) (src-up N (RO.φ N k))))
    part-bk N {k} x (plane xo y ly ee _) un nl =
      subst (λ z → k ∈ bk′ N z) (sym (lane-φ xo y ly))
        (bk-lane N (lastWith-∈ _ (Seats N) (mg-holder N xo y ly))
          (in-up {B = Rel.bk (Out.rel (LaneRec.lane (RC N xo))) N}
                 (Rel.in-bk (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ (rt-tab N xo y) (unp₀ ee un) (lane-nl xo y ly nl)) (lane-up (RC N xo) k)))
    part-bk N x (phand xo y ly _ _ h) un nl = hand-bk N xo y ly h

    mg-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    mg-in-bk {N} x un nl = part-bk N x (part (j→ x)) un nl

    -- A LANE ROW'S IMAGE IS IN THE IMAGE'S FIRST INSTANT exactly when the
    -- row is in the joiner's: the lane's home, and its subscription's.
    home-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → Unpinned e
              → ¬ RL (RC N xo) k → (instantOf (lφ (RC N xo) k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
    home-lane N {q} {k = k} xo y ly un nl = mk⇔ to′ from′
      where
        R = RC N xo
        RL′ = Out.rel (LaneRec.lane R)
        φL = Rel.φ RL′ N
        Sl = RS N xo
        Sl* = laneX (RS* N xo)
        H = Corr.home (Rel.corr RL′ N ⦃ rc-ok N xo ⦄) (rt-tab N xo y) un nl
        HS = SO.sub-inst N xo
        i-lφ : instantOf (lφ R k) ≡ instantOf (φL k)
        i-lφ = trans (cong instantOf (lφ-ˡ R k)) (inst-ˡ (φL k) (lZs R k))
        S*lφ : Sl* ≼ lφ R k
        S*lφ = ≼-trans {Sl*} {φL k} {lφ R k} (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ (rt-tab N xo y) un nl)
                 (subst (φL k ≼_) (sym (lφ-ˡ R k)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs R k))))
        to′ : instantOf (lφ R k) ≡ instantOf c₁ → instantOf k ≡ instantOf p
        to′ ilc = trans (Equivalence.to H (trans (sym i-lφ) (trans ilc (sym iS*c)))) (Equivalence.from HS iS*c)
          where
            iS*c : instantOf Sl* ≡ instantOf c₁
            iS*c = btw≼ c₁ Sl* (lφ R k) (proj₂ (SO.sub-after N xo)) S*lφ (sym ilc)
        from′ : instantOf k ≡ instantOf p → instantOf (lφ R k) ≡ instantOf c₁
        from′ ikp = trans i-lφ (trans (Equivalence.from H (trans ikp (sym iSp))) (Equivalence.to HS iSp))
          where
            iSp : instantOf Sl ≡ instantOf p
            iSp = btw p Sl k (proj₁ (SO.sub-after N xo)) ly (sym ikp)

    mono-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′
              → Pair N k k′ e e′ → φ′ N k ≺ φ′ N k′
    mono-pair N x x′ un un′ nl nl′ lt (same xo y ly ee y′ ly′ ee′) =
      subst₂ _≺_ (sym (lane-φ xo y ly)) (sym (lane-φ xo y′ ly′))
        (Corr.mono (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo y) (rt-tab N xo y′) (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) lt)
    mono-pair N x x′ un un′ nl nl′ lt (outer o o′) = mono-o N x x′ un un′ nl nl′ lt o o′
    mono-pair N x x′ un un′ nl nl′ lt (apart ap)   = mono-x N x x′ un un′ nl nl′ lt ap
    mono-pair N {k} {k′} x x′ un un′ nl nl′ lt (handed (inj₁ h)) =
      Equivalence.to (proj₁ (SO.hand-twin N h x′ un′ nl′ (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))) lt
    mono-pair N {k} {k′} x x′ un un′ nl nl′ lt (handed (inj₂ h)) =
      Equivalence.to (proj₁ (twin-sym (SO.hand-twin N h x un nl (λ e → ≺-irrefl {k} (subst (k ≺_) (sym e) lt))))) lt

    mono′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → k ≺ k′ → φ′ N k ≺ φ′ N k′
    mono′ N x x′ un un′ nl nl′ lt = mono-pair N x x′ un un′ nl nl′ lt (pair (part (j→ x)) (part (j→ x′)))

    -- Two unpinned joiner rows order as their images do.
    mono← : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → φ′ N k ≺ φ′ N k′ → k ≺ k′
    mono← N {k} {k′} x x′ un un′ nl nl′ lt* = go (≼-or-≻ k k′)
      where
        same-or : k ≺ k′ ⊎ k ≡ k′ → k ≺ k′
        same-or (inj₁ lt) = lt
        same-or (inj₂ eq) = ⊥-elim (≺-irrefl {φ′ N k′} (subst (λ z → φ′ N z ≺ φ′ N k′) eq lt*))
        go : k ≼ k′ ⊎ k′ ≺ k → k ≺ k′
        go (inj₁ le) = same-or (≼-split {k} {k′} le)
        go (inj₂ gt) = ⊥-elim (≺-absurd {φ′ N k} {φ′ N k′} lt* (mono′ N x′ x un′ un nl′ nl gt))

    ≼-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
          → (k ≼ k′ ⇔ φ′ N k ≼ φ′ N k′)
    ≼-img N {k} {k′} x x′ un un′ nl nl′ = mk⇔ to from
      where
        to : k ≼ k′ → φ′ N k ≼ φ′ N k′
        to le lt* = le (mono← N {k′} {k} x′ x un′ un nl′ nl lt*)
        from : φ′ N k ≼ φ′ N k′ → k ≼ k′
        from le* lt = le* (mono′ N {k′} {k} x′ x un′ un nl′ nl lt)

    -- The joiner's row at a source end.
    oend-row : ∀ N {c} → oM N c end → Σ (Ev B) λ e → TR (Pd op N) c e × Unpinned e
    oend-row N {c} x = dec (done? N c) (λ d → end , j← (Joining.oend x d) tt , tt) (λ nd → skip , j← (Joining.opass x nd) tt , tt)
