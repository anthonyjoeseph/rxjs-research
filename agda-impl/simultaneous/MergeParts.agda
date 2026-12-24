{-# OPTIONS --guardedness #-}

-- A JOINER'S PARTS IN ORDER, over any seating of its lanes
-- (`SeatParts`): two rows of different parts order as their parts lie
-- under the join, given how the seating orders its lanes (`SeatOrdOf`);
-- the join's images lie after its subscription, and its preimages strip
-- to their part's.
module simultaneous.MergeParts where

open import Data.Bool using (true; false; T; if_then_else_)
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
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ticks; ≺→≼; ≺-≼-≺; ≼-split; ≺-ext; ≼-or-≻)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.JoinInv using (ix01)
open import denotation.Laws.BoundedInv using (first-child)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.TablePos using (asRow; asPut; Mode; ord-down; Ren; Tab; _⊕ˡ_; ⊕ˡ-++; ⊑-⊕ˡ; inst-ˡ; Twin; Ahead; twin-sym;
  twin-ext; ord-ext; ord-back)
open import simultaneous.TableDen using (Admits; Aligned; tab-func)
open import simultaneous.TableFair using (Good; good; there′; LinkedOn; lv-of; Parts; Fair; fair-to; fair-ext; Sees)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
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
  -- rows are fair to every lane (`src-clear`), a value as its marker; of
  -- two lanes, one's rows and hand-offs are fair to the other's
  -- subscription, or that other's are to its (`lanes-hang`): it is queued
  -- under the other's end; a lane subscribes after the joiner, in its
  -- instant as the joiner's image is in its own (`sub-after`,
  -- `sub-inst`); and a lane's seat's row is imaged in its elaborated
  -- subscription's instant (`seat-img`).
  --
  -- A value is kept only as its marker: a queued lane subscribes under the
  -- row of the value its chain begins at.  An end handed off is kept only
  -- as its hand-off's row: whatever it handed off to subscribes under it.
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

    -- The source seen from a pair: its rows but values, its puts on skips,
    -- and its values' markers.
    record SrcClear (N : ℕ) (w w* : Pos) : Set₁ where
      no-eta-equality
      constructor mkSrcClear
      field
        rows  : ∀ {k e} zs zs* → oM N k e → Unpinned e → (∀ {a} → ¬ e ≡ out a) → ¬ RO.Late N k → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
        puts  : ∀ {k l} zs zs* → oM N k skip → RO.Put N k l → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        marks : ∀ {b a} zs zs* → oM N b (out a) → Fair (maps env) ρ N w w* asRow ((b ⊕ [ ix 0 ]) ⊕ˡ zs) ((val* N b ⊕ [ ix 0 ]) ⊕ˡ zs*)

    -- A lane's rows kept against another part: all but an end it hands off.
    LKeep : ∀ N {q a} → oM N q (out a) → Pos → Set
    LKeep N xo k = ¬ (TR (LaneRec.tab (RC N xo)) k end × Hand N k)

    -- A lane seen from a pair: its rows kept, and its hand-offs' rows.
    record Clear (N : ℕ) {q a} (xo : oM N q (out a)) (w w* : Pos) : Set₁ where
      no-eta-equality
      pattern
      constructor mkClear
      field
        lane  : LParts N xo w w* (LKeep N xo)
        hands : ∀ {c} zs zs* → RT N xo c end → RS N xo ≺ c → Hand N c → Fair (maps env) ρ N w w* asRow ((c ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ (RC N xo) c ⊕ [ ix 0 ]) ⊕ˡ zs*)

    -- A lane subscribed where another's end hands off, as its image is
    -- where the end's image does.
    record Behind (N : ℕ) {q a q₁ a₁} (xo : oM N q (out a)) (xo₁ : oM N q₁ (out a₁)) : Set where
      no-eta-equality
      pattern
      constructor mkBehind
      field
        c    : Pos
        endc : RT N xo₁ c end
        past : RS N xo₁ ≺ c
        hand : Hand N c
        sub≡ : RS N xo ≡ c ⊕ [ ix 1 ]
        ls*  : List Label
        img≡ : laneX (RS* N xo) ≡ lφ (RC N xo₁) c ⊕ˡ (ix 1 ∷ ls*)

    -- A lane queued under another's end, through however many others.
    data Under (N : ℕ) : ∀ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → Set where
      under₁ : ∀ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Behind N xo xo′ → Under N xo xo′
      under⁺ : ∀ {q a q₁ a₁ q′ a′} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} {xo′ : oM N q′ (out a′)} → Behind N xo xo₁ → Under N xo₁ xo′ → Under N xo xo′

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

    record SeatOrd : Set₁ where
      no-eta-equality
      field
        src-clear : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → SrcClear N (RS N xo) (laneX (RS* N xo))
        lanes-hang : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
                   → Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Under N xo′ xo
        sub-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → p ≺ RS N xo × c₁ ≺ laneX (RS* N xo)
        sub-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → (instantOf (RS N xo) ≡ instantOf p ⇔ instantOf (laneX (RS* N xo)) ≡ instantOf c₁)
        seat-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → instantOf (φ′ N (LaneRec.seat (RC N xo) ⊕ [ ix 0 ])) ≡ instantOf (RS* N xo)

  -- WHAT IS FAIR TO A LANE, seen from under one of its rows; and so from a
  -- lane queued under its end.
  module SeatUnder {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open SeatOrdOf Os Ls Lc al lk Sg J
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lφ-ˡ; lzs-sub)
    private module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

    -- A lane's end is not late.
    end-nl : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ¬ RL (RC N xo) c
    end-nl N xo y ly = lane-nl xo y ly (lane-end-late xo y ly)

    lane-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e} (xo : oM N q (out a)) → RT N xo y e → Unpinned e → ¬ RL (RC N xo) y → ∀ {b u u*} → SFair N xo b u u*
             → ∀ l ls l* ls* → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N y ⊕ˡ (l* ∷ ls*)) b u u*
    lane-see N {y = y} xo z un nl F l ls l* ls* = fair-to (λ {m} {x} {x*} F′ → cw {m} {x} {x*} F′) (cw F) F
      where
        φy = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N y
        cw : Sees (maps env) ρ N (RS N xo) (laneX (RS* N xo)) (y ⊕ˡ (l ∷ ls)) (φy ⊕ˡ (l* ∷ ls*))
        cw {m} {x} {x*} F′ = ord-down {m} {x} {x*} {y} {φy} (l ∷ ls) (l* ∷ ls*) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F′ (rt-tab N xo z) un nl)

    -- Under a lane's image, as under its record's.
    lφ-ext : ∀ {N} (R : LaneRec N) y ws
           → lφ R y ⊕ˡ ws ≡ Rel.φ (Out.rel (LaneRec.lane R)) N y ⊕ˡ (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R y) ++ ws))
    lφ-ext {N} R y ws =
      trans (cong (_⊕ˡ ws) (trans (lφ-ˡ R y) (cong (φy ⊕ˡ_) (proj₂ (lzs-sub R y)))))
            (sym (⊕ˡ-++ φy (sub (readerR (LaneRec.stE R)) ∷ proj₁ (lzs-sub R y)) ws))
      where φy = Rel.φ (Out.rel (LaneRec.lane R)) N y

    behind-see : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁
               → ∀ {b u u*} → SFair N xo₁ b u u* → SFair N xo b u u*
    behind-see N {xo₁ = xo₁} (mkBehind c yc lc _ e ls* e*) {b} {u} {u*} F =
      subst₂ (λ w w* → Fair (maps env) ρ N w w* b u u*) (sym e) (sym (trans e* (lφ-ext (RC N xo₁) c (ix 1 ∷ ls*))))
        (lane-see N xo₁ yc tt (end-nl N xo₁ yc lc) F (ix 1) [] (sub (readerR (RS* N xo₁))) (proj₁ (lzs-sub (RC N xo₁) c) ++ (ix 1 ∷ ls*)))

    -- An end's children, one seen from under another.
    end-sib : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → ∀ {i j} → ¬ i ≡ j → ∀ ls ls* zs zs*
            → Fair (maps env) ρ N (c ⊕ˡ (ix i ∷ ls)) (lφ (RC N xo) c ⊕ˡ (ix i ∷ ls*)) asRow ((c ⊕ [ ix j ]) ⊕ˡ zs) ((lφ (RC N xo) c ⊕ [ ix j ]) ⊕ˡ zs*)
    end-sib N {c = c} xo y ly {i} {j} ne ls ls* zs zs* =
      fair-ext {u = c ⊕ [ ix j ]} zs zs* (subst₂ (λ w v → Fair (maps env) ρ N (c ⊕ˡ (ix i ∷ ls)) w asRow (c ⊕ [ ix j ]) v) (sym ei) (sym ej)
        (own-sib (Out.rest (LaneRec.lane R)) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) tt (end-nl N xo y ly) j (sub r) (ws ++ (ix j ∷ [])) (ix i) ls (sub r) (ws ++ (ix i ∷ ls*))
          (subst₂ (λ v w → Twin (c ⊕ [ ix j ]) v (c ⊕ˡ (ix i ∷ ls)) w) ej ei
            (twin-ext [] [] ls ls* (sib-twin c (lφ R c) {j} {i} (λ e → ne (sym e)))))))
      where
        R = RC N xo
        r = readerR (LaneRec.stE R)
        ws = proj₁ (lzs-sub R c)
        ei = lφ-ext R c (ix i ∷ ls*)
        ej = lφ-ext R c (ix j ∷ [])

    clear-map : ∀ N {q a w w* v v*} (xo : oM N q (out a)) → (∀ {b u u*} → Fair (maps env) ρ N w w* b u u* → Fair (maps env) ρ N v v* b u u*)
              → Clear N xo w w* → Clear N xo v v*
    clear-map N xo to (mkClear L H) =
      mkClear ((λ zs zs* x u nl kk → to (proj₁ L zs zs* x u nl kk)) , (λ zs zs* x pu kk → to (proj₂ L zs zs* x pu kk)))
              (λ zs zs* y ly h → to (H zs zs* y ly h))

    -- A lane's rows and hand-offs, seen from under its handed-off end.
    behind-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Behind N xo xo′
                → Clear N xo′ (RS N xo) (laneX (RS* N xo))
    behind-fair N {xo′ = xo′} (mkBehind c yc lc hc e ls* e*) =
      subst₂ (Clear N xo′) (sym e) (sym e*) (mkClear
        ( (λ zs zs* x u nl kk → at₁ (proj₁ FL zs zs* x u nl (nc kk))) , (λ zs zs* x pu kk → at₁ (proj₂ FL zs zs* x pu (nc kk))) ) hs)
      where
        R′ = RC N xo′
        W = lφ-ext R′ c (ix 1 ∷ ls*)
        at₁ : ∀ {b u u*} → Fair (maps env) ρ N (c ⊕ [ ix 1 ]) (Rel.φ (Out.rel (LaneRec.lane R′)) N c ⊕ˡ (sub (readerR (LaneRec.stE R′)) ∷ (proj₁ (lzs-sub R′ c) ++ (ix 1 ∷ ls*)))) b u u*
            → Fair (maps env) ρ N (c ⊕ [ ix 1 ]) (lφ R′ c ⊕ˡ (ix 1 ∷ ls*)) b u u*
        at₁ {b} {u} {u*} = subst (λ w → Fair (maps env) ρ N (c ⊕ [ ix 1 ]) w b u u*) (sym W)
        FL = RL′.fair-below R′ N ⦃ rc-ok N xo′ ⦄ (rt-tab N xo′ yc) tt (end-nl N xo′ yc lc) (ix 1) [] (sub (readerR (LaneRec.stE R′))) (proj₁ (lzs-sub R′ c) ++ (ix 1 ∷ ls*))
        nc : ∀ {k} → LKeep N xo′ k → ¬ k ≡ c
        nc kk refl = kk (rt-tab N xo′ yc , hc)
        hs : ∀ {c′} zs zs* → RT N xo′ c′ end → RS N xo′ ≺ c′ → Hand N c′
           → Fair (maps env) ρ N (c ⊕ [ ix 1 ]) (lφ R′ c ⊕ˡ (ix 1 ∷ ls*)) asRow ((c′ ⊕ [ ix 0 ]) ⊕ˡ zs) ((lφ R′ c′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
        hs {c′} zs zs* y ly h = dec (c′ ≟ᵖ c)
          (λ { refl → end-sib N xo′ y ly {1} {0} (λ ()) [] ls* zs zs* })
          (λ ne → at₁ (subst (Fair (maps env) ρ N _ _ asRow ((c′ ⊕ [ ix 0 ]) ⊕ˡ zs)) (sym (lφ-ext R′ c′ (ix 0 ∷ zs*)))
                    (proj₁ FL (ix 0 ∷ zs) (sub (readerR (LaneRec.stE R′)) ∷ (proj₁ (lzs-sub R′ c′) ++ (ix 0 ∷ zs*))) (rt-tab N xo′ y) tt (end-nl N xo′ y ly) ne)))

    under-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} → Under N xo xo′
               → Clear N xo′ (RS N xo) (laneX (RS* N xo))
    under-fair N (under₁ B) = behind-fair N B
    under-fair N {xo′ = xo′} (under⁺ B U) = clear-map N xo′ (λ F → behind-see N B F) (under-fair N U)

    -- A row's lane is a value's of the same source row.
    same-lane : ∀ N {q a q′ a′ k e} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → q′ ≡ q → RT N xo′ k e → RT N xo k e × RS N xo ≺ k
    same-lane N {q} {a} {k = k} {e} xo xo′ refl y = at-a (o-func xo′ xo) xo′ y
      where
        at-a : ∀ {a₁} → a₁ ≡ a → (xo₁ : oM N q (out a₁)) → RT N xo₁ k e → RT N xo k e × RS N xo ≺ k
        at-a refl xo₁ y₁ = let z = rt-irr N xo₁ xo y₁ in z , lane-past N xo z

    -- What is another part's to the lane one is queued behind is to it.
    step-good : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁ w w*} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁
              → Good (maps env) ρ N (RS N xo₁) (laneX (RS* N xo₁)) w w* → Good (maps env) ρ N (RS N xo) (laneX (RS* N xo)) w w*
    step-good N {w = w} {w*} {xo₁ = xo₁} B@(mkBehind c yc lc _ e ls* e*) G =
      good (behind-see N B (there′ G))
        (subst₂ (Fair (maps env) ρ N w w* asRow) (sym e) (sym (trans e* (lφ-ext (RC N xo₁) c (ix 1 ∷ ls*))))
          (proj₁ (RL′.fair-apart (RC N xo₁) N ⦃ rc-ok N xo₁ ⦄ G) (ix 1 ∷ []) (sub (readerR (RS* N xo₁)) ∷ (proj₁ (lzs-sub (RC N xo₁) c) ++ (ix 1 ∷ ls*)))
            (rt-tab N xo₁ yc) tt (end-nl N xo₁ yc lc) tt))

  -- A JOINER'S PARTS, ORDERED, given its seating's order.
  module SeatParts {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                   (SO : SeatOrdOf.SeatOrd Os Ls Lc al lk Sg J) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open SeatOrdOf Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open SeatOrdOf Os Ls Lc al lk Sg J using (lput-xr; lput-x; src-after; SFair; LParts) public
    module SO = SeatOrd SO
    open SeatUnder Os Ls Lc al lk Sg J public

    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lZs; lφ-ˡ; lzs-sub) public
    private module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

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

    -- An outer row fair to a value's lane.
    outer-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k} (xo : oM N q (out a)) → Base N k → SFair N xo asRow k (φ′ N k)
    outer-fair N {k = k} xo (base b e₀ x u nl zs zs* at₀ img kd) = by kd at₀ img
      where
        C = SO.src-clear N xo
        val-mark : ∀ {a′} → e₀ ≡ out a′ → oM N b (out a′)
        val-mark refl = x
        by : ∀ {ys ys*} → Kind N b e₀ ys ys* → k ≡ b ⊕ˡ ys → φ′ N k ≡ RO.φ N b ⊕ˡ ys* → SFair N xo asRow k (φ′ N k)
        by (inj₁ (refl , refl , ne)) e e* = subst₂ (SFair N xo asRow) (sym e) (sym e*) (SrcClear.rows C [] (srcZs N (RO.φ N b)) x u ne nl)
        by (inj₂ (refl , refl , _ , eq)) e e* = subst₂ (SFair N xo asRow) (sym e) (sym e*) (SrcClear.marks C [] [] (val-mark eq))

    outer-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a k′ e′} → Base N k → (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′
                    → ¬ RL (RC N xo) k′ → Twin k (φ′ N k) k′ (φ′ N k′)
    outer-lane-twin N B xo y ly un nl = twin-lane N xo y ly (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (outer-fair N xo B) (rt-tab N xo y) un nl)

    -- Of two lanes, one's rows and hand-offs are fair to the other's
    -- subscription.
    lanes-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q
               → Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Clear N xo (RS N xo′) (laneX (RS* N xo′))
    lanes-fair N xo xo′ ne = [ inj₁ , (λ U → inj₂ (under-fair N U)) ]′ (SO.lanes-hang N xo xo′ ne)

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

    -- A lane's row not handed off at an end is kept.
    kept-row : ∀ N {q a k e₀} (xo : oM N q (out a)) → RT N xo k e₀ → (e₀ ≡ end → ¬ Hand N k) → LKeep N xo k
    kept-row N xo y nh (te , h) =
      nh (tab-func n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) (rt-tab N xo y) te) h

    -- A lane's row it puts is no end: kept.
    kept-put : ∀ N {q a k e₀ l} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l → LKeep N xo k
    kept-put N {k = k} xo y ly pl (te , _) = go (lane-put→ xo y ly pl)
      where
        go : ∀ {l} → lPut (RC N xo) k l → ⊥
        go (_ , ef , _) = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) te)) ef) tt

    -- A lane's row is kept or a handed-off end.
    kept-or-held : ∀ N {q a k e₀} (xo : oM N q (out a)) → RT N xo k e₀ → LKeep N xo k ⊎ (RT N xo k end × Hand N k)
    kept-or-held N {k = k} {e₀} xo y = dec (hand? N k) (λ h → at-end e₀ y h) (λ nh → inj₁ (λ (_ , h) → nh h))
      where
        at-end : ∀ e → RT N xo k e → Hand N k → LKeep N xo k ⊎ (RT N xo k end × Hand N k)
        at-end end     z h = inj₂ (z , h)
        at-end skip    z _ = inj₁ (kept-row N xo z (λ ()))
        at-end (out _) z _ = inj₁ (kept-row N xo z (λ ()))
        at-end (pin _) z _ = inj₁ (kept-row N xo z (λ ()))

    -- A hand-off's row, fair as its lane is seen.
    clear-hand : ∀ N {q a c w w*} (xo : oM N q (out a)) → Clear N xo w w* → RT N xo c end → RS N xo ≺ c → Hand N c
               → Fair (maps env) ρ N w w* asRow (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
    clear-hand N {c = c} {w} {w*} xo C y ly h = subst (Fair (maps env) ρ N w w* asRow (c ⊕ [ ix 0 ])) (sym (hand-φ N xo y h)) (Clear.hands C [] [] y ly h)

    -- Two lanes' rows: one's fair to the other's lane.
    lane-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′ q a e₀ q′ a′ e₀′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′
                   → ¬ Late′ N k → ¬ Late′ N k′
                   → (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e) → (e₀ ≡ end → ¬ Hand N k)
                   → (xo′ : oM N q′ (out a′)) → RT N xo′ k′ e₀′ → RS N xo′ ≺ k′ → (¬ e₀′ ≡ end → e₀′ ≡ e′) → (e₀′ ≡ end → ¬ Hand N k′)
                   → ¬ q′ ≡ q → Twin k (φ′ N k) k′ (φ′ N k′)
    lane-lane-twin N {k} {k′} x x′ un un′ nl nl′ xo y ly ee nh xo′ y′ ly′ ee′ nh′ ne = ll (lanes-fair N xo xo′ ne)
      where
        ll : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Clear N xo (RS N xo′) (laneX (RS* N xo′)) → Twin k (φ′ N k) k′ (φ′ N k′)
        ll (inj₁ C) = twin-sym (twin-lane N xo y ly (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄
                        (lp-row N xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row N xo′ y′ nh′)) (rt-tab N xo y) (unp₀ ee un) (lane-nl xo y ly nl)))
        ll (inj₂ C) = twin-lane N xo′ y′ ly′ (RL′.twin (RC N xo′) N ⦃ rc-ok N xo′ ⦄
                        (lp-row N xo (Clear.lane C) y ly ee un nl (kept-row N xo y nh)) (rt-tab N xo′ y′) (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))

    ----------------------------------------------------------------------
    -- A HAND-OFF'S ROW among the others.

    -- What is fair to a lane, against a hand-off of it.
    fair-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c u u*} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → SFair N xo asRow u u*
              → Twin (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ])) u u*
    fair-hand N {c = c} {u} {u*} xo y ly h F =
      subst (λ z → Twin (c ⊕ [ ix 0 ]) z u u*) (sym (trans (hand-φ N xo y h) (lφ-ext R c (ix 0 ∷ []))))
        (twin-sym (twin-ext [] [] (ix 0 ∷ []) (sub (readerR (LaneRec.stE R)) ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ [])))
          (RL′.twin R N ⦃ rc-ok N xo ⦄ F (rt-tab N xo y) tt (end-nl N xo y ly))))
      where R = RC N xo

    -- Two rows of one lane, the one a hand-off's end.
    hand-own-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c k e} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → RT N xo k e → RS N xo ≺ k → Unpinned e
                  → ¬ RL (RC N xo) k → ¬ k ≡ c → ∀ ys ys* → Twin (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ])) (k ⊕ˡ ys) (lφ (RC N xo) k ⊕ˡ ys*)
    hand-own-twin N {c = c} {k} xo y ly h yk lyk un nl ne ys ys* =
      subst₂ (λ z w → Twin (c ⊕ [ ix 0 ]) z (k ⊕ˡ ys) w) (sym (trans (hand-φ N xo y h) (lφ-ext R c (ix 0 ∷ [])))) (sym (lφ-ext R k ys*))
        (twin-ext (ix 0 ∷ []) (sub r ∷ (proj₁ (lzs-sub R c) ++ (ix 0 ∷ []))) ys (sub r ∷ (proj₁ (lzs-sub R k) ++ ys*))
          (rel-twin (Out.rest (LaneRec.lane R)) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) (rt-tab N xo yk) tt un (end-nl N xo y ly) nl (λ e → ne (sym e))))
      where
        R = RC N xo
        r = readerR (LaneRec.stE R)

    hand-lane-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a c e} → HandAt N k → (xo : oM N q (out a)) → RT N xo c e → RS N xo ≺ c → Unpinned e
                   → ¬ RL (RC N xo) c → LKeep N xo c → Twin k (φ′ N k) c (φ′ N c)
    hand-lane-twin N {q = q} {c = c} (q₂ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) xo y ly un nl kk = dec (q₂ ≟ᵖ q) own other
      where
        own : q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) c (φ′ N c)
        own eq = let (z , lz) = same-lane N xo xo₂ eq y₂ in
          subst (Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) c) (sym (lane-φ xo y ly))
            (hand-own-twin N xo z lz h₂ y ly un nl (λ { refl → kk (rt-tab N xo z , h₂) }) [] [])
        other : ¬ q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) c (φ′ N c)
        other ne = [ (λ C → twin-lane N xo y ly (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (clear-hand N xo₂ C y₂ ly₂ h₂) (rt-tab N xo y) un nl))
                   , (λ C → fair-hand N xo₂ y₂ ly₂ h₂ (lp-lrow N xo (Clear.lane C) y ly un nl kk)) ]′ (lanes-fair N xo xo₂ ne)

    hand-hand-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a c} → HandAt N k → (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c → ¬ c ⊕ [ ix 0 ] ≡ k
                   → Twin k (φ′ N k) (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
    hand-hand-twin N {q = q} {c = c} (q₂ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) xo y ly h nk = dec (q₂ ≟ᵖ q) own other
      where
        own : q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
        own eq = let (z , lz) = same-lane N xo xo₂ eq y₂ in
          subst (Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ])) (sym (hand-φ N xo y h))
            (hand-own-twin N xo z lz h₂ y ly tt (end-nl N xo y ly) (λ { refl → nk refl }) (ix 0 ∷ []) (ix 0 ∷ []))
        other : ¬ q₂ ≡ q → Twin (c₂ ⊕ [ ix 0 ]) (φ′ N (c₂ ⊕ [ ix 0 ])) (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
        other ne = [ (λ C → twin-sym (fair-hand N xo y ly h (clear-hand N xo₂ C y₂ ly₂ h₂)))
                   , (λ C → fair-hand N xo₂ y₂ ly₂ h₂ (clear-hand N xo C y ly h)) ]′ (lanes-fair N xo xo₂ ne)

    -- A hand-off's row is twin to every other row.
    hand-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′} → HandAt N k → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → ¬ k′ ≡ k → Twin k (φ′ N k) k′ (φ′ N k′)
    hand-twin N {k} {k′} H@(_ , _ , xo₂ , c₂ , y₂ , ly₂ , h₂ , refl) x un nl ne = by (part (j→ x))
      where
        by : Part N k′ _ → Twin k (φ′ N k) k′ (φ′ N k′)
        by (pmark xo)              = fair-hand N xo₂ y₂ ly₂ h₂ (outer-fair N xo₂ (obase N x un nl (inj₂ (_ , _ , xo , refl))))
        by (psrc x₀ nv _)          = fair-hand N xo₂ y₂ ly₂ h₂ (outer-fair N xo₂ (obase N x un nl (inj₁ (_ , x₀ , nv))))
        by (plane xo y ly ee nh)   = hand-lane-twin N H xo y ly (unp₀ ee un) (lane-nl xo y ly nl) (kept-row N xo y nh)
        by (phand xo y ly _ _ h)   = hand-hand-twin N H xo y ly h ne

    -- A hand-off's row before a lane's row, even an end handed off, is
    -- imaged before it.
    hand-lane-lt : ∀ N ⦃ _ : OkAt Sp N ⦄ {k q a c e} → HandAt N k → (xo : oM N q (out a)) → RT N xo c e → RS N xo ≺ c → Unpinned e
                 → ¬ RL (RC N xo) c → k ≺ c → φ′ N k ≺ φ′ N c
    hand-lane-lt N {k} {c = c} H xo y ly un nl lt = by (kept-or-held N xo y)
      where
        by : LKeep N xo c ⊎ (RT N xo c end × Hand N c) → φ′ N k ≺ φ′ N c
        by (inj₁ kk) = Equivalence.to (proj₁ (hand-lane-twin N H xo y ly un nl kk)) lt
        by (inj₂ (yc , h)) = past (below-mark {φ′ N k} {φ′ N c} (subst (φ′ N k ≺_) φc (Equivalence.to (proj₁ tw) (≺-trans {k} {c} {c ⊕ [ ix 0 ]} lt (≺-ext c [])))))
          where
            tw = hand-hand-twin N H xo yc ly h (λ e → ≺-irrefl {k} (≺-trans {k} {c} {k} lt (subst (c ≺_) e (≺-ext c []))))
            φc : φ′ N (c ⊕ [ ix 0 ]) ≡ φ′ N c ⊕ [ ix 0 ]
            φc = trans (hand-φ N xo yc h) (cong (_⊕ [ ix 0 ]) (sym (lane-φ xo yc ly)))
            past : φ′ N k ≺ φ′ N c ⊎ φ′ N k ≡ φ′ N c → φ′ N k ≺ φ′ N c
            past (inj₁ l) = l
            past (inj₂ e) = ⊥-elim (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ tw)))) (subst (φ′ N k ⊑_) (sym φc) (subst (λ z → φ′ N k ⊑ (z ⊕ [ ix 0 ])) e (⊑-snoc⁺ (φ′ N k)))))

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
        go (l′ , pu , x , refl) = ahead-put {k} {l′} {k′} {φ′ N k′} {x} (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ F
          (λ u → ≺-irrefl {k} (≺-≼-≺ {k} {k′} {k} lt (⊑-≼ u))) (rt-tab N xo y) pu) lt

    -- A lane's put before an end handed off fair to the lane.
    lane-put-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l c c*} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
                  → SFair N xo asRow (c ⊕ [ ix 0 ]) (c* ⊕ [ ix 0 ]) → k ≺ c → l ≼ c*
    lane-put-hand N {k = k} {l = l} {c} {c*} xo y ly pl F lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
      where
        lt′ : k ≺ (c ⊕ [ ix 0 ])
        lt′ = ≺-trans {k} {c} {c ⊕ [ ix 0 ]} lt (≺-ext c [])
        go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≼ c*
        go (l′ , pu , x , refl) = past (below-mark {l′} {c*} (Equivalence.to (proj₁ ah) lt′))
          where
            ah = RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ F (λ u → ≺-irrefl {k} (≺-≼-≺ {k} {c ⊕ [ ix 0 ]} {k} lt′ (⊑-≼ u))) (rt-tab N xo y) pu
            nu : ¬ l′ ⊑ c*
            nu u = proj₁ (proj₂ ah) (⊑-trans u (⊑-snoc⁺ c*))
            past : l′ ≺ c* ⊎ l′ ≡ c* → (l′ ⊕ [ x ]) ≼ c*
            past (inj₁ h) = ≺→≼ {l′ ⊕ [ x ]} {c*} (ord-ext (x ∷ []) [] nu h)
            past (inj₂ e) = ⊥-elim (nu (subst (l′ ⊑_) e (⊑-refl l′)))

    -- A put fair to a lane, before a later row of the lane.
    put-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l k′ e′} (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
             → SFair N xo asPut k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ N k′
    put-lane N {k = k} {l} {k′} xo y ly un nl F nu lt =
      subst (l ≼_) (trans (sym (lφ-ˡ (RC N xo) k′)) (sym (lane-φ xo y ly)))
        (≺→≼ {l} {φL k′ ⊕ˡ lZs (RC N xo) k′} (ord-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)))
      where
        φL = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N
        ah : Ahead k l k′ (φL k′)
        ah = RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ F (rt-tab N xo y) un nl

    -- A source put before a later lane row.
    src-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l k′ e′} (xo : oM N q (out a)) → RT N xo k′ e′ → RS N xo ≺ k′ → Unpinned e′ → ¬ RL (RC N xo) k′
                 → SrcPut N k l → ¬ k ⊑ k′ → k ≺ k′ → l ≼ φ′ N k′
    src-lane-put N {k′ = k′} xo y ly un nl (l′ , x₀ , pu , eq , _) nu lt =
      subst (_≼ φ′ N k′) (sym (trans eq (srcAt-ˡ N l′))) (put-lane N xo y ly un nl (SrcClear.puts (SO.src-clear N xo) [] (srcZs N l′) x₀ pu) nu lt)

    lane-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ e l k′ e′} → TR (Pd op N) k e → (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k
                → (¬ e₀ ≡ end → e₀ ≡ e) → Put′ N k l
                → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → OuterAt N k′ ⊎ (Σ Pos λ q′ → LaneAt N q′ k′ e′ × ¬ q ≡ q′) → l ≼ φ′ N k′
    lane-before N x xo y ly ee pl x′ un′ nl′ lt (inj₁ o′) = lane-put-x N xo y ly pl (outer-fair N xo (obase N x′ un′ nl′ o′)) lt
    lane-before N {k = k} {l = l} {k′ = k′} x xo y ly ee pl x′ un′ nl′ lt (inj₂ (q′ , (a′ , xo′ , e₀′ , y′ , ly′ , ee′ , nh′) , ne)) =
      lb (lanes-fair N xo xo′ (λ e → ne (sym e)))
      where
        lb : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Clear N xo (RS N xo′) (laneX (RS* N xo′)) → l ≼ φ′ N k′
        lb (inj₁ C) = lane-put-x N xo y ly pl (lp-row N xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row N xo′ y′ nh′)) lt
        lb (inj₂ C) = put-lane N xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′) (lp-put N xo (Clear.lane C) y ly pl (kept-put N xo y ly pl)) (mg-pre x x′ lt) lt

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
        other : ∀ {q′ a′ e′} → ¬ q′ ≡ q → (xo′ : oM N q′ (out a′)) → RT N xo′ k e′ → RS N xo′ ≺ k → Put′ N k l → l ≼ φ′ N c
        other ne xo′ y′ ly′ pl₀ = lb (lanes-fair N xo xo′ ne)
          where
            held : Clear N xo (RS N xo′) (laneX (RS* N xo′)) → LKeep N xo c ⊎ (RT N xo c end × Hand N c) → l ≼ φ′ N c
            held C (inj₁ kk)       = lane-put-x N xo′ y′ ly′ pl₀ (lp-lrow N xo (Clear.lane C) yc lyc un nl kk) lt
            held C (inj₂ (ye , h)) = subst (l ≼_) (sym (lane-φ xo yc lyc)) (lane-put-hand N xo′ y′ ly′ pl₀ (Clear.hands C [] [] ye lyc h) lt)
            lb : Clear N xo′ (RS N xo) (laneX (RS* N xo)) ⊎ Clear N xo (RS N xo′) (laneX (RS* N xo′)) → l ≼ φ′ N c
            lb (inj₁ C) = put-lane N xo yc lyc un nl (lp-put N xo′ (Clear.lane C) y′ ly′ pl₀ (kept-put N xo′ y′ ly′ pl₀)) nu lt
            lb (inj₂ C) = held C (kept-or-held N xo yc)
        by : PutSplit N k l → l ≼ φ′ N c
        by (inj₁ (_ , x₀ , pl₀)) = src-lane-put N xo yc lyc un nl (src-put N x₀ pl₀) nu lt
        by (inj₂ (inj₁ (q′ , _ , _ , xo′ , (y′ , ly′) , pl₀))) = dec (q′ ≟ᵖ q) (λ eq → in-lane (proj₁ (same-lane N xo xo′ eq y′)) pl₀) (λ ne → other ne xo′ y′ ly′ pl₀)
        by (inj₂ (inj₂ (h , eq))) = subst (_≼ φ′ N c) (sym eq) (≺→≼ {φ′ N k} {φ′ N c} (hand-lane-lt N h xo yc lyc un nl lt))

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
      Equivalence.to (proj₁ (hand-twin N h x′ un′ nl′ (λ e → ≺-irrefl {k} (subst (k ≺_) e lt)))) lt
    mono-pair N {k} {k′} x x′ un un′ nl nl′ lt (handed (inj₂ h)) =
      Equivalence.to (proj₁ (twin-sym (hand-twin N h x un nl (λ e → ≺-irrefl {k} (subst (k ≺_) (sym e) lt))))) lt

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
