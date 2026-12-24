{-# OPTIONS --guardedness #-}

-- A SEATED JOINER'S PUT LIES PAST EVERY EARLIER SHOWN ROW'S IMAGE
-- (`GenPast.j-put-past`), over any seated joiner `JoinGenRest` orders.
--
-- A shown row is a source's end or a lane's shown row.  An outer put is
-- the source's: past an end's image as the source puts it past its
-- row's, and past a lane row's as the lane orders the put fair to it.  A
-- lane's put is the lane's own: past its own rows' as the lane puts it,
-- and past a source end's or another lane's row's as the lane puts ahead
-- of a row fair to it.  A hand-off's put is its image, one label under
-- its lane's end's: past a row fair to the lane as the lane's end is,
-- past its own lane's earlier row as the lane maps its rows in order,
-- and past another lane's row as one lane is fair to the other.

module simultaneous.JoinGenPast where

open import Data.Bool using (T)
open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; _≺_; out; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺)
open import denotation.Laws.BoundedInv using (first-child)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; shownᵇ; _⊕ˡ_; ord-down; ord-ext)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out; flat-ap; img-row; ahead-back)
open import simultaneous.MergeParts using (below-mark)
open import simultaneous.PosDown using (tw-ah)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec; skip-out)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenRest using (module JoinGenRest)

module JoinGenPast {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenPast {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J)
                 (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO) (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd)
                 (Rs : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO using (lput-x; SFair; LParts; RootMark; lZs; lp-row; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; hand-put; obase; outer-fair; lanes-fair; mg-pre)
    open JoinGenRest.GenRest.Ordered n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H Rs using (φL; lane-img; hand-img; end-nl; sameL; not-hand; handAt; mark-put; LPut; lput; sh-un)
    module SO = MergeParts.SeatOrdOf.SeatOrd SO
    module SR = RestAt (Out.rest Os)
    module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

    ----------------------------------------------------------------------
    -- AGAINST A FAIR ROW.

    -- A lane's put past a row fair to the lane before it.
    pp-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k₁} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Put′ N k l
            → SFair N xo asRow k₁ (φ′ N k₁) → ¬ k₁ ⊑ k → k₁ ≺ k → φ′ N k₁ ≺ l
    pp-fair N {k = k} {l = l} {k₁ = k₁} xo y ly pl F nu lt = go (lput N xo y ly pl)
      where
        go : LPut N xo k l → φ′ N k₁ ≺ l
        go (l′ , pu , x , refl) =
          ≺-≼-≺ {φ′ N k₁} {l′} {l′ ⊕ [ x ]}
            (proj₁ (ahead-back (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ {k₁} {φ′ N k₁} F {k} {_} {l′} nu (rt-tab N xo y) pu) lt))
            (⊑-≼ {l′} {l′ ⊕ [ x ]} ([ x ] , refl))

    -- A hand-off's put past a row fair to its lane before it: the row
    -- ordered against the lane's end, one label down.
    pp-hand-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c y l} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c → Hand N c
                 → Put′ N (c ⊕ [ ix 0 ]) l → SFair N xo asRow y (φ′ N y) → y ≺ (c ⊕ [ ix 0 ]) → φ′ N y ≺ l
    pp-hand-fair N {c = c} {y} xo yc lc h pl F lt =
      subst (φ′ N y ≺_) (trans (sym (hand-img N xo yc h)) (sym (hand-put N (handAt N xo yc lc h) pl)))
        (Equivalence.to (proj₁ (ord-down {asRow} {y} {φ′ N y} {c} {φL (RC N xo) c} (ix 0 ∷ []) (lZs (RC N xo) c ++ ix 0 ∷ [])
           (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F (rt-tab N xo yc) tt (end-nl N xo yc lc)))) lt)

    -- A source end fair to every lane: no marker of a value.
    end-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {c q a} → TR (Pd op N) c end → oM N c end → ¬ Late′ N c → (xo : oM N q (out a)) → SFair N xo asRow c (φ′ N c)
    end-fair N {c} x x₀ nl xo = go (outer-fair N xo (obase N x tt nl (inj₁ (_ , x₀ , λ ()))))
      where
        go : SFair N xo asRow c (φ′ N c) ⊎ RootMark N xo c → SFair N xo asRow c (φ′ N c)
        go (inj₁ F) = F
        go (inj₂ (_ , _ , xb , _ , eq)) = ⊥-elim (RO.flat xb (subst (λ z → oM N z end) eq x₀))

    ----------------------------------------------------------------------
    -- PAST A SOURCE'S END.

    -- A source put past a source end's image, as the source puts it.
    pp-end-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c k′ l} → oM N c end → SrcPut N k′ l → c ≺ k′ → φ′ N c ≺ l
    pp-end-src N {c} x₀ (l′ , xs , pu , refl , e* , y*) lt =
      subst₂ _≺_ (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c)))) (sym (srcAt-ˡ N l′))
        (ord-ext (srcZs N (RO.φ N c)) (srcZs N l′) (flat-ap (Out.rel Os) (proj₂ (img-row (Out.rel Os) N x₀ tt)) y* pl) pl)
      where
        pl : RO.φ N c ≺ l′
        pl = SR.put-past N x₀ tt (nl-ev (RO.corr N) x₀ (λ ())) xs (pu , e* , y*) lt

    pp-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {c k′ e′ l} → TR (Pd op N) c end → oM N c end → ¬ Late′ N c → TR (Pd op N) k′ e′ → Part N k′ e′ → Put′ N k′ l → c ≺ k′ → φ′ N c ≺ l
    pp-end N x x₀ nl x′ (pmark xo) pl lt                = ⊥-elim (mark-put N xo pl)
    pp-end N x x₀ nl x′ (psrc xs _ _) pl lt             = pp-end-src N x₀ (src-put N xs pl) lt
    pp-end N x x₀ nl x′ (plane xo y ly _ _) pl lt       = pp-fair N xo y ly pl (end-fair N x x₀ nl xo) (mg-pre x x′ lt) lt
    pp-end N x x₀ nl x′ (phand xo yc lc _ _ h) pl lt    = pp-hand-fair N xo yc lc h pl (end-fair N x x₀ nl xo) lt

    ----------------------------------------------------------------------
    -- PAST A LANE'S SHOWN ROW.

    -- A source put past a lane's row before it, fair to the lane.
    pp-lane-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ k′ l} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k → Unpinned e₀
                → ¬ RL (RC N xo) k → SrcPut N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane-src N {k = k} xo y ly un nlL (l′ , xs , pu , refl , _) lt =
      subst₂ _≺_ (sym (lane-img N xo y ly)) (sym (srcAt-ˡ N l′)) (ord-ext (lZs (RC N xo) k) [] (proj₂ ab) (proj₁ ab))
      where
        ab : (φL (RC N xo) k ≺ (l′ ⊕ˡ srcZs N l′)) × ¬ φL (RC N xo) k ⊑ (l′ ⊕ˡ srcZs N l′)
        ab = ahead-back (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄
               (proj₂ (SO.src-fair N xo) [] (srcZs N l′) xs pu (λ ku → skip-out (proj₂ (SO.root-out N xo xs ku))))
               (rt-tab N xo y) un nlL) lt

    -- A lane's put past its own row before it, as the lane puts it.
    pp-lane-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ k′ e₀′ l} (xo : oM N q (out a)) → RT N xo k e₀ → RS N xo ≺ k
                → T (shownᵇ e₀) → ¬ RL (RC N xo) k → RT N xo k′ e₀′ → RS N xo ≺ k′ → Put′ N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane-own N {k = k} {l = l} xo y ly sh nlL y′ ly′ pl lt = go (lane-put→ xo y′ ly′ pl)
      where
        go : lPut (RC N xo) _ l → φ′ N k ≺ l
        go ((l′ , pu , _ , ex , e* , yr , _ , _) , _ , _) = subst (_≺ l) (sym (lane-img N xo y ly)) (by ex)
          where
            pl′ : φL (RC N xo) k ≺ l′
            pl′ = RL′.put-past (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) sh nlL (rt-tab N xo y′) (pu , e* , yr) lt
            na : ¬ φL (RC N xo) k ⊑ l′
            na = flat-ap (Out.rel (LaneRec.lane (RC N xo))) (proj₂ (img-row (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) sh)) yr pl′
            at : ∀ {x} → l ≡ l′ ⊕ [ x ] → (φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺ l
            at {x} eq = subst ((φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺_) (sym eq) (ord-ext (lZs (RC N xo) k) (x ∷ []) na pl′)
            by : ∀ {x x′} → l ≡ l′ ⊕ [ x ] ⊎ l ≡ l′ ⊕ [ x′ ] → (φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺ l
            by (inj₁ eq) = at eq
            by (inj₂ eq) = at eq

    -- Another lane's put past a lane's row before it: one lane fair to
    -- the other.
    pp-lanes : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q′ a′ k′ e₀′ l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → T (shownᵇ e)
             → (e ≡ end → ¬ Hand N k) → ¬ Late′ N k → (xo′ : oM N q′ (out a′)) → RT N xo′ k′ e₀′ → RS N xo′ ≺ k′ → Put′ N k′ l
             → ¬ q′ ≡ q → ¬ k ⊑ k′ → k ≺ k′ → φ′ N k ≺ l
    pp-lanes N {k = k} {l = l} xo y ly sh nh nl xo′ y′ ly′ pl ne nu lt = go (lanes-fair N xo′ xo (λ e → ne (sym e)))
      where
        go : LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo) ⊎ LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′)
           → φ′ N k ≺ l
        go (inj₁ L) = pp-fair N xo′ y′ ly′ pl (lp-row N xo L y ly (λ _ → refl) (sh-un sh) nl (kept-row N xo′ xo y nh)) nu lt
        go (inj₂ L) = subst (_≺ l) (sym (lane-img N xo y ly)) (ord-ext (lZs (RC N xo) k) [] (proj₂ ab) (proj₁ ab))
          where
            ab : (φL (RC N xo) k ≺ l) × ¬ φL (RC N xo) k ⊑ l
            ab = ahead-back (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (lp-put N xo′ L y′ ly′ pl (kept-put N xo xo′ y′ ly′ pl))
                   (rt-tab N xo y) (sh-un sh) (lane-nl xo y ly nl)) lt

    -- A hand-off's put past its own lane's row before it: the lane maps
    -- the row before its end, apart from it.
    pp-hand-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e c l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → T (shownᵇ e)
                → (e ≡ end → ¬ Hand N k) → ¬ RL (RC N xo) k → RT N xo c end → RS N xo ≺ c → Hand N c → Put′ N (c ⊕ [ ix 0 ]) l
                → k ≺ (c ⊕ [ ix 0 ]) → φ′ N k ≺ l
    pp-hand-own N {k = k} {c = c} {l} xo y ly sh nh nlL yc lc h pl lt = go (below-mark lt)
      where
        go : k ≺ c ⊎ k ≡ c → φ′ N k ≺ l
        go (inj₂ eq) = ⊥-elim (not-hand N xo y nh yc h (sym eq))
        go (inj₁ kc) =
          subst₂ _≺_ (sym (lane-img N xo y ly)) (trans (sym (hand-img N xo yc h)) (sym (hand-put N (handAt N xo yc lc h) pl)))
            (ord-ext (lZs (RC N xo) k) (lZs (RC N xo) c ++ ix 0 ∷ []) na mo)
          where
            mo : φL (RC N xo) k ≺ φL (RC N xo) c
            mo = Corr.mono (Rel.corr (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄) (rt-tab N xo y) (rt-tab N xo yc) (sh-un sh) tt nlL
                   (end-nl N xo yc lc) kc
            na : ¬ φL (RC N xo) k ⊑ φL (RC N xo) c
            na = flat-ap (Out.rel (LaneRec.lane (RC N xo))) (proj₂ (img-row (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (rt-tab N xo y) sh))
                   (proj₂ (img-row (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (rt-tab N xo yc) tt)) mo

    -- Another lane's hand-off's put past a lane's row before it: the
    -- hand-off fair to the row's lane, or the row to the hand-off's.
    pp-hand-lanes : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e q′ a′ c l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → T (shownᵇ e)
                  → (e ≡ end → ¬ Hand N k) → ¬ Late′ N k → (xo′ : oM N q′ (out a′)) → RT N xo′ c end → RS N xo′ ≺ c → Hand N c
                  → Put′ N (c ⊕ [ ix 0 ]) l → ¬ q′ ≡ q → k ≺ (c ⊕ [ ix 0 ]) → φ′ N k ≺ l
    pp-hand-lanes N {k = k} {c = c} {l} xo y ly sh nh nl xo′ yc lc h pl ne lt = go (lanes-fair N xo xo′ ne)
      where
        go : LParts N xo′ (RS N xo) (laneX (RS* N xo)) (LKeep N xo xo′) ⊎ LParts N xo (RS N xo′) (laneX (RS* N xo′)) (LKeep N xo′ xo)
           → φ′ N k ≺ l
        go (inj₂ L) = pp-hand-fair N xo′ yc lc h pl (lp-row N xo L y ly (λ _ → refl) (sh-un sh) nl (kept-row N xo′ xo y nh)) lt
        go (inj₁ L) =
          subst₂ _≺_ (sym (lane-img N xo y ly)) (trans (sym (hand-img N xo′ yc h)) (sym (hand-put N (handAt N xo′ yc lc h) pl)))
            (ord-ext (lZs (RC N xo) k) [] (proj₂ ab) (proj₁ ab))
          where
            kp : LKeep N xo xo′ c
            kp (cu , _ , _) = first-child c {k} (≼-≺-≺ {c} {RS N xo} {k} (⊑-≼ cu) ly) lt
            ab : (φL (RC N xo) k ≺ (φL (RC N xo′) c ⊕ˡ (lZs (RC N xo′) c ++ ix 0 ∷ [])))
               × ¬ φL (RC N xo) k ⊑ (φL (RC N xo′) c ⊕ˡ (lZs (RC N xo′) c ++ ix 0 ∷ []))
            ab = ahead-back (tw-ah (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄
                   (proj₁ L (ix 0 ∷ []) (lZs (RC N xo′) c ++ ix 0 ∷ []) (rt-tab N xo′ yc) tt (end-nl N xo′ yc lc) kp)
                   (rt-tab N xo y) (sh-un sh) (lane-nl xo y ly nl))) lt

    pp-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e k′ e′ l} (xo : oM N q (out a)) → RT N xo k e → RS N xo ≺ k → T (shownᵇ e)
            → (e ≡ end → ¬ Hand N k) → ¬ Late′ N k → ¬ k ⊑ k′ → Part N k′ e′ → Put′ N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane N xo y ly sh nh nl nu (pmark xo′) pl lt   = ⊥-elim (mark-put N xo′ pl)
    pp-lane N xo y ly sh nh nl nu (psrc xs _ _) pl lt = pp-lane-src N xo y ly (sh-un sh) (lane-nl xo y ly nl) (src-put N xs pl) lt
    pp-lane N {q} xo y ly sh nh nl nu (plane {q = q′} xo′ y′ ly′ _ _) pl lt =
      dec (q′ ≟ᵖ q)
        (λ e₁ → pp-lane-own N xo y ly sh (lane-nl xo y ly nl) (proj₁ (sameL N xo xo′ e₁ y′)) (proj₂ (sameL N xo xo′ e₁ y′)) pl lt)
        (λ ne → pp-lanes N xo y ly sh nh nl xo′ y′ ly′ pl ne nu lt)
    pp-lane N {q} xo y ly sh nh nl nu (phand {q = q′} xo′ yc lc _ _ h) pl lt =
      dec (q′ ≟ᵖ q)
        (λ e₁ → pp-hand-own N xo y ly sh nh (lane-nl xo y ly nl) (proj₁ (sameL N xo xo′ e₁ yc)) (proj₂ (sameL N xo xo′ e₁ yc)) h
                  pl lt)
        (λ ne → pp-hand-lanes N xo y ly sh nh nl xo′ yc lc h pl ne lt)

    ----------------------------------------------------------------------
    -- THE ASSEMBLY.

    pp-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l} → TR (Pd op N) k e → MJ.Jc N k e → T (shownᵇ e) → ¬ Late′ N k → TR (Pd op N) k′ e′ → Part N k′ e′ → Put′ N k′ l
          → k ≺ k′ → φ′ N k ≺ l
    pp-at N x (Joining.val _) ()
    pp-at N x (Joining.step _) ()
    pp-at N x (Joining.opin _) ()
    pp-at N x (Joining.oend x₀ _) _ nl x′ pt pl lt = pp-end N x x₀ nl x′ pt pl lt
    pp-at N x (Joining.opass _ _) ()
    pp-at N x (Joining.lane xo _ yl _ wk) sh nl x′ pt pl lt =
      pp-lane N xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) sh (λ { refl _ → wk }) nl (mg-pre x x′ lt) pt pl lt
    pp-at N x (Joining.lend xo _ yl _ nh _) sh nl x′ pt pl lt =
      pp-lane N xo (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) sh (λ _ → nh) nl (mg-pre x x′ lt) pt pl lt
    pp-at N x (Joining.lpass _ _ _ _ _ _) ()
    pp-at N x (Joining.hand _ _ _ _ _) ()
    pp-at N x (Joining.left _ _ _ _ _) ()
    pp-at N x (Joining.run () _)
    pp-at N x (Joining.rend () _ _)
    pp-at N x (Joining.rpass () _ _)
    pp-at N x (Joining.rhand () _)

    j-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l} → TR (Pd op N) k e → T (shownᵇ e) → ¬ Late′ N k → TR (Pd op N) k′ e′ → Put′ N k′ l
               → k ≺ k′ → φ′ N k ≺ l
    j-put-past N x sh nl x′ pl lt = pp-at N x (j→ x) sh nl x′ (part (j→ x′)) pl lt
