{-# OPTIONS --safe --guardedness #-}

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
open import denotation.Laws.Modulus using (≺-≼-≺)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; shownᵇ; _⊕ˡ_; ord-down; ord-ext)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out; flat-ap; img-row; ahead-back)
open import simultaneous.MergeParts using (below-mark)
open import simultaneous.PosDown using (as-ah; tw-ah)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.JoinGenRest using (module JoinGenRest)

module JoinGenPast {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenPast (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Clear; module Clear; module SrcClear; lput-x; SFair; lZs; clear-hand; end-nl; lp-row; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; hand-put; obase; outer-fair; lanes-fair)
    open JoinGenRest.GenRest n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Rests; module Ordered)

    module By (Rs : Rests) where
      open Ordered Rs using (φL; lane-img; hand-img; sameL; not-hand; handAt; mark-put; LPut; lput; sh-un)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      ----------------------------------------------------------------------
      -- AGAINST A FAIR ROW.

      -- A lane's put past a row fair to the lane before it.
      pp-fair : ∀ {q a k e₀ l k₁} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Put′ k l
              → SFair xo asRow k₁ (φ′ k₁) → k₁ ≺ k → φ′ k₁ ≺ l
      pp-fair {k = k} {l = l} {k₁ = k₁} xo y ly pl F lt = go (lput xo y ly pl)
        where
          go : LPut xo k l → φ′ k₁ ≺ l
          go (l′ , pu , x , refl) =
            ≺-≼-≺ {φ′ k₁} {l′} {l′ ⊕ [ x ]}
              (proj₁ (ahead-back (as-ah (RL′.put-ahead (RC xo) {k₁} {φ′ k₁} F {k} {_} {l′} (rt-tab xo y) pu)) lt))
              (⊑-≼ {l′} {l′ ⊕ [ x ]} ([ x ] , refl))

      -- A hand-off's put past a row fair to its lane before it: the row
      -- ordered against the lane's end, one label down.
      pp-hand-fair : ∀ {q a c y l} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c → Hand c
                   → Put′ (c ⊕ [ ix 0 ]) l → SFair xo asRow y (φ′ y) → y ≺ (c ⊕ [ ix 0 ]) → φ′ y ≺ l
      pp-hand-fair {c = c} {y} xo yc lc h pl F lt =
        subst (φ′ y ≺_) (trans (sym (hand-img xo yc h)) (sym (hand-put (handAt xo yc lc h) pl)))
          (Equivalence.to (proj₁ (ord-down {asRow} {y} {φ′ y} {c} {φL (RC xo) c} (ix 0 ∷ []) (lZs (RC xo) c ++ ix 0 ∷ [])
             (RL′.twin (RC xo) F (rt-tab xo yc) tt (end-nl xo yc lc)))) lt)

      -- A source end fair to every lane: no marker of a value.
      end-fair : ∀ {c q a} → TR (Pd op) c end → oM c end → ¬ Late′ c → (xo : oM q (out a)) → SFair xo asRow c (φ′ c)
      end-fair x x₀ nl xo = outer-fair xo (obase x tt nl (inj₁ (_ , x₀ , λ ())))

      ----------------------------------------------------------------------
      -- PAST A SOURCE'S END.

      -- A source put past a source end's image, as the source puts it.
      pp-end-src : ∀ {c k′ l} → oM c end → SrcPut k′ l → c ≺ k′ → φ′ c ≺ l
      pp-end-src {c} x₀ (l′ , xs , pu , refl , e* , y*) lt =
        subst₂ _≺_ (sym (trans (mg-φ-src x₀ (λ ()) tt) (srcAt-ˡ (RO.φ c)))) (sym (srcAt-ˡ l′))
          (ord-ext (srcZs (RO.φ c)) (srcZs l′) (flat-ap (Out.rel Os) (proj₂ (img-row (Out.rel Os) x₀ tt)) y* pl) pl)
        where
          pl : RO.φ c ≺ l′
          pl = SR.put-past x₀ tt (nl-ev RO.corr x₀ (λ ())) xs (pu , e* , y*) lt

      pp-end : ∀ {c k′ e′ l} → TR (Pd op) c end → oM c end → ¬ Late′ c → TR (Pd op) k′ e′ → Part k′ e′ → Put′ k′ l → c ≺ k′ → φ′ c ≺ l
      pp-end x x₀ nl x′ (pmark xo) pl lt                = ⊥-elim (mark-put xo pl)
      pp-end x x₀ nl x′ (psrc xs _ _) pl lt             = pp-end-src x₀ (src-put xs pl) lt
      pp-end x x₀ nl x′ (plane xo y ly _ _) pl lt       = pp-fair xo y ly pl (end-fair x x₀ nl xo) lt
      pp-end x x₀ nl x′ (phand xo yc lc _ _ h) pl lt    = pp-hand-fair xo yc lc h pl (end-fair x x₀ nl xo) lt

      ----------------------------------------------------------------------
      -- PAST A LANE'S SHOWN ROW.

      -- A source put past a lane's row before it, fair to the lane.
      pp-lane-src : ∀ {q a k e₀ k′ l} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k → Unpinned e₀
                  → ¬ RL (RC xo) k → SrcPut k′ l → k ≺ k′ → φ′ k ≺ l
      pp-lane-src {k = k} xo y ly un nlL (l′ , xs , pu , refl , _) lt =
        subst₂ _≺_ (sym (lane-img xo y ly)) (sym (srcAt-ˡ l′)) (ord-ext (lZs (RC xo) k) [] (proj₂ ab) (proj₁ ab))
        where
          ab : (φL (RC xo) k ≺ (l′ ⊕ˡ srcZs l′)) × ¬ φL (RC xo) k ⊑ (l′ ⊕ˡ srcZs l′)
          ab = ahead-back (RL′.twin (RC xo)
                 (SrcClear.puts (SO.src-clear xo) [] (srcZs l′) xs (λ ()) pu)
                 (rt-tab xo y) un nlL) lt

      -- A lane's put past its own row before it, as the lane puts it.
      pp-lane-own : ∀ {q a k e₀ k′ e₀′ l} (xo : oM q (out a)) → RT xo k e₀ → RS xo ≺ k
                  → T (shownᵇ e₀) → ¬ RL (RC xo) k → RT xo k′ e₀′ → RS xo ≺ k′ → Put′ k′ l → k ≺ k′ → φ′ k ≺ l
      pp-lane-own {k = k} {l = l} xo y ly sh nlL y′ ly′ pl lt = go (lane-put→ xo y′ ly′ pl)
        where
          go : lPut (RC xo) _ l → φ′ k ≺ l
          go ((l′ , pu , _ , ex , e* , yr , _ , _) , _ , _) = subst (_≺ l) (sym (lane-img xo y ly)) (by ex)
            where
              pl′ : φL (RC xo) k ≺ l′
              pl′ = RL′.put-past (RC xo) (rt-tab xo y) sh nlL (rt-tab xo y′) (pu , e* , yr) lt
              na : ¬ φL (RC xo) k ⊑ l′
              na = flat-ap (Out.rel (LaneRec.lane (RC xo))) (proj₂ (img-row (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo y) sh)) yr pl′
              at : ∀ {x} → l ≡ l′ ⊕ [ x ] → (φL (RC xo) k ⊕ˡ lZs (RC xo) k) ≺ l
              at {x} eq = subst ((φL (RC xo) k ⊕ˡ lZs (RC xo) k) ≺_) (sym eq) (ord-ext (lZs (RC xo) k) (x ∷ []) na pl′)
              by : ∀ {x x′} → l ≡ l′ ⊕ [ x ] ⊎ l ≡ l′ ⊕ [ x′ ] → (φL (RC xo) k ⊕ˡ lZs (RC xo) k) ≺ l
              by (inj₁ eq) = at eq
              by (inj₂ eq) = at eq

      -- Another lane's put past a lane's row before it: one lane fair to
      -- the other.
      pp-lanes : ∀ {q a k e q′ a′ k′ e₀′ l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → T (shownᵇ e)
               → (e ≡ end → ¬ Hand k) → ¬ Late′ k → (xo′ : oM q′ (out a′)) → RT xo′ k′ e₀′ → RS xo′ ≺ k′ → Put′ k′ l
               → ¬ q′ ≡ q → k ≺ k′ → φ′ k ≺ l
      pp-lanes {k = k} {l = l} xo y ly sh nh nl xo′ y′ ly′ pl ne lt = go (lanes-fair xo′ xo (λ e → ne (sym e)))
        where
          go : Clear xo (RS xo′) (laneX (RS* xo′)) ⊎ Clear xo′ (RS xo) (laneX (RS* xo)) → φ′ k ≺ l
          go (inj₁ C) = pp-fair xo′ y′ ly′ pl (lp-row xo (Clear.lane C) y ly (λ _ → refl) (sh-un sh) nl (kept-row xo y nh)) lt
          go (inj₂ C) = subst (_≺ l) (sym (lane-img xo y ly)) (ord-ext (lZs (RC xo) k) [] (proj₂ ab) (proj₁ ab))
            where
              ab : (φL (RC xo) k ≺ l) × ¬ φL (RC xo) k ⊑ l
              ab = ahead-back (RL′.twin (RC xo) (lp-put xo′ (Clear.lane C) y′ ly′ pl (kept-put xo′ y′ ly′ pl))
                     (rt-tab xo y) (sh-un sh) (lane-nl xo y ly nl)) lt

      -- A hand-off's put past its own lane's row before it: the lane maps
      -- the row before its end, apart from it.
      pp-hand-own : ∀ {q a k e c l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → T (shownᵇ e)
                  → (e ≡ end → ¬ Hand k) → ¬ RL (RC xo) k → RT xo c end → RS xo ≺ c → Hand c → Put′ (c ⊕ [ ix 0 ]) l
                  → k ≺ (c ⊕ [ ix 0 ]) → φ′ k ≺ l
      pp-hand-own {k = k} {c = c} {l} xo y ly sh nh nlL yc lc h pl lt = go (below-mark lt)
        where
          go : k ≺ c ⊎ k ≡ c → φ′ k ≺ l
          go (inj₂ eq) = ⊥-elim (not-hand xo y nh yc h (sym eq))
          go (inj₁ kc) =
            subst₂ _≺_ (sym (lane-img xo y ly)) (trans (sym (hand-img xo yc h)) (sym (hand-put (handAt xo yc lc h) pl)))
              (ord-ext (lZs (RC xo) k) (lZs (RC xo) c ++ ix 0 ∷ []) na mo)
            where
              mo : φL (RC xo) k ≺ φL (RC xo) c
              mo = Corr.mono (Rel.corr (Out.rel (LaneRec.lane (RC xo)))) (rt-tab xo y) (rt-tab xo yc) (sh-un sh) tt nlL
                     (end-nl xo yc lc) kc
              na : ¬ φL (RC xo) k ⊑ φL (RC xo) c
              na = flat-ap (Out.rel (LaneRec.lane (RC xo))) (proj₂ (img-row (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo y) sh))
                     (proj₂ (img-row (Out.rel (LaneRec.lane (RC xo))) (rt-tab xo yc) tt)) mo

      -- Another lane's hand-off's put past a lane's row before it: the
      -- hand-off fair to the row's lane, or the row to the hand-off's.
      pp-hand-lanes : ∀ {q a k e q′ a′ c l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → T (shownᵇ e)
                    → (e ≡ end → ¬ Hand k) → ¬ Late′ k → (xo′ : oM q′ (out a′)) → RT xo′ c end → RS xo′ ≺ c → Hand c
                    → Put′ (c ⊕ [ ix 0 ]) l → ¬ q′ ≡ q → k ≺ (c ⊕ [ ix 0 ]) → φ′ k ≺ l
      pp-hand-lanes {k = k} {c = c} {l} xo y ly sh nh nl xo′ yc lc h pl ne lt = go (lanes-fair xo xo′ ne)
        where
          go : Clear xo′ (RS xo) (laneX (RS* xo)) ⊎ Clear xo (RS xo′) (laneX (RS* xo′)) → φ′ k ≺ l
          go (inj₂ C) = pp-hand-fair xo′ yc lc h pl (lp-row xo (Clear.lane C) y ly (λ _ → refl) (sh-un sh) nl (kept-row xo y nh)) lt
          go (inj₁ C) =
            subst₂ _≺_ (sym (lane-img xo y ly)) (sym (hand-put (handAt xo′ yc lc h) pl)) (ord-ext (lZs (RC xo) k) [] (proj₂ ab) (proj₁ ab))
            where
              ab : (φL (RC xo) k ≺ φ′ (c ⊕ [ ix 0 ])) × ¬ φL (RC xo) k ⊑ φ′ (c ⊕ [ ix 0 ])
              ab = ahead-back (tw-ah (RL′.twin (RC xo) (clear-hand xo′ C yc lc h) (rt-tab xo y) (sh-un sh) (lane-nl xo y ly nl))) lt

      pp-lane : ∀ {q a k e k′ e′ l} (xo : oM q (out a)) → RT xo k e → RS xo ≺ k → T (shownᵇ e)
              → (e ≡ end → ¬ Hand k) → ¬ Late′ k → Part k′ e′ → Put′ k′ l → k ≺ k′ → φ′ k ≺ l
      pp-lane xo y ly sh nh nl (pmark xo′) pl lt   = ⊥-elim (mark-put xo′ pl)
      pp-lane xo y ly sh nh nl (psrc xs _ _) pl lt = pp-lane-src xo y ly (sh-un sh) (lane-nl xo y ly nl) (src-put xs pl) lt
      pp-lane {q} xo y ly sh nh nl (plane {q = q′} xo′ y′ ly′ _ _) pl lt =
        dec (q′ ≟ᵖ q)
          (λ e₁ → pp-lane-own xo y ly sh (lane-nl xo y ly nl) (proj₁ (sameL xo xo′ e₁ y′)) (proj₂ (sameL xo xo′ e₁ y′)) pl lt)
          (λ ne → pp-lanes xo y ly sh nh nl xo′ y′ ly′ pl ne lt)
      pp-lane {q} xo y ly sh nh nl (phand {q = q′} xo′ yc lc _ _ h) pl lt =
        dec (q′ ≟ᵖ q)
          (λ e₁ → pp-hand-own xo y ly sh nh (lane-nl xo y ly nl) (proj₁ (sameL xo xo′ e₁ yc)) (proj₂ (sameL xo xo′ e₁ yc)) h
                    pl lt)
          (λ ne → pp-hand-lanes xo y ly sh nh nl xo′ yc lc h pl ne lt)

      ----------------------------------------------------------------------
      -- THE ASSEMBLY.

      pp-at : ∀ {k e k′ e′ l} → TR (Pd op) k e → MJ.Jc k e → T (shownᵇ e) → ¬ Late′ k → TR (Pd op) k′ e′ → Part k′ e′ → Put′ k′ l
            → k ≺ k′ → φ′ k ≺ l
      pp-at x (Joining.val _) ()
      pp-at x (Joining.step _) ()
      pp-at x (Joining.opin _) ()
      pp-at x (Joining.oend x₀ _) _ nl x′ pt pl lt = pp-end x x₀ nl x′ pt pl lt
      pp-at x (Joining.opass _ _) ()
      pp-at x (Joining.lane xo _ yl _ wk) sh nl x′ pt pl lt =
        pp-lane xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) sh (λ { refl _ → wk }) nl pt pl lt
      pp-at x (Joining.lend xo _ yl _ nh _) sh nl x′ pt pl lt =
        pp-lane xo (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) sh (λ _ → nh) nl pt pl lt
      pp-at x (Joining.lpass _ _ _ _ _ _) ()
      pp-at x (Joining.hand _ _ _ _ _) ()
      pp-at x (Joining.left _ _ _ _ _) ()
      pp-at x (Joining.run () _)
      pp-at x (Joining.rend () _ _)
      pp-at x (Joining.rpass () _ _)
      pp-at x (Joining.rhand () _)

      j-put-past : ∀ {k e k′ e′ l} → TR (Pd op) k e → T (shownᵇ e) → ¬ Late′ k → TR (Pd op) k′ e′ → Put′ k′ l
                 → k ≺ k′ → φ′ k ≺ l
      j-put-past x sh nl x′ pl lt = pp-at x (j→ x) sh nl x′ (part (j→ x′)) pl lt
