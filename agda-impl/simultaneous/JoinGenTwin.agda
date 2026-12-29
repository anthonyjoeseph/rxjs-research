{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S PUT AND A LIVE ROW LIE ASIDE AS THEIR IMAGES DO
-- (`GenTwin.j-put-twin`), for a put whose row is not itself live.
--
-- Two rows of one part are the part's own: the source's put against its
-- live row, a lane's against its own row or its own end, a hand-off
-- lying one label under that.  Two of different parts are one part's
-- fact about a row or a put fair to it, whichever of the two is seen by
-- the nephew.  A hand-off's put is its image, the twin of every row.

module simultaneous.JoinGenTwin where

open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; _≺_; out; skip; end; pin; module Joining)
open import denotation.Laws.Worlds using (⊕-assoc; ⊕-identityʳ; _⊑_)
open import quickcheck.Tabled using (Table)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; _⊕ˡ_; Ahead)
open import simultaneous.TableDen using (Admits; Aligned; tab-func)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out)
open import simultaneous.PosDown using (Aside; as-ext; tw-as)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.JoinGenRest using (module JoinGenRest)

module JoinGenTwin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenTwin (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                 (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                 (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; module By; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Clear; module Clear; module SrcClear; lput-x; SFair; lZs; clear-hand; end-nl; lp-row; lp-put; kept-row; kept-put;
      srcZs; srcAt-ˡ; SrcPut; src-put; hand-put; obase; outer-fair; lanes-fair; Base; base; hand-twin)
    open JoinGenRest.GenRest n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO using (Rests; module Ordered)

    module By (Rs : Rests) where
      open Ordered Rs using (φL; lane-img; hand-img; sameL; handAt; mark-put; lput; lane-ah)
      module SO = MergeParts.SeatOrdOf.SeatOrd SO
      module SR = RestAt (Out.rest Os)
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

      -- No row of the joiner lies over another.
      off : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → ¬ k ≡ k′ → ¬ k ⊑ k′
      off {k = k} x x′ ne ([] , eq)       = ne (sym (trans eq (⊕-identityʳ k)))
      off x x′ ne (_ ∷ _ , refl)      = pd-flat {op} x x′

      ah-as : ∀ {k l y y*} → ¬ k ⊑ y → Ahead k l y y* → Aside k l y y*
      ah-as na (o , a , b , c) = o , na , c , a , b

      -- A source's put row, not live in the joiner, is not live there.
      own-src : ∀ {k} → oM k skip → ¬ Own (TR (Pd op)) Late′ k → ¬ Own oM RO.Late k
      own-src x₀ nw (e , x , un , nl) = nw (_ , j← (Joining.step x₀) tt , tt , λ l → nl (src-late→ x₀ l))

      -- A lane's put row neither.
      own-lane : ∀ {q a k e e₀ l} (xo : oM q (out a)) → TR (Pd op) k e → RT xo k e₀ → RS xo ≺ k → (¬ e₀ ≡ end → e₀ ≡ e)
               → lPut (RC xo) k l → ¬ Own (TR (Pd op)) Late′ k → ¬ Own (TR (LaneRec.tab (RC xo))) (RL (RC xo)) k
      own-lane xo x y ly ee (_ , _ , sp) nw (e₁ , y₁ , un₁ , nl₁) = by (sp y₁) (tab-func n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo)) (rt-tab xo y) y₁)
        where
          by : e₁ ≡ skip ⊎ (Σ Pos λ r → e₁ ≡ pin r) → _ ≡ e₁ → ⊥
          by (inj₂ (_ , refl)) _ = un₁
          by (inj₁ refl) refl    = nw (_ , x , subst Unpinned (ee (λ ())) tt , λ l → nl₁ (lane-late→ xo y ly l))

      module Row {k k′ e′} (x′ : TR (Pd op) k′ e′) (un′ : Unpinned e′) (nl′ : ¬ Late′ k′) (nk : ¬ k ⊑ k′) where

        -- A put ahead of a lane's row, or of its end handed off.
        lane-aside : ∀ {l q a e₀} (xo : oM q (out a)) → RT xo k′ e₀ → RS xo ≺ k′ → Ahead k l k′ (φL (RC xo) k′) → Aside k l k′ (φ′ k′)
        lane-aside {l} xo y ly ah =
          subst (Aside k l k′) (sym (lane-img xo y ly)) (as-ext {k} {l} {k′} {φL (RC xo) k′} [] [] [] (lZs (RC xo) k′) (ah-as {k} {l} {k′} nk ah))

        lane-aside′ : ∀ {l l′ x q a e₀} (xo : oM q (out a)) → RT xo k′ e₀ → RS xo ≺ k′ → l ≡ l′ ⊕ [ x ] → Aside k l′ k′ (φL (RC xo) k′) → Aside k l k′ (φ′ k′)
        lane-aside′ {l′ = l′} {x} xo y ly refl as =
          subst (Aside k (l′ ⊕ [ x ]) k′) (sym (lane-img xo y ly)) (as-ext {k} {l′} {k′} {φL (RC xo) k′} [] (x ∷ []) [] (lZs (RC xo) k′) as)

      module Hand′ {k q a c} (xo : oM q (out a)) (y : RT xo c end) (h : Hand c) where

        hand-aside : ∀ {l} us → Aside k l c (φL (RC xo) c) → Aside k (l ⊕ˡ us) (c ⊕ [ ix 0 ]) (φ′ (c ⊕ [ ix 0 ]))
        hand-aside {l} us as =
          subst (Aside k (l ⊕ˡ us) (c ⊕ [ ix 0 ])) (sym (hand-img xo y h))
            (as-ext {k} {l} {c} {φL (RC xo) c} [] us (ix 0 ∷ []) (lZs (RC xo) c ++ ix 0 ∷ []) as)

        up : ¬ k ⊑ (c ⊕ [ ix 0 ]) → ¬ k ⊑ c
        up na (zs , eq) = na (zs ++ ix 0 ∷ [] , trans (cong (_⊕ [ ix 0 ]) eq) (⊕-assoc k zs (ix 0 ∷ [])))

      module Put {k e l k′ e′} (x : TR (Pd op) k e) (nw : ¬ Own (TR (Pd op)) Late′ k) (pl : Put′ k l)
                 (x′ : TR (Pd op) k′ e′) (un′ : Unpinned e′) (nl′ : ¬ Late′ k′) where

        ne : ¬ k ≡ k′
        ne refl = nw (_ , x′ , un′ , nl′)

        nk : ¬ k ⊑ k′
        nk = off x x′ ne

        open Row {k} x′ un′ nl′ nk

        -- The source's put.
        src-base : SrcPut k l → Base k′ → Aside k l k′ (φ′ k′)
        src-base (l′ , x₀ , pu , refl , _) (base b e₀ x₁ u₁ nl₁ zs zs* at img kd) =
          subst₂ (λ z w → Aside k z k′ w) (sym (srcAt-ˡ l′)) (sym img)
            (subst (λ w → Aside k (l′ ⊕ˡ srcZs l′) w (RO.φ b ⊕ˡ zs*)) (sym at)
              (as-ext {k} {l′} {b} {RO.φ b} [] (srcZs l′) zs zs* (SR.put-twin x₀ (own-src x₀ nw) pu x₁ u₁ nl₁)))

        src-ah : ∀ {q a c e₀} (xo : oM q (out a)) → SrcPut k l → RT xo c e₀ → Unpinned e₀ → ¬ RL (RC xo) c → Ahead k l c (φL (RC xo) c)
        src-ah {c = c} xo (l′ , x₀ , pu , refl , _) y un nl =
          subst (λ z → Ahead k z c (φL (RC xo) c)) (sym (srcAt-ˡ l′))
            (RL′.twin (RC xo) (SrcClear.puts (SO.src-clear xo) [] (srcZs l′) x₀ (λ ()) pu) (rt-tab xo y) un nl)

        src : SrcPut k l → Part k′ e′ → Aside k l k′ (φ′ k′)
        src sp (pmark xo)            = src-base sp (obase x′ un′ nl′ (inj₂ (_ , _ , xo , refl)))
        src sp (psrc x₁ ne₁ _)       = src-base sp (obase x′ un′ nl′ (inj₁ (_ , x₁ , ne₁)))
        src sp (plane xo y ly ee _)  = lane-aside xo y ly (src-ah xo sp y (unp₀ ee un′) (lane-nl xo y ly nl′))
        src sp (phand {c = c} xo y ly _ _ h) =
          Hand′.hand-aside xo y h [] (ah-as {k} {l} {c} (Hand′.up xo y h nk) (src-ah xo sp y tt (end-nl xo y ly)))

        -- A lane's.
        module Of {q a e₀} (xo : oM q (out a)) (y : RT xo k e₀) (ly : RS xo ≺ k) (ee : ¬ e₀ ≡ end → e₀ ≡ e) where

          lp = lput xo y ly pl

          past : SFair xo asRow k′ (φ′ k′) → Aside k l k′ (φ′ k′)
          past F = lane-ah xo F y lp

          own : ∀ {c e₁} → RT xo c e₁ → Unpinned e₁ → ¬ RL (RC xo) c → Aside k (proj₁ lp) c (φL (RC xo) c)
          own yc un nl = RL′.put-twin (RC xo) (rt-tab xo y) (own-lane xo x y ly ee (lane-put→ xo y ly pl) nw)
                           (proj₁ (proj₂ lp)) (rt-tab xo yc) un nl

          seen : ∀ {q′ a′ c e₁} (xo′ : oM q′ (out a′)) → Clear xo (RS xo′) (laneX (RS* xo′)) → RT xo′ c e₁ → Unpinned e₁ → ¬ RL (RC xo′) c
               → Ahead k l c (φL (RC xo′) c)
          seen xo′ C yc un nl = RL′.twin (RC xo′) (lp-put xo (Clear.lane C) y ly pl (kept-put xo y ly pl)) (rt-tab xo′ yc) un nl

          lane : Part k′ e′ → Aside k l k′ (φ′ k′)
          lane (pmark xo′)              = past (outer-fair xo (obase x′ un′ nl′ (inj₂ (_ , _ , xo′ , refl))))
          lane (psrc x₁ ne₁ _)          = past (outer-fair xo (obase x′ un′ nl′ (inj₁ (_ , x₁ , ne₁))))
          lane (plane {q′} xo′ y′ ly′ ee′ nh′) = dec (q′ ≟ᵖ q) sibling nephew
            where
              sibling : q′ ≡ q → Aside k l k′ (φ′ k′)
              sibling eq = let (y₁ , ly₁) = sameL xo xo′ eq y′ in
                lane-aside′ xo y₁ ly₁ (proj₂ (proj₂ (proj₂ lp))) (own y₁ (unp₀ ee′ un′) (lane-nl xo y₁ ly₁ nl′))
              nephew : ¬ q′ ≡ q → Aside k l k′ (φ′ k′)
              nephew nq = [ (λ C → past (lp-row xo′ (Clear.lane C) y′ ly′ ee′ un′ nl′ (kept-row xo′ y′ nh′)))
                         , (λ C → lane-aside xo′ y′ ly′ (seen xo′ C y′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))) ]′ (lanes-fair xo xo′ nq)
          lane (phand {q′} {c = c} xo′ y′ ly′ _ _ h) = dec (q′ ≟ᵖ q) sibling nephew
            where
              sibling : q′ ≡ q → Aside k l k′ (φ′ k′)
              sibling eq = let (y₁ , ly₁) = sameL xo xo′ eq y′ in
                subst (λ z → Aside k z k′ (φ′ k′)) (sym (proj₂ (proj₂ (proj₂ lp))))
                  (Hand′.hand-aside xo y₁ h (proj₁ (proj₂ (proj₂ lp)) ∷ []) (own y₁ tt (end-nl xo y₁ ly₁)))
              nephew : ¬ q′ ≡ q → Aside k l k′ (φ′ k′)
              nephew nq = [ (λ C → past (clear-hand xo′ C y′ ly′ h))
                         , (λ C → Hand′.hand-aside xo′ y′ h [] (ah-as {k} {l} {c} (Hand′.up xo′ y′ h nk) (seen xo′ C y′ tt (end-nl xo′ y′ ly′)))) ]′ (lanes-fair xo xo′ nq)

        put : Part k e → Aside k l k′ (φ′ k′)
        put (pmark xo)            = ⊥-elim (mark-put xo pl)
        put (psrc x₀ _ _)         = src (src-put x₀ pl) (part (j→ x′))
        put (plane xo y ly ee _)  = Of.lane xo y ly ee (part (j→ x′))
        put (phand xo y ly _ _ h) =
          subst (λ z → Aside k z k′ (φ′ k′)) (sym (hand-put (handAt xo y ly h) pl)) (tw-as {k} {φ′ k} {k′} {φ′ k′} (hand-twin (handAt xo y ly h) x′ un′ nl′ (λ eq → ne (sym eq))))

      j-put-twin : ∀ {k e l k′ e′} → TR (Pd op) k e → ¬ Own (TR (Pd op)) Late′ k → Put′ k l
                 → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → Aside k l k′ (φ′ k′)
      j-put-twin x nw pl x′ un′ nl′ = Put.put x nw pl x′ un′ nl′ (part (j→ x))
