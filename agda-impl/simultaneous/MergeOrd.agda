{-# OPTIONS --safe --guardedness #-}

module simultaneous.MergeOrd where

open import Data.List using ([]; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Laws.Worlds using (module InvAt; ⊕-identityʳ; ⊑-≼)
open import denotation.Laws.Worlds using (inside-⊑)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.PosUnder using (ix0-first)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-ext; ≼-trans; ≼-≺-≺; ≺-≼-≺; ≺-irrefl; ≺-absurd; ≼-or-≻)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; Rel; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.InsideInst using (inside-inst)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TablePos using (asRow; Ren; inst-ˡ; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (tab-at; Admits; Aligned)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (EnvR; Heard; heard-in; lw; lw*; maps; Out; RestAt)
open import simultaneous.LaneEndSched using (laneX; readerR)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import denotation.Up using (up)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (dec; pin-skip; work←; ⇔-subst; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.CorrPlace using (module PlaceBy)

-- Past a position and not its first child: past that child.
mark≺ : ∀ {j z} → j ≺ z → ¬ z ≡ j ⊕ [ ix 0 ] → (j ⊕ [ ix 0 ]) ≺ z
mark≺ {j} {z} lt ne with ⊑? (j ⊕ [ ix 0 ]) z
... | no nu              = ix0-first lt nu
... | yes ([] , eq)      = ⊥-elim (ne (trans eq (⊕-identityʳ (j ⊕ [ ix 0 ]))))
... | yes (l ∷ ys , eq)  = subst ((j ⊕ [ ix 0 ]) ≺_) (sym eq) (≺-ext (j ⊕ [ ix 0 ]) ys)

-- A JOINER'S CORRESPONDENCE (`SeatOrdBy.Fields.j-corr`), ASSEMBLED, over
-- any seating of its lanes.  One part's rows carry their
-- part's correspondence over field by field, across parts as
-- `MergeParts` orders them.  A lane row placed by its lane leading its instant
-- is placed in the merge's by the least merge row of that instant
-- (`place-lead`, over `least-tr`).
--
-- A lane's row past the lane's end is placed by the lane's own
-- correspondence, whose pins hold past its end; an elaborated lane row
-- past the lane's end shares its instant with that end (`place-past-end`).
private
  -- What precedes a position precedes everything under it.
  ≼-ˡ : ∀ a b zs → a ≼ b → a ≼ (b ⊕ˡ zs)
  ≼-ˡ a b zs le = ≼-trans {a} {b} {b ⊕ˡ zs} le (⊑-≼ (⊑-⊕ˡ b zs))

module MergeOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- A JOINER'S CORRESPONDENCE, ASSEMBLED over its seating, given where
  -- its end is decided as its image's.
  module SeatOrdBy (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg)
                   (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)
    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J SO
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr; lane-pin-fair; lane-pin-row)
    private module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))

    -- A join's lane row, as its lane's.
    lrt : ∀ {q a k e} (xo : oM q (out a)) → Lane q a k e → RT xo k e
    lrt xo yl = proj₁ (lane→ xo yl)

    lst : ∀ {q a k e} (xo : oM q (out a)) (yl : Lane q a k e) → RS xo ≺ k
    lst xo yl = proj₂ (lane→ xo yl)

    ----------------------------------------------------------------------
    -- A LANE'S PIN AGAINST THE OTHER LANES.  One queued under the pin's
    -- lane subscribes past an end of it, and no pin connects past an end
    -- of its lane; what is seen from the lane its record bounds.

    -- No pin of a lane connects past an end of it.
    end-pin : ∀ {q a c k r} (xo : oM q (out a)) → RT xo c end → RT xo k (pin r) → c ≺ r → ⊥
    end-pin {c = c} {k} {r} xo yc yk lt = by (≼-or-≻ k c)
      where
        I = tab-at n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo))
        by : k ≼ c ⊎ c ≺ k → ⊥
        by (inj₁ le) = ≺-irrefl {c} (≺-≼-≺ {c} {r} {c} lt (≼-trans {r} {k} {c} (⊑-≼ (inside-⊑ r k (proj₂ (InvAt.pinned I (rt-tab xo yk))))) le))
        by (inj₂ gt) with InvAt.quiet I (rt-tab xo yc) (rt-tab xo yk) gt
        ... | _ , refl , rc = ≺-absurd {c} {r} lt rc

    -- A queued lane is subscribed after the lane it waited on is.
    behind-after : ∀ {q a q₁ a₁} {xo : oM q (out a)} {xo₁ : oM q₁ (out a₁)} → Behind xo xo₁ → laneX (RS* xo₁) ≼ laneX (RS* xo)
    behind-after {xo₁ = xo₁} (mkBehind c yc lc _ _ ls* e*) =
      subst (laneX (RS* xo₁) ≼_) (sym (trans e* (lφ-ext (RC xo₁) c (ix 1 ∷ ls*))))
        (≼-ˡ (laneX (RS* xo₁)) (Rel.φ (Out.rel (LaneRec.lane (RC xo₁))) c) (sub (readerR (LaneRec.stE (RC xo₁))) ∷ (proj₁ (lzs-sub (RC xo₁) c) ++ (ix 1 ∷ ls*)))
          (Rel.after-φ (Out.rel (LaneRec.lane (RC xo₁))) (rt-tab xo₁ yc) tt (end-nl xo₁ yc lc)))

    -- So past the image of an end of whichever it is queued under.
    under-end : ∀ {q a q₀ a₀} {xo₀ : oM q₀ (out a₀)} {xo : oM q (out a)} → Under xo₀ xo
              → Σ Pos λ c → RT xo c end × RS xo ≺ c × Rel.φ (Out.rel (LaneRec.lane (RC xo))) c ≼ laneX (RS* xo₀)
    under-end {xo = xo} (under₁ (mkBehind c yc lc _ _ ls* e*)) =
      c , yc , lc , subst (φc ≼_) (sym (trans e* (lφ-ext (RC xo) c (ix 1 ∷ ls*))))
        (⊑-≼ (⊑-⊕ˡ φc (sub (readerR (LaneRec.stE (RC xo))) ∷ (proj₁ (lzs-sub (RC xo) c) ++ (ix 1 ∷ ls*)))))
      where φc = Rel.φ (Out.rel (LaneRec.lane (RC xo))) c
    under-end {xo₀ = xo₀} {xo} (under⁺ {xo₁ = xo₁} B U) =
      let (c , yc , lc , le) = under-end U
      in c , yc , lc , ≼-trans {Rel.φ (Out.rel (LaneRec.lane (RC xo))) c} {laneX (RS* xo₁)} {laneX (RS* xo₀)} le (behind-after B)

    -- No lane queued under a pin's is imaged before the elaborated pin.
    under-pin : ∀ {q a k r l′ p′ q₀ a₀} (xo : oM q (out a)) → RT xo k (pin r)
              → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ → TR (LaneRec.tab* (RC xo)) l′ (pin p′)
              → {xo₀ : oM q₀ (out a₀)} → Under xo₀ xo → laneX (RS* xo₀) ≺ p′ → ⊥
    under-pin {p′ = p′} xo yk pu yr {xo₀} U lt =
      let (c , yc , lc , le) = under-end U
      in end-pin xo yc yk (RL′.pin-own (RC xo) (rt-tab xo yc) tt (end-nl xo yc lc) (rt-tab xo yk) pu yr
           (≼-≺-≺ {Rel.φ (Out.rel (LaneRec.lane (RC xo))) c} {laneX (RS* xo₀)} {p′} le lt))

    -- A lane's put of a pin, its record's.
    pin-put : ∀ {q a k r l p′} (xo : oM q (out a)) → RT xo k (pin r) → lPut (RC xo) k l → RT* xo l (pin p′)
            → Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′ × TR (LaneRec.tab* (RC xo)) l′ (pin p′)
    pin-put {k = k} {l = l} {p′} xo y ((l′ , pu , _ , _ , e* , yr , _ , pn) , _) y* = l′ , pu , subst (TR (LaneRec.tab* (RC xo)) l′) e≡ yr
      where
        w = pn (rt-tab xo y)
        yr′ : TR (LaneRec.tab* (RC xo)) l′ (pin (proj₁ w))
        yr′ = subst (TR (LaneRec.tab* (RC xo)) l′) (proj₁ (proj₂ w)) yr
        e≡ : e* ≡ pin p′
        e≡ = trans (proj₁ (proj₂ w))
          (InvAt.func (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC xo))) k′ c′)) {ρ*c} Dc (LaneRec.adm* (RC xo)))
            (subst (λ z → TR (ETab (RC xo)) z (pin (proj₁ w))) (sym (proj₂ (proj₂ w))) (lane-pin-row (RC xo) yr′)) (rt*-tab xo y*))

    -- A lane pin's connect bounds every other lane's value imaged before
    -- its elaborated pin.
    pin-past : ∀ {q a k r l p′ q₀ a₀ k₀ b} (xo : oM q (out a)) → RT xo k (pin r) → lPut (RC xo) k l
             → RT* xo l (pin p′) → (∀ {u u*} → SFair xo asRow u u* → u* ≺ p′ → u ≺ r)
             → (xo₀ : oM q₀ (out a₀)) → ¬ q₀ ≡ q → RT xo₀ k₀ (out b) → RS xo₀ ≺ k₀ → φ′ k₀ ≺ p′ → k₀ ≺ r
    pin-past {p′ = p′} {k₀ = k₀} xo y lp y* fc xo₀ ne y₀ ly₀ lt = [ seen , (λ U → ⊥-elim (queued U)) ]′ (SO.lanes-hang xo xo₀ ne)
      where
        R₀ = RC xo₀
        φ₀ = Rel.φ (Out.rel (LaneRec.lane R₀)) k₀
        nl₀ : ¬ RL R₀ k₀
        nl₀ = nl-ev (Rel.corr (Out.rel (LaneRec.lane R₀))) (rt-tab xo₀ y₀) (λ ())
        seen : Clear xo₀ (RS xo) (laneX (RS* xo)) → k₀ ≺ _
        seen C = fc (lp-lrow xo₀ (Clear.lane C) y₀ ly₀ tt nl₀ (kept-row xo₀ y₀ (λ ()))) lt
        queued : Under xo₀ xo → ⊥
        queued U = let (_ , pu , yr) = pin-put xo y lp y* in
          under-pin xo y pu yr U
            (≼-≺-≺ {laneX (RS* xo₀)} {φ₀} {p′} (Rel.after-φ (Out.rel (LaneRec.lane R₀)) (rt-tab xo₀ y₀) tt nl₀)
              (≼-≺-≺ {φ₀} {φ₀ ⊕ˡ lZs R₀ k₀} {p′} (⊑-≼ (⊑-⊕ˡ φ₀ (lZs R₀ k₀))) (subst (_≺ p′) (trans (lane-φ xo₀ y₀ ly₀) (lφ-ˡ R₀ k₀)) lt)))

    module Fields (done-src : ∀ {c} → oM c end → MJ.J.Done c ⇔ MJ*.J.Done (srcφ c))
                  (done-lane : ∀ {q a c} (xo : oM q (out a)) → RT xo c end → RS xo ≺ c
                             → MJ.J.Done c ⇔ MJ*.J.Done (lφ (RC xo) c)) where
      open Imaged done-src done-lane

      ----------------------------------------------------------------------
      -- THE FIELDS.  Each splits its row's join by pattern, never by a
      -- `with`: a `with` here abstracts over a context holding the
      -- elaborated tables.
      row-step : ∀ {k} (x₀ : oM k skip) → (CO.Imaged k skip × ¬ RO.Late k) ⊎ (_≡_ {A = Ev A} skip skip × RO.Late k × CO.PutAt k)
               → (MImaged k skip × ¬ Late′ k) ⊎ (_≡_ {A = Ev B} skip skip × Late′ k × MPutAt k)
      row-step x₀ (inj₁ (im , nl)) = inj₁ (img-step x₀ nl im , λ l → nl (src-late→ x₀ l))
      row-step x₀ (inj₂ (_ , lt , pa)) = inj₂ (refl , src-late← x₀ lt , putAt-src x₀ pa)

      row-lane : ∀ {q a k e} (xo : oM q (out a)) → Runs q → (y : RT xo k e) (ly : RS xo ≺ k) → ¬ Off q k → Work e → Unpinned e
               → (Corr.Imaged (lane-corr (RC xo)) k e × ¬ RL (RC xo) k) ⊎ (e ≡ skip × RL (RC xo) k × Corr.PutAt (lane-corr (RC xo)) k)
               → (MImaged k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × MPutAt k)
      row-lane xo r y ly nc w un (inj₁ (im , nl)) = inj₁ (img-lane xo r y ly un nl nc w im , λ l → nl (lane-late→ xo y ly l))
      row-lane xo r y ly nc w _ (inj₂ (eq , lt , pa)) = inj₂ (eq , lane-late← xo y ly lt , putAt-lane xo r y ly nc pa)

      row-j : ∀ {k e} → MJ.Jc k e → Unpinned e → (MImaged k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × MPutAt k)
      row-j (Joining.val xo) un                    = inj₁ (img-mark xo , mark-late xo)
      row-j (Joining.step x₀) un                   = row-step x₀ (CO.row→ x₀ tt)
      row-j (Joining.opin _) un                    = ⊥-elim un
      row-j (Joining.oend x₀ d) un                 = inj₁ (img-end x₀ d , end-late x₀)
      row-j (Joining.opass x₀ nd) un               = inj₁ (img-pass x₀ nd , end-late x₀)
      row-j (Joining.lane xo r yl nc w) un         =
        row-lane xo r (lrt xo yl) (lst xo yl) nc w un (Corr.row→ (lane-corr (RC xo)) (rt-tab xo (lrt xo yl)) un)
      row-j (Joining.lend xo r yl nc nh d) un      = inj₁ (img-lend xo r (lrt xo yl) (lst xo yl) nc nh d , lane-end-late xo (lrt xo yl) (lst xo yl))
      row-j (Joining.lpass xo r yl nc nh nd) un    = inj₁ (img-lpass xo r (lrt xo yl) (lst xo yl) nc nh nd , lane-end-late xo (lrt xo yl) (lst xo yl))
      row-j (Joining.hand xo r yl nc h) un         = inj₁ (img-hand xo r (lrt xo yl) (lst xo yl) nc h , hand-late xo (lrt xo yl) h)
      row-j (Joining.left _ _ _ _ _) un            = ⊥-elim un
      row-j (Joining.run () _) un
      row-j (Joining.rend () _ _) un
      row-j (Joining.rpass () _ _) un
      row-j (Joining.rhand () _) un

      row→′ : ∀ {k e} → TR (Pd op) k e → Unpinned e → (MImaged k e × ¬ Late′ k) ⊎ (e ≡ skip × Late′ k × MPutAt k)
      row→′ x un = row-j (j→ x) un

      late-lane : ∀ {q a k e} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → ¬ Off q k
                → e ≡ skip × Corr.PutAt (lane-corr (RC xo)) k → e ≡ skip × MPutAt k
      late-lane xo r y ly nc (eq , pa) = eq , putAt-lane xo r y ly nc pa

      late-j : ∀ {k e} → Late′ k → MJ.Jc k e → e ≡ skip × MPutAt k
      late-j l (Joining.val xo)    = ⊥-elim (mark-late xo l)
      late-j l (Joining.step x₀)   = refl , putAt-src x₀ (proj₂ (CO.late-put (src-late→ x₀ l) x₀))
      late-j l (Joining.opin x₀)   = ⊥-elim (pin-skip (proj₁ (CO.late-put (src-late→ x₀ l) x₀)))
      late-j l (Joining.oend x₀ _)  = ⊥-elim (end-late x₀ l)
      late-j l (Joining.opass x₀ _) = ⊥-elim (end-late x₀ l)
      late-j l (Joining.lane xo r yl nc _) =
        late-lane xo r (lrt xo yl) (lst xo yl) nc
          (Corr.late-put (lane-corr (RC xo)) (lane-late→ xo (lrt xo yl) (lst xo yl) l) (rt-tab xo (lrt xo yl)))
      late-j l (Joining.lend xo _ yl _ _ _)  = ⊥-elim (lane-end-late xo (lrt xo yl) (lst xo yl) l)
      late-j l (Joining.lpass xo _ yl _ _ _) = ⊥-elim (lane-end-late xo (lrt xo yl) (lst xo yl) l)
      late-j l (Joining.hand xo _ yl _ h)    = ⊥-elim (hand-late xo (lrt xo yl) h l)
      late-j l (Joining.left xo _ yl _ _) =
        ⊥-elim (pin-skip (proj₁ (Corr.late-put (lane-corr (RC xo)) (lane-late→ xo (lrt xo yl) (lst xo yl) l) (rt-tab xo (lrt xo yl)))))
      late-j l (Joining.run () _)
      late-j l (Joining.rend () _ _)
      late-j l (Joining.rpass () _ _)
      late-j l (Joining.rhand () _)

      late-put′ : ∀ {k e} → Late′ k → TR (Pd op) k e → e ≡ skip × MPutAt k
      late-put′ l x = late-j l (j→ x)

      -- A lane pin's connect bounds the values imaged before its elaborated
      -- pin: its own lane's as the lane says, any other's by the seating.
      bound-same : ∀ {q a r p′ a₀ k₀ b} (xo : oM q (out a)) (xo₀ : oM q (out a₀)) → a₀ ≡ a
                 → (∀ {k₀ b} → TR (LaneRec.tab (RC xo)) k₀ (out b) → lφ (RC xo) k₀ ≺ p′ → k₀ ≺ r)
                 → RT xo₀ k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ r
      bound-same {p′ = p′} xo xo₀ refl bd y₀ lt = bd (rt-tab xo y) (subst (_≺ p′) (lane-φ xo y (lane-past xo y)) lt)
        where y = rt-irr xo₀ xo y₀

      bound-at : ∀ {q a r p′ q₀ a₀ k₀ b} (xo : oM q (out a))
               → (∀ {k₀ b} → TR (LaneRec.tab (RC xo)) k₀ (out b) → lφ (RC xo) k₀ ≺ p′ → k₀ ≺ r)
               → q₀ ≡ q → (xo₀ : oM q₀ (out a₀)) → RT xo₀ k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ r
      bound-at xo bd refl xo₀ y₀ lt = bound-same xo xo₀ (o-func xo₀ xo) bd y₀ lt

      bound-j : ∀ {q a k r l p′ k₀ b} (xo : oM q (out a)) → RT xo k (pin r) → RS xo ≺ k → lPut (RC xo) k l
              → RT* xo l (pin p′) → (∀ {u u*} → SFair xo asRow u u* → u* ≺ p′ → u ≺ r)
              → (∀ {k₀ b} → TR (LaneRec.tab (RC xo)) k₀ (out b) → lφ (RC xo) k₀ ≺ p′ → k₀ ≺ r)
              → MJ.Jc k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ r
      bound-j {q} xo y ly pu y* fc bd (Joining.lane {q = q₀} xo₀ _ yl₀ _ _) lt =
        dec (q₀ ≟ᵖ q) (λ eq → bound-at xo bd eq xo₀ (lrt xo₀ yl₀) lt) (λ ne → pin-past xo y pu y* fc xo₀ ne (lrt xo₀ yl₀) (lst xo₀ yl₀) lt)
      bound-j xo y ly pu y* fc bd (Joining.run () _) lt

      pin-bound : ∀ {q a k r l p′} (xo : oM q (out a)) → RT xo k (pin r) → RS xo ≺ k → lPut (RC xo) k l
                → RT* xo l (pin p′) → (∀ {u u*} → SFair xo asRow u u* → u* ≺ p′ → u ≺ r)
                → (∀ {k₀ b} → TR (LaneRec.tab (RC xo)) k₀ (out b) → lφ (RC xo) k₀ ≺ p′ → k₀ ≺ r)
                → ∀ {k₀ b} → TR (Pd op) k₀ (out b) → φ′ k₀ ≺ p′ → k₀ ≺ r
      pin-bound xo y ly pu y* fc bd x₀ lt = bound-j xo y ly pu y* fc bd (j→ x₀) lt

      -- A lane's pin, with what bounds the pairs fair to its lane.
      -- A kept pin is homed: by its lane uncut, or by the value cutting
      -- its lane inside its connect, whose mark is of its instant.
      homed-kept : ∀ {q a k r} (xo : oM q (out a)) → Runs q → RT xo k (pin r) → RS xo ≺ k
                 → Kept q k r → Corr.Homed (lane-corr (RC xo)) k → MHomed k
      homed-kept xo ro y ly (inj₁ nc) h = homed-lane xo ro y ly nc h
      homed-kept {k = k} xo ro y ly (inj₂ (ins , nr)) h =
        [ (λ nc → homed-lane xo ro y ly nc h)
        , (λ { (q′ , a′ , x′ , lt , ie) →
               homed-at (mark-row x′) (mark≺ {q′} {k} lt (λ e → held-apart xo y ly (inj₂ (q′ , a′ , x′ , e)))) (trans (inst-⊕ q′ [ ix 0 ]) ie)}) ]′
        (left-on xo y ins nr)

      pin-at : ∀ {q a k r} (xo : oM q (out a)) → Runs q → (y : RT xo k (pin r)) → RS xo ≺ k → Kept q k r
             → (pa : Corr.PinAt (lane-corr (RC xo)) k r)
             → (∀ {u u*} → SFair xo asRow u u* → u* ≺ proj₁ (proj₂ (proj₁ pa)) → u ≺ r)
             → MPinAt k r
      pin-at xo ro y ly kp ((l , p′ , y* , pu , bd) , h) fc =
        (l , p′ , pin-row* xo ro y ly kp pu y*′ fc , lane-put← xo y ly pu , pin-bound xo y ly pu y*′ fc bd) , homed-kept xo ro y ly kp h
        where y*′ = rt*-of xo y y*

      pin-j : ∀ {k r} → TR (Pd op) k (pin r) → MJ.Jc k (pin r) → MPinAt k r
      pin-j x (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
      pin-j x (Joining.lane xo ro yl nc _) =
        pin-at xo ro (lrt xo yl) (lst xo yl) (inj₁ nc) (Corr.pin→ (lane-corr (RC xo)) (rt-tab xo (lrt xo yl)))
          (lane-pin-fair (RC xo) (rt-tab xo (lrt xo yl)))
      pin-j x (Joining.left xo ro yl nr ins) =
        pin-at xo ro (lrt xo yl) (lst xo yl) (inj₂ (ins , nr)) (Corr.pin→ (lane-corr (RC xo)) (rt-tab xo (lrt xo yl)))
          (lane-pin-fair (RC xo) (rt-tab xo (lrt xo yl)))
      pin-j x (Joining.run () _)

      pin→′ : ∀ {k r} → TR (Pd op) k (pin r) → MPinAt k r
      pin→′ x = pin-j x (j→ x)

      -- A hand-off's row puts its own image, before every later row's.
      hand-before : ∀ {k l k′ e′} → HandAt k → TR (Pd op) k skip → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
                  → l ≼ φ′ k′
      hand-before {k} {l} {k′} h x pl x′ un′ nl′ lt =
        subst (_≼ φ′ k′) (sym (hand-put h pl)) (≺→≼ {φ′ k} {φ′ k′} (mono′ x x′ tt un′ (hand-at-late h) nl′ lt))

      put-pair : ∀ {k l k′ e′} → TR (Pd op) k skip → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
               → Pair k k′ skip e′ → l ≼ φ′ k′
      put-pair {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.put-before (lane-corr (RC xo)) (rt-tab xo (lane-at xo y ee pu)) pu (rt-tab xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      put-pair x pl x′ un′ nl′ lt (outer o o′) = put-before-o x pl x′ un′ nl′ lt o o′
      put-pair x pl x′ un′ nl′ lt (apart ap)   = put-before-x x pl x′ un′ nl′ lt ap
      put-pair x pl x′ un′ nl′ lt (handed (inj₁ h)) = hand-before h x pl x′ un′ nl′ lt
      put-pair x pl x′ un′ nl′ lt (handed (inj₂ h′)) = put-hand x pl x′ h′ lt

      put-before′ : ∀ {k l k′ e′} → TR (Pd op) k skip → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
      put-before′ x pl x′ un′ nl′ lt = put-pair x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      pin-pair : ∀ {k r l k′ e′} → TR (Pd op) k (pin r) → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′
               → Pair k k′ (pin r) e′ → l ≼ φ′ k′
      pin-pair {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.pin-before (lane-corr (RC xo)) (rt-tab xo (lane-at xo y ee pu)) pu (rt-tab xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      pin-pair x pl x′ un′ nl′ lt (outer o _) = ⊥-elim (pin-not-outer x o)
      pin-pair x pl x′ un′ nl′ lt (apart ap)  = pin-before-x x pl x′ un′ nl′ lt ap
      pin-pair x pl x′ un′ nl′ lt (handed (inj₁ h)) = ⊥-elim (hand-unpin h x)
      pin-pair x pl x′ un′ nl′ lt (handed (inj₂ h′)) = put-hand x pl x′ h′ lt

      pin-before′ : ∀ {k r l k′ e′} → TR (Pd op) k (pin r) → Put′ k l → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′ → k ≺ k′ → l ≼ φ′ k′
      pin-before′ x pl x′ un′ nl′ lt = pin-pair x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      -- What an elaborated row shows, read back to the joiner.
      Back : Pos → Ev (IE B) → Set
      Back l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ k × TR (Pd op) k e × Unpinned e × ¬ Late′ k × Matches e e′

      -- The value an elaborated lane row is of, its lane running and not
      -- cut off there.
      LaneOf : Pos → Ev (IE B) → Set
      LaneOf l e′ = Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → RT* xo l e′ × Runs* (val* q) × ¬ Off* (val* q) l

      lane-of : ∀ {q* a* l e′} → oM* q* (out a*) → Lane* q* a* l e′ → Runs* q* → ¬ Off* q* l → LaneOf l e′
      lane-of xo* y* r* nc* = lane-had (lane-of* xo* y*) r* nc*
        where
          lane-had : ∀ {q* l e′} → (Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → RT* xo l e′ × q* ≡ val* q)
                  → Runs* q* → ¬ Off* q* l → LaneOf l e′
          lane-had (q , a , xo , y*′ , refl) r* nc* = q , a , xo , y*′ , r* , nc*

      shown-at : ∀ {q a l e′} (xo : oM q (out a)) → Runs* (val* q) → ¬ Off* (val* q) l → Work e′ → RT* xo l e′
               → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC xo) k × TR (LaneRec.tab (RC xo)) k e × Unpinned e × ¬ RL (RC xo) k × Matches e e′)
               → Back l e′
      shown-at xo r* nc* w y*′ (k , e , refl , x , un , nl , mt) =
        k , e , sym (lane-φ xo yk lt)
          , j← (Joining.lane xo ro (→lane xo yk lt) (on← xo ro yk lt un nl (≼-refl {lφ (RC xo) k}) nc*) (work← w mt)) un , un
          , (λ l → nl (lane-late→ xo yk lt l)) , mt
        where
          yk = rt-of* xo y*′ x
          lt = lane-past xo yk
          ro = runs← xo r*

      shown-of : ∀ {l e′} → Shown (One valuesOf) e′ → Work e′ → LaneOf l e′ → Back l e′
      shown-of sh w (q , a , xo , y*′ , r* , nc*) = shown-at xo r* nc* w y*′ (Corr.shown← (lane-corr (RC xo)) (rt*-tab xo y*′) sh)

      shown-lane : ∀ {q* a* l e′} → oM* q* (out a*) → Runs* q* → Lane* q* a* l e′ → ¬ Off* q* l
                 → Shown (One valuesOf) e′ → Work e′ → Back l e′
      shown-lane xo* r* y* nc* sh w = shown-of sh w (lane-of xo* y* r* nc*)

      lend-end : ∀ {q a l} (xo : oM q (out a)) → Runs* (val* q) → ¬ Off* (val* q) l → ¬ Hand* l → MJ*.J.Done l
               → RT* xo l end → ∀ k {e} → l ≡ lφ (RC xo) k → TR (LaneRec.tab (RC xo)) k e
               → Unpinned e → ¬ RL (RC xo) k → Matches e end → e ≡ end → Back l end
      lend-end xo r* nc* nh* d* y*′ k refl x un nl mt refl =
        k , end , sym (lane-φ xo yk lt)
          , j← (Joining.lend xo ro (→lane xo yk lt) (on← xo ro yk lt un nl (≼-refl {lφ (RC xo) k}) nc*) (λ h → nh* (hand→* xo yk h))
                 (Equivalence.from (done-lane xo yk lt) d*)) tt , tt
          , (λ l′ → nl (lane-late→ xo yk lt l′)) , mt
        where
          yk = rt-of* xo y*′ x
          lt = lane-past xo yk
          ro = runs← xo r*

      lend-at : ∀ {q a l} (xo : oM q (out a)) → Runs* (val* q) → ¬ Off* (val* q) l → ¬ Hand* l → MJ*.J.Done l
              → RT* xo l end
              → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC xo) k × TR (LaneRec.tab (RC xo)) k e × Unpinned e × ¬ RL (RC xo) k × Matches e end)
              → Back l end
      lend-at xo r* nc* nh* d* y*′ (k , e , eq , x , un , nl , mt) = lend-end xo r* nc* nh* d* y*′ k eq x un nl mt (ends un mt)

      lend-of : ∀ {l} → ¬ Hand* l → MJ*.J.Done l → LaneOf l end → Back l end
      lend-of nh* d* (q , a , xo , y*′ , r* , nc*) = lend-at xo r* nc* nh* d* y*′ (Corr.shown← (lane-corr (RC xo)) (rt*-tab xo y*′) tt)

      shown-lend : ∀ {q* a* l} → oM* q* (out a*) → Runs* q* → Lane* q* a* l end → ¬ Off* q* l → ¬ Hand* l → MJ*.J.Done l
                 → Back l end
      shown-lend xo* r* y* nc* nh* d* = lend-of nh* d* (lane-of xo* y* r* nc*)

      shown-end : ∀ {l} → MJ*.J.Done l → (Σ Pos λ c → oM c end × l ≡ srcφ c) → Back l end
      shown-end d* (c , xc , refl) =
        c , end , sym (mg-φ-src xc (λ ()) tt) , j← (Joining.oend xc (Equivalence.from (done-src xc) d*)) tt , tt , end-late xc , m-ee {B}

      shown-j : ∀ {l e′} → Shown (One valuesOf) e′ → MJ*.Jc l e′ → Back l e′
      shown-j sh (Joining.val _)     = ⊥-elim sh
      shown-j sh (Joining.step _)    = ⊥-elim sh
      shown-j sh (Joining.opin _)    = ⊥-elim sh
      shown-j sh (Joining.opass _ _) = ⊥-elim sh
      shown-j sh (Joining.oend x* d*) = shown-end d* (each-end← x*)
      shown-j sh (Joining.lane xo* r* y* nc* w)      = shown-lane xo* r* y* nc* sh w
      shown-j sh (Joining.lend xo* r* y* nc* nh* d*) = shown-lend xo* r* y* nc* nh* d*
      shown-j sh (Joining.lpass _ _ _ _ _ _) = ⊥-elim sh
      shown-j sh (Joining.hand _ _ _ _ _)    = ⊥-elim sh
      shown-j sh (Joining.left _ _ _ _ _)    = ⊥-elim sh
      shown-j sh (Joining.run () _)
      shown-j sh (Joining.rend () _ _)
      shown-j sh (Joining.rpass () _ _)
      shown-j sh (Joining.rhand () _)

      shown←′ : ∀ {l e′} → TR Q′ l e′ → Shown (One valuesOf) e′ → Back l e′
      shown←′ y sh = shown-j sh (j*→ y)

      -- Two rows, one a hand-off's: twins.
      hand-inst : ∀ {k k′ e′} → HandAt k → TR (Pd op) k′ e′ → Unpinned e′ → ¬ Late′ k′
                → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
      hand-inst {k} {k′} h x′ un′ nl′ =
        dec (k′ ≟ᵖ k) (λ e → mk⇔ (λ _ → cong instantOf (sym e)) (λ _ → cong (λ z → instantOf (φ′ z)) (sym e)))
                      (λ ne → let t = proj₁ (proj₂ (hand-twin h x′ un′ nl′ ne)) in mk⇔ (Equivalence.from t) (Equivalence.to t))

      inst-pair : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
                → Pair k k′ e e′ → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
      inst-pair x x′ un un′ nl nl′ (same xo y ly ee y′ ly′ ee′) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) (cong instantOf (sym (lane-φ xo y′ ly′))) refl refl
          (Corr.inst (lane-corr (RC xo)) (rt-tab xo y) (rt-tab xo y′) (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′))
      inst-pair x x′ un un′ nl nl′ (outer o o′) = inst-o x x′ un un′ nl nl′ o o′
      inst-pair x x′ un un′ nl nl′ (apart ap)   = inst-x x x′ un un′ nl nl′ ap
      inst-pair x x′ un un′ nl nl′ (handed (inj₁ h)) = hand-inst h x′ un′ nl′
      inst-pair x x′ un un′ nl nl′ (handed (inj₂ h′)) = flip-sym (hand-inst h′ x un nl)
        where
          flip-sym : ∀ {A : Set} {a b c d : A} → (a ≡ b ⇔ c ≡ d) → (b ≡ a ⇔ d ≡ c)
          flip-sym i = mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e)))

      inst′ : ∀ {k k′ e e′} → TR (Pd op) k e → TR (Pd op) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ k → ¬ Late′ k′
            → (instantOf (φ′ k) ≡ instantOf (φ′ k′) ⇔ instantOf k ≡ instantOf k′)
      inst′ x x′ un un′ nl nl′ = inst-pair x x′ un un′ nl nl′ (pair (part (j→ x)) (part (j→ x′)))

      home-part : ∀ {k e} → Unpinned e → ¬ Late′ k → Part k e → (instantOf (φ′ k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      home-part un nl (pmark {q} xo) =
        ⇔-subst (sym (trans (cong instantOf (mg-φ-mark xo)) (trans (inst-⊕ (val* q) [ ix 0 ]) (inst-ˡ (RO.φ q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])))))
          (sym ic₁) (sym (inst-⊕ q [ ix 0 ])) refl
          (CO.home xo tt (nl-ev RO.corr xo (λ ())))
      home-part un nl (psrc {k} x₀ ne up) =
        ⇔-subst (sym (trans (cong instantOf (mg-φ-src x₀ ne (up un))) (src-inst (RO.φ k)))) (sym ic₁) refl refl
          (CO.home x₀ (up un) (λ l → nl (src-late← x₀ l)))
      home-part un nl (plane xo y ly ee _) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) refl refl refl (home-lane xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
      home-part un nl (phand {c = c} xo y ly _ _ h) =
        ⇔-subst (sym (trans (cong instantOf (hand-φ xo y h)) (inst-⊕ (lφ (RC xo) c) [ ix 0 ]))) refl (sym (inst-⊕ c [ ix 0 ])) refl
          (home-lane xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly)))

      home′ : ∀ {k e} → TR (Pd op) k e → Unpinned e → ¬ Late′ k → (instantOf (φ′ k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      home′ x un nl = home-part un nl (part (j→ x))

      -- A JOINER ROW OF AN INSTANT PLACES EVERY ROW OF ITS IMAGE'S: the
      -- least unpinned joiner row of the instant leads the joiner's,
      -- imaged with the instant's image; or it is put, homed only in the
      -- subscription's instant, which the row's image then shares.
      place-by : ∀ {k m} → MRow k → instantOf (φ′ k) ≡ instantOf m → MPlace m
      place-by {k} {m} (_ , x₁ , un₁ , nl₁ , _) ik =
        inj₁ (PlaceBy.place-by p c₁ φ′ Put′ Late′ (Pd op) (TR Q′) row→′ inst′ home′ {m = m} x₁ un₁ nl₁ ik)

      -- A lane row leading its lane's instant, placed in the joiner's.
      place-lead : ∀ {q a k e m} (xo : oM q (out a)) → Runs q → RT xo k e → RS xo ≺ k → ¬ Off q k → Unpinned e
                 → ¬ RL (RC xo) k → Corr.Imaged (lane-corr (RC xo)) k e → instantOf (lφ (RC xo) k) ≡ instantOf m → MPlace m
      place-lead {e = end} {m} xo r y ly nc un nl im ie =
        dec (hand? _)
          (λ h → place-by {m = m} (hand-row xo r y ly nc h)
                   (trans (cong instantOf (hand-φ xo y h)) (trans (inst-⊕ (lφ (RC xo) _) [ ix 0 ]) ie)))
          (λ nh → place-by {m = m} (lane-merge xo r y nc un nl im (λ _ → nh)) (trans (cong instantOf (lane-φ xo y ly)) ie))
      place-lead {e = out _} {m} xo r y ly nc un nl im ie = place-by {m = m} (lane-merge xo r y nc un nl im (λ ())) (trans (cong instantOf (lane-φ xo y ly)) ie)
      place-lead {e = skip} {m} xo r y ly nc un nl im ie = place-by {m = m} (lane-merge xo r y nc un nl im (λ ())) (trans (cong instantOf (lane-φ xo y ly)) ie)
      place-lead {e = pin _} xo r y ly nc () nl im ie

      -- A value whose elaboration lies in `m`'s instant places `m`, by its
      -- mark.
      place-sup : ∀ {k a m} → oM k (out a) → instantOf (val* k) ≡ instantOf m → MPlace m
      place-sup {k} {m = m} x ie =
        place-by {m = m} (mark-row x) (trans (cong instantOf (mg-φ-mark x)) (trans (inst-⊕ (val* k) [ ix 0 ]) ie))

      -- A source row, imaged in `m`'s instant, places `m`.
      place-src : ∀ {k e m} → oM k e → Unpinned e → ¬ RO.Late k → CO.Imaged k e → instantOf (RO.φ k) ≡ instantOf m → MPlace m
      place-src {k} {out a} {m} x _ _ _ ie = place-sup {m = m} x (trans (inst-ˡ (RO.φ k) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ie)
      place-src {k} {skip} {m} x un nl im ie =
        place-by {m = m} (src-merge x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src x (λ ()) un)) (trans (src-inst (RO.φ k)) ie))
      place-src {k} {end} {m} x un nl im ie =
        place-by {m = m} (src-merge x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src x (λ ()) un)) (trans (src-inst (RO.φ k)) ie))
      place-src {e = pin _} x () _ _ _

      -- A live row of the source's image places `m` of its instant.
      place-img : ∀ {l e′ m} → S* l e′ → Live S* l → instantOf l ≡ instantOf m → MPlace m
      place-img {l} {m = m} y lv il =
        [ [ (λ isp → inj₁ (inj₁ (trans (sym il) (trans isp (sym ic₁)))))
          , (λ { (_ , _ , x , un , nl , im , _ , ik) → place-src {m = m} x un nl im (trans ik il)}) ]′
        , (λ h → inj₂ (heard-in ρι ρ* l m il (Out.hears Os h))) ]′ (CO.place y lv)

      -- The source's place, read through `each`.
      place-each : ∀ {m e*} → oM* m e* → MPlace m
      place-each {m} x* = [ (λ i → inj₁ (inj₁ i)) , (λ { (_ , _ , y , lv , il) → place-img {m = m} y lv il}) ]′ (img-each-at x*)

      -- A value's marker places what lies past its elaborated value's
      -- marker in its instant.
      place-mark : ∀ {q a m} → oM q (out a) → (val* q ⊕ [ ix 0 ]) ≼ m → instantOf (val* q) ≡ instantOf m → MPlace m
      place-mark {q} {m = m} xo le ie =
        inj₁ (inj₂ (q ⊕ [ ix 0 ] , skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark xo
             , inj₁ (subst (_≼ m) (sym (mg-φ-mark xo)) le)
             , trans (cong instantOf (mg-φ-mark xo)) (trans (inst-⊕ (val* q) [ ix 0 ]) ie)))

      place-v : ∀ {q*} → (Σ Pos λ q → Σ A λ a → oM q (out a) × q* ≡ val* q) → MPlace (q* ⊕ [ ix 0 ])
      place-v (q , a , xo , refl) = place-mark {m = val* q ⊕ [ ix 0 ]} xo (≼-refl {val* q ⊕ [ ix 0 ]}) (sym (inst-⊕ (val* q) [ ix 0 ]))

      place-val : ∀ {q* a*} → oM* q* (out a*) → MPlace (q* ⊕ [ ix 0 ])
      place-val xo* = place-v (mg-val← xo*)

      place-row : ∀ {q a k e₀ m} (xo : oM q (out a)) → RT xo k e₀
                → lφ (RC xo) k ≼ m → instantOf (lφ (RC xo) k) ≡ instantOf m → MRow k → MPlace m
      place-row {k = k} {m = m} xo yk le ie (e₁ , x₁ , un₁ , nl₁ , im₁) =
        inj₁ (inj₂ (k , e₁ , x₁ , un₁ , nl₁ , im₁ , inj₁ (subst (_≼ m) (sym (lane-φ xo yk lt)) le)
             , subst (λ z → instantOf z ≡ instantOf m) (sym (lane-φ xo yk lt)) ie))
        where lt = lane-past xo yk

      -- A lane row placed by its lane, placed in the joiner's: at its
      -- elaborated subscription's instant by its seat's row.  A lane's
      -- end placing what follows it hands off, or is the joiner's own.
      place-in : ∀ {q a m e*} (xo : oM q (out a)) → Runs q → ¬ Off* (val* q) m → RT* xo m e*
               → instantOf m ≡ instantOf (RS* xo)
                 ⊎ Σ Pos (λ k → Σ (Ev B) λ e → TR (LaneRec.tab (RC xo)) k e × Unpinned e × ¬ RL (RC xo) k × Corr.Imaged (lane-corr (RC xo)) k e
                     × (lφ (RC xo) k ≼ m ⊎ Corr.Leads (lane-corr (RC xo)) k) × instantOf (lφ (RC xo) k) ≡ instantOf m)
               → MPlace m
      place-in {m = m} xo r _ _ (inj₁ ie) = place-by {m = m} (seat-row xo r) (trans (SO.seat-img xo) (sym ie))
      place-in {m = m} xo r nc* y*′ (inj₂ (k , e , x , un , nl , im , inj₂ ld , ie)) =
        [ (λ nc → place-lead {m = m} xo r yk (lane-past xo yk) nc un nl im ie) , (λ { (_ , _ , x′ , ie′) → place-sup {m = m} x′ ie′}) ]′
          (lead-on xo r yk (lane-past xo yk) un nl ld ie nc*)
        where yk = rt-of* xo y*′ x
      place-in {m = m} xo r nc* y*′ (inj₂ (k , end , x , un , nl , im , inj₁ le , ie)) =
        dec (hand? k)
          (λ h → place-by {m = m} (hand-row xo r yk (lane-past xo yk) nc h)
                   (trans (cong instantOf (hand-φ xo yk h)) (trans (inst-⊕ (lφ (RC xo) k) [ ix 0 ]) ie)))
          (λ nh → place-row {m = m} xo yk le ie (lane-merge xo r yk nc un nl im (λ _ → nh)))
        where
          yk = rt-of* xo y*′ x
          nc = on← xo r yk (lane-past xo yk) un nl le nc*
      place-in {m = m} xo r nc* y*′ (inj₂ (k , out v , x , un , nl , im , inj₁ le , ie)) =
        place-row {m = m} xo yk le ie (lane-merge xo r yk (on← xo r yk (lane-past xo yk) un nl le nc*) un nl im (λ ()))
        where yk = rt-of* xo y*′ x
      place-in {m = m} xo r nc* y*′ (inj₂ (k , skip , x , un , nl , im , inj₁ le , ie)) =
        place-row {m = m} xo yk le ie (lane-merge xo r yk (on← xo r yk (lane-past xo yk) un nl le nc*) un nl im (λ ()))
        where yk = rt-of* xo y*′ x
      place-in xo r nc* y*′ (inj₂ (k , pin _ , x , () , _))

      -- An elaborated lane row past the elaborated lane's end lies in the
      -- end's burst (`InvAt.burst`), so in its instant: placed by the plain
      -- end whose image the end is.
      place-past-end : ∀ {q a m e* c} (xo : oM q (out a)) → Runs q → ¬ Off* (val* q) m → RT* xo m e*
                     → TR (ETab (RC xo)) c end → c ≺ m → MPlace m
      place-past-end {q} {a} {m} {c = c} xo r nc* y*′ yc cm =
        place-in {m = m} xo r nc* y*′ (inj₂ (k , e , x , un , nl , (end , subst (λ z → TR (ETab (RC xo)) z end) eq yc , mt)
                                       , inj₁ (subst (_≼ m) eq (≺→≼ {c} {m} cm)) , subst (λ z → instantOf z ≡ instantOf m) eq ie))
        where
          sh = Corr.shown← (lane-corr (RC xo)) yc tt
          k : Pos
          k = proj₁ sh
          e : Ev B
          e = proj₁ (proj₂ sh)
          eq : c ≡ lφ (RC xo) k
          eq = proj₁ (proj₂ (proj₂ sh))
          x = proj₁ (proj₂ (proj₂ (proj₂ sh)))
          un = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sh))))
          nl = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          mt = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          bu = InvAt.burst (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a (RC xo))) k′ c′)) {ρ*c} Dc (LaneRec.adm* (RC xo))) yc (rt*-tab xo y*′) cm
          w : Pos
          w = proj₁ bu
          ie : instantOf c ≡ instantOf m
          ie = trans (inside-inst w c (proj₁ (proj₂ (proj₂ bu)))) (sym (inside-inst w m (proj₂ (proj₂ (proj₂ bu)))))

      place-live : ∀ {q a m e*} (xo : oM q (out a)) → Runs q → ¬ Off* (val* q) m → RT* xo m e* → Live (TR Q′) m
                 → Live (TR (ETab (RC xo))) m ⊎ (Σ Pos λ c → TR (ETab (RC xo)) c end × c ≺ m) → MPlace m
      place-live xo r nc* y*′ lv (inj₁ lv′)           = [ place-in xo r nc* y*′ , inj₂ ]′ (Corr.place (lane-corr (RC xo)) (rt*-tab xo y*′) lv′)
      place-live xo r nc* y*′ lv (inj₂ (c , yc , cm)) = place-past-end xo r nc* y*′ yc cm

      place-of : ∀ {m e*} → Live (TR Q′) m → LaneOf m e* → MPlace m
      place-of {m} lv (q , a , xo , y*′ , r* , nc*) =
        place-live xo (runs← xo r*) nc* y*′ lv (live? (ETab (RC xo)) m)

      place-lane : ∀ {q* a* m e*} → oM* q* (out a*) → Runs* q* → Lane* q* a* m e* → ¬ Off* q* m → Live (TR Q′) m → MPlace m
      place-lane xo* r* y* nc* lv = place-of lv (lane-of xo* y* r* nc*)

      -- An elaborated hand-off's row: past the end of the elaborated lane
      -- it hands off from, placed by the plain hand-off's.
      place-hand : ∀ {c*} → Hand* c* → LaneOf c* end → MPlace (c* ⊕ [ ix 0 ])
      place-hand {c*} h* (q , a , xo , y*′ , r*′ , nc*′) = go (Corr.shown← (lane-corr (RC xo)) (rt*-tab xo y*′) tt)
        where
          ro = runs← xo r*′
          go : (Σ Pos λ k → Σ (Ev B) λ e → c* ≡ lφ (RC xo) k × TR (LaneRec.tab (RC xo)) k e × Unpinned e × ¬ RL (RC xo) k × Matches e end)
             → MPlace (c* ⊕ [ ix 0 ])
          go (k , e , eq , x , un , nl , mt) =
            place-by {m = c* ⊕ [ ix 0 ]} (hand-row xo ro yk lt nc h) (cong instantOf (trans (hand-φ xo yk h) (cong (_⊕ [ ix 0 ]) (sym eq))))
            where
              yk = rt-of* xo y*′ (subst (TR (LaneRec.tab (RC xo)) k) (ends un mt) x)
              lt = lane-past xo yk
              h = hand*← xo yk (subst Hand* eq h*)
              nc = on← xo ro yk lt tt (lane-nl xo yk lt (lane-end-late xo yk lt)) (≼-refl {lφ (RC xo) k}) (subst (λ z → ¬ Off* (val* q) z) eq nc*′)

      place-j : ∀ {m e′} → Live (TR Q′) m → MJ*.Jc m e′ → MPlace m
      place-j lv (Joining.val xo*)                    = place-val xo*
      place-j _  (Joining.step x*)                    = place-each x*
      place-j _  (Joining.opin x*)                    = place-each x*
      place-j _  (Joining.oend x* _)                  = place-each x*
      place-j _  (Joining.opass x* _)                 = place-each x*
      place-j lv (Joining.lane xo* r* y* nc* _)    = place-lane xo* r* y* nc* lv
      place-j lv (Joining.lend xo* r* y* nc* _ _)  = place-lane xo* r* y* nc* lv
      place-j lv (Joining.lpass xo* r* y* nc* _ _)  = place-lane xo* r* y* nc* lv
      place-j lv (Joining.hand xo* r* y* nc* h*)   = place-hand h* (lane-of xo* y* r* nc*)
      place-j {m} lv (Joining.left xo* r* y* nr ins) =
        [ (λ nc* → place-lane xo* r* y* nc* lv) , (λ { (_ , _ , x′ , ie) → place-sup {m = m} x′ ie}) ]′ (left-on* xo* y* ins nr)
      place-j lv (Joining.run () _)
      place-j lv (Joining.rend () _ _)
      place-j lv (Joining.rpass () _ _)
      place-j lv (Joining.rhand () _)

      place′ : ∀ {m e′} → TR Q′ m e′ → Live (TR Q′) m → MPlace m
      place′ y lv = place-j lv (j*→ y)

      j-corr : Corr {B} p c₁ φ′ Put′ Late′ (Heard ρι ρ*) (TR (Pd op)) (TR Q′)
      j-corr = record
        { row→ = row→′ ; late-put = late-put′ ; pin→ = pin→′ ; put-before = put-before′ ; pin-before = pin-before′
        ; shown← = shown←′ ; place = place′ ; mono = mono′ ; inst = inst′ ; home = home′ }
