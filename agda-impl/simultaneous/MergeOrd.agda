{-# OPTIONS --safe --guardedness #-}

module simultaneous.MergeOrd where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Laws.Worlds using (module InvAt; ⊕-identityʳ; ⊑-≼)
open import denotation.Laws.Worlds using (inside-⊑)
open import denotation.Laws.Count using (⊑?)
open import library.HorizonCorr using (ix0-first)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import library.Readings using (instantOf)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-ext; ≼-trans; ≼-≺-≺; ≺-≼-≺; ≺-irrefl; ≺-absurd; ≼-or-≻)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (module Elaborate)
open import library.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Muted; muted-end; Corr; nl-ev)
open import library.OkAt using (OkAt)
open import simultaneous.RelRecord using (Rel)
open import library.TableKit using (TR)
open import simultaneous.Matched using (m-ss; m-ee; ends) renaming (M to Matches)
open import library.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import library.InsideInst using (inside-inst)
open import library.Readings using (inst-⊕)
open import library.TablePos using (asRow; inst-ˡ; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.ElabTab using (Ren)
open import library.TableDen using (tab-at; Admits; Aligned)
open import library.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; Heard; heard-in; lw; lw*; maps; Out; RestAt)

open Elaborate {C = Timeline} ending using (IE; elab)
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
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* hiding (∧-l; ∧-r; outᵇ-t; outAt-t; outAt-E)

  -- A JOINER'S CORRESPONDENCE, ASSEMBLED over its seating, given where
  -- its end is decided as its image's.
  module SeatOrdBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                   (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                   (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J
    open MergeParts.SeatParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO
    open LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr; lane-pin-fair)
    private module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

    -- A join's lane row, as its lane's.
    lrt : ∀ {N q a k e} (xo : oM N q (out a)) → Lane N q a k e → RT N xo k e
    lrt {N} xo yl = proj₁ (lane→ N xo yl)

    lst : ∀ {N q a k e} (xo : oM N q (out a)) (yl : Lane N q a k e) → RS N xo ≺ k
    lst {N} xo yl = proj₂ (lane→ N xo yl)

    ----------------------------------------------------------------------
    -- A LANE'S PIN AGAINST THE OTHER LANES.  One queued under the pin's
    -- lane subscribes past an end of it, and no pin connects past an end
    -- of its lane; what is seen from the lane its record bounds.

    -- No pin of a lane connects past an end of it.
    end-pin : ∀ N {q a c k r} (xo : oM N q (out a)) → RT N xo c end → RT N xo k (pin r) → c ≺ r → ⊥
    end-pin N {c = c} {k} {r} xo yc yk lt = by (≼-or-≻ k c)
      where
        I = tab-at n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N
        by : k ≼ c ⊎ c ≺ k → ⊥
        by (inj₁ le) = ≺-irrefl {c} (≺-≼-≺ {c} {r} {c} lt (≼-trans {r} {k} {c} (⊑-≼ (inside-⊑ r k (proj₂ (InvAt.pinned I (rt-tab N xo yk))))) le))
        by (inj₂ gt) with InvAt.quiet I (rt-tab N xo yc) (rt-tab N xo yk) gt
        ... | _ , refl , rc = ≺-absurd {c} {r} lt rc

    -- A queued lane is subscribed after the lane it waited on is.
    behind-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₁ a₁} {xo : oM N q (out a)} {xo₁ : oM N q₁ (out a₁)} → Behind N xo xo₁ → (RS* N xo₁) ≼ (RS* N xo)
    behind-after N {xo₁ = xo₁} (mkBehind c yc lc _ _ ls* e*) =
      subst ((RS* N xo₁) ≼_) (sym e*)
        (≼-ˡ (RS* N xo₁) (Rel.φ (Out.rel (LaneRec.lane (RC N xo₁))) N c) (ix 1 ∷ ls*)
          (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo₁))) ⦃ rc-ok N xo₁ ⦄ (rt-tab N xo₁ yc) tt (end-nl N xo₁ yc lc)))

    -- So past the image of an end of whichever it is queued under.
    under-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q₀ a₀} {xo₀ : oM N q₀ (out a₀)} {xo : oM N q (out a)} → Under N xo₀ xo
              → Σ Pos λ c → RT N xo c end × RS N xo ≺ c × Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c ≼ (RS* N xo₀)
    under-end N {xo = xo} (under₁ (mkBehind c yc lc _ _ ls* e*)) =
      c , yc , lc , subst (φc ≼_) (sym e*)
        (⊑-≼ (⊑-⊕ˡ φc (ix 1 ∷ ls*)))
      where φc = Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c
    under-end N {xo₀ = xo₀} {xo} (under⁺ {xo₁ = xo₁} B U) =
      let (c , yc , lc , le) = under-end N U
      in c , yc , lc , ≼-trans {Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c} {(RS* N xo₁)} {(RS* N xo₀)} le (behind-after N B)

    -- No lane queued under a pin's is imaged before the elaborated pin.
    under-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l′ p′ q₀ a₀} (xo : oM N q (out a)) → RT N xo k (pin r)
              → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ → TR (LaneRec.tab* (RC N xo)) l′ (pin p′)
              → {xo₀ : oM N q₀ (out a₀)} → Under N xo₀ xo → (RS* N xo₀) ≺ p′ → ⊥
    under-pin N {p′ = p′} xo yk pu yr {xo₀} U lt =
      let (c , yc , lc , le) = under-end N U
      in end-pin N xo yc yk (RL′.pin-own (RC N xo) N ⦃ rc-ok N xo ⦄ (rt-tab N xo yc) tt (end-nl N xo yc lc) (rt-tab N xo yk) pu yr
           (≼-≺-≺ {Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N c} {(RS* N xo₀)} {p′} le lt))

    -- A lane pin's connect bounds every other lane's value imaged before
    -- its elaborated pin.
    pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′ q₀ a₀ k₀ b} (xo : oM N q (out a)) → RT N xo k (pin r) → lPut (RC N xo) k l
             → RT* N xo l (pin p′) → (∀ {u u*} → SFair N xo asRow u u* → u* ≺ p′ → u ≺ r)
             → (xo₀ : oM N q₀ (out a₀)) → ¬ q₀ ≡ q → RT N xo₀ k₀ (out b) → RS N xo₀ ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
    pin-past N {p′ = p′} {k₀ = k₀} xo y lp y* fc xo₀ ne y₀ ly₀ lt = [ seen , (λ U → ⊥-elim (queued U)) ]′ (SO.lanes-hang N xo xo₀ ne)
      where
        R₀ = RC N xo₀
        φ₀ = Rel.φ (Out.rel (LaneRec.lane R₀)) N k₀
        nl₀ : ¬ RL R₀ k₀
        nl₀ = nl-ev (Rel.corr (Out.rel (LaneRec.lane R₀)) N ⦃ rc-ok N xo₀ ⦄) (rt-tab N xo₀ y₀) (λ ())
        seen : Clear N xo₀ (RS N xo) (RS* N xo) → k₀ ≺ _
        seen C = fc (lp-lrow N xo₀ (Clear.lane C) y₀ ly₀ tt nl₀ (kept-row N xo₀ y₀ (λ ()))) lt
        queued : Under N xo₀ xo → ⊥
        queued U = under-pin N xo y (proj₁ lp) (rt*-tab N xo y*) U
          (≼-≺-≺ {(RS* N xo₀)} {φ₀} {p′} (Rel.after-φ (Out.rel (LaneRec.lane R₀)) ⦃ rc-ok N xo₀ ⦄ (rt-tab N xo₀ y₀) tt nl₀)
            (subst (_≺ p′) (lane-φ xo₀ y₀ ly₀) lt))

    module Fields (done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c))
                  (done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RT N xo c end → RS N xo ≺ c
                             → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC N xo) c)) where
      open Imaged done-src done-lane

      ----------------------------------------------------------------------
      -- THE FIELDS.  Each splits its row's join by pattern, never by a
      -- `with`: a `with` here abstracts over a context holding the
      -- elaborated tables.
      row-step : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} (x₀ : oM N k skip) → (CO.Imaged N k skip × ¬ RO.Late N k) ⊎ (_≡_ {A = Ev A} skip skip × RO.Late N k × CO.PutAt N k)
               → (MImaged N k skip × ¬ Late′ N k) ⊎ (_≡_ {A = Ev B} skip skip × Late′ N k × MPutAt N k)
      row-step N x₀ (inj₁ (im , nl)) = inj₁ (img-step N x₀ nl im , λ l → nl (src-late→ x₀ l))
      row-step N x₀ (inj₂ (_ , lt , pa)) = inj₂ (refl , src-late← x₀ lt , putAt-src N x₀ pa)

      row-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → (y : RT N xo k e) (ly : RS N xo ≺ k) → ¬ Off N q k → Work e → Unpinned e
               → (Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e × ¬ RL (RC N xo) k) ⊎ (e ≡ skip × RL (RC N xo) k × Corr.PutAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k)
               → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × Late′ N k × MPutAt N k)
      row-lane N xo r y ly nc w un (inj₁ (im , nl)) = inj₁ (img-lane N xo r y ly un nl nc w im , λ l → nl (lane-late→ xo y ly l))
      row-lane N xo r y ly nc w _ (inj₂ (eq , lt , pa)) = inj₂ (eq , lane-late← xo y ly lt , putAt-lane N xo r y ly nc pa)

      row-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → MJ.Jc N k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × Late′ N k × MPutAt N k)
      row-j N (Joining.val xo) un                    = inj₁ (img-mark N xo , mark-late xo)
      row-j N (Joining.step x₀) un                   = row-step N x₀ (CO.row→ N x₀ tt)
      row-j N (Joining.opin _) un                    = ⊥-elim un
      row-j N (Joining.oend x₀ d) un                 = inj₁ (img-end N x₀ d , end-late x₀)
      row-j N (Joining.opass x₀ nd) un               = inj₁ (img-pass N x₀ nd , end-late x₀)
      row-j N (Joining.lane xo r yl nc w) un         =
        row-lane N xo r (lrt xo yl) (lst xo yl) nc w un (Corr.row→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo (lrt xo yl)) un)
      row-j N (Joining.lend xo r yl nc nh d) un      = inj₁ (img-lend N xo r (lrt xo yl) (lst xo yl) nc nh d , lane-end-late xo (lrt xo yl) (lst xo yl))
      row-j N (Joining.lpass xo r yl nc nh nd) un    = inj₁ (img-lpass N xo r (lrt xo yl) (lst xo yl) nc nh nd , lane-end-late xo (lrt xo yl) (lst xo yl))
      row-j N (Joining.hand xo r yl nc h) un         = inj₁ (img-hand N xo r (lrt xo yl) (lst xo yl) nc h , hand-late xo (lrt xo yl) h)
      row-j N (Joining.left _ _ _ _ _) un            = ⊥-elim un
      row-j N (Joining.run () _) un
      row-j N (Joining.rend () _ _) un
      row-j N (Joining.rpass () _ _) un
      row-j N (Joining.rhand () _) un

      row→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × Late′ N k × MPutAt N k)
      row→′ N x un = row-j N (j→ x) un

      late-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → ¬ Off N q k
                → e ≡ skip × Corr.PutAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k → e ≡ skip × MPutAt N k
      late-lane N xo r y ly nc (eq , pa) = eq , putAt-lane N xo r y ly nc pa

      late-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → MJ.Jc N k e → e ≡ skip × MPutAt N k
      late-j N l (Joining.val xo)    = ⊥-elim (mark-late xo l)
      late-j N l (Joining.step x₀)   = refl , putAt-src N x₀ (proj₂ (CO.late-put N (src-late→ x₀ l) x₀))
      late-j N l (Joining.opin x₀)   = ⊥-elim (pin-skip (proj₁ (CO.late-put N (src-late→ x₀ l) x₀)))
      late-j N l (Joining.oend x₀ _)  = ⊥-elim (end-late x₀ l)
      late-j N l (Joining.opass x₀ _) = ⊥-elim (end-late x₀ l)
      late-j N l (Joining.lane xo r yl nc _) =
        late-lane N xo r (lrt xo yl) (lst xo yl) nc
          (Corr.late-put (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-late→ xo (lrt xo yl) (lst xo yl) l) (rt-tab N xo (lrt xo yl)))
      late-j N l (Joining.lend xo _ yl _ _ _)  = ⊥-elim (lane-end-late xo (lrt xo yl) (lst xo yl) l)
      late-j N l (Joining.lpass xo _ yl _ _ _) = ⊥-elim (lane-end-late xo (lrt xo yl) (lst xo yl) l)
      late-j N l (Joining.hand xo _ yl _ h)    = ⊥-elim (hand-late xo (lrt xo yl) h l)
      late-j N l (Joining.left xo _ yl _ _) =
        ⊥-elim (pin-skip (proj₁ (Corr.late-put (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-late→ xo (lrt xo yl) (lst xo yl) l) (rt-tab N xo (lrt xo yl)))))
      late-j N l (Joining.run () _)
      late-j N l (Joining.rend () _ _)
      late-j N l (Joining.rpass () _ _)
      late-j N l (Joining.rhand () _)

      late-put′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → TR (Pd op N) k e → e ≡ skip × MPutAt N k
      late-put′ N l x = late-j N l (j→ x)

      -- A lane pin's connect bounds the values imaged before its elaborated
      -- pin: its own lane's as the lane says, any other's by the seating.
      bound-same : ∀ N {q a r p′ a₀ k₀ b} (xo : oM N q (out a)) (xo₀ : oM N q (out a₀)) → a₀ ≡ a
                 → (∀ {k₀ b} → TR (LaneRec.tab (RC N xo)) k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
                 → RT N xo₀ k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-same N {p′ = p′} xo xo₀ refl bd y₀ lt = bd (rt-tab N xo y) (subst (_≺ p′) (lane-φ xo y (lane-past N xo y)) lt)
        where y = rt-irr N xo₀ xo y₀

      bound-at : ∀ N {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a))
               → (∀ {k₀ b} → TR (LaneRec.tab (RC N xo)) k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
               → q₀ ≡ q → (xo₀ : oM N q₀ (out a₀)) → RT N xo₀ k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-at N xo bd refl xo₀ y₀ lt = bound-same N xo xo₀ (o-func xo₀ xo) bd y₀ lt

      bound-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′ k₀ b} (xo : oM N q (out a)) → RT N xo k (pin r) → RS N xo ≺ k → lPut (RC N xo) k l
              → RT* N xo l (pin p′) → (∀ {u u*} → SFair N xo asRow u u* → u* ≺ p′ → u ≺ r)
              → (∀ {k₀ b} → TR (LaneRec.tab (RC N xo)) k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
              → MJ.Jc N k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-j N {q} xo y ly pu y* fc bd (Joining.lane {q = q₀} xo₀ _ yl₀ _ _) lt =
        dec (q₀ ≟ᵖ q) (λ eq → bound-at N xo bd eq xo₀ (lrt xo₀ yl₀) lt) (λ ne → pin-past N xo y pu y* fc xo₀ ne (lrt xo₀ yl₀) (lst xo₀ yl₀) lt)
      bound-j N xo y ly pu y* fc bd (Joining.run () _) lt

      pin-bound : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′} (xo : oM N q (out a)) → RT N xo k (pin r) → RS N xo ≺ k → lPut (RC N xo) k l
                → RT* N xo l (pin p′) → (∀ {u u*} → SFair N xo asRow u u* → u* ≺ p′ → u ≺ r)
                → (∀ {k₀ b} → TR (LaneRec.tab (RC N xo)) k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
                → ∀ {k₀ b} → TR (Pd op N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      pin-bound N xo y ly pu y* fc bd x₀ lt = bound-j N xo y ly pu y* fc bd (j→ x₀) lt

      -- A lane's pin, with what bounds the pairs fair to its lane.
      -- A kept pin is homed: by its lane uncut, or by the value cutting
      -- its lane inside its connect, whose mark is of its instant.
      homed-kept : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r} (xo : oM N q (out a)) → Runs N q → RT N xo k (pin r) → RS N xo ≺ k
                 → Kept N q k r → Corr.Homed (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k → MHomed N k
      homed-kept N xo ro y ly (inj₁ nc) h = homed-lane N xo ro y ly nc h
      homed-kept N {k = k} xo ro y ly (inj₂ (ins , nr)) h =
        [ (λ nc → homed-lane N xo ro y ly nc h)
        , (λ { (q′ , a′ , x′ , lt , ie) →
               homed-at N (mark-row N x′) (mark≺ {q′} {k} lt (λ e → held-apart xo y ly (inj₂ (q′ , a′ , x′ , e)))) (trans (inst-⊕ q′ [ ix 0 ]) ie) }) ]′
        (left-on N xo y ins nr)

      pin-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r} (xo : oM N q (out a)) → Runs N q → (y : RT N xo k (pin r)) → RS N xo ≺ k → Kept N q k r
             → (pa : Corr.PinAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k r)
             → (∀ {u u*} → SFair N xo asRow u u* → u* ≺ proj₁ (proj₂ (proj₁ pa)) → u ≺ r)
             → MPinAt N k r
      pin-at N xo ro y ly kp ((l , p′ , y* , pu , bd) , h) fc =
        (l , p′ , pin-row* N xo ro y ly kp pu y*′ fc , lane-put← xo y ly pu , pin-bound N xo y ly pu y*′ fc bd) , homed-kept N xo ro y ly kp h
        where y*′ = rt*-of N xo y y*

      pin-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (Pd op N) k (pin r) → MJ.Jc N k (pin r) → MPinAt N k r
      pin-j N x (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
      pin-j N x (Joining.lane xo ro yl nc _) =
        pin-at N xo ro (lrt xo yl) (lst xo yl) (inj₁ nc) (Corr.pin→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo (lrt xo yl)))
          (lane-pin-fair (RC N xo) ⦃ rc-ok N xo ⦄ (rt-tab N xo (lrt xo yl)))
      pin-j N x (Joining.left xo ro yl nr ins) =
        pin-at N xo ro (lrt xo yl) (lst xo yl) (inj₂ (ins , nr)) (Corr.pin→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo (lrt xo yl)))
          (lane-pin-fair (RC N xo) ⦃ rc-ok N xo ⦄ (rt-tab N xo (lrt xo yl)))
      pin-j N x (Joining.run () _)

      pin→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (Pd op N) k (pin r) → MPinAt N k r
      pin→′ N x = pin-j N x (j→ x)

      -- A hand-off's row puts its own image, before every later row's.
      hand-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → HandAt N k → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                  → l ≼ φ′ N k′
      hand-before N {k} {l} {k′} h x pl x′ un′ nl′ lt =
        subst (_≼ φ′ N k′) (sym (hand-put N h pl)) (≺→≼ {φ′ N k} {φ′ N k′} (mono′ N x x′ tt un′ (hand-at-late h) nl′ lt))

      put-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
               → Pair N k k′ skip e′ → l ≼ φ′ N k′
      put-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.put-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo (lane-at xo y ee pu)) pu (rt-tab N xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      put-pair N x pl x′ un′ nl′ lt (outer o o′) = put-before-o N x pl x′ un′ nl′ lt o o′
      put-pair N x pl x′ un′ nl′ lt (apart ap)   = put-before-x N x pl x′ un′ nl′ lt ap
      put-pair N x pl x′ un′ nl′ lt (handed (inj₁ h)) = hand-before N h x pl x′ un′ nl′ lt
      put-pair N x pl x′ un′ nl′ lt (handed (inj₂ h′)) = put-hand N x pl x′ h′ lt

      put-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
      put-before′ N x pl x′ un′ nl′ lt = put-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      -- A skip's put shows nothing: a hand-off's its image, a source's
      -- and a lane's what the source and the lane show there.
      put-mute-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → SrcPut N k l → Σ (Ev (IE B)) λ e* → TR (Q′ N) l e* × Muted e*
      put-mute-src N (l′ , x₀ , pu , refl , _) =
        let (_ , y , mu) = CO.put-mute N x₀ pu in
        skip , j*← (Joining.step (each-skip N y (muted-end mu) (put-live N x₀ pu))) , inj₁ refl

      put-mute-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k l} (xo : oM N q (out a)) → Runs N q → RT N xo k skip → RS N xo ≺ k → ¬ Off N q k → Put′ N k l
                    → Σ (Ev (IE B)) λ e* → TR (Q′ N) l e* × Muted e*
      put-mute-lane N xo r y ly nc pl =
        let pu = lane-put→ xo y ly pl
            (e* , y* , mu) = Corr.put-mute (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo y) pu
        in e* , lane-row* N xo (runs→ N xo r) (rt*-of N xo y y*) (put-on N xo r y ly nc pu) (work-mu mu) , mu
        where
          work-mu : ∀ {e : Ev (IE B)} → Muted e → Work e
          work-mu (inj₁ refl)       = tt
          work-mu (inj₂ (_ , refl)) = tt

      put-mute-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l e} → MJ.Jc N k e → e ≡ skip → Put′ N k l → Σ (Ev (IE B)) λ e* → TR (Q′ N) l e* × Muted e*
      put-mute-j N (Joining.val xo) _ pl = put-mute-src N (outer-put N (inj₂ (_ , _ , xo , refl)) pl)
      put-mute-j N (Joining.step x₀) _ pl = put-mute-src N (src-put N x₀ pl)
      put-mute-j N (Joining.opin x₀) () pl
      put-mute-j N (Joining.oend x₀ _) () pl
      put-mute-j N (Joining.opass x₀ _) _ pl = put-mute-src N (src-put N x₀ pl)
      put-mute-j N (Joining.lane xo r yl nc _) refl pl = put-mute-lane N xo r (lrt xo yl) (lst xo yl) nc pl
      put-mute-j N (Joining.lend xo _ yl _ _ _) () pl
      put-mute-j N (Joining.lpass xo _ yl _ _ _) _ pl = ⊥-elim (lput-end (RC N xo) (lane-put→ xo (lrt xo yl) (lst xo yl) pl) (rt-tab N xo (lrt xo yl)))
      put-mute-j N (Joining.hand xo r yl nc h) _ pl =
        skip , subst (λ z → TR (Q′ N) z skip) (sym (hand-put N (_ , _ , xo , _ , lrt xo yl , lst xo yl , h , refl) pl))
                 (proj₁ (proj₂ (img-hand N xo r (lrt xo yl) (lst xo yl) nc h))) , inj₁ refl
      put-mute-j N (Joining.left _ _ _ _ _) () pl
      put-mute-j N (Joining.run () _)
      put-mute-j N (Joining.rend () _ _)
      put-mute-j N (Joining.rpass () _ _)
      put-mute-j N (Joining.rhand () _)

      pin-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
               → Pair N k k′ (pin r) e′ → l ≼ φ′ N k′
      pin-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.pin-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo (lane-at xo y ee pu)) pu (rt-tab N xo y′) (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      pin-pair N x pl x′ un′ nl′ lt (outer o _) = ⊥-elim (pin-not-outer x o)
      pin-pair N x pl x′ un′ nl′ lt (apart ap)  = pin-before-x N x pl x′ un′ nl′ lt ap
      pin-pair N x pl x′ un′ nl′ lt (handed (inj₁ h)) = ⊥-elim (hand-unpin N h x)
      pin-pair N x pl x′ un′ nl′ lt (handed (inj₂ h′)) = put-hand N x pl x′ h′ lt

      pin-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
      pin-before′ N x pl x′ un′ nl′ lt = pin-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      -- What an elaborated row shows, read back to the joiner.
      Back : ℕ → Pos → Ev (IE B) → Set
      Back N l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (Pd op N) k e × Unpinned e × ¬ Late′ N k × Matches e e′

      -- The value an elaborated lane row is of, its lane running and not
      -- cut off there.
      LaneOf : ℕ → Pos → Ev (IE B) → Set
      LaneOf N l e′ = Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → RT* N xo l e′ × Runs* N (val* N q) × ¬ Off* N (val* N q) l

      lane-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e′} → oM* N q* (out a*) → Lane* N q* a* l e′ → Runs* N q* → ¬ Off* N q* l → LaneOf N l e′
      lane-of N xo* y* r* nc* = lane-had N (lane-of* N xo* y*) r* nc*
        where
          lane-had : ∀ N {q* l e′} → (Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → RT* N xo l e′ × q* ≡ val* N q)
                  → Runs* N q* → ¬ Off* N q* l → LaneOf N l e′
          lane-had N (q , a , xo , y*′ , refl) r* nc* = q , a , xo , y*′ , r* , nc*

      shown-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → Work e′ → RT* N xo l e′
               → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × TR (LaneRec.tab (RC N xo)) k e × Unpinned e × ¬ RL (RC N xo) k × Matches e e′)
               → Back N l e′
      shown-at N xo r* nc* w y*′ (k , e , refl , x , un , nl , mt) =
        k , e , sym (lane-φ xo yk lt)
          , j← (Joining.lane xo ro (→lane N xo yk lt) (on← N xo ro yk lt un nl (≼-refl {lφ (RC N xo) k}) nc*) (work← w mt)) un , un
          , (λ l → nl (lane-late→ xo yk lt l)) , mt
        where
          yk = rt-of* N xo y*′ x
          lt = lane-past N xo yk
          ro = runs← N xo r*

      shown-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → Shown (One valuesOf) e′ → Work e′ → LaneOf N l e′ → Back N l e′
      shown-of N sh w (q , a , xo , y*′ , r* , nc*) = shown-at N xo r* nc* w y*′ (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt*-tab N xo y*′) sh)

      shown-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e′} → oM* N q* (out a*) → Runs* N q* → Lane* N q* a* l e′ → ¬ Off* N q* l
                 → Shown (One valuesOf) e′ → Work e′ → Back N l e′
      shown-lane N xo* r* y* nc* sh w = shown-of N sh w (lane-of N xo* y* r* nc*)

      lend-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → ¬ Hand* N l → MJ*.J.Done N l
               → RT* N xo l end → ∀ k {e} → l ≡ lφ (RC N xo) k → TR (LaneRec.tab (RC N xo)) k e
               → Unpinned e → ¬ RL (RC N xo) k → Matches e end → e ≡ end → Back N l end
      lend-end N xo r* nc* nh* d* y*′ k refl x un nl mt refl =
        k , end , sym (lane-φ xo yk lt)
          , j← (Joining.lend xo ro (→lane N xo yk lt) (on← N xo ro yk lt un nl (≼-refl {lφ (RC N xo) k}) nc*) (λ h → nh* (hand→* N xo yk h))
                 (Equivalence.from (done-lane N xo yk lt) d*)) tt , tt
          , (λ l′ → nl (lane-late→ xo yk lt l′)) , mt
        where
          yk = rt-of* N xo y*′ x
          lt = lane-past N xo yk
          ro = runs← N xo r*

      lend-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → ¬ Hand* N l → MJ*.J.Done N l
              → RT* N xo l end
              → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × TR (LaneRec.tab (RC N xo)) k e × Unpinned e × ¬ RL (RC N xo) k × Matches e end)
              → Back N l end
      lend-at N xo r* nc* nh* d* y*′ (k , e , eq , x , un , nl , mt) = lend-end N xo r* nc* nh* d* y*′ k eq x un nl mt (ends un mt)

      lend-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {l} → ¬ Hand* N l → MJ*.J.Done N l → LaneOf N l end → Back N l end
      lend-of N nh* d* (q , a , xo , y*′ , r* , nc*) = lend-at N xo r* nc* nh* d* y*′ (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt*-tab N xo y*′) tt)

      shown-lend : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l} → oM* N q* (out a*) → Runs* N q* → Lane* N q* a* l end → ¬ Off* N q* l → ¬ Hand* N l → MJ*.J.Done N l
                 → Back N l end
      shown-lend N xo* r* y* nc* nh* d* = lend-of N nh* d* (lane-of N xo* y* r* nc*)

      shown-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {l} → MJ*.J.Done N l → (Σ Pos λ c → oM N c end × l ≡ srcφ N c) → Back N l end
      shown-end N d* (c , xc , refl) =
        c , end , sym (mg-φ-src N xc (λ ()) tt) , j← (Joining.oend xc (Equivalence.from (done-src N xc) d*)) tt , tt , end-late xc , m-ee {B}

      shown-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → Shown (One valuesOf) e′ → MJ*.Jc N l e′ → Back N l e′
      shown-j N sh (Joining.val _)     = ⊥-elim sh
      shown-j N sh (Joining.step _)    = ⊥-elim sh
      shown-j N sh (Joining.opin _)    = ⊥-elim sh
      shown-j N sh (Joining.opass _ _) = ⊥-elim sh
      shown-j N sh (Joining.oend x* d*) = shown-end N d* (each-end← N x*)
      shown-j N sh (Joining.lane xo* r* y* nc* w)      = shown-lane N xo* r* y* nc* sh w
      shown-j N sh (Joining.lend xo* r* y* nc* nh* d*) = shown-lend N xo* r* y* nc* nh* d*
      shown-j N sh (Joining.lpass _ _ _ _ _ _) = ⊥-elim sh
      shown-j N sh (Joining.hand _ _ _ _ _)    = ⊥-elim sh
      shown-j N sh (Joining.left _ _ _ _ _)    = ⊥-elim sh
      shown-j N sh (Joining.run () _)
      shown-j N sh (Joining.rend () _ _)
      shown-j N sh (Joining.rpass () _ _)
      shown-j N sh (Joining.rhand () _)

      shown←′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′ → Back N l e′
      shown←′ N y sh = shown-j N sh (j*→ y)

      -- Two rows, one a hand-off's: twins.
      hand-inst : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′} → HandAt N k → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′
                → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      hand-inst N {k} {k′} h x′ un′ nl′ =
        dec (k′ ≟ᵖ k) (λ e → mk⇔ (λ _ → cong instantOf (sym e)) (λ _ → cong (λ z → instantOf (φ′ N z)) (sym e)))
                      (λ ne → let t = proj₁ (proj₂ (hand-twin N h x′ un′ nl′ ne)) in mk⇔ (Equivalence.from t) (Equivalence.to t))

      inst-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
                → Pair N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      inst-pair N x x′ un un′ nl nl′ (same xo y ly ee y′ ly′ ee′) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) (cong instantOf (sym (lane-φ xo y′ ly′))) refl refl
          (Corr.inst (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt-tab N xo y) (rt-tab N xo y′) (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′))
      inst-pair N x x′ un un′ nl nl′ (outer o o′) = inst-o N x x′ un un′ nl nl′ o o′
      inst-pair N x x′ un un′ nl nl′ (apart ap)   = inst-x N x x′ un un′ nl nl′ ap
      inst-pair N x x′ un un′ nl nl′ (handed (inj₁ h)) = hand-inst N h x′ un′ nl′
      inst-pair N x x′ un un′ nl nl′ (handed (inj₂ h′)) = flip-sym (hand-inst N h′ x un nl)
        where
          flip-sym : ∀ {A : Set} {a b c d : A} → (a ≡ b ⇔ c ≡ d) → (b ≡ a ⇔ d ≡ c)
          flip-sym i = mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e)))

      inst′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
            → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      inst′ N x x′ un un′ nl nl′ = inst-pair N x x′ un un′ nl nl′ (pair (part (j→ x)) (part (j→ x′)))

      home-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Unpinned e → ¬ Late′ N k → Part N k e → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      home-part N un nl (pmark {q} xo) =
        ⇔-subst (sym (trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) (inst-ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])))))
          (sym ic₁) (sym (inst-⊕ q [ ix 0 ])) refl
          (CO.home N xo tt (nl-ev (RO.corr N) xo (λ ())))
      home-part N un nl (psrc {k} x₀ ne up) =
        ⇔-subst (sym (trans (cong instantOf (mg-φ-src N x₀ ne (up un))) (src-inst N (RO.φ N k)))) (sym ic₁) refl refl
          (CO.home N x₀ (up un) (λ l → nl (src-late← x₀ l)))
      home-part N un nl (plane xo y ly ee _) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) refl refl refl (home-lane N xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
      home-part N un nl (phand {c = c} xo y ly _ _ h) =
        ⇔-subst (sym (trans (cong instantOf (hand-φ N xo y h)) (inst-⊕ (lφ (RC N xo) c) [ ix 0 ]))) refl (sym (inst-⊕ c [ ix 0 ])) refl
          (home-lane N xo y ly tt (lane-nl xo y ly (lane-end-late xo y ly)))

      home′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      home′ N x un nl = home-part N un nl (part (j→ x))

      -- A JOINER ROW OF AN INSTANT PLACES EVERY ROW OF ITS IMAGE'S: the
      -- least unpinned joiner row of the instant leads the joiner's,
      -- imaged with the instant's image; or it is put, homed only in the
      -- subscription's instant, which the row's image then shares.
      place-by : ∀ N ⦃ _ : OkAt Sp N ⦄ {k m} → MRow N k → instantOf (φ′ N k) ≡ instantOf m → MPlace N m
      place-by N {k} {m} (_ , x₁ , un₁ , nl₁ , _) ik =
        inj₁ (PlaceBy.place-by p c₁ (φ′ N) (Put′ N) (Late′ N) (Pd op N) (TR (Q′ N)) (row→′ N) (inst′ N) (home′ N) {m = m} x₁ un₁ nl₁ ik)

      -- A lane row leading its lane's instant, placed in the joiner's.
      place-lead : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : oM N q (out a)) → Runs N q → RT N xo k e → RS N xo ≺ k → ¬ Off N q k → Unpinned e
                 → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e → instantOf (lφ (RC N xo) k) ≡ instantOf m → MPlace N m
      place-lead N {e = end} {m} xo r y ly nc un nl im ie =
        dec (hand? N _)
          (λ h → place-by N {m = m} (hand-row N xo r y ly nc h)
                   (trans (cong instantOf (hand-φ N xo y h)) (trans (inst-⊕ (lφ (RC N xo) _) [ ix 0 ]) ie)))
          (λ nh → place-by N {m = m} (lane-merge N xo r y nc un nl im (λ _ → nh)) (trans (cong instantOf (lane-φ xo y ly)) ie))
      place-lead N {e = out _} {m} xo r y ly nc un nl im ie = place-by N {m = m} (lane-merge N xo r y nc un nl im (λ ())) (trans (cong instantOf (lane-φ xo y ly)) ie)
      place-lead N {e = skip} {m} xo r y ly nc un nl im ie = place-by N {m = m} (lane-merge N xo r y nc un nl im (λ ())) (trans (cong instantOf (lane-φ xo y ly)) ie)
      place-lead N {e = pin _} xo r y ly nc () nl im ie

      -- A value whose elaboration lies in `m`'s instant places `m`, by its
      -- mark.
      place-sup : ∀ N ⦃ _ : OkAt Sp N ⦄ {k a m} → oM N k (out a) → instantOf (val* N k) ≡ instantOf m → MPlace N m
      place-sup N {k} {m = m} x ie =
        place-by N {m = m} (mark-row N x) (trans (cong instantOf (mg-φ-mark N x)) (trans (inst-⊕ (val* N k) [ ix 0 ]) ie))

      -- A source row, imaged in `m`'s instant, places `m`.
      place-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e m} → oM N k e → Unpinned e → ¬ RO.Late N k → CO.Imaged N k e → instantOf (RO.φ N k) ≡ instantOf m → MPlace N m
      place-src N {k} {out a} {m} x _ _ _ ie = place-sup N {m = m} x (trans (inst-ˡ (RO.φ N k) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ie)
      place-src N {k} {skip} {m} x un nl im ie =
        place-by N {m = m} (src-merge N x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src N x (λ ()) un)) (trans (src-inst N (RO.φ N k)) ie))
      place-src N {k} {end} {m} x un nl im ie =
        place-by N {m = m} (src-merge N x (λ ()) un nl im) (trans (cong instantOf (mg-φ-src N x (λ ()) un)) (trans (src-inst N (RO.φ N k)) ie))
      place-src N {e = pin _} x () _ _ _

      -- A live row of the source's image places `m` of its instant.
      place-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′ m} → S* N l e′ → Live (S* N) l → instantOf l ≡ instantOf m → MPlace N m
      place-img N {l} {m = m} y lv il =
        [ [ (λ isp → inj₁ (inj₁ (trans (sym il) (trans isp (sym ic₁)))))
          , (λ { (_ , _ , x , un , nl , im , _ , ik) → place-src N {m = m} x un nl im (trans ik il) }) ]′
        , (λ h → inj₂ (heard-in ρι ρ* l m il (Out.hears Os h))) ]′ (CO.place N y lv)

      -- The source's place, read through `each`.
      place-each : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e*} → oM* N m e* → MPlace N m
      place-each N {m} x* = [ (λ i → inj₁ (inj₁ i)) , (λ { (_ , _ , y , lv , il) → place-img N {m = m} y lv il }) ]′ (img-each-at N x*)

      -- A value's marker places what lies past its elaborated value's
      -- marker in its instant.
      place-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m} → oM N q (out a) → (val* N q ⊕ [ ix 0 ]) ≼ m → instantOf (val* N q) ≡ instantOf m → MPlace N m
      place-mark N {q} {m = m} xo le ie =
        inj₁ (inj₂ (q ⊕ [ ix 0 ] , skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo
             , inj₁ (subst (_≼ m) (sym (mg-φ-mark N xo)) le)
             , trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) ie)))

      place-v : ∀ N ⦃ _ : OkAt Sp N ⦄ {q*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → MPlace N (q* ⊕ [ ix 0 ])
      place-v N (q , a , xo , refl) = place-mark N {m = val* N q ⊕ [ ix 0 ]} xo (≼-refl {val* N q ⊕ [ ix 0 ]}) (sym (inst-⊕ (val* N q) [ ix 0 ]))

      place-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a*} → oM* N q* (out a*) → MPlace N (q* ⊕ [ ix 0 ])
      place-val N xo* = place-v N (mg-val← N xo*)

      place-row : ∀ N {q a k e₀ m} (xo : oM N q (out a)) → RT N xo k e₀
                → lφ (RC N xo) k ≼ m → instantOf (lφ (RC N xo) k) ≡ instantOf m → MRow N k → MPlace N m
      place-row N {k = k} {m = m} xo yk le ie (e₁ , x₁ , un₁ , nl₁ , im₁) =
        inj₁ (inj₂ (k , e₁ , x₁ , un₁ , nl₁ , im₁ , inj₁ (subst (_≼ m) (sym (lane-φ xo yk lt)) le)
             , subst (λ z → instantOf z ≡ instantOf m) (sym (lane-φ xo yk lt)) ie))
        where lt = lane-past N xo yk

      -- A lane row placed by its lane, placed in the joiner's: at its
      -- elaborated subscription's instant by its seat's row.  A lane's
      -- end placing what follows it hands off, or is the joiner's own.
      place-in : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e*} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → RT* N xo m e*
               → instantOf m ≡ instantOf (RS* N xo)
                 ⊎ Σ Pos (λ k → Σ (Ev B) λ e → TR (LaneRec.tab (RC N xo)) k e × Unpinned e × ¬ RL (RC N xo) k × Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e
                     × (lφ (RC N xo) k ≼ m ⊎ Corr.Leads (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k) × instantOf (lφ (RC N xo) k) ≡ instantOf m)
               → MPlace N m
      place-in N {m = m} xo r _ _ (inj₁ ie) = place-by N {m = m} (seat-row N xo r) (trans (SO.seat-img N xo) (sym ie))
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , e , x , un , nl , im , inj₂ ld , ie)) =
        [ (λ nc → place-lead N {m = m} xo r yk (lane-past N xo yk) nc un nl im ie) , (λ { (_ , _ , x′ , ie′) → place-sup N {m = m} x′ ie′ }) ]′
          (lead-on N xo r yk (lane-past N xo yk) un nl ld ie nc*)
        where yk = rt-of* N xo y*′ x
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , end , x , un , nl , im , inj₁ le , ie)) =
        dec (hand? N k)
          (λ h → place-by N {m = m} (hand-row N xo r yk (lane-past N xo yk) nc h)
                   (trans (cong instantOf (hand-φ N xo yk h)) (trans (inst-⊕ (lφ (RC N xo) k) [ ix 0 ]) ie)))
          (λ nh → place-row N {m = m} xo yk le ie (lane-merge N xo r yk nc un nl im (λ _ → nh)))
        where
          yk = rt-of* N xo y*′ x
          nc = on← N xo r yk (lane-past N xo yk) un nl le nc*
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , out v , x , un , nl , im , inj₁ le , ie)) =
        place-row N {m = m} xo yk le ie (lane-merge N xo r yk (on← N xo r yk (lane-past N xo yk) un nl le nc*) un nl im (λ ()))
        where yk = rt-of* N xo y*′ x
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , skip , x , un , nl , im , inj₁ le , ie)) =
        place-row N {m = m} xo yk le ie (lane-merge N xo r yk (on← N xo r yk (lane-past N xo yk) un nl le nc*) un nl im (λ ()))
        where yk = rt-of* N xo y*′ x
      place-in N xo r nc* y*′ (inj₂ (k , pin _ , x , () , _))

      -- An elaborated lane row past the elaborated lane's end lies in the
      -- end's burst (`InvAt.burst`), so in its instant: placed by the plain
      -- end whose image the end is.
      place-past-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e* c} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → RT* N xo m e*
                     → TR (ETab (RC N xo) N) c end → c ≺ m → MPlace N m
      place-past-end N {q} {a} {m} {c = c} xo r nc* y*′ yc cm =
        place-in N {m = m} xo r nc* y*′ (inj₂ (k , e , x , un , nl , (end , subst (λ z → TR (ETab (RC N xo) N) z end) eq yc , mt)
                                       , inj₁ (subst (_≼ m) eq (≺→≼ {c} {m} cm)) , subst (λ z → instantOf z ≡ instantOf m) eq ie))
        where
          sh = Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) yc tt
          k : Pos
          k = proj₁ sh
          e : Ev B
          e = proj₁ (proj₂ sh)
          eq : c ≡ lφ (RC N xo) k
          eq = proj₁ (proj₂ (proj₂ sh))
          x = proj₁ (proj₂ (proj₂ (proj₂ sh)))
          un = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sh))))
          nl = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          mt = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          bu = InvAt.burst (tab-at n (elab ρι² (f (LaneRec.a (RC N xo)))) {ρ*h} uρ*h Dh (LaneRec.adm* (RC N xo)) N) yc (rt*-tab N xo y*′) cm
          w : Pos
          w = proj₁ bu
          ie : instantOf c ≡ instantOf m
          ie = trans (inside-inst w c (proj₁ (proj₂ (proj₂ bu)))) (sym (inside-inst w m (proj₂ (proj₂ (proj₂ bu)))))

      place-live : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e*} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → RT* N xo m e* → Live (TR (Q′ N)) m
                 → Live (TR (ETab (RC N xo) N)) m ⊎ (Σ Pos λ c → TR (ETab (RC N xo) N) c end × c ≺ m) → MPlace N m
      place-live N xo r nc* y*′ lv (inj₁ lv′)           = [ place-in N xo r nc* y*′ , inj₂ ]′ (Corr.place (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt*-tab N xo y*′) lv′)
      place-live N xo r nc* y*′ lv (inj₂ (c , yc , cm)) = place-past-end N xo r nc* y*′ yc cm

      place-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e*} → Live (TR (Q′ N)) m → LaneOf N m e* → MPlace N m
      place-of N {m} lv (q , a , xo , y*′ , r* , nc*) =
        place-live N xo (runs← N xo r*) nc* y*′ lv (live? (ETab (RC N xo) N) m)

      place-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* m e*} → oM* N q* (out a*) → Runs* N q* → Lane* N q* a* m e* → ¬ Off* N q* m → Live (TR (Q′ N)) m → MPlace N m
      place-lane N xo* r* y* nc* lv = place-of N lv (lane-of N xo* y* r* nc*)

      -- An elaborated hand-off's row: past the end of the elaborated lane
      -- it hands off from, placed by the plain hand-off's.
      place-hand : ∀ N ⦃ _ : OkAt Sp N ⦄ {c*} → Hand* N c* → LaneOf N c* end → MPlace N (c* ⊕ [ ix 0 ])
      place-hand N {c*} h* (q , a , xo , y*′ , r*′ , nc*′) = go (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (rt*-tab N xo y*′) tt)
        where
          ro = runs← N xo r*′
          go : (Σ Pos λ k → Σ (Ev B) λ e → c* ≡ lφ (RC N xo) k × TR (LaneRec.tab (RC N xo)) k e × Unpinned e × ¬ RL (RC N xo) k × Matches e end)
             → MPlace N (c* ⊕ [ ix 0 ])
          go (k , e , eq , x , un , nl , mt) =
            place-by N {m = c* ⊕ [ ix 0 ]} (hand-row N xo ro yk lt nc h) (cong instantOf (trans (hand-φ N xo yk h) (cong (_⊕ [ ix 0 ]) (sym eq))))
            where
              yk = rt-of* N xo y*′ (subst (TR (LaneRec.tab (RC N xo)) k) (ends un mt) x)
              lt = lane-past N xo yk
              h = hand*← N xo yk (subst (Hand* N) eq h*)
              nc = on← N xo ro yk lt tt (lane-nl xo yk lt (lane-end-late xo yk lt)) (≼-refl {lφ (RC N xo) k}) (subst (λ z → ¬ Off* N (val* N q) z) eq nc*′)

      place-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → Live (TR (Q′ N)) m → MJ*.Jc N m e′ → MPlace N m
      place-j N lv (Joining.val xo*)                    = place-val N xo*
      place-j N _  (Joining.step x*)                    = place-each N x*
      place-j N _  (Joining.opin x*)                    = place-each N x*
      place-j N _  (Joining.oend x* _)                  = place-each N x*
      place-j N _  (Joining.opass x* _)                 = place-each N x*
      place-j N lv (Joining.lane xo* r* y* nc* _)    = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.lend xo* r* y* nc* _ _)  = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.lpass xo* r* y* nc* _ _)  = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.hand xo* r* y* nc* h*)   = place-hand N h* (lane-of N xo* y* r* nc*)
      place-j N {m} lv (Joining.left xo* r* y* nr ins) =
        [ (λ nc* → place-lane N xo* r* y* nc* lv) , (λ { (_ , _ , x′ , ie) → place-sup N {m = m} x′ ie }) ]′ (left-on* N xo* y* ins nr)
      place-j N lv (Joining.run () _)
      place-j N lv (Joining.rend () _ _)
      place-j N lv (Joining.rpass () _ _)
      place-j N lv (Joining.rhand () _)

      place′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m → MPlace N m
      place′ N y lv = place-j N lv (j*→ y)

      j-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr {B} p c₁ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (Pd op N)) (TR (Q′ N))
      j-corr N = record
        { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; put-mute = (λ x pl → put-mute-j N (j→ x) refl pl) ; pin-before = pin-before′ N
        ; shown← = shown←′ N ; place = place′ N ; mono = mono′ N ; inst = inst′ N ; home = home′ N }
