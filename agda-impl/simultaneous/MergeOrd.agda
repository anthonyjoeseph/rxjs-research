{-# OPTIONS --guardedness #-}

module simultaneous.MergeOrd where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Bool using (T; true)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; inside)
open import denotation.Laws.Worlds using (InvAt; inside-⊑; ⊕-identityʳ)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.HorizonCorr using (ix0-first)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; Work; pin; _≼_; _≺_; Ev; out; skip; end; module Joining)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Modulus using (≺-trans; ≼-refl; ticks; ≺→≼; ≺-ext)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Corr; nl-ev)
open import simultaneous.TableKit using (TR; m-ss; m-ee; ends) renaming (M to Matches)
open import simultaneous.Attribution using (One; Shown; Live)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.TableEnv using (LinkedOn; lv-of; Ren; Tab; tab-at; Admits; EnvR; lw; lw*; Aligned; maps; inst-ˡ)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)
open import denotation.Up using (up)
open import simultaneous.MergeCorr using (dec; pin-skip; work←; ⇔-subst)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.CorrPlace using (module PlaceBy)

-- Past a position and not its first child: past that child.
mark≺ : ∀ {j z} → j ≺ z → ¬ z ≡ j ⊕ [ ix 0 ] → (j ⊕ [ ix 0 ]) ≺ z
mark≺ {j} {z} lt ne with ⊑? (j ⊕ [ ix 0 ]) z
... | no nu              = ix0-first lt nu
... | yes ([] , eq)      = ⊥-elim (ne (trans eq (⊕-identityʳ (j ⊕ [ ix 0 ]))))
... | yes (l ∷ ys , eq)  = subst ((j ⊕ [ ix 0 ]) ≺_) (sym eq) (≺-ext (j ⊕ [ ix 0 ]) ys)

-- A row inside another is of its instant.
inside-inst : ∀ r k → T (inside r k) → instantOf k ≡ instantOf r
inside-inst r k ins = trans (cong instantOf (proj₂ (inside-⊑ r k ins))) (inst-⊕ r (proj₁ (inside-⊑ r k ins)))

-- A JOINER'S CORRESPONDENCE (`OrdBy.Fields.j-corr`), ASSEMBLED; the plain
-- merge's is its instance (`OverOrd`).  One part's rows carry their
-- part's correspondence over field by field, across parts as
-- `MergeParts` orders them.  A lane row placed by its lane leading its instant
-- is placed in the merge's by the least merge row of that instant
-- (`place-lead`, over `least-tr`).
--
-- A lane's row past the lane's end is placed by the lane's own
-- correspondence, whose pins hold past its end; an elaborated lane row
-- past the lane's end shares its instant with that end (`place-past-end`).
module MergeOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeParts n f s ρ uρ ρι ρ* uρ* env p p* ad ad* public

  -- A JOINER'S CORRESPONDENCE, ASSEMBLED, given where its end is decided
  -- as its image's.
  module OrdBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
               (J : Joiners.Joiner Os Ls Lc al lk) where
    open Joiners Os Ls Lc al lk
    open Joins J
    open LC.Over Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr; lane-pin-fair)
    open PartsBy Os Ls Lc al lk J public

    module Fields (done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c))
                  (done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                             → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC N xo) c)) where
      open Imaged done-src done-lane

      ----------------------------------------------------------------------
      -- THE FIELDS.  Each splits its row's join by pattern, never by a
      -- `with`: a `with` here abstracts over a context holding the
      -- elaborated tables.
      row-step : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} (x₀ : oM N k skip) → (CO.Imaged N k skip × ¬ RO.Late N k) ⊎ (_≡_ {A = Ev A} skip skip × CO.PutAt N k)
               → (MImaged N k skip × ¬ Late′ N k) ⊎ (_≡_ {A = Ev B} skip skip × MPutAt N k)
      row-step N x₀ (inj₁ (im , nl)) = inj₁ (img-step N x₀ nl im , λ l → nl (src-late→ x₀ l))
      row-step N x₀ (inj₂ (_ , pa))  = inj₂ (refl , putAt-src N x₀ pa)

      row-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → (y : LM a (q ⊕ [ ix 1 ]) N k e) (ly : (q ⊕ [ ix 1 ]) ≺ k) → ¬ Off N q k → Work e → Unpinned e
               → (Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e × ¬ RL (RC N xo) k) ⊎ (e ≡ skip × Corr.PutAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k)
               → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
      row-lane N xo r y ly nc w un (inj₁ (im , nl)) = inj₁ (img-lane N xo r y ly un nl nc w im , λ l → nl (lane-late→ xo y ly l))
      row-lane N xo r y ly nc w _ (inj₂ (eq , pa)) = inj₂ (eq , putAt-lane N xo r y ly nc pa)

      row-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → MJ.Jc N k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
      row-j N (Joining.val xo) un                    = inj₁ (img-mark N xo , mark-late xo)
      row-j N (Joining.step x₀) un                   = row-step N x₀ (CO.row→ N x₀ tt)
      row-j N (Joining.opin _) un                    = ⊥-elim un
      row-j N (Joining.oend x₀ d) un                 = inj₁ (img-end N x₀ d , end-late x₀)
      row-j N (Joining.opass x₀ nd) un               = inj₁ (img-pass N x₀ nd , end-late x₀)
      row-j N (Joining.lane xo r (y , ly) nc w) un    = row-lane N xo r y ly nc w un (Corr.row→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y un)
      row-j N (Joining.lend xo r (y , ly) nc nh d) un  = inj₁ (img-lend N xo r y ly nc nh d , lane-end-late xo y ly)
      row-j N (Joining.lpass xo r (y , ly) nc nh nd) un = inj₁ (img-lpass N xo r y ly nc nh nd , lane-end-late xo y ly)
      row-j N (Joining.hand _ _ _ _ ()) un
      row-j N (Joining.left _ _ _ _ _) un            = ⊥-elim un
      row-j N (Joining.run () _) un
      row-j N (Joining.rend () _ _) un
      row-j N (Joining.rpass () _ _) un
      row-j N (Joining.rhand () _) un

      row→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → (MImaged N k e × ¬ Late′ N k) ⊎ (e ≡ skip × MPutAt N k)
      row→′ N x un = row-j N (j→ x) un

      late-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → ¬ Off N q k
                → e ≡ skip × Corr.PutAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k → e ≡ skip × MPutAt N k
      late-lane N xo r y ly nc (eq , pa) = eq , putAt-lane N xo r y ly nc pa

      late-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → MJ.Jc N k e → e ≡ skip × MPutAt N k
      late-j N l (Joining.val xo)    = ⊥-elim (mark-late xo l)
      late-j N l (Joining.step x₀)   = refl , putAt-src N x₀ (proj₂ (CO.late-put N (src-late→ x₀ l) x₀))
      late-j N l (Joining.opin x₀)   = ⊥-elim (pin-skip (proj₁ (CO.late-put N (src-late→ x₀ l) x₀)))
      late-j N l (Joining.oend x₀ _)  = ⊥-elim (end-late x₀ l)
      late-j N l (Joining.opass x₀ _) = ⊥-elim (end-late x₀ l)
      late-j N l (Joining.lane xo r (y , ly) nc _) = late-lane N xo r y ly nc (Corr.late-put (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-late→ xo y ly l) y)
      late-j N l (Joining.lend xo _ (y , ly) _ _ _)  = ⊥-elim (lane-end-late xo y ly l)
      late-j N l (Joining.lpass xo _ (y , ly) _ _ _) = ⊥-elim (lane-end-late xo y ly l)
      late-j N l (Joining.hand _ _ _ _ ())
      late-j N l (Joining.left xo _ (y , ly) _ _) = ⊥-elim (pin-skip (proj₁ (Corr.late-put (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-late→ xo y ly l) y)))
      late-j N l (Joining.run () _)
      late-j N l (Joining.rend () _ _)
      late-j N l (Joining.rpass () _ _)
      late-j N l (Joining.rhand () _)

      late-put′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → Late′ N k → TR (Pd op N) k e → e ≡ skip × MPutAt N k
      late-put′ N l x = late-j N l (j→ x)

      -- A lane pin's connect bounds the values imaged before its elaborated
      -- pin: its own lane's as the lane says.
      bound-same : ∀ N {q a r p′ a₀ k₀ b} (xo : oM N q (out a)) → a₀ ≡ a
                 → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
                 → LM a₀ (q ⊕ [ ix 1 ]) N k₀ (out b) → (q ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-same N {p′ = p′} xo refl bd y₀ ly₀ lt = bd y₀ (subst (_≺ p′) (lane-φ xo y₀ ly₀) lt)

      bound-at : ∀ N {q a r p′ q₀ a₀ k₀ b} (xo : oM N q (out a))
               → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
               → q₀ ≡ q → oM N q₀ (out a₀) → LM a₀ (q₀ ⊕ [ ix 1 ]) N k₀ (out b) → (q₀ ⊕ [ ix 1 ]) ≺ k₀ → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-at N xo bd refl xo₀ y₀ ly₀ lt = bound-same N xo (o-func xo₀ xo) bd y₀ ly₀ lt

      bound-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a r p′ k₀ b} (xo : oM N q (out a))
              → (∀ {u u*} → LFair N q true u u* → u* ≺ p′ → u ≺ r)
              → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
              → MJ.Jc N k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      bound-j N {q} xo fc bd (Joining.lane {q = q₀} xo₀ _ (y₀ , ly₀) _ _) lt =
        dec (q₀ ≟ᵖ q) (λ eq → bound-at N xo bd eq xo₀ y₀ ly₀ lt) (λ ne → pin-past-x N xo fc xo₀ ne y₀ ly₀ lt)
      bound-j N xo fc bd (Joining.run () _) lt

      pin-bound : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a r p′} (xo : oM N q (out a))
                → (∀ {u u*} → LFair N q true u u* → u* ≺ p′ → u ≺ r)
                → (∀ {k₀ b} → LM a (q ⊕ [ ix 1 ]) N k₀ (out b) → lφ (RC N xo) k₀ ≺ p′ → k₀ ≺ r)
                → ∀ {k₀ b} → TR (Pd op N) k₀ (out b) → φ′ N k₀ ≺ p′ → k₀ ≺ r
      pin-bound N xo fc bd x₀ lt = bound-j N xo fc bd (j→ x₀) lt

      -- A lane's pin, with what bounds the pairs fair to its lane.
      -- A kept pin is homed: by its lane uncut, or by the value cutting
      -- its lane inside its connect, whose mark is of its instant.
      homed-kept : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                 → Kept N q k r → Corr.Homed (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k → MHomed N k
      homed-kept N xo ro y ly (inj₁ nc) h = homed-lane N xo ro y ly nc h
      homed-kept N {k = k} xo ro y ly (inj₂ (ins , nr)) h =
        [ (λ nc → homed-lane N xo ro y ly nc h)
        , (λ { (q′ , a′ , x′ , lt , ie) →
               homed-at N (mark-row N x′) (mark≺ {q′} {k} lt (λ e → held-apart xo y ly (inj₂ (q′ , a′ , x′ , e)))) (trans (inst-⊕ q′ [ ix 0 ]) ie) }) ]′
        (left-on N xo y ins nr)

      pin-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → Kept N q k r
             → (pa : Corr.PinAt (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k r)
             → (∀ {u u*} → LFair N q true u u* → u* ≺ proj₁ (proj₂ (proj₁ pa)) → u ≺ r)
             → MPinAt N k r
      pin-at N xo ro y ly kp ((l , p′ , y* , pu , bd) , h) fc =
        (l , p′ , pin-row* N xo ro y ly kp pu y* fc , lane-put← xo y ly pu , pin-bound N xo fc bd) , homed-kept N xo ro y ly kp h

      pin-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (Pd op N) k (pin r) → MJ.Jc N k (pin r) → MPinAt N k r
      pin-j N x (Joining.opin x₀)                = ⊥-elim (no-opin x x₀)
      pin-j N x (Joining.lane xo ro (y , ly) nc _) =
        pin-at N xo ro y ly (inj₁ nc) (Corr.pin→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y) (lane-pin-fair (RC N xo) ⦃ rc-ok N xo ⦄ y)
      pin-j N x (Joining.left xo ro (y , ly) nr ins) =
        pin-at N xo ro y ly (inj₂ (ins , nr)) (Corr.pin→ (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y) (lane-pin-fair (RC N xo) ⦃ rc-ok N xo ⦄ y)
      pin-j N x (Joining.run () _)

      pin→′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r} → TR (Pd op N) k (pin r) → MPinAt N k r
      pin→′ N x = pin-j N x (j→ x)

      put-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
               → Pair N k k′ skip e′ → l ≼ φ′ N k′
      put-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.put-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      put-pair N x pl x′ un′ nl′ lt (outer o o′) = put-before-o N x pl x′ un′ nl′ lt o o′
      put-pair N x pl x′ un′ nl′ lt (apart ap)   = put-before-x N x pl x′ un′ nl′ lt ap
      put-pair N x pl x′ un′ nl′ lt (handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
      put-pair N x pl x′ un′ nl′ lt (handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

      put-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′ e′} → TR (Pd op N) k skip → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
      put-before′ N x pl x′ un′ nl′ lt = put-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      pin-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
               → Pair N k k′ (pin r) e′ → l ≼ φ′ N k′
      pin-pair N {l = l} x pl x′ un′ nl′ lt (same xo y ly ee y′ ly′ ee′) =
        subst (l ≼_) (sym (lane-φ xo y′ ly′))
          (Corr.pin-before (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) (lane-at xo y ee pu) pu y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
        where pu = lane-put→ xo y ly pl
      pin-pair N x pl x′ un′ nl′ lt (outer o _) = ⊥-elim (pin-not-outer x o)
      pin-pair N x pl x′ un′ nl′ lt (apart ap)  = pin-before-x N x pl x′ un′ nl′ lt ap
      pin-pair N x pl x′ un′ nl′ lt (handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
      pin-pair N x pl x′ un′ nl′ lt (handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

      pin-before′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l k′ e′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′ → l ≼ φ′ N k′
      pin-before′ N x pl x′ un′ nl′ lt = pin-pair N x pl x′ un′ nl′ lt (pair (part (j→ x)) (part (j→ x′)))

      -- What an elaborated row shows, read back to the merge.
      Back : ℕ → Pos → Ev (IE B) → Set
      Back N l e′ = Σ Pos λ k → Σ (Ev B) λ e → l ≡ φ′ N k × TR (Pd op N) k e × Unpinned e × ¬ Late′ N k × Matches e e′

      -- The value an elaborated lane row is of, its lane running and not
      -- cut off there.
      LaneOf : ℕ → Pos → Ev (IE B) → Set
      LaneOf N l e′ = Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e′ × Runs* N (val* N q) × ¬ Off* N (val* N q) l

      lane-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e′} → oM* N q* (out a*) → LnM* N q* a* l e′ → Runs* N q* → ¬ Off* N q* l → LaneOf N l e′
      lane-of N xo* y* r* nc* = lane-had N (mg-lane-of* N xo* (proj₁ y*)) r* nc*
        where
          lane-had : ∀ N {q* l e′} → (Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ _ → LM* a (st* N q) N l e′ × q* ≡ val* N q)
                  → Runs* N q* → ¬ Off* N q* l → LaneOf N l e′
          lane-had N (q , a , xo , y*′ , refl) r* nc* = q , a , xo , y*′ , r* , nc*

      shown-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → Work e′
               → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e e′)
               → Back N l e′
      shown-at N xo r* nc* w (k , e , refl , yk , un , nl , mt) =
        k , e , sym (lane-φ xo yk lt)
          , j← (Joining.lane xo ro (yk , lt) (on← N xo ro yk lt un nl (≼-refl {lφ (RC N xo) k}) nc*) (work← w mt)) un , un
          , (λ l → nl (lane-late→ xo yk lt l)) , mt
        where
          lt = lane-past N xo yk
          ro = runs← N xo r*

      shown-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → Shown (One valuesOf) e′ → Work e′ → LaneOf N l e′ → Back N l e′
      shown-of N sh w (q , a , xo , y*′ , r* , nc*) = shown-at N xo r* nc* w (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y*′ sh)

      shown-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e′} → oM* N q* (out a*) → Runs* N q* → LnM* N q* a* l e′ → ¬ Off* N q* l
                 → Shown (One valuesOf) e′ → Work e′ → Back N l e′
      shown-lane N xo* r* y* nc* sh w = shown-of N sh w (lane-of N xo* y* r* nc*)

      lend-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → MJ*.J.Done N l
               → ∀ k {e} → l ≡ lφ (RC N xo) k → LM a (q ⊕ [ ix 1 ]) N k e
               → Unpinned e → ¬ RL (RC N xo) k → Matches e end → e ≡ end → Back N l end
      lend-end N xo r* nc* d* k refl yk un nl mt refl =
        k , end , sym (lane-φ xo yk lt)
          , j← (Joining.lend xo ro (yk , lt) (on← N xo ro yk lt un nl (≼-refl {lφ (RC N xo) k}) nc*) (λ ())
                 (Equivalence.from (done-lane N xo yk lt) d*)) tt , tt
          , (λ l′ → nl (lane-late→ xo yk lt l′)) , mt
        where
          lt = lane-past N xo yk
          ro = runs← N xo r*

      lend-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l} (xo : oM N q (out a)) → Runs* N (val* N q) → ¬ Off* N (val* N q) l → MJ*.J.Done N l
              → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ lφ (RC N xo) k × LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Matches e end)
              → Back N l end
      lend-at N xo r* nc* d* (k , e , eq , yk , un , nl , mt) = lend-end N xo r* nc* d* k eq yk un nl mt (ends un mt)

      lend-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {l} → MJ*.J.Done N l → LaneOf N l end → Back N l end
      lend-of N d* (q , a , xo , y*′ , r* , nc*) = lend-at N xo r* nc* d* (Corr.shown← (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y*′ tt)

      shown-lend : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l} → oM* N q* (out a*) → Runs* N q* → LnM* N q* a* l end → ¬ Off* N q* l → MJ*.J.Done N l → Back N l end
      shown-lend N xo* r* y* nc* d* = lend-of N d* (lane-of N xo* y* r* nc*)

      shown-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {l} → MJ*.J.Done N l → (Σ Pos λ c → oM N c end × l ≡ srcφ N c) → Back N l end
      shown-end N d* (c , xc , refl) =
        c , end , sym (mg-φ-src N xc (λ ()) tt) , j← (Joining.oend xc (Equivalence.from (done-src N xc) d*)) tt , tt , end-late xc , m-ee {B}

      shown-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → Shown (One valuesOf) e′ → MJ*.Jc N l e′ → Back N l e′
      shown-j N sh (Joining.val _)     = ⊥-elim sh
      shown-j N sh (Joining.step _)    = ⊥-elim sh
      shown-j N sh (Joining.opin _)    = ⊥-elim sh
      shown-j N sh (Joining.opass _ _) = ⊥-elim sh
      shown-j N sh (Joining.oend x* d*) = shown-end N d* (each-end← N x*)
      shown-j N sh (Joining.lane xo* r* y* nc* w)    = shown-lane N xo* r* y* nc* sh w
      shown-j N sh (Joining.lend xo* r* y* nc* _ d*) = shown-lend N xo* r* y* nc* d*
      shown-j N sh (Joining.lpass _ _ _ _ _ _) = ⊥-elim sh
      shown-j N sh (Joining.hand _ _ _ _ ())
      shown-j N sh (Joining.left _ _ _ _ _)    = ⊥-elim sh
      shown-j N sh (Joining.run () _)
      shown-j N sh (Joining.rend () _ _)
      shown-j N sh (Joining.rpass () _ _)
      shown-j N sh (Joining.rhand () _)

      shown←′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {l e′} → TR (Q′ N) l e′ → Shown (One valuesOf) e′ → Back N l e′
      shown←′ N y sh = shown-j N sh (j*→ y)


      inst-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′
                → Pair N k k′ e e′ → (instantOf (φ′ N k) ≡ instantOf (φ′ N k′) ⇔ instantOf k ≡ instantOf k′)
      inst-pair N x x′ un un′ nl nl′ (same xo y ly ee y′ ly′ ee′) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) (cong instantOf (sym (lane-φ xo y′ ly′))) refl refl
          (Corr.inst (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′))
      inst-pair N x x′ un un′ nl nl′ (outer o o′) = inst-o N x x′ un un′ nl nl′ o o′
      inst-pair N x x′ un un′ nl nl′ (apart ap)   = inst-x N x x′ un un′ nl nl′ ap
      inst-pair N x x′ un un′ nl nl′ (handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
      inst-pair N x x′ un un′ nl nl′ (handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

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
      home-part N un nl (plane xo y ly ee) =
        ⇔-subst (cong instantOf (sym (lane-φ xo y ly))) refl refl refl (home-lane N xo y ly (unp₀ ee un) (lane-nl xo y ly nl))
      home-part N un nl (phand _ _ _ ())

      home′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → (instantOf (φ′ N k) ≡ instantOf c₁ ⇔ instantOf k ≡ instantOf p)
      home′ N x un nl = home-part N un nl (part (j→ x))

      -- A MERGE ROW OF AN INSTANT PLACES EVERY ROW OF ITS IMAGE'S: the
      -- least unpinned merge row of the instant leads the merge's, imaged
      -- with the instant's image; or it is put, homed only in the
      -- subscription's instant, which the row's image then shares.
      place-by : ∀ N ⦃ _ : OkAt Sp N ⦄ {k m} → MRow N k → instantOf (φ′ N k) ≡ instantOf m → MPlace N m
      place-by N {k} {m} (_ , x₁ , un₁ , nl₁ , _) ik =
        PlaceBy.place-by p c₁ (φ′ N) (Put′ N) (Late′ N) (Pd op N) (TR (Q′ N)) (row→′ N) (inst′ N) (home′ N) {m = m} x₁ un₁ nl₁ ik

      -- A lane row leading its lane's instant, placed in the merge's.
      place-lead : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e m} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → ¬ Off N q k → Unpinned e
                 → ¬ RL (RC N xo) k → Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e → instantOf (lφ (RC N xo) k) ≡ instantOf m → MPlace N m
      place-lead N {m = m} xo r y ly nc un nl im ie = place-by N {m = m} (lane-merge N xo r y nc un nl im (λ _ ())) (trans (cong instantOf (lane-φ xo y ly)) ie)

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
      place-img N {m = m} y lv il =
        [ (λ isp → inj₁ (trans (sym il) (trans isp (sym ic₁))))
        , (λ { (_ , _ , x , un , nl , im , _ , ik) → place-src N {m = m} x un nl im (trans ik il) }) ]′ (CO.place N y lv)

      -- The source's place, read through `each`.
      place-each : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e*} → oM* N m e* → MPlace N m
      place-each N {m} x* = [ inj₁ , (λ { (_ , _ , y , lv , il) → place-img N {m = m} y lv il }) ]′ (img-each-at N x*)

      -- A value's marker places what lies past its elaborated lane's
      -- subscription in its instant.
      place-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m} → oM N q (out a) → (val* N q ⊕ [ ix 0 ]) ≼ m → instantOf (val* N q) ≡ instantOf m → MPlace N m
      place-mark N {q} {m = m} xo le ie =
        inj₂ (q ⊕ [ ix 0 ] , skip , j← (Joining.val xo) tt , tt , mark-late xo , img-mark N xo
             , inj₁ (subst (_≼ m) (sym (mg-φ-mark N xo)) le)
             , trans (cong instantOf (mg-φ-mark N xo)) (trans (inst-⊕ (val* N q) [ ix 0 ]) ie))

      place-v : ∀ N ⦃ _ : OkAt Sp N ⦄ {q*} → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → MPlace N (q* ⊕ [ ix 0 ])
      place-v N (q , a , xo , refl) = place-mark N {m = val* N q ⊕ [ ix 0 ]} xo (≼-refl {val* N q ⊕ [ ix 0 ]}) (sym (inst-⊕ (val* N q) [ ix 0 ]))

      place-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a*} → oM* N q* (out a*) → MPlace N (q* ⊕ [ ix 0 ])
      place-val N xo* = place-v N (mg-val← N xo*)

      place-row : ∀ N {q a k e₀ m} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀
                → lφ (RC N xo) k ≼ m → instantOf (lφ (RC N xo) k) ≡ instantOf m → MRow N k → MPlace N m
      place-row N {k = k} {m = m} xo yk le ie (e₁ , x₁ , un₁ , nl₁ , im₁) =
        inj₂ (k , e₁ , x₁ , un₁ , nl₁ , im₁ , inj₁ (subst (_≼ m) (sym (lane-φ xo yk lt)) le)
             , subst (λ z → instantOf z ≡ instantOf m) (sym (lane-φ xo yk lt)) ie)
        where lt = lane-past N xo yk

      place-in : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e*} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → LM* a (st* N q) N m e*
               → instantOf m ≡ instantOf (st* N q)
                 ⊎ Σ Pos (λ k → Σ (Ev B) λ e → LM a (q ⊕ [ ix 1 ]) N k e × Unpinned e × ¬ RL (RC N xo) k × Corr.Imaged (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k e
                     × (lφ (RC N xo) k ≼ m ⊎ Corr.Leads (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) k) × instantOf (lφ (RC N xo) k) ≡ instantOf m)
               → MPlace N m
      place-in N {q} {m = m} xo _ _ y*′ (inj₁ ie) =
        place-mark N {m = m} xo (≺→≼ {val* N q ⊕ [ ix 0 ]} {m} (≺-trans {val* N q ⊕ [ ix 0 ]} {val* N q ⊕ [ ix 1 ]} {m} (ticks (val* N q) 0) (proj₂ (mg-lane-at* N xo y*′))))
          (trans (sym (inst-⊕ (val* N q) [ ix 1 ])) (sym (trans ie (cong instantOf (st*-val (proj₁ (mg-valAt N xo)))))))
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , e , yk , un , nl , im , inj₂ ld , ie)) =
        [ (λ nc → place-lead N {m = m} xo r yk (lane-past N xo yk) nc un nl im ie) , (λ { (_ , _ , x′ , ie′) → place-sup N {m = m} x′ ie′ }) ]′
          (lead-on N xo r yk (lane-past N xo yk) un nl ld ie nc*)
      place-in N {m = m} xo r nc* y*′ (inj₂ (k , e , yk , un , nl , im , inj₁ le , ie)) =
        place-row N {m = m} xo yk le ie (lane-merge N xo r yk (on← N xo r yk (lane-past N xo yk) un nl le nc*) un nl im (λ _ ()))

      -- An elaborated lane row past the elaborated lane's end lies in the
      -- end's burst (`InvAt.burst`), so in its instant: placed by the plain
      -- end whose image the end is.
      place-past-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e* c} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → LM* a (st* N q) N m e* → LM* a (st* N q) N c end → c ≺ m → MPlace N m
      place-past-end N {q} {a} {m} {c = c} xo r nc* y*′ yc cm =
        place-in N {m = m} xo r nc* y*′ (inj₂ (k , e , x , un , nl , (end , subst (λ z → LM* a (st* N q) N z end) eq yc , mt)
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
          bu = InvAt.burst (tab-at n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) uρ*c Dc (LaneRec.adm* (RC N xo)) N) yc y*′ cm
          w : Pos
          w = proj₁ bu
          ie : instantOf c ≡ instantOf m
          ie = trans (inside-inst w c (proj₁ (proj₂ (proj₂ bu)))) (sym (inside-inst w m (proj₂ (proj₂ (proj₂ bu)))))

      place-live : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a m e*} (xo : oM N q (out a)) → Runs N q → ¬ Off* N (val* N q) m → LM* a (st* N q) N m e* → Live (TR (Q′ N)) m
                 → Live (LM* a (st* N q) N) m ⊎ (Σ Pos λ c → LM* a (st* N q) N c end × c ≺ m) → MPlace N m
      place-live N xo r nc* y*′ lv (inj₁ lv′)           = place-in N xo r nc* y*′ (Corr.place (lane-corr (RC N xo) ⦃ rc-ok N xo ⦄) y*′ lv′)
      place-live N xo r nc* y*′ lv (inj₂ (c , yc , cm)) = place-past-end N xo r nc* y*′ yc cm

      place-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e*} → Live (TR (Q′ N)) m → LaneOf N m e* → MPlace N m
      place-of N {m} lv (q , a , xo , y*′ , r* , nc*) =
        place-live N xo (runs← N xo r*) nc* y*′ lv (live? (Tab n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c (st* N q) N) m)

      place-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* m e*} → oM* N q* (out a*) → Runs* N q* → LnM* N q* a* m e* → ¬ Off* N q* m → Live (TR (Q′ N)) m → MPlace N m
      place-lane N xo* r* y* nc* lv = place-of N lv (lane-of N xo* y* r* nc*)

      place-j : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → Live (TR (Q′ N)) m → MJ*.Jc N m e′ → MPlace N m
      place-j N lv (Joining.val xo*)                    = place-val N xo*
      place-j N _  (Joining.step x*)                    = place-each N x*
      place-j N _  (Joining.opin x*)                    = place-each N x*
      place-j N _  (Joining.oend x* _)                  = place-each N x*
      place-j N _  (Joining.opass x* _)                 = place-each N x*
      place-j N lv (Joining.lane xo* r* y* nc* _)    = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.lend xo* r* y* nc* _ _)  = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.lpass xo* r* y* nc* _ _)  = place-lane N xo* r* y* nc* lv
      place-j N lv (Joining.hand _ _ _ _ ())
      place-j N {m} lv (Joining.left xo* r* y* nr ins) =
        [ (λ nc* → place-lane N xo* r* y* nc* lv) , (λ { (_ , _ , x′ , ie) → place-sup N {m = m} x′ ie }) ]′ (left-on* N xo* y* ins nr)
      place-j N lv (Joining.run () _)
      place-j N lv (Joining.rend () _ _)
      place-j N lv (Joining.rpass () _ _)
      place-j N lv (Joining.rhand () _)

      place′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {m e′} → TR (Q′ N) m e′ → Live (TR (Q′ N)) m → MPlace N m
      place′ N y lv = place-j N lv (j*→ y)

      j-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr {B} p c₁ (φ′ N) (Put′ N) (Late′ N) (TR (Pd op N)) (TR (Q′ N))
      j-corr N = record
        { row→ = row→′ N ; late-put = late-put′ N ; pin→ = pin→′ N ; put-before = put-before′ N ; pin-before = pin-before′ N
        ; shown← = shown←′ N ; place = place′ N ; mono = mono′ N ; inst = inst′ N ; home = home′ N }

  -- THE PLAIN MERGE'S.
  module OverOrd {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*) where
    open PartsOrd Os Ls Lc al lk public
    open OrdBy Os Ls Lc al lk (Joiners.mergeJ Os Ls Lc al lk) public
    open Fields done-src done-lane public
