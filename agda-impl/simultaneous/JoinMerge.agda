{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN SEATING AS A SEATED JOINER'S (`JoinGen.GenBase.Hold`), over
-- any joiner at it: the merge, the switch and the exhaust.  Each value's
-- lane is seated under its own row, none is waited on and none handed
-- off, so what the generic pair owes about lanes behind lanes is vacuous,
-- and the rest is read off the source's record by the lane's label path.
--
-- A joiner's rows are the merge's, its completions aside (`Relax`), so
-- the merge's boundaries bound them too.

module simultaneous.JoinMerge where

open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≺_; _≼_; Ev; out; skip; end; pin; EmissionSet; Superseded; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; inW; step; plain-ix; module InvAt)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺-trans; ≺-ext)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.HorizonJoin using (module MergeJ; module JoinJ; module JoinBd)
open JoinBd using (laneB; laneH)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.CutParts using (merge-tr←)
import quickcheck.Tabled as Tb
open import simultaneous.HorizonCorr using (ix0-first)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.RowOut using (pin-out)
open import simultaneous.TablePos using (asRow; Ren; Tab*; wk; Order; Twin; twin-ext; ord-down; _⊕ˡ_; ⊑-⊕ˡ; Lvl; cut)
open import simultaneous.PosDown using (down; lvl-sub*)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.LaneEndSched using (laneX; laneXt)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits; admits-row; dbd; dlist; tab-at; w-mono⁼)
open import simultaneous.TableFair using (LinkedOn; lv-of; Fair; Good; good; fair-to; fair-dn; fair-ext)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out; RestAt; World; at-hot)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.LaneOver using (module LaneOver)
open import simultaneous.LaneBd using (module LaneBd)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenRest using (module JoinGenRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

-- A JOINER'S ROW, READ AS THE MERGE'S: every joiner's rows are the
-- merge's, a completion or none where the merge completes.
module Relax {A B : Set} (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B) (Runs : ℕ → Pos → Set) (Off : ℕ → Pos → Pos → Set) where
  module RJ = JoinJ o L Runs Off
  module MJ₀ = MergeJ o L

  oend₀ : ∀ {N c} → o N c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  oend₀ x (yesᵈ d) = end , Joining.oend x d
  oend₀ x (noᵈ nd) = skip , Joining.opass x nd

  lend₀ : ∀ {N q a c} → o N q (out a) → RJ.Lane N q a c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  lend₀ x y (yesᵈ d) = end , Joining.lend x tt y (λ ()) (λ ()) d
  lend₀ x y (noᵈ nd) = skip , Joining.lpass x tt y (λ ()) (λ ()) nd

  relax : ∀ {N y e} → (∀ c → Dec (MJ₀.J.Done N c)) → RJ.Jc N y e → Σ (Ev B) (MJ₀.Jc N y)
  relax d (Joining.val x)                  = skip , Joining.val x
  relax d (Joining.step x)                 = skip , Joining.step x
  relax d (Joining.opin x)                 = _ , Joining.opin x
  relax d (Joining.oend {c} x _)           = oend₀ x (d c)
  relax d (Joining.opass {c} x _)          = oend₀ x (d c)
  relax d (Joining.lane x _ y _ w)         = _ , Joining.lane x tt y (λ ()) w
  relax d (Joining.lend {c = c} x _ y _ _ _)  = lend₀ x y (d c)
  relax d (Joining.lpass {c = c} x _ y _ _ _) = lend₀ x y (d c)
  relax d (Joining.hand _ _ _ _ ())
  relax d (Joining.left x _ y _ ins)       = _ , Joining.left x tt y (λ ()) ins
  relax d (Joining.run () _)
  relax d (Joining.rend () _ _)
  relax d (Joining.rpass () _ _)
  relax d (Joining.rhand () _)

module JoinMerge {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Base {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (module LaneRec)
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; oM*; LM; LM*; RC; mergeSeat; mergePlain; mergeJ; st*; val*; st*-val; each-row; mg-val←; Joiner; module Joiner; module Joins)

    module _ (J : Joiner) where
      open Joins J using (φ′; mg-φ-mark; mark-late)
      open Joiner J using (Runs; Off; Runs*; Off*)
      open SeatUnder.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergePlain using (under₁; under⁺; mkBehind)
      open MergeSeats.MergeSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (mergeOrd; LFair; LS; lx-eq; lane-good)
      module LO = LaneOver.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J
      module G = JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd

      BdL* : A → Pos → ℕ → Pos → Tag → Set
      BdL* a w = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) w

      BdLM BdLM* : ℕ → Pos → A → Pos → Tag → Set
      BdLM  N q a = bdP n (f a) ρ uρ (dbd (lw env)) (q ⊕ [ ix 1 ]) N
      BdLM* N q a = BdL* a (q ⊕ [ ix 1 ]) N

      -- A value's elaborated lane, read at its schedule's subscription.
      st-sv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
      st-sv N xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N xo))

      bdl*-to : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} → oM N q (out a) → BdL* a (st* N q) N b g → BdLM* N (val* N q) a b g
      bdl*-to N {a = a} {b} {g} xo y = subst (λ w → BdL* a w N b g) (st-sv N xo) y

      bdl*-from : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} → oM N q (out a) → BdLM* N (val* N q) a b g → BdL* a (st* N q) N b g
      bdl*-from N {a = a} {b} {g} xo y = subst (λ w → BdL* a w N b g) (sym (st-sv N xo)) y

      -- THE LANE'S BOUNDARIES ARE ITS RECORD'S.
      bdl→ : ∀ N {q a b g} (xo : oM N q (out a)) → BdLM N q a b g → Rel.Bd (Out.rel (LaneRec.lane (RC N xo))) N b g
      bdl→ N xo x = SameBd.from (Out.bd-pin (LaneRec.lane (RC N xo))) x

      bdl← : ∀ N {q a b g} (xo : oM N q (out a)) → ⊤ → Rel.Bd (Out.rel (LaneRec.lane (RC N xo))) N b g → BdLM N q a b g
      bdl← N xo _ x = SameBd.to (Out.bd-pin (LaneRec.lane (RC N xo))) x

      bdl*→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → BdLM* N (val* N q) a b g → Rel.Bd* (Out.rel (LaneRec.lane (RC N xo))) N b g
      bdl*→ N {q} {a} xo y = SameBd.from (Out.bd-pin* (LaneRec.lane (RC N xo))) (LA.lane-bd→ (bdl*-from N xo y))
        where module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) a (st* N q) (LaneRec.adm* (RC N xo))

      bdl*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → ⊤ → Rel.Bd* (Out.rel (LaneRec.lane (RC N xo))) N b g → BdLM* N (val* N q) a b g
      bdl*← N {q} {a} xo _ y = bdl*-to N xo (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane (RC N xo))) y))
        where module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) a (st* N q) (LaneRec.adm* (RC N xo))

      -- THE LANES' BOUNDARIES ARE THE MERGE'S.
      mg-laneB : ∀ N {q a b g} → oM N q (out a) → BdLM N q a b g → jbd (mergeᶠ nothing) N b g
      mg-laneB N {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB N {g = held r} x b₀ = laneH x tt b₀ (λ ())

      mg-laneB* : ∀ N {q a b g} → oM* N q (out a) → BdLM* N q a b g → jbd* (mergeᶠ nothing) N b g
      mg-laneB* N {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB* N {g = held r} x b₀ = laneH x tt b₀ (λ ())

      module Rx  = Relax oM LM Runs Off
      module Rx* = Relax oM* LM* Runs* Off*

      mg-gap : ∀ N {b g y e} → jbd (mergeᶠ nothing) N b g → Rx.RJ.Jc N y e → ¬ y ⊑ b
      mg-gap N b₀ y = Cuts.Bounded.gap (jtree (mergeᶠ nothing)) b₀
        (merge-tr← n f s uρ p {N} (proj₂ (Rx.relax (Joiner.done? mergeJ N) y)))

      mg-gap* : ∀ N {b g y e} → jbd* (mergeᶠ nothing) N b g → Rx*.RJ.Jc N y e → ¬ y ⊑ b
      mg-gap* N b₀ y = Cuts.Bounded.gap (jbounded* (mergeᶠ nothing)) b₀
        (merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} (proj₂ (Rx*.relax (Joiner.done*? mergeJ N) y)))

      hold : G.Hold
      hold .G.Hold.BdL = BdLM
      hold .G.Hold.BdL* = BdLM*
      hold .G.Hold.Subd = λ _ _ → ⊤
      hold .G.Hold.subd-of = λ _ _ _ → tt
      hold .G.Hold.subd-of* = λ _ _ _ → tt
      hold .G.Hold.bdl→ = bdl→
      hold .G.Hold.bdl← = bdl←
      hold .G.Hold.bdl*→ = bdl*→
      hold .G.Hold.bdl*← = bdl*←
      hold .G.Hold.gap-l = λ N xo b₀ y → mg-gap N (mg-laneB N xo b₀) y
      hold .G.Hold.gap-l* = λ N xo b₀ y → mg-gap* N (mg-laneB* N xo b₀) y
      hold .G.Hold.held-l = λ N xo b₀ y yr → mg-gap N (mg-laneB N xo b₀) y (⊑-trans yr (Cuts.Bounded.held-under (jtree (mergeᶠ nothing)) (mg-laneB N xo b₀)))
      hold .G.Hold.held-l* = λ N xo b₀ y yr → mg-gap* N (mg-laneB* N xo b₀) y (⊑-trans yr (Cuts.Bounded.held-under (jbounded* (mergeᶠ nothing)) (mg-laneB* N xo b₀)))
      hold .G.Hold.held-in-l = λ N {q} {a} xo b₀ → Cuts.Bounded.held-in (tree-bounded true n (f a) ρ uρ (lw env) (q ⊕ [ ix 1 ]) (admits-row n s uρ (lw env) ad xo)) b₀
      hold .G.Hold.held-in-l* = λ N {q} {a} xo b₀ →
            Cuts.Bounded.held-in (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c Dc (q ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ xo)) b₀
      hold .G.Hold.o-fair = λ N bf xo → LO.bd-lane N bf xo
      hold .G.Hold.o-out = λ N mk xo → LO.mark-out {N} mk xo
      hold .G.Hold.l-out = λ { _ _ _ (under₁ (mkBehind _ _ _ () _ _ _)) ; _ _ _ (under⁺ (mkBehind _ _ _ () _ _ _) _) }

      ----------------------------------------------------------------------
      -- WHAT THE PLAIN SEATING OWES ITS ORDER (`JoinGenRest.GenRest.Rests`):
      -- each lane is subscribed one label path down from its value's row, so
      -- the source's record orders it as it does the value.
      private
        module RO = Rel (Out.rel Os)
        module SR = RestAt (Out.rest Os)

      open JoinGen.GenBase.Pairs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd hold using (Hangs; module JP; φo-val; g-φ-val) public
      open JoinGen.GenBase n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd using (φo)

      private
        Ψ = maps env

        nlv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ RO.Late N q
        nlv N xo = nl-ev (RO.corr N) xo (λ ())

        -- The source's elaborated subscription, under the join's.
        spZs : List Label
        spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

        to-src : ∀ N {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p sp* b u u*
        to-src N = fair-dn {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} [] spZs

        good-src : ∀ N {w w*} → Good Ψ ρ N p p* w w* → Good Ψ ρ N p sp* w w*
        good-src N (good there′ back beyond) = good (to-src N there′) (fair-ext {Ψ = Ψ} {ρ = ρ} {N = N} [] spZs back) beyond

      seat-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) {b u u*} → Fair Ψ ρ N p p* b u u* → LFair N q b u u*
      seat-fair N {q} xo F = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} (λ {b} {u} {u*} G → ord {b} {u} {u*} G) (ord F) F
        where
          ord : ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* (q ⊕ [ ix 1 ]) (laneX (st* N q))
          ord {b} {u} {u*} G = subst (Order b u u* (q ⊕ [ ix 1 ])) (lx-eq N xo)
            (ord-down {b} {u} {u*} {q} {RO.φ N q} (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) (SR.twin N (to-src N G) xo tt (nlv N xo)))

      seat-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl q q* p p* → q ≺ p
                → ∀ {qv a} → oM N qv (out a) → Lvl q q* (qv ⊕ [ ix 1 ]) (laneX (st* N qv))
      seat-seen N {q} {q*} al′ ct qp {qv} xo =
        subst (Lvl q q* (qv ⊕ [ ix 1 ])) (lx-eq N xo)
          (down (cut (SR.seen N al′ (lvl-sub* ct qp* spZs) qp) xo tt (nlv N xo))
            (≺-≼-≺ {q} {p} {qv} qp (RO.after xo)) (≺-≼-≺ {q*} {sp*} {RO.φ N qv} (≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))) (RO.after-φ xo tt (nlv N xo)))
            (ix 1 ∷ []) (sub c₁ ∷ LS (st* N qv)))
        where
          qp* : q* ≺ p*
          qp* = proj₁ ct qp

      seat-world : ∀ N {q a} → oM N q (out a) → World ρ N p (q ⊕ [ ix 1 ])
      seat-world N xo =
        w-mono⁼ (λ hh → let (_ , i , _ , r) = dlist (lw env) {N} hh in at-hot ρ i r)
          (inW (step (inW (InvAt.world (tab-at n s uρ (lw env) ad N) xo)) plain-ix))

      -- A pin of the source's connecting past a lane's subscription, past
      -- its value.
      seat-pin : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l′ p′} → oM N q (out a) → oM N k (pin r) → RO.Put N k l′ → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ (pin p′)
               → laneX (st* N q) ≺ p′ → ∀ {y} → World ρ N (q ⊕ [ ix 1 ]) y → ¬ r ⊑ y
      seat-pin N {q} {p′ = p′} xo xk pu yl lt =
        pin-out n s uρ (lw env) ad {N} xo xk (SR.pin-own N xo tt (nlv N xo) xk pu yl
          (≼-≺-≺ {RO.φ N q} {laneX (st* N q)} {p′} (subst (RO.φ N q ≼_) (lx-eq N xo) (⊑-≼ (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ LS (st* N q))))) lt))

      LRow : ∀ N → Pos → Pos → Pos → Set₁
      LRow N q w w* = Fair Ψ ρ N w w* asRow (q ⊕ [ ix 1 ]) (laneX (st* N q))

      seat-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a w w*} → oM N q (out a) → Good Ψ ρ N p p* w w* → LRow N q w w*
      seat-back N {q} {w = w} {w*} xo G =
        subst (Fair Ψ ρ N w w* asRow (q ⊕ [ ix 1 ])) (lx-eq N xo)
          (proj₁ (SR.fair-apart N (good-src N G)) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nlv N xo) tt)

      -- A row of the source's other than the value.
      below-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b e} → oM N q (out a) → oM N b e → Unpinned e → ¬ RO.Late N b → ¬ q ≡ b
                 → ∀ l ls l* ls* → LRow N q (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*))
      below-back N {q} {b = b} xo xb un nl ne l ls l* ls* =
        subst (Fair Ψ ρ N (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ])) (lx-eq N xo)
          (proj₁ (SR.fair-below N xb un nl l ls l* ls*) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nlv N xo) ne)

      src-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b e} → oM N q (out a) → oM N b e → (∀ {a′} → ¬ e ≡ out a′) → Unpinned e → ¬ RO.Late N b
               → ∀ l ls l* ls* → LRow N q (b ⊕ˡ (l ∷ ls)) (RO.φ N b ⊕ˡ (l* ∷ ls*))
      src-back N xo xb nv un nl = below-back N xo xb un nl (λ { refl → nv (RO.func xb xo) })

      -- The value's own marker: its lane's elder sibling.
      own-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a)
               → ∀ l ls l* ls* → LRow N q ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* N q ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      own-back N {q} xo l ls l* ls* =
        subst (Fair Ψ ρ N ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)) asRow (q ⊕ [ ix 1 ])) (lx-eq N xo)
          (own-sib (Out.rest Os) N xo tt (nlv N xo) 1 (sub c₁) (LS (st* N q)) (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*) tw)
        where
          v = val* N q
          tw : Twin (q ⊕ [ ix 1 ]) (RO.φ N q ⊕ˡ (sub c₁ ∷ LS (st* N q))) ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          tw = subst (λ w → Twin (q ⊕ [ ix 1 ]) w ((q ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((v ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*)))
                 (trans (sym (cong laneX (st-sv N xo))) (sym (lx-eq N xo)))
                 (twin-ext [] (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])) (l ∷ ls) (l* ∷ ls*) (sib-twin q v {1} {0} (λ ())))

      mark-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} → oM N q (out a) → oM N b (out a′)
                → ∀ l ls l* ls* → LRow N q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (φ′ N (b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
      mark-back N {q} {b = b} xo xb l ls l* ls* =
        subst (λ w → LRow N q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) (w ⊕ˡ (l* ∷ ls*))) (sym (mg-φ-mark N xb)) (by (q ≟ᵖ b))
        where
          by : Dec (q ≡ b) → LRow N q ((b ⊕ [ ix 0 ]) ⊕ˡ (l ∷ ls)) ((val* N b ⊕ [ ix 0 ]) ⊕ˡ (l* ∷ ls*))
          by (yesᵈ refl) = own-back N xo l ls l* ls*
          by (noᵈ ne)    = below-back N xo xb tt (nlv N xb) ne (ix 0) (l ∷ ls) (sub c₁) (ix 1 ∷ ix 0 ∷ ix 0 ∷ l* ∷ ls*)

      -- A VALUE CUTS A PAIR AS ITS IMAGE DOES: its marker is a join row, and
      -- no join row lies over either side; so a value is superseded before
      -- the pair's plain side exactly where its image is before the other.
      val-cut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z) → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*)
              → (q ≺ z → val* N q ≺ z*) × (val* N q ≺ z* → q ≺ z)
      val-cut N {q} {z = z} {z*} x bt nj nj* = to , from
        where
          v = val* N q
          mk≡ : φ′ N (q ⊕ [ ix 0 ]) ≡ v ⊕ [ ix 0 ]
          mk≡ = trans (g-φ-val N x) (cong (_⊕ [ ix 0 ]) (φo-val N x))
          mb = bt (inj₁ (skip , Joining.val x , tt , mark-late x))
          to : q ≺ z → v ≺ z*
          to lt = ≺-trans {v} {v ⊕ [ ix 0 ]} {z*} (≺-ext v []) (subst (_≺ z*) mk≡ (proj₁ mb (ix0-first {q} {z} lt (nj (Joining.val x)))))
          from : v ≺ z* → q ≺ z
          from lt = ≺-trans {q} {q ⊕ [ ix 0 ]} {z} (≺-ext q []) (proj₂ mb (subst (_≺ z*) (sym mk≡) (ix0-first {v} {z*} lt (nj* (Joining.val (each-row x))))))

      sup→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z) → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*)
           → ¬ Superseded (oM N) q z → ¬ Superseded (oM* N) (φo N q) z*
      sup→ N {q} {z = z} {z*} xo bt nj nj* nc (_ , _ , x* , l₁ , l₂) = go (mg-val← N x*) l₁ l₂
        where
          go : ∀ {v} → (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × v ≡ val* N q′) → φo N q ≺ v → v ≺ z* → ⊥
          go (q′ , a′ , x′ , refl) m₁ m₂ =
            nc (q′ , a′ , x′ , Equivalence.from (MergeSeats.PartsOrd.val≺ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x′) (subst (_≺ val* N q′) (φo-val N xo) m₁) , proj₂ (val-cut N x′ bt nj nj*) m₂)

      sup← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z) → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*)
           → ¬ Superseded (oM* N) (φo N q) z* → ¬ Superseded (oM N) q z
      sup← N {q} xo bt nj nj* nc* (q′ , a′ , x′ , sql , sqz) =
        nc* (val* N q′ , a′ , each-row x′
            , subst (_≺ val* N q′) (sym (φo-val N xo)) (Equivalence.to (MergeSeats.PartsOrd.val≺ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x′) sql)
            , proj₁ (val-cut N x′ bt nj nj*) sqz)

      rests : (H : Hangs) → JoinGenRest.GenRest.Rests n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd hold H
      rests H = record
        { seat-fair = seat-fair ; seat-seen = seat-seen ; seat-world = λ N xo → seat-world N xo ; seat-back = seat-back
        ; src-back = src-back ; mark-back = mark-back
        ; lanes-back = λ N xo xo′ ne → inj₁ (Good.there′ (lane-good N xo xo′ ne))
        ; pin-off = seat-pin }
