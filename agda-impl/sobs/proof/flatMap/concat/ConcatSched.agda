{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S SCHEDULES AGREE: the elaborated merge starts each
-- value's lane where the plain one's image lies (`SchedMap`), its values
-- and its lanes' ends ordered as their images (`SeatPoints`).  So each
-- elaborated lane is its value's, a place is handed off exactly where
-- its image is, and a value runs exactly where its image does.
module sobs.proof.flatMap.concat.ConcatSched where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_; _<_)
open import Data.Nat.Properties using (<-cmp)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; EmissionSet; Unpinned; out; skip; pin; end; _≺_; module Values; After)
open import denotation.Laws.Worlds using (⊑-refl; ⊕-injˡ; plain-ix; inW; nest⁼; world-after; module InvAt; InvD)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Cut using (inv-sub)
open import denotation.Laws.BoundedInv using (module BoundedI)
import quickcheck.Tabled as Tb
open import sobs.implementation.InstEmit using (IE)
open import library.Listing using (UncutEnv)
open import library.ListTR using (ent)
open import library.ReadRows using (Muted; muted-end)
open import sobs.proof.common.TableCorr using (Corr)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (module Rel)
open import library.TableKit using (TR)
open import sobs.proof.common.Matched using (ends) renaming (M to Matches)
open import library.TablePos using (Tab)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Admits; Aligned; tab-at; tab-inv; admits-at; den-ex; den-ok)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*; maps; module Out)
open import library.TableFair using (LinkedOn; lv-of)
open import sobs.proof.flatMap.LaneCorr using (module LaneCorr)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeHeld using (module MergeHeld)
open import sobs.proof.flatMap.MergeSeats using (module MergeSeats)
open import sobs.proof.flatMap.concat.ConcatSeat using (module ConcatSeat)
open import sobs.proof.flatMap.concat.ConcatRecs using (module ConcatRecs)
open import sobs.proof.flatMap.concat.ConcatChain using (module ConcatChain)
open import sobs.proof.flatMap.SeatPoints using (module SeatPoints)
import library.SchedMap as SM

-- An end among a level's values' lanes', and its image.
record EndOf {A : Set} (Nth : Pos → A → Set) (Row : ∀ {q a} → Nth q a → Set) (img : ∀ {q a} → Nth q a → Pos) (c* : Pos) : Set where
  no-eta-equality ; pattern
  constructor endat
  field
    {q}  : Pos
    {a}  : A
    nth  : Nth q a
    row  : Row nth
    img≡ : c* ≡ img nth

module ConcatSched {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module Sched {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open ConcatSeat.Seat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (module CB; module CB*; module NT; RCc; RTc; Started; LaneC; LaneC*; cc-rc-sub; rc-after; tab-of; ccPlain)
    open ConcatRecs.Records n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (own-stE; behind-stE; end-src; rc-tag)
    open ConcatChain.Chains n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (cc-chain; cc-hand-one)
    open LaneCorr.Over n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (lane-corr)
    module SP = SeatPoints.Over n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccPlain
    module Pt = SeatPoints.Over.Points n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccPlain
                  cc-chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    lane* : A → Obs Timeline _ (IE B)
    lane* a = laneᵉ a

    val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
    val≺ N xo x = MergeSeats.PartsOrd.val≺ n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x

    ----------------------------------------------------------------------
    -- A LANE'S RECORD AGAINST ITS SCHEDULE.

    -- Its tables, read at its subscription and back.
    tab-to : ∀ N (R : LaneRec N) {s₀ a₀ c e} → LaneRec.st R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (LaneRec.tab R) c e → TR (Tab n (f a₀) ρ s₀ N) c e
    tab-to N R refl refl y = y

    etab-to : ∀ N (R : LaneRec N) {s₀ a₀ l e} → LaneRec.stE R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (ETab R N) l e → LM* a₀ s₀ N l e × s₀ ≺ l
    etab-to N R refl refl y = y , world-after (InvAt.world I y) (InvAt.real I y)
      where I = tab-at n (lane* (LaneRec.a R)) {ρ*h} uρ*h Dh (LaneRec.adm* R) N

    etab-of : ∀ N (R : LaneRec N) {s₀ a₀ l e} → LaneRec.stE R ≡ s₀ → LaneRec.a R ≡ a₀ → LM* a₀ s₀ N l e → TR (ETab R N) l e
    etab-of N R refl refl y = y

    end-row* : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {c} → TR (LaneRec.tab R) c end → TR (ETab R N) (lφ R c) end
    end-row* R y = lane-end-image R y

    -- An elaborated lane's end is its lane's end's image.
    end-row← : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {l} → TR (ETab R N) l end → Σ Pos λ c → l ≡ lφ R c × TR (LaneRec.tab R) c end
    end-row← R y* = go (Corr.shown← (lane-corr R) y* tt)
      where
        go : ∀ {l} → (Σ Pos λ c → Σ (Ev B) λ e → l ≡ lφ R c × TR (LaneRec.tab R) c e × Unpinned e × ¬ RL R c × Matches e end)
           → Σ Pos λ c → l ≡ lφ R c × TR (LaneRec.tab R) c end
        go (c , e , eq , y , un , _ , m) = c , eq , subst (TR (LaneRec.tab R) c) (ends un m) y

    -- No source row is a started lane's end.
    end-out : ∀ N {q a c q′ a′} (xo : oM N q (out a)) → RTc N xo c end → oM N q′ (out a′) → ¬ c ≡ q′
    end-out N xo (st , y) x e = end-src N (rc-tag N xo st) y x e

    ----------------------------------------------------------------------
    -- THE CORRESPONDENCE AT A CUT.

    module _ (N : ℕ) ⦃ okS : OkAt Sp N ⦄ where

      -- Level i's lane's end, with its image.
      EndAt : ℕ → Pos → Pos → Set
      EndAt i c = EndOf (Values.Nth (oM N) i) (λ nth → RTc N (NT.nth-val N nth) c end) (λ nth → lφ (RCc N (NT.nth-val N nth)) c)

      -- A value's image is `each`'s row, and each such row is one's.
      val-row* : ∀ {q a} → oM N q (out a) → oM* N (val* N q) (out a)
      val-row* xo = each-row xo

      val-row← : ∀ {q* a} → oM* N q* (out a) → Σ Pos λ q → oM N q (out a) × q* ≡ val* N q
      val-row← x* = go x* (mg-val← N x*)
        where
          go : ∀ {q* a} → oM* N q* (out a) → (Σ Pos λ q → Σ A λ a₀ → oM N q (out a₀) × q* ≡ val* N q) → Σ Pos λ q → oM N q (out a) × q* ≡ val* N q
          go x (q , a₀ , xo , refl) = q , subst (λ z → oM N q (out z)) (each-func (val-row* xo) x) xo , refl

      -- A started lane, ending, ends its level.
      end-level : ∀ {i q a c} (nth : Values.Nth (oM N) i q a) → RTc N (NT.nth-val N nth) c end → CB.BN.Ends N i (CB.BN.Sched N i) c
      end-level {i} {q} {a} {c} nth y@((i′ , s′ , (nth′ , sts) , e) , ty) = at (NT.nth-inj N nth′ nth)
        where
          xo = NT.nth-val N nth
          a≡ = proj₂ (cc-rc-sub N xo (nth′ , sts))
          at : i′ ≡ i → CB.BN.Ends N i (CB.BN.Sched N i) c
          at refl = q , a , s′ , nth , sts , ent (3 + N) n (f a) (uρ N) s′ (tab-to N (RCc N xo) (sym e) a≡ ty) , subst (_≺ c) (sym e) (rc-after N xo ty)

      points : SM.Points k (CB.fD N) (oM N) (CB*.fD N) (oM* N)
      SM.Points.vm   points = val* N
      SM.Points.End  points = EndAt
      SM.Points.o→   points = val-row*
      SM.Points.o←   points = val-row←
      SM.Points.vv   points = val≺ N
      SM.Points.ve   points x (endat nth y refl) = Pt.mark-end N x (NT.nth-val N nth) y
      SM.Points.ev   points x (endat nth y refl) = Pt.end-mark N x (NT.nth-val N nth) y
      SM.Points.ee   points (endat nth y refl) (endat nth′ y′ refl) = Pt.end-end N (NT.nth-val N nth) (NT.nth-val N nth′) y y′
      SM.Points.ends points (endat nth y _) = end-level nth y

      -- A lane subscribed as the schedule seats it.
      seat-st : ∀ {i q a s′ s*} (xo : oM N q (out a)) → CB.BN.Sub N i q s′ a → SM.Points.Seat points i q s′ s* → LaneRec.stE (RCc N xo) ≡ s*
      seat-st {q = q} xo sb SM.Points.own = own-stE N xo (⊕-injˡ (LaneRec.seat (RCc N xo)) q (proj₁ (cc-rc-sub N xo sb)))
      seat-st xo sb (SM.Points.queued {c = c} _ (endat nth (st , y) refl)) =
        behind-stE N xo (NT.nth-val N nth) (⊕-injˡ (LaneRec.seat (RCc N xo)) c (proj₁ (cc-rc-sub N xo sb))) st y

      -- Its elaborated lane is its value's record's.
      lane-of : ∀ {i q a s′ s*} (xo : oM N q (out a)) → CB.BN.Sub N i q s′ a → SM.Points.Seat points i q s′ s* → ∀ {l e} → LM* a s* N l e → TR (ETab (RCc N xo) N) l e
      lane-of xo sb se y = etab-of N (RCc N xo) (seat-st xo sb se) (proj₂ (cc-rc-sub N xo sb)) y

      lanes-end : SM.LanesEnd k (CB.fD N) (oM N) (CB*.fD N) (oM* N) points
      SM.LanesEnd.lane→ lanes-end {i} {q} {s′} {s*} {a} {c} sb@(nth , _) se ((y , _) , lt) =
        lφ R c , endat nth (st₀ , ty) refl , ent (3 + N) n (lane* a) (uρ*h N) s* (proj₁ y*) , proj₂ y*
        where
          xo = NT.nth-val N nth
          R = RCc N xo
          rs = cc-rc-sub N xo sb
          st₀ : Started N xo
          st₀ = i , s′ , sb , sym (proj₁ rs)
          ty : TR (LaneRec.tab R) c end
          ty = tab-of N R (proj₁ rs) (proj₂ rs) y
          y* : LM* a s* N (lφ R c) end × s* ≺ lφ R c
          y* = etab-to N R (seat-st xo sb se) (proj₂ rs) (end-row* R ⦃ LaneRec.ok R ⦄ ty)
      SM.LanesEnd.lane← lanes-end {i} {q} {s′} {s*} {a} sb@(nth , _) se ((y , _) , lt) = go (end-row← R ⦃ LaneRec.ok R ⦄ (lane-of xo sb se y))
        where
          xo = NT.nth-val N nth
          R = RCc N xo
          go : ∀ {c*} → (Σ Pos λ c → c* ≡ lφ R c × TR (LaneRec.tab R) c end) → Σ Pos λ c → EndAt i c c*
          go (c , e , ty) = c , endat nth ((i , s′ , sb , sym (proj₁ (cc-rc-sub N xo sb))) , ty) e

      module AG = SM.Agree k (CB.fD N) (oM N) (CB*.fD N) (oM* N) points lanes-end

      -- A started lane's end, at its value's level.
      end-of : ∀ {q a c} (xo : oM N q (out a)) → RTc N xo c end → Σ ℕ λ i → EndAt i c (lφ (RCc N xo) c)
      end-of xo y@((i , _ , (nth , _) , _) , _) =
        i , endat nth y₁ (SP.img-same N xo (NT.nth-val N nth) y y₁)
        where y₁ = MergeCorr.Joiners.PlainSeating.rt-irr ccPlain N xo (NT.nth-val N nth) y

      -- A value's image is no lane's end's.
      val-end : ∀ {q a c q′ a′} (xo : oM N q (out a)) → RTc N xo c end → oM N q′ (out a′) → ¬ lφ (RCc N xo) c ≡ val* N q′
      val-end {c = c} {q′} xo y x e =
        end-out N xo y x (Equivalence.from (AG.order-eq {c} {lφ (RCc N xo) c} {q′} {val* N q′} (Pt.end-mark N x xo y) (Pt.mark-end N x xo y)) e)

    ----------------------------------------------------------------------
    -- WHAT THE SEATING'S ELABORATED HALF OWES.

    -- The elaborated lanes are the plain ones' images.
    cc-lane-at* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′} (xo : oM N q (out a)) → Started N xo → TR (ETab (RCc N xo) N) l e′ → LaneC* N (val* N q) a l e′
    cc-lane-at* N xo (i , _ , sb , _) y =
      let (s* , sb* , se) = AG.sub→ N sb
          (y* , lt) = etab-to N (RCc N xo) (seat-st N xo sb se) (proj₂ (cc-rc-sub N xo sb)) y
      in i , s* , sb* , y* , lt

    cc-lane-of* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a* l e*} → oM* N q* (out a*) → LaneC* N q* a* l e*
                → Σ Pos λ q → Σ A λ a → Σ (oM N q (out a)) λ xo → (Started N xo × TR (ETab (RCc N xo) N) l e*) × q* ≡ val* N q
    cc-lane-of* N {a* = a*} _ (i , s* , sb* , y , _) =
      let (q , s′ , sb , e , se) = AG.sub← N sb*
          xo = NT.nth-val N (proj₁ sb)
      in q , a* , xo , ((i , s′ , sb , sym (proj₁ (cc-rc-sub N xo sb))) , lane-of N xo sb se y) , e

    -- A hand-off: alike in the image, past no put.
    cc-hand→* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB.BN.Queued N c
              → CB*.BN.Queued N (lφ (RCc N xo) c)
    cc-hand→* N xo st y h = AG.queued→ N (proj₂ (end-of N xo (st , y))) (λ x → end-out N xo (st , y) x) h

    cc-hand*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) c end → CB*.BN.Queued N (lφ (RCc N xo) c)
              → CB.BN.Queued N c
    cc-hand*← N {c = c} xo st y h = go (AG.queued← N h)
      where
        go : (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × lφ (RCc N xo) c ≡ val* N q′)
             ⊎ (Σ ℕ λ j → Σ Pos λ c′ → EndAt N j c′ (lφ (RCc N xo) c) × CB.BN.Queued N c′) → CB.BN.Queued N c
        go (inj₁ (_ , _ , x , e)) = ⊥-elim (val-end N xo (st , y) x e)
        go (inj₂ (_ , _ , E , h′)) = subst (CB.BN.Queued N) (Equivalence.from (AG.ee-eq N E (proj₂ (end-of N xo (st , y)))) refl) h′

    -- An elaborated lane's row is no value's image: the lane lies in a
    -- value's second child's world.
    module _ (N : ℕ) where
      private
        O* : EmissionSet A
        O* = oM* N
        ok* = admits-at Dh ad₁ N
        fi* : ∀ a → InvD _ (CB*.fD N a)
        fi* a s′ oks = inv-sub proj₁ (tab-inv (3 + N) n (lane* a) (den-ex Dh N) (den-ok Dh N) (uρ*h N) s′ oks)
        Io* = tab-at n eachS {ρ*h} uρ*h Dh ad₁ N

      lane-off : ∀ {i q* s* a l e} → CB*.BN.Sub N i q* s* a → LM* a s* N l e → s* ≺ l → ∀ {e₀} → O* l e₀ → ⊥
      lane-off {s* = s*} {a} {l} sb y lt x with BoundedI.seat* ok* k (CB*.fD N) fi* Io* sb
      ... | BoundedI.seat′ _ _ _ nr rw =
        InvAt.under Io* (Nths*.nth-val nr) x plain-ix
          (nest⁼ rw (inW (BoundedI.row-w ok* k (CB*.fD N) fi* Io* sb (ent (3 + N) n (lane* a) (uρ*h N) s* y , lt)))) (⊑-refl l)
        where module Nths* = Nths O*

      -- Two levels' elaborated lanes share no row.
      two-lanes : ∀ {i j q* s* a r* w* b l e e′} → i < j → CB*.BN.Sub N i q* s* a → CB*.BN.Sub N j r* w* b
                → After (CB*.fD N a) s* l e → After (CB*.fD N b) w* l e′ → ⊥
      two-lanes {l = l} lt sb sb′ x x′ with BoundedI.rel ok* k (CB*.fD N) fi* Io* lt sb sb′
      ... | BoundedI.apart xr xr′ ne rw rw′ =
        BoundedI.apart-ww ok* k (CB*.fD N) fi* Io* xr xr′ ne (nest⁼ rw (inW (BoundedI.row-w ok* k (CB*.fD N) fi* Io* sb x)))
          (nest⁼ rw′ (inW (BoundedI.row-w ok* k (CB*.fD N) fi* Io* sb′ x′)))
      ... | BoundedI.queued-in ac _ v =
        InvAt.under (BoundedI.LI ok* k (CB*.fD N) fi* Io* sb) (proj₁ ac) (proj₁ x) plain-ix (nest⁼ v (inW (BoundedI.row-w ok* k (CB*.fD N) fi* Io* sb′ x′))) (⊑-refl l)

      -- So one elaborated row is read alike in whichever lanes show it.
      lane-row : ∀ {q* a r* b l e e′} → LaneC* N q* a l e → LaneC* N r* b l e′ → e ≡ e′
      lane-row {a = a} {b = b} {l} (i , s* , sb , y , lt) (j , w* , sb′ , y′ , lt′) = go (<-cmp i j)
        where
          x  = ent (3 + N) n (lane* a) (uρ*h N) s* y , lt
          x′ = ent (3 + N) n (lane* b) (uρ*h N) w* y′ , lt′
          go : Tri (i < j) (i ≡ j) (j < i) → _
          go (tri< i<j _ _) = ⊥-elim (two-lanes i<j sb sb′ x x′)
          go (tri> _ _ j<i) = ⊥-elim (two-lanes j<i sb′ sb x′ x)
          go (tri≈ _ refl _) with BoundedI.sub-fun ok* k (CB*.fD N) fi* Io* sb sb′
          ... | refl , refl , refl = InvAt.func (BoundedI.LI ok* k (CB*.fD N) fi* Io* sb) (proj₁ x) (proj₁ x′)

    -- So an elaborated lane's row is no value's image.
    row-off-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a l e′ q′ a′} (xo : oM N q (out a)) → Started N xo → TR (ETab (RCc N xo) N) l e′ → oM N q′ (out a′) → ¬ l ≡ val* N q′
    row-off-val N {l = l} {a′ = a′} xo st y* x e = go (cc-lane-at* N xo st y*)
      where
        go : ∀ {q* a e′} → LaneC* N q* a l e′ → ⊥
        go (_ , _ , sb* , y₁ , lt) = lane-off N sb* y₁ lt (subst (λ z → oM* N z (out a′)) (sym e) (val-row* N x))

    -- A put lies on a muted row.
    put-muted : ∀ {N} (R : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl R) N ⦄ {y l e} → TR (LaneRec.tab R) y e → lPut R y l
              → Σ (Ev (IE B)) λ e* → TR (ETab R N) l e* × Muted e*
    put-muted R x (pu , (e* , y* , pn) , _ , sk) = go (sk x) x
      where
        go : ∀ {e} → e ≡ skip ⊎ (Σ Pos λ r → e ≡ pin r) → TR (LaneRec.tab R) _ e → Σ (Ev (IE B)) λ e* → TR (ETab R _) _ e* × Muted e*
        go (inj₁ refl)       x′ = Corr.put-mute (Rel.corr (Out.rel (LaneRec.lane R)) _) x′ pu
        go (inj₂ (_ , refl)) x′ = e* , y* , inj₂ (pn x′)

    cc-put-unhanded : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e l e′} (xo : oM N q (out a)) → Started N xo → TR (LaneRec.tab (RCc N xo)) y e
                    → TR (ETab (RCc N xo) N) l e′ → lPut (RCc N xo) y l → ¬ CB*.BN.Queued N l
    cc-put-unhanded N {l = l} xo st y y* pu h = go (AG.queued← N h)
      where
        go : (Σ Pos λ q′ → Σ A λ a′ → oM N q′ (out a′) × l ≡ val* N q′) ⊎ (Σ ℕ λ j → Σ Pos λ c′ → EndAt N j c′ l × CB.BN.Queued N c′) → ⊥
        go (inj₁ (_ , _ , x , e)) = row-off-val N xo st y* x e
        go (inj₂ (_ , _ , endat nth (st′ , ty) e , _)) =
          let xo′ = NT.nth-val N nth
              (_ , y′ , m) = put-muted (RCc N xo) ⦃ LaneRec.ok (RCc N xo) ⦄ y pu
              ye = subst (λ w → TR (ETab (RCc N xo′) N) w end) (sym e) (end-row* (RCc N xo′) ⦃ LaneRec.ok (RCc N xo′) ⦄ ty)
          in muted-end m (lane-row N (cc-lane-at* N xo st y′) (cc-lane-at* N xo′ st′ ye))

    -- A value runs exactly where its image does.
    cc-runs→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → CB.BN.Indexed N q → CB*.BN.Indexed N (val* N q)
    cc-runs→ N _ (i , a , nth) = i , a , AG.nth→ N nth

    val-inj : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → val* N q ≡ val* N q′ → q ≡ q′
    val-inj N {q} {q′ = q′} xo x = Equivalence.from (AG.order-eq N {q} {val* N q} {q′} {val* N q′} (val≺ N xo x) (val≺ N x xo))

    cc-runs← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → CB*.BN.Indexed N (val* N q) → CB.BN.Indexed N q
    cc-runs← N {q} xo (i , a , nth*) = go (AG.nth← N nth*)
      where
        go : (Σ Pos λ q′ → Values.Nth (oM N) i q′ a × val* N q ≡ val* N q′) → CB.BN.Indexed N q
        go (q′ , nth , e) = i , a , subst (λ z → Values.Nth (oM N) i z a) (sym (val-inj N xo (NT.nth-val N nth) e)) nth

    ----------------------------------------------------------------------
    -- WHERE THE ELABORATED QUEUE SUBSCRIBES A VALUE'S IMAGE'S LANE:
    -- exactly where the value's is, at its record's subscription.
    sub-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} → oM N q (out a) → CB*.BN.Sub N i (val* N q) s* a → Σ Pos λ s′ → CB.BN.Sub N i q s′ a × SM.Points.Seat (points N) i q s′ s*
    sub-back N {i} {q} {a} {s*} xo sb* = go (AG.sub← N sb*)
      where
        go : (Σ Pos λ q′ → Σ Pos λ s′ → CB.BN.Sub N i q′ s′ a × val* N q ≡ val* N q′ × SM.Points.Seat (points N) i q′ s′ s*)
           → Σ Pos λ s′ → CB.BN.Sub N i q s′ a × SM.Points.Seat (points N) i q s′ s*
        go (q′ , s′ , sb , e , se) with val-inj N xo (NT.nth-val N (proj₁ sb)) e
        ... | refl = s′ , sb , se

    cc-sub*-started : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} (xo : oM N q (out a)) → CB*.BN.Sub N i (val* N q) s* a → Started N xo
    cc-sub*-started N {i} xo sb* = let (s′ , sb , _) = sub-back N xo sb* in i , s′ , sb , sym (proj₁ (cc-rc-sub N xo sb))

    cc-rc-sub* : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} (xo : oM N q (out a)) → CB*.BN.Sub N i (val* N q) s* a → LaneRec.stE (RCc N xo) ≡ s*
    cc-rc-sub* N xo sb* = let (_ , sb , se) = sub-back N xo sb* in seat-st N xo sb se

    cc-sub*-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Started N xo → Σ ℕ λ i → CB*.BN.Sub N i (val* N q) (LaneRec.stE (RCc N xo)) a
    cc-sub*-at N {q} {a} xo (i , _ , sb , _) =
      let (_ , sb* , se) = AG.sub→ N sb in i , subst (λ z → CB*.BN.Sub N i (val* N q) z a) (sym (seat-st N xo sb se)) sb*
