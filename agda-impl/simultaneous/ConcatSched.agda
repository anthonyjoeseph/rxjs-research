{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S SCHEDULES AGREE: the elaborated merge starts each
-- value's lane where the plain one's image lies (`SchedMap`), its values
-- and its lanes' ends ordered as their images (`SeatPoints`).  So each
-- elaborated lane is its value's, a place is handed off exactly where
-- its image is, and a value runs exactly where its image does.
module simultaneous.ConcatSched where

open import Data.Bool using (if_then_else_)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; EmissionSet; Unpinned; out; end; _≺_; module Values)
open import denotation.Laws.Worlds using (⊑-refl; ⊕-injˡ; ⊕-injʳ; plain-ix; inW; nest⁼; world-after; module InvAt; InvD)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Cut using (inv-sub)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.ListTR using (ent)
open import simultaneous.TableCorr using (Corr; module Rel)
open import simultaneous.TableKit using (TR; ends) renaming (M to Matches)
open import simultaneous.TablePos using (Ren; _⊕ˡ_)
open import simultaneous.LaneEndSched using (readerR)
open import simultaneous.TableDen using (Admits; Aligned; tab-at; tab-inv; den-ex; den-ok)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; module Out)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatRecs using (module ConcatRecs)
open import simultaneous.ConcatChain using (module ConcatChain)
open import simultaneous.SeatPoints using (module SeatPoints)
open import simultaneous.Budget using (Tab; defers; leaves)
import simultaneous.SchedMap as SM

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; laneˢ; laneSrc)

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

-- A put, at a reader's child or a first one, is no end's image.
put-not-end : ∀ {l l′ w r} → l ≡ l′ ⊕ [ sub r ] ⊎ l ≡ l′ ⊕ [ ix 0 ] → ¬ l ≡ w ⊕ [ last ]
put-not-end {l′ = l′} {w} (inj₁ a) b with ⊕-injʳ l′ w (trans (sym a) b)
... | ()
put-not-end {l′ = l′} {w} (inj₂ a) b with ⊕-injʳ l′ w (trans (sym a) b)
... | ()

module ConcatSched {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ ρι ρ* env p p* ad ad*

  module Sched (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
               (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
      using (module CB; module CB*; module NT; RCc; RTc; Started; LaneC; LaneC*; cc-rc-sub; rc-after; tab-of; ccPlain)
    open ConcatRecs.Records n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (own-stE; behind-stE; end-src; rc-tag)
    open ConcatChain.Chains n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (cc-chain; cc-hand-one)
    open LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls using (lane-corr)
    module SP = SeatPoints.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccPlain
    module Pt = SeatPoints.Over.Points n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccPlain
                  cc-chain (λ {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    lane* : A → Obs Timeline _ (IE B)
    lane* a = laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)

    val≺ : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → (q ≺ q′ ⇔ val* q ≺ val* q′)
    val≺ xo x = MergeSeats.PartsOrd.val≺ n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk xo x

    ----------------------------------------------------------------------
    -- A LANE'S RECORD AGAINST ITS SCHEDULE.

    -- Its tables, read at its subscription and back.
    tab-to : ∀ (R : LaneRec) {s₀ a₀ c e} → LaneRec.st R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (LaneRec.tab R) c e → TR (Tab n (f a₀) ρ s₀) c e
    tab-to R refl refl y = y

    etab-to : ∀ (R : LaneRec) {s₀ a₀ l e} → LaneRec.stE R ≡ s₀ → LaneRec.a R ≡ a₀ → TR (ETab R) l e → LM* a₀ s₀ l e × s₀ ≺ l
    etab-to R refl refl y = y , world-after (InvAt.world I y) (InvAt.real I y)
      where I = tab-at n (lane* (LaneRec.a R)) {ρ*c} Dc (LaneRec.adm* R)

    etab-of : ∀ (R : LaneRec) {s₀ a₀ l e} → LaneRec.stE R ≡ s₀ → LaneRec.a R ≡ a₀ → LM* a₀ s₀ l e → TR (ETab R) l e
    etab-of R refl refl y = y

    -- A lane's end is imaged at `laneˢ`'s end.
    end-img : ∀ (R : LaneRec) {c} → TR (LaneRec.tab R) c end → lφ R c ≡ LaneRec.endImage R c
    end-img R {c} y = cong (λ b → if b then LaneRec.endImage R c else LaneRec.outImage R c) (endAt-I (LaneRec.tab R) y)

    end-row* : ∀ (R : LaneRec) {c} → TR (LaneRec.tab R) c end → TR (ETab R) (lφ R c) end
    end-row* R y = subst (λ w → TR (ETab R) w end) (sym (end-img R y)) (lane-end-image R y)

    -- An elaborated lane's end is its lane's end's image.
    end-row← : ∀ (R : LaneRec) {l} → TR (ETab R) l end → Σ Pos λ c → l ≡ lφ R c × TR (LaneRec.tab R) c end
    end-row← R y* = go (Corr.shown← (lane-corr R) y* tt)
      where
        go : ∀ {l} → (Σ Pos λ c → Σ (Ev B) λ e → l ≡ lφ R c × TR (LaneRec.tab R) c e × Unpinned e × ¬ RL R c × Matches e end)
           → Σ Pos λ c → l ≡ lφ R c × TR (LaneRec.tab R) c end
        go (c , e , eq , y , un , _ , m) = c , eq , subst (TR (LaneRec.tab R) c) (ends un m) y

    -- No source row is a started lane's end.
    end-out : ∀ {q a c q′ a′} (xo : oM q (out a)) → RTc xo c end → oM q′ (out a′) → ¬ c ≡ q′
    end-out xo (st , y) x e = end-src (rc-tag xo st) y x e

    ----------------------------------------------------------------------
    -- THE CORRESPONDENCE AT A CUT.

    -- Level i's lane's end, with its image.
    EndAt : ℕ → Pos → Pos → Set
    EndAt i c = EndOf (Values.Nth oM i) (λ nth → RTc (NT.nth-val nth) c end) (λ nth → lφ (RCc (NT.nth-val nth)) c)

    -- A value's image is `each`'s row, and each such row is one's.
    val-row* : ∀ {q a} → oM q (out a) → oM* (val* q) (out a)
    val-row* xo = each-row xo

    val-row← : ∀ {q* a} → oM* q* (out a) → Σ Pos λ q → oM q (out a) × q* ≡ val* q
    val-row← x* = go x* (mg-val← x*)
      where
        go : ∀ {q* a} → oM* q* (out a) → (Σ Pos λ q → Σ A λ a₀ → oM q (out a₀) × q* ≡ val* q) → Σ Pos λ q → oM q (out a) × q* ≡ val* q
        go x (q , a₀ , xo , refl) = q , subst (λ z → oM q (out z)) (each-func (val-row* xo) x) xo , refl

    -- A started lane, ending, ends its level, whatever row its value has.
    end-level : ∀ {i q a c} (nth : Values.Nth oM i q a) (xo : oM q (out a)) → RTc xo c end → CB.BN.Ends i (CB.BN.Sched i) c
    end-level {i} {q} {a} {c} nth xo ((i′ , s′ , (nth′ , sts) , e) , ty) = at (NT.nth-inj nth′ nth)
      where
        a≡ = proj₂ (cc-rc-sub xo (nth′ , sts))
        at : i′ ≡ i → CB.BN.Ends i (CB.BN.Sched i) c
        at refl = q , a , s′ , nth , sts , ent (tab-to (RCc xo) (sym e) a≡ ty) , subst (_≺ c) (sym e) (rc-after xo ty)

    points : SM.Points k CB.fD oM CB*.fD oM*
    SM.Points.vm   points = val*
    SM.Points.End  points = EndAt
    SM.Points.o→   points = val-row*
    SM.Points.o←   points = val-row←
    SM.Points.vv   points = val≺
    SM.Points.ve   points x (endat nth y refl) = Pt.mark-end x (NT.nth-val nth) y
    SM.Points.ev   points x (endat nth y refl) = Pt.end-mark x (NT.nth-val nth) y
    SM.Points.ee   points (endat nth y refl) (endat nth′ y′ refl) = Pt.end-end (NT.nth-val nth) (NT.nth-val nth′) y y′
    SM.Points.ends points (endat nth y _) = end-level nth (NT.nth-val nth) y

    -- A lane subscribed as the schedule seats it.
    seat-st : ∀ {i q a s′ s*} (xo : oM q (out a)) → CB.BN.Sub i q s′ a → SM.Points.Seat points i q s′ s* → LaneRec.stE (RCc xo) ≡ s*
    seat-st {q = q} xo sb SM.Points.own = own-stE xo (⊕-injˡ (LaneRec.seat (RCc xo)) q (proj₁ (cc-rc-sub xo sb)))
    seat-st xo sb (SM.Points.queued {c = c} _ (endat nth (st , y) refl)) =
      behind-stE xo (NT.nth-val nth) (⊕-injˡ (LaneRec.seat (RCc xo)) c (proj₁ (cc-rc-sub xo sb))) st y

    -- Its elaborated lane is its value's record's.
    lane-of : ∀ {i q a s′ s*} (xo : oM q (out a)) → CB.BN.Sub i q s′ a → SM.Points.Seat points i q s′ s* → ∀ {l e} → LM* a s* l e → TR (ETab (RCc xo)) l e
    lane-of xo sb se y = etab-of (RCc xo) (seat-st xo sb se) (proj₂ (cc-rc-sub xo sb)) y

    -- A subscribed lane's end is its record's, its image the elaborated
    -- lane's; and back.  Whatever row its value has.
    lane-to : ∀ {i q s′ s* a c} (xo : oM q (out a)) → CB.BN.Sub i q s′ a → SM.Points.Seat points i q s′ s* → LM a s′ c end
            → RTc xo c end × LM* a s* (lφ (RCc xo) c) end × s* ≺ lφ (RCc xo) c
    lane-to {i} {s′ = s′} {c = c} xo sb se y =
      ((i , s′ , sb , sym (proj₁ rs)) , ty) , etab-to (RCc xo) (seat-st xo sb se) (proj₂ rs) (end-row* (RCc xo) ty)
      where
        rs = cc-rc-sub xo sb
        ty : TR (LaneRec.tab (RCc xo)) c end
        ty = tab-of (RCc xo) (proj₁ rs) (proj₂ rs) y

    lane-from : ∀ {i q s′ s* a c*} (xo : oM q (out a)) → CB.BN.Sub i q s′ a → SM.Points.Seat points i q s′ s* → LM* a s* c* end
              → Σ Pos λ c → RTc xo c end × c* ≡ lφ (RCc xo) c
    lane-from {i} {s′ = s′} xo sb se y =
      let (c , e , ty) = end-row← (RCc xo) (lane-of xo sb se y) in c , ((i , s′ , sb , sym (proj₁ (cc-rc-sub xo sb))) , ty) , e

    lanes-end : SM.LanesEnd k CB.fD oM CB*.fD oM* points
    SM.LanesEnd.lane→ lanes-end sb@(nth , _) se ((y , _) , _) =
      let (r , y* , lt) = lane-to (NT.nth-val nth) sb se y in _ , endat nth r refl , ent y* , lt
    SM.LanesEnd.lane← lanes-end sb@(nth , _) se ((y , _) , _) =
      let (c , r , e) = lane-from (NT.nth-val nth) sb se y in c , endat nth r e

    module AG = SM.Agree k CB.fD oM CB*.fD oM* points lanes-end

    -- A started lane's end, at its value's level.
    end-of : ∀ {q a c} (xo : oM q (out a)) → RTc xo c end → Σ ℕ λ i → EndAt i c (lφ (RCc xo) c)
    end-of xo y@((i , _ , (nth , _) , _) , _) =
      i , endat nth y₁ (SP.img-same xo (NT.nth-val nth) y y₁)
      where y₁ = MergeCorr.Joiners.PlainSeating.rt-irr ccPlain xo (NT.nth-val nth) y

    -- A value's image is no lane's end's.
    val-end : ∀ {q a c q′ a′} (xo : oM q (out a)) → RTc xo c end → oM q′ (out a′) → ¬ lφ (RCc xo) c ≡ val* q′
    val-end {c = c} {q′} xo y x e =
      end-out xo y x (Equivalence.from (AG.order-eq {c} {lφ (RCc xo) c} {q′} {val* q′} (Pt.end-mark x xo y) (Pt.mark-end x xo y)) e)

    ----------------------------------------------------------------------
    -- WHAT THE SEATING'S ELABORATED HALF OWES.

    -- The elaborated lanes are the plain ones' images.
    cc-lane-at* : ∀ {q a l e′} (xo : oM q (out a)) → Started xo → TR (ETab (RCc xo)) l e′ → LaneC* (val* q) a l e′
    cc-lane-at* xo (i , _ , sb , _) y =
      let (s* , sb* , se) = AG.sub→ sb
          (y* , lt) = etab-to (RCc xo) (seat-st xo sb se) (proj₂ (cc-rc-sub xo sb)) y
      in i , s* , sb* , y* , lt

    cc-lane-of* : ∀ {q* a* l e*} → oM* q* (out a*) → LaneC* q* a* l e*
                → Σ Pos λ q → Σ A λ a → Σ (oM q (out a)) λ xo → (Started xo × TR (ETab (RCc xo)) l e*) × q* ≡ val* q
    cc-lane-of* {a* = a*} _ (i , s* , sb* , y , _) =
      let (q , s′ , sb , e , se) = AG.sub← sb*
          xo = NT.nth-val (proj₁ sb)
      in q , a* , xo , ((i , s′ , sb , sym (proj₁ (cc-rc-sub xo sb))) , lane-of xo sb se y) , e

    -- A hand-off: alike in the image, past no put.
    cc-hand→* : ∀ {q a c} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) c end → CB.BN.Queued c
              → CB*.BN.Queued (lφ (RCc xo) c)
    cc-hand→* xo st y h = AG.queued→ (proj₂ (end-of xo (st , y))) (λ x → end-out xo (st , y) x) h

    cc-hand*← : ∀ {q a c} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) c end → CB*.BN.Queued (lφ (RCc xo) c)
              → CB.BN.Queued c
    cc-hand*← {c = c} xo st y h = go (AG.queued← h)
      where
        go : (Σ Pos λ q′ → Σ A λ a′ → oM q′ (out a′) × lφ (RCc xo) c ≡ val* q′)
             ⊎ (Σ ℕ λ j → Σ Pos λ c′ → EndAt j c′ (lφ (RCc xo) c) × CB.BN.Queued c′) → CB.BN.Queued c
        go (inj₁ (_ , _ , x , e)) = ⊥-elim (val-end xo (st , y) x e)
        go (inj₂ (_ , _ , E , h′)) = subst CB.BN.Queued (Equivalence.from (AG.ee-eq E (proj₂ (end-of xo (st , y)))) refl) h′

    -- An elaborated lane's row is no value's image: the lane lies in a
    -- value's second child's world.
    private
      O* : EmissionSet A
      O* = oM*
      ok* = proj₁ ad₁
      fi* : ∀ a → InvD _ (CB*.fD a)
      fi* a s′ oks = inv-sub proj₁ (tab-inv (3 + leaves n) (defers n) (lane* a) (den-ex Dc) (den-ok Dc) s′ oks)
      Io* = tab-at n eachS {ρ*c} Dc ad₁

    lane-off : ∀ {i q* s* a l e} → CB*.BN.Sub i q* s* a → LM* a s* l e → s* ≺ l → ∀ {e₀} → O* l e₀ → ⊥
    lane-off {s* = s*} {a} {l} sb y lt x with BoundedI.seat* ok* k CB*.fD fi* Io* sb
    ... | BoundedI.seat′ _ _ _ nr rw =
      InvAt.under Io* (Nths*.nth-val nr) x plain-ix
        (nest⁼ rw (inW (BoundedI.row-w ok* k CB*.fD fi* Io* sb (ent y , lt)))) (⊑-refl l)
      where module Nths* = Nths O*

    -- So an elaborated lane's row is no value's image.
    row-off-val : ∀ {q a l e′ q′ a′} (xo : oM q (out a)) → Started xo → TR (ETab (RCc xo)) l e′ → oM q′ (out a′) → ¬ l ≡ val* q′
    row-off-val {l = l} {a′ = a′} xo st y* x e = go (cc-lane-at* xo st y*)
      where
        go : ∀ {q* a e′} → LaneC* q* a l e′ → ⊥
        go (_ , _ , sb* , y₁ , lt) = lane-off sb* y₁ lt (subst (λ z → oM* z (out a′)) (sym e) (val-row* x))

    -- A put lies at no lane's end's image.
    put-off-end : ∀ (R R′ : LaneRec) {y l c} → lPut R y l → TR (LaneRec.tab R′) c end → ¬ l ≡ lφ R′ c
    put-off-end R R′ {c = c} ((l′ , _ , _ , sh , _) , _) ty e =
      put-not-end {l′ = l′} {w = Rel.φ (Out.rel (LaneRec.lane R′)) c ⊕ˡ (sub (readerR (LaneRec.stE R′)) ∷ ix 1 ∷ ix 0 ∷ [])} sh (trans e (end-img R′ ty))

    cc-put-unhanded : ∀ {q a y e l e′} (xo : oM q (out a)) → Started xo → TR (LaneRec.tab (RCc xo)) y e
                    → TR (ETab (RCc xo)) l e′ → lPut (RCc xo) y l → ¬ CB*.BN.Queued l
    cc-put-unhanded {l = l} xo st _ y* pu h = go (AG.queued← h)
      where
        go : (Σ Pos λ q′ → Σ A λ a′ → oM q′ (out a′) × l ≡ val* q′) ⊎ (Σ ℕ λ j → Σ Pos λ c′ → EndAt j c′ l × CB.BN.Queued c′) → ⊥
        go (inj₁ (_ , _ , x , e)) = row-off-val xo st y* x e
        go (inj₂ (_ , _ , endat nth (_ , ty) e , _)) = put-off-end (RCc xo) (RCc (NT.nth-val nth)) pu ty e

    -- A value runs exactly where its image does.
    cc-runs→ : ∀ {q a} → oM q (out a) → CB.BN.Indexed q → CB*.BN.Indexed (val* q)
    cc-runs→ _ (i , a , nth) = i , a , AG.nth→ nth

    val-inj : ∀ {q a q′ a′} → oM q (out a) → oM q′ (out a′) → val* q ≡ val* q′ → q ≡ q′
    val-inj {q} {q′ = q′} xo x = Equivalence.from (AG.order-eq {q} {val* q} {q′} {val* q′} (val≺ xo x) (val≺ x xo))

    cc-runs← : ∀ {q a} → oM q (out a) → CB*.BN.Indexed (val* q) → CB.BN.Indexed q
    cc-runs← {q} xo (i , a , nth*) = go (AG.nth← nth*)
      where
        go : (Σ Pos λ q′ → Values.Nth oM i q′ a × val* q ≡ val* q′) → CB.BN.Indexed q
        go (q′ , nth , e) = i , a , subst (λ z → Values.Nth oM i z a) (sym (val-inj xo (NT.nth-val nth) e)) nth

    ----------------------------------------------------------------------
    -- WHERE THE ELABORATED QUEUE SUBSCRIBES A VALUE'S IMAGE'S LANE:
    -- exactly where the value's is, at its record's subscription.
    sub-back : ∀ {i q a s*} → oM q (out a) → CB*.BN.Sub i (val* q) s* a → Σ Pos λ s′ → CB.BN.Sub i q s′ a × SM.Points.Seat points i q s′ s*
    sub-back {i} {q} {a} {s*} xo sb* = go (AG.sub← sb*)
      where
        go : (Σ Pos λ q′ → Σ Pos λ s′ → CB.BN.Sub i q′ s′ a × val* q ≡ val* q′ × SM.Points.Seat points i q′ s′ s*)
           → Σ Pos λ s′ → CB.BN.Sub i q s′ a × SM.Points.Seat points i q s′ s*
        go (q′ , s′ , sb , e , se) with val-inj xo (NT.nth-val (proj₁ sb)) e
        ... | refl = s′ , sb , se

    cc-sub*-started : ∀ {i q a s*} (xo : oM q (out a)) → CB*.BN.Sub i (val* q) s* a → Started xo
    cc-sub*-started {i} xo sb* = let (s′ , sb , _) = sub-back xo sb* in i , s′ , sb , sym (proj₁ (cc-rc-sub xo sb))

    cc-rc-sub* : ∀ {i q a s*} (xo : oM q (out a)) → CB*.BN.Sub i (val* q) s* a → LaneRec.stE (RCc xo) ≡ s*
    cc-rc-sub* xo sb* = let (_ , sb , se) = sub-back xo sb* in seat-st xo sb se
