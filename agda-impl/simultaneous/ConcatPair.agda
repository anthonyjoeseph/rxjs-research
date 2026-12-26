{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S HANGS (`hold`, `hangs`) AND SETTLING (`settles`),
-- what its seating owes the generic seated joiner (`JoinGenJoin`).  Its
-- lanes hang where their queue subscribes them (`CcJ.LBd`), so a lane's
-- boundaries are its record's exactly when it is subscribed (`Started`),
-- on the elaborated side at its record's elaborated subscription.  Its
-- joins' boundaries are the tree's as they stand, and no lane is cut
-- off.  A lane running at a cut settles at a shallower one read off its
-- record there (`ConcatDown`).
module simultaneous.ConcatPair where

open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (no)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; pin; _≼_)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Modulus using (≼-trans)
open import denotation.Laws.Worlds using (⊑-trans; ⊑-≼)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.HorizonJoin using (module JoinBd)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits; dbd)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.LaneBd using (module LaneBd)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatChain using (module ConcatChain)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenCut using (module JoinGenCut)
open import simultaneous.ConcatOrd using (module ConcatOrd)
open import simultaneous.ConcatDown using (module ConcatDown)
import simultaneous.CcTree as CC
open import simultaneous.ConcatSched using (module ConcatSched)
open import simultaneous.SeatChainRest using (module SeatChainRest)
open JoinBd using (outerB; laneB; laneH)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module ConcatPair {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Pair {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; oM*; val*; LaneRec; module RO)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (module CB; module CB*; RCc; RTc; Started; cc-rc-sub)
    open ConcatJoin.Join n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (ccSeat; ccJ)
    open ConcatOrd.Ord n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (module CJ; ccOrd; cc-done-src; cc-done-lane)
    open ConcatSched.Sched n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (cc-sub*-started; cc-rc-sub*; cc-sub*-at)
    open ConcatChain.Chains n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (cc-chain)
    open CJ using (op; module MJ*)
    open MergeCorr.Joiners.Seated.Joiner ccJ using (tr←; tr*←)

    -- A lane's boundaries, plain and elaborated, at the subscription its
    -- queue gives it.
    BdLf : A → Pos → ℕ → Pos → Tag → Set
    BdLf a w = bdP n (f a) ρ uρ (dbd (lw env)) w

    BdLf* : A → Pos → ℕ → Pos → Tag → Set
    BdLf* a w = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) w

    BdLc BdLc* : ℕ → Pos → A → Pos → Tag → Set
    BdLc  = CB.LBd BdLf
    BdLc* = CB*.LBd BdLf*

    -- A subscribed lane's boundaries are its record's.
    bdl→ : ∀ N {q a b g} (xo : oM N q (out a)) → BdLc N q a b g → Rel.Bd (Out.rel (LaneRec.lane (RCc N xo))) N b g
    bdl→ N {b = b} {g} xo (i , w , sb , x) =
      SameBd.from (Out.bd-pin (LaneRec.lane (RCc N xo)))
        (subst₂ (λ v c → BdLf c v N b g) (sym (proj₁ (cc-rc-sub N xo sb))) (sym (proj₂ (cc-rc-sub N xo sb))) x)

    bdl← : ∀ N {q a b g} (xo : oM N q (out a)) → Started N xo → Rel.Bd (Out.rel (LaneRec.lane (RCc N xo))) N b g → BdLc N q a b g
    bdl← N {b = b} {g} xo (i , w , sb , eq) x =
      i , w , sb , subst₂ (λ v c → BdLf c v N b g) (sym eq) (proj₂ (cc-rc-sub N xo sb)) (SameBd.to (Out.bd-pin (LaneRec.lane (RCc N xo))) x)

    bdl*→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → BdLc* N (val* N q) a b g → Rel.Bd* (Out.rel (LaneRec.lane (RCc N xo))) N b g
    bdl*→ N {a = a} {b} {g} xo (i , w , sb , y) =
      SameBd.from (Out.bd-pin* (LaneRec.lane R)) (LA.lane-bd→ (subst₂ (λ v c → BdLf* c v N b g) (sym (cc-rc-sub* N xo sb)) (sym a≡) y))
      where
        R = RCc N xo
        a≡ : LaneRec.a R ≡ a
        a≡ = proj₂ (cc-rc-sub N xo (proj₁ (proj₂ (proj₂ (cc-sub*-started N xo sb)))))
        module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
          (LaneRec.a R) (LaneRec.stE R) (LaneRec.adm* R)

    bdl*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → Started N xo → Rel.Bd* (Out.rel (LaneRec.lane (RCc N xo))) N b g → BdLc* N (val* N q) a b g
    bdl*← N {a = a} {b} {g} xo st x =
      proj₁ si , LaneRec.stE R , proj₂ si , subst (λ c → BdLf* c (LaneRec.stE R) N b g) a≡ (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane R)) x))
      where
        R = RCc N xo
        si = cc-sub*-at N xo st
        a≡ : LaneRec.a R ≡ a
        a≡ = proj₂ (cc-rc-sub N xo (proj₁ (proj₂ (proj₂ st))))
        module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
          (LaneRec.a R) (LaneRec.stE R) (LaneRec.adm* R)

    -- A lane's boundaries are the join's: past no row of it, and what
    -- they hold under them.
    lane-jbd : ∀ N {q a b g} → oM N q (out a) → BdLc N q a b g → jbd op N b g
    lane-jbd N {g = free}   x₀ y@(i , _ , sb , _) = laneB x₀ (i , _ , proj₁ sb) y (λ ())
    lane-jbd N {g = held r} x₀ y@(i , _ , sb , _) = laneH x₀ (i , _ , proj₁ sb) y (λ ())

    lane-jbd* : ∀ N {q a b g} → oM* N q (out a) → BdLc* N q a b g → jbd* op N b g
    lane-jbd* N {g = free}   x₀ y@(i , _ , sb , _) = laneB x₀ (i , _ , proj₁ sb) y (λ ())
    lane-jbd* N {g = held r} x₀ y@(i , _ , sb , _) = laneH x₀ (i , _ , proj₁ sb) y (λ ())

    hold : JoinGen.GenBase.Hold n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd
    hold = record
      { BdL = BdLc ; BdL* = BdLc*
      ; Subd = Started
      ; subd-of = λ N xo (i , w , sb , _) → i , w , sb , sym (proj₁ (cc-rc-sub N xo sb))
      ; subd-of* = λ N xo (_ , _ , sb , _) → cc-sub*-started N xo sb
      ; bdl→ = bdl→ ; bdl← = bdl← ; bdl*→ = bdl*→ ; bdl*← = bdl*←
      ; gap-l = λ N x₀ y j → Cuts.Bounded.gap (jtree op) (lane-jbd N x₀ y) (tr← j)
      ; gap-l* = λ N x₀ y j → Cuts.Bounded.gap (jbounded* op) (lane-jbd* N x₀ y) (tr*← j)
      ; held-l = λ N x₀ y j jr → Cuts.Bounded.gap (jtree op) (lane-jbd N x₀ y) (tr← j) (⊑-trans jr (Cuts.Bounded.held-under (jtree op) (lane-jbd N x₀ y)))
      ; held-l* = λ N x₀ y j jr → Cuts.Bounded.gap (jbounded* op) (lane-jbd* N x₀ y) (tr*← j) (⊑-trans jr (Cuts.Bounded.held-under (jbounded* op) (lane-jbd* N x₀ y)))
      ; held-in-l = λ N x₀ y → Cuts.Bounded.held-in (jtree op) (lane-jbd N x₀ y)
      ; held-in-l* = λ N x₀ y → Cuts.Bounded.held-in (jbounded* op) (lane-jbd* N x₀ y)
      ; o-fair = λ N bf xo → SeatChainRest.Over.bd-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ N bf (cc-chain N xo)
      ; o-out = λ N mk xo → SeatChainRest.Over.src-out n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ N mk (cc-chain N xo)
      ; l-out = λ { N xo xo′ U (b , g , y , at) → SeatChainRest.Over.lane-out n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ N U (b , g , bdl→ N xo y , at) } }

    hangs : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd hold
    hangs = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ N ()
      ; cut→ = λ N _ _ _ _ _ ()
      ; cut← = λ N _ _ _ _ _ ()
      ; done-src = cc-done-src ; done-lane = cc-done-lane }

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S ROWS SETTLE ACROSS CUTS, its lanes never cut
    -- off.
    module GC = JoinGenCut.GenCut n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ

    module CD = ConcatDown.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k

    private
      stE-≼ : ∀ w z → laneX w ≼ z → w ≼ z
      stE-≼ w z = ≼-trans {w} {laneX w} {z} (⊑-≼ (CD.stE-⊑ w))

      -- A started lane has its level, and its hangs at a deeper record
      -- alike are its queue's.
      indexed : ∀ {N q a} {xo : oM N q (out a)} → Started N xo → CB.BN.Indexed N q
      indexed (i , _ , (nth , _) , _) = i , _ , nth

      plain-hang : ∀ {N N′ q a b g} {xo : oM N q (out a)} {R′ : LaneRec N′} → Started N xo → CD.Alike (RCc N xo) R′
                 → Rel.Bd (Out.rel (LaneRec.lane R′)) N b g → BdLc N q a b g
      plain-hang {N} {b = b} {g} {xo} {R′} (i , w , sb , eq) (a≡ , s≡ , _) y =
        i , w , sb , subst₂ (λ v c → BdLf c v N b g) (sym (trans eq (cong (_⊕ [ ix 1 ]) s≡))) (trans (sym a≡) (proj₂ (cc-rc-sub N xo sb)))
          (SameBd.to (Out.bd-pin (LaneRec.lane R′)) y)

      -- The elaborated merge's tree, its schedule compared across cuts.
      lane* : A → _
      lane* a = laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)

    -- The elaborated join's end and hand-offs, read off its rows up to them.
    cc-done*-agree : ∀ {N N′ z} → N ≤ N′ → GC.CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
    cc-done*-agree {N} {N′} {z} le cl = CC.done-ag n lane* eachS {ρ*c} uρ*c Dc {c₁} ad₁ k {N} {N′} {z} le (λ {b} {g} → cl {b} {g})

    cc-hand*-agree : ∀ {N N′ z} → N ≤ N′ → GC.CQ N z → (CB*.BN.Queued N z → CB*.BN.Queued N′ z) × (CB*.BN.Queued N′ z → CB*.BN.Queued N z)
    cc-hand*-agree {N} {N′} {z} le cl = CC.queued-ag n lane* eachS {ρ*c} uρ*c Dc {c₁} ad₁ k {N} {N′} {z} le (λ {b} {g} → cl {b} {g})

    -- A running lane row's lane, at a shallower cut before which where the
    -- row hangs lies, is subscribed there, seated alike.
    cc-seat-settle : ∀ {N N′ q a k₀ e z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
                   → RTc N′ xo′ k₀ e → laneX (LaneRec.stE (RCc N′ xo′)) ≼ z → GC.CQ N z
                   → CB.BN.Indexed N q × GC.LClear N (RCc N′ xo′) z × GC.SeatSame (RCc N xo) (RCc N′ xo′) × Started N xo
                     × OkAt (LaneRec.Sl (RCc N′ xo′)) N
    cc-seat-settle {N} {N′} {q} {z = z} le xo xo′ (st′ , _) lx cl = indexed st , (λ {b} {g} y → cl (hangs* g y)) , alike xo , st , CD.lane-speaks {N} {N′} {z} le (λ {b} {g} → cl {b} {g}) xo′ st′ rz
      where
        rz : LaneRec.stE (RCc N′ xo′) ≼ z
        rz = stE-≼ (LaneRec.stE (RCc N′ xo′)) z lx
        hangs* = CD.lane-hangs* {N} {N′} {z} le (λ {b} {g} → cl {b} {g}) xo′ st′ rz
        alike = CD.lane-alike {N} {N′} {z} le (λ {b} {g} → cl {b} {g}) xo′ st′ rz
        st = CD.lane-starts {N} {N′} {z} le (λ {b} {g} → cl {b} {g}) xo′ st′ rz xo

    -- A running lane's pin alike, at a cut clear of the connect that made
    -- it and of its image's.
    cc-pin-settle : ∀ {N N′ q a k₀ r l′ r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
                  → RTc N′ xo′ k₀ (pin r) → TR (LaneRec.tab* (RCc N′ xo′)) l′ (pin r*)
                  → Cuts.Clear (λ M → TR (Pd op M)) (jbd op) N r → GC.CQ N r* → Cuts.HeldClear (λ M → TR (CJ.Q′ M)) (jbd* op) N r* l′
                  → Σ (oM N q (out a)) λ xo → CB.BN.Indexed N q × GC.LClear₀ N (RCc N′ xo′) r × GC.LClear N (RCc N′ xo′) r* × GC.LHeld N (RCc N′ xo′) r* l′
                    × GC.SeatSame (RCc N xo) (RCc N′ xo′) × Started N xo × OkAt (LaneRec.Sl (RCc N′ xo′)) N
    cc-pin-settle {N} {N′} {q} {r = r} {r* = r*} le xo′ (st′ , _) yr cp cq hc =
      xo₀ , indexed st , (λ {b} {g} y → cp (lane-jbd N xo₀ (plain-hang {N} {N′} {R′ = R′} st (alike xo₀) y)))
      , (λ {b} {g} y → cq (hangs* g y)) , (λ {b} y → hc (hangs* (held r*) y)) , alike xo₀ , st , CD.lane-speaks {N} {N′} {r*} le (λ {b} {g} → cq {b} {g}) xo′ st′ rz
      where
        R′ = RCc N′ xo′
        rz : LaneRec.stE (RCc N′ xo′) ≼ r*
        rz = stE-≼ (LaneRec.stE R′) r* (Rel.pin-after* (Out.rel (LaneRec.lane R′)) yr)
        xo₀ = CD.lane-there {N} {N′} {r*} le (λ {b} {g} → cq {b} {g}) xo′ st′ rz
        hangs* = CD.lane-hangs* {N} {N′} {r*} le (λ {b} {g} → cq {b} {g}) xo′ st′ rz
        alike = CD.lane-alike {N} {N′} {r*} le (λ {b} {g} → cq {b} {g}) xo′ st′ rz
        st = CD.lane-starts {N} {N′} {r*} le (λ {b} {g} → cq {b} {g}) xo′ st′ rz xo₀

    settles : JoinGenCut.GenCut.Settles n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    settles = record
      { done*-agree = cc-done*-agree
      ; hand*-agree = cc-hand*-agree
      ; val-sub = CD.val-sub
      ; seat-settle = λ {_} {_} {_} {_} {_} {_} {z} le xo xo′ y _ _ _ _ lx cl →
          let (r , lc , sa , st , ok) = cc-seat-settle {z = z} le xo xo′ y lx (λ {b} {g} → cl {b} {g})
          in r , (λ ()) , lc , sa , (λ ty → st , ty) , ok
      ; off? = λ _ _ _ → no (λ ())
      ; kept-pull = λ { _ _ _ _ _ _ _ () _ _ }
      ; pin-settle = λ le xo′ y _ _ _ _ _ yr cp cq hc →
          let (xo , r , lc₀ , lc , lh , sa , st , ok) = cc-pin-settle le xo′ y yr cp cq hc
          in xo , r , (λ ()) , lc₀ , lc , lh , sa , (λ ty → st , ty) , ok }
