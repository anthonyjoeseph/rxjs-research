{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE'S PAIR (`cc-bcorr`): the generic seated joiner's
-- (`JoinGen.GenBase.Pairs.PairBy.bcorr`), over the bounded merge's
-- seating and order.  Its lanes hang where their queue subscribes them
-- (`CcJ.LBd`), so a lane's boundaries are its record's exactly when it
-- is subscribed (`Started`), on the elaborated side at its record's
-- elaborated subscription.  Its joins' boundaries are the tree's as
-- they stand, and no lane is cut off.
module simultaneous.ConcatPair where

open import Data.Bool using (true)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; skip; _≺_; _≼_)
open import simultaneous.LaneEndSched using (laneX)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Stable)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableEnv using (LinkedOn; Ren; Aligned; EnvR; maps; lw; lw*; Admits; dbd; SameBd; Out; BdFair; lv-of)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.LaneBd using (module LaneBd)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenHang using (module JoinGenHang)
open JoinBd using (outerB; laneB; laneH)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module ConcatPair {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module MCo = MergeOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module CS = ConcatSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JG = JoinGen n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module JGH = JoinGenHang n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module LBo = LaneBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Pair {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) Sp p p*)
              (k : ℕ) where
    open MCo.Joiners Os Ls Lc al lk using (oM; oM*; val*; LaneRec; module RO)
    open CS.Seat Os Ls Lc al lk k using (module CB; module CB*; RCc; RTc; Started; cc-rc-sub; ccSeat; ccJ; ccOrd; cc-done-src; cc-done-lane; module CJ)
    open CJ using (op; φ′; Late′; Put′; module MJ; module MJ*)
    open MCo.SeatOrdOf Os Ls Lc al lk ccSeat ccJ using (RS; Under; SFair)
    open MCo.Joiners.Seated.Joiner ccJ using (tr←; tr*←)
    module LB = LBo.Over Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    module G = JG.GenBase Os Ls Lc al lk ccSeat ccJ ccOrd

    -- A lane's boundaries, plain and elaborated, at the subscription its
    -- queue gives it.
    BdLf : A → Pos → ℕ → Pos → Tag → Set
    BdLf a w = bdP n (f a) ρ uρ (dbd (lw env)) w

    BdLf* : A → Pos → ℕ → Pos → Tag → Set
    BdLf* a w = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) w

    BdLc BdLc* : ℕ → Pos → A → Pos → Tag → Set
    BdLc  = CB.LBd BdLf
    BdLc* = CB*.LBd BdLf*

    ----------------------------------------------------------------------
    -- WHAT THE BOUNDED MERGE'S QUEUE OWES ITS PAIRS.
    postulate
      -- the elaborated queue subscribes a value's image's lane exactly
      -- where the value's is, at its record's elaborated subscription
      cc-sub*-started : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} (xo : oM N q (out a)) → CB*.BN.Sub N i (val* N q) s* a → Started N xo
      cc-rc-sub* : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a s*} (xo : oM N q (out a)) → CB*.BN.Sub N i (val* N q) s* a → LaneRec.stE (RCc N xo) ≡ s*
      cc-sub*-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Started N xo → Σ ℕ λ i → CB*.BN.Sub N i (val* N q) (LaneRec.stE (RCc N xo)) a
      -- an outer pair fair to every lane
      cc-o-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N) z z*
                → ∀ {q a} (xo : oM N q (out a)) → SFair N xo true z z*
      -- a value a lane's subscription lies under, fair to the lane through its guard
      cc-mark-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b a′} (xo : oM N q (out a)) → oM N b (out a′) → b ⊑ RS N xo
                   → SFair N xo true (b ⊕ [ ix 0 ]) (val* N b ⊕ [ ix 0 ])
      -- an end a lane is seated under, fair to the lane through its hand-off
      cc-hand-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → RTc N xo′ c end → CB.BN.Queued N c → c ⊑ RS N xo
                   → SFair N xo true (c ⊕ [ ix 0 ]) (φ′ N (c ⊕ [ ix 0 ]))
      -- a lane queued under another's end, cut by the other's pairs
      cc-queued-row : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                    → Mark (BdLc N q a) z → Mark (BdLc* N (val* N q) a) z* → G.LOrd N xo z z* → G.OwnBtw N xo z z* → G.OwnBtw N xo′ z z*
      cc-queued-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → Under N xo′ xo
                    → Mark (BdLc N q a) z → Mark (BdLc* N (val* N q) a) z* → G.LOrd N xo z z* → G.OwnBtw N xo z z*
                    → ∀ {k e l} → RTc N xo′ k e → Put′ N k l → (k ≺ z → l ≺ z*) × (l ≺ z* → k ≺ z)
      -- a lane queued under another's end puts its rows off the other's marks
      cc-queued-off : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z* k e l} (xo′ : oM N q′ (out a′)) (xo : oM N q (out a)) → Under N xo xo′
                    → Mark (BdLc* N (val* N q′) a′) z* → G.LOrd N xo′ z z* → RTc N xo k e → RS N xo ≺ k → Put′ N k l → ¬ φ′ N k ⊑ z*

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
        module LA = LB.At (LaneRec.a R) (LaneRec.stE R) (LaneRec.adm* R)

    bdl*← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} (xo : oM N q (out a)) → Started N xo → Rel.Bd* (Out.rel (LaneRec.lane (RCc N xo))) N b g → BdLc* N (val* N q) a b g
    bdl*← N {a = a} {b} {g} xo st x =
      proj₁ si , LaneRec.stE R , proj₂ si , subst (λ c → BdLf* c (LaneRec.stE R) N b g) a≡ (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane R)) x))
      where
        R = RCc N xo
        si = cc-sub*-at N xo st
        a≡ : LaneRec.a R ≡ a
        a≡ = proj₂ (cc-rc-sub N xo (proj₁ (proj₂ (proj₂ st))))
        module LA = LB.At (LaneRec.a R) (LaneRec.stE R) (LaneRec.adm* R)

    -- A lane's boundaries are the join's: past no row of it, and what
    -- they hold under them.
    lane-jbd : ∀ N {q a b g} → oM N q (out a) → BdLc N q a b g → jbd op N b g
    lane-jbd N {g = free}   x₀ y@(i , _ , sb , _) = laneB x₀ (i , _ , proj₁ sb) y (λ ())
    lane-jbd N {g = held r} x₀ y@(i , _ , sb , _) = laneH x₀ (i , _ , proj₁ sb) y (λ ())

    lane-jbd* : ∀ N {q a b g} → oM* N q (out a) → BdLc* N q a b g → jbd* op N b g
    lane-jbd* N {g = free}   x₀ y@(i , _ , sb , _) = laneB x₀ (i , _ , proj₁ sb) y (λ ())
    lane-jbd* N {g = held r} x₀ y@(i , _ , sb , _) = laneH x₀ (i , _ , proj₁ sb) y (λ ())

    hold : G.Hold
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
      ; o-fair = cc-o-fair ; mark-fair = cc-mark-fair ; hand-fair = cc-hand-fair
      ; queued-row = cc-queued-row ; queued-put = cc-queued-put ; queued-off = cc-queued-off }

    module GP = G.Pairs hold

    hangs : GP.Hangs
    hangs = record
      { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
      ; off*-up = λ N ()
      ; cut→ = λ N _ _ _ _ _ ()
      ; cut← = λ N _ _ _ _ _ ()
      ; done-src = cc-done-src ; done-lane = cc-done-lane }

    -- THE BOUNDED MERGE'S PAIR.
    cc-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
    cc-bcorr = GP.PairBy.bcorr hangs

    -- A put skip's image lies over no elaborated boundary.
    cc-put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR (Pd op N) y skip → ¬ Late′ N y → Put′ N y l → jbd* op N b g → ¬ φ′ N y ⊑ b
    cc-put-off* = GP.PairBy.put-off* hangs

    ----------------------------------------------------------------------
    -- THE BOUNDED MERGE'S ROWS SETTLE ACROSS CUTS: the generic seated
    -- joiner's (`JoinGenHang.GenHang.Settled.stable`), its lanes never
    -- cut off.
    module GH = JGH.GenHang Os Ls Lc al lk ccSeat ccJ ccOrd hold hangs

    postulate
      -- the elaborated join's end and hand-offs read off its rows up to them
      cc-done*-agree : ∀ {N N′ z} → N ≤ N′ → GH.CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
      cc-hand*-agree : ∀ {N N′ z} → N ≤ N′ → GH.CQ N z → (CB*.BN.Queued N z → CB*.BN.Queued N′ z) × (CB*.BN.Queued N′ z → CB*.BN.Queued N z)
      -- a value's image lies before its lane's elaborated subscription
      cc-val-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → RO.φ N q ≼ laneX (LaneRec.stE (RCc N xo))
      -- a running lane row's lane, at a shallower cut before which where
      -- the row hangs lies, is subscribed there, seated alike
      cc-seat-settle : ∀ {N N′ q a k e z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
                     → RTc N′ xo′ k e → LaneRec.st (RCc N′ xo′) ≺ k → CB.BN.Indexed N′ q
                     → GH.ZRow N′ xo′ k e z → laneX (LaneRec.stE (RCc N′ xo′)) ≼ z → GH.CQ N z
                     → CB.BN.Indexed N q × GH.LClear N (RCc N′ xo′) z × GH.SeatSame (RCc N xo) (RCc N′ xo′) × Started N xo
                       × OkAt (LaneRec.Sl (RCc N′ xo′)) N

    settles : GH.Settles
    settles = record
      { done*-agree = cc-done*-agree
      ; hand*-agree = cc-hand*-agree
      ; val-sub = cc-val-sub
      ; seat-settle = λ le xo xo′ y ly rn _ _ _ zr lx cl →
          let (r , lc , sa , st , ok) = cc-seat-settle le xo xo′ y ly rn zr lx cl
          in r , (λ ()) , lc , sa , (λ ty → st , ty) , ok }

    cc-stable : Stable Sp (λ N → TR (Pd op N)) (λ N → TR (CJ.Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
    cc-stable = GH.Settled.stable settles
