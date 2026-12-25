{-# OPTIONS --guardedness #-}

-- A BOUNDED MERGE'S LANE AT A SHALLOWER CUT.  A deeper cut's tagged
-- record, subscribed on the elaborated side at or before a position the
-- shallower cut's elaborated hangs clear, is that cut's too: its value a
-- value there, started, its record there seated and elaborated alike
-- (`Down`), and the cut one its own pair speaks for.
--
-- Down the levels (`down`), as a queued lane's cuts are those where the
-- lane it waited on ends alike: that lane settles there, its end lying
-- before the queued one's subscription.
module simultaneous.ConcatDown where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Maybe using (just)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≮0)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; _≺_; _≼_; module Values)
open import denotation.Laws.Nth using (module Nths)
import denotation.Laws.Join as LJ
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊕-injˡ; ⊑-≼; ⊑-snoc⁺; ⊑-trans)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; okAt; Rel; nl-ev; rel-pull; φ≡)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Tab; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (Admits; Aligned; dbd)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonTree using (bd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatOrd using (module ConcatOrd)
open import simultaneous.LaneBd using (module LaneBd)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatRecs using (module ConcatRecs)
open import simultaneous.ConcatSched using (module ConcatSched; endat)
import simultaneous.CcTree as CC
import simultaneous.SchedMap as SM

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module ConcatDown {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open MergeHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (module CB; module CB*; module NT; RCc; RTc; Started; cc-rc-sub; rec-sub; rc-canon; canon-same; tab-of; Waited; SeatView; rc-seat)
    open ConcatRecs.Records n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (Tags; View; vval; vqd; view-of; view-canon; rc-tag; tag-stE; qd-waited; end-src; end-tag; qd-stE; Under; own-stE)
    open ConcatSched.Sched n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (points; EndAt; module AG; seat-st; end-of; val-end; end-img; sub-back; cc-sub*-started; cc-rc-sub*; cc-sub*-at)
    open ConcatJoin.Join n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (ccSeat; ccJ)
    open ConcatOrd.Ord n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (ccOrd)

    -- Two cuts' records of one lane: one value, one seat, one elaborated
    -- subscription.
    Alike : ∀ {N N′} → LaneRec N → LaneRec N′ → Set
    Alike R R′ = LaneRec.a R ≡ LaneRec.a R′ × LaneRec.seat R ≡ LaneRec.seat R′ × LaneRec.stE R ≡ LaneRec.stE R′

    -- A tagged record's elaborated subscription is its value's image's.
    Subbed* : ∀ N → Pos → Pos → A → Set
    Subbed* N q r a = Σ ℕ λ i → CB*.BN.Sub N i (val* N q) r a

    tag-sub* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q R} → (q , R) ∈ Tags N → Σ (oM N q (out (LaneRec.a R))) λ _ → Subbed* N q (LaneRec.stE R) (LaneRec.a R)
    tag-sub* N {q} {R} m = go (rec-sub N m)
      where
        go : (Σ ℕ λ j → Σ Pos λ s₂ → Σ A λ a₂ → CB.BN.Sub N j q s₂ a₂ × LaneRec.st R ≡ s₂ × LaneRec.a R ≡ a₂)
           → Σ (oM N q (out (LaneRec.a R))) λ _ → Subbed* N q (LaneRec.stE R) (LaneRec.a R)
        go (j , s₂ , _ , sb , _ , refl) =
          xo , j , subst (λ w → CB*.BN.Sub N j (val* N q) w (LaneRec.a R)) (trans (sym (seat-st N xo sb (proj₂ (proj₂ up)))) (tag-stE N (rc-tag N xo st₀) m)) (proj₁ (proj₂ up))
          where
            xo = NT.nth-val N (proj₁ sb)
            up = AG.sub→ N sb
            st₀ : Started N xo
            st₀ = j , s₂ , sb , sym (proj₁ (cc-rc-sub N xo sb))

    -- A lane is subscribed past its value.
    sub-past : ∀ N {i q* r a} → CB*.BN.Sub N i q* r a → q* ≺ r
    sub-past N {i} {q*} {r} {a} (_ , sts) = LJ.Join.BoundedJ.starts-past r k {f = CB*.fD N} {oM* N} {i} {q*} {CB*.BN.Sched N i} {r} sts

    -- The seat an elaborated subscription names: a value's own, or the
    -- end it is queued at.
    seat-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a r w} → oM N q (out a) → SM.Points.Seat (points N) i q r w → w ≡ val* N q ⊕ [ ix 1 ] → r ≡ q ⊕ [ ix 1 ]
    seat-own N xo SM.Points.own e = refl
    seat-own N {q = q} xo (SM.Points.queued {c* = c*} _ (endat nth y refl)) e = ⊥-elim (val-end N (NT.nth-val N nth) y xo (⊕-injˡ c* (val* N q) e))

    seat-behind : ∀ N ⦃ _ : OkAt Sp N ⦄ {i q a r w q₁ a₁ c} → oM N q (out a) → (x₁ : oM N q₁ (out a₁)) → RTc N x₁ c end
                → SM.Points.Seat (points N) i q r w → w ≡ lφ (RCc N x₁) c ⊕ [ ix 1 ] → r ≡ c ⊕ [ ix 1 ]
    seat-behind N {q = q} {c = c} xo x₁ y SM.Points.own e = ⊥-elim (val-end N x₁ y xo (sym (⊕-injˡ (val* N q) (lφ (RCc N x₁) c) e)))
    seat-behind N {c = c} xo x₁ y (SM.Points.queued {c* = c*} _ E) e =
      cong (_⊕ [ ix 1 ]) (Equivalence.from (AG.ee-eq N E (proj₂ (end-of N x₁ y))) (⊕-injˡ c* (lφ (RCc N x₁) c) e))

    stE-⊑ : ∀ w → w ⊑ laneX w
    stE-⊑ w = ⊑-⊕ˡ w (ix 0 ∷ ix 1 ∷ laneXt w)

    -- A record's end's image is at its lane's.
    end-under : ∀ {N} (R : LaneRec N) M ⦃ _ : OkAt (LaneRec.Sl R) M ⦄ {c} → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) M) c end
              → (LaneRec.stE R ≼ Rel.φ (Out.rel (LaneRec.lane R)) M c) × (Rel.φ (Out.rel (LaneRec.lane R)) M c ≼ (endImageAt R M c ⊕ [ ix 1 ]))
    end-under R M {c} y =
      ≼-trans {LaneRec.stE R} {laneX (LaneRec.stE R)} {φc} (⊑-≼ (stE-⊑ (LaneRec.stE R))) (Rel.after-φ (Out.rel (LaneRec.lane R)) y tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R)) M) y (λ ())))
      , ⊑-≼ (⊑-trans (⊑-⊕ˡ φc (sub (readerR (LaneRec.stE R)) ∷ ix 1 ∷ ix 0 ∷ [])) (⊑-trans (⊑-snoc⁺ _) (⊑-snoc⁺ _)))
      where φc = Rel.φ (Out.rel (LaneRec.lane R)) M c

    module _ {N N′ z} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (cl : ∀ {b g} → jbd* (mergeᶠ (just k)) N b g → z ≺ b) where

      -- Subscribed before the hangs, so at the shallower cut too.
      sub*-down : ∀ {i q* r a} → r ≼ z → CB*.BN.Sub N′ i q* r a → CB*.BN.Sub N i q* r a
      sub*-down {i} {q*} {r} {a} rz sb =
        CC.sub-down n (λ v → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f v) k′ c′)) eachS {ρ*c} uρ*c Dc {c₁} ad₁ k {N} {N′} {z} le (λ {b} {g} → cl {b} {g}) {i} {q*} {r} {a} rz sb

      -- A value imaged before the hangs, the shallower cut's, imaged alike.
      val-down : ∀ {q a} → oM N′ q (out a) → val* N′ q ≼ z → oM N q (out a) × val* N q ≡ val* N′ q
      val-down {q} xo′ vz = proj₁ pr , cong (_⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (proj₁ (proj₂ (proj₂ pr)))
        where
          φz : RO.φ N′ q ≼ z
          φz = ≼-trans {RO.φ N′ q} {val* N′ q} {z} (⊑-≼ (⊑-⊕ˡ (RO.φ N′ q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))) vz
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
                 (λ {b} {g} y → ≼-≺-≺ {RO.φ N′ q} {z} {b} φz (cl (JoinBd.outerB (JoinGen.GenBase.g-each-bd← n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd N (SameBd.to (Out.bd-pin* Os) y)))))

      -- A record's elaborated hangs, its lane subscribed there, are the
      -- merge's.
      rec-jbd* : ∀ {i q*} (R : LaneRec N′) → CB*.BN.Sub N i q* (LaneRec.stE R) (LaneRec.a R) → ∀ {b} g → Rel.Bd* (Out.rel (LaneRec.lane R)) N b g → jbd* (mergeᶠ (just k)) N b g
      rec-jbd* {i} {q*} R sb {b} g y = at g (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane R)) y))
        where
          module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
            (LaneRec.a R) (LaneRec.stE R) (LaneRec.adm* R)
          xo* : oM* N q* (out (LaneRec.a R))
          xo* = Nths.nth-val (oM* N) (proj₁ sb)
          at : ∀ g → bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f (LaneRec.a R)) k′ c′)) ρ*c uρ*c (dbd Dc) (LaneRec.stE R) N b g → jbd* (mergeᶠ (just k)) N b g
          at free     y₁ = JoinBd.laneB xo* (i , _ , proj₁ sb) (i , _ , sb , y₁) (λ ())
          at (held r) y₁ = JoinBd.laneH xo* (i , _ , proj₁ sb) (i , _ , sb , y₁) (λ ())

      -- What a deeper cut's record is at the shallower.
      Down : Pos → LaneRec N′ → Set
      Down q R = Σ (oM N q (out (LaneRec.a R))) λ xo →
        OkAt (LaneRec.Sl R) N × Started N xo × Alike (RCc N xo) R × Subbed* N q (LaneRec.stE R) (LaneRec.a R)

      -- The seat shown as its view says, all else is read off the
      -- subscription.
      private
        module Got {q i} (R : LaneRec N′) (xo′ : oM N′ q (out (LaneRec.a R))) (sb′ : CB*.BN.Sub N′ i (val* N′ q) (LaneRec.stE R) (LaneRec.a R)) (rz : LaneRec.stE R ≼ z) where
          v≺ : val* N′ q ≺ LaneRec.stE R
          v≺ = sub-past N′ {i} {val* N′ q} {LaneRec.stE R} {LaneRec.a R} sb′
          vd : oM N q (out (LaneRec.a R)) × val* N q ≡ val* N′ q
          vd = val-down xo′ (≺→≼ {val* N′ q} {z} (≺-≼-≺ {val* N′ q} {LaneRec.stE R} {z} v≺ rz))
          xo : oM N q (out (LaneRec.a R))
          v≡ : val* N q ≡ val* N′ q
          xo = proj₁ vd
          v≡ = proj₂ vd
          sbN : CB*.BN.Sub N i (val* N q) (LaneRec.stE R) (LaneRec.a R)
          sbN = subst (λ w → CB*.BN.Sub N i w (LaneRec.stE R) (LaneRec.a R)) (sym v≡) (sub*-down {i} {val* N′ q} {LaneRec.stE R} {LaneRec.a R} rz sb′)
          back = sub-back N xo sbN
          se = proj₂ (proj₂ back)
          seat≡ : ∀ {c} → proj₁ back ≡ c ⊕ [ ix 1 ] → LaneRec.seat (RCc N xo) ≡ c
          seat≡ {c} e = ⊕-injˡ (LaneRec.seat (RCc N xo)) c (trans (proj₁ (cc-rc-sub N xo (proj₁ (proj₂ back)))) e)
          got : OkAt (LaneRec.Sl R) N → LaneRec.seat (RCc N xo) ≡ LaneRec.seat R → Down q R
          got ok e = xo , ok , cc-sub*-started N xo sbN , (proj₂ (rc-canon N xo) , e , cc-rc-sub* N xo sbN) , i , sbN

      down : ∀ F {q R} → (q , R) ∈ Tags N′ → Under F N′ q → LaneRec.stE R ≼ z → Down q R

      down-by : ∀ F {q R} → (q , R) ∈ Tags N′ → Under F N′ q → LaneRec.stE R ≼ z → View N′ q R → Down q R

      down F m h rz = down-by F m h rz (view-of N′ m)

      down-by F {q} m h rz (vval a x) = G.got ok (G.seat≡ (seat-own N G.xo G.se (trans (st*-val x) (cong (_⊕ [ ix 1 ]) (sym G.v≡)))))
        where
          su = tag-sub* N′ m
          module G = Got (valRec N′ (valAt q a x)) (proj₁ su) (proj₂ (proj₂ su)) rz
          ok : OkAt (LaneRec.Sl (valRec N′ (valAt q a x))) N
          ok = okAt (o , (_ , G.xo) , trans (st*-val G.xo) (trans (cong (_⊕ [ ix 1 ]) G.v≡) (sym (st*-val x))))
      down-by F {q} m h rz (vqd {q₁} R₁ m₁ {c} x a) = go F h (qd-waited N′ m refl (end-src N′ m₁ x))
        where
          su = tag-sub* N′ m
          module G = Got (queuedRec N′ R₁ x a) (proj₁ su) (proj₂ (proj₂ su)) rz
          go : ∀ F → Under F N′ q → (Σ ℕ λ j → (Σ A λ a₀ → Values.Nth (oM N′) j q a₀) × Waited N′ j c) → Down q (queuedRec N′ R₁ x a)
          go zero     h₁ (_ , (_ , nth) , _) = ⊥-elim (n≮0 (h₁ nth))
          go (suc F₁) h₁ (j , (_ , nth) , j′ , lt , q′ , a′ , nth′ , (st , y) , _) = fin (end-tag N′ (NT.nth-val N′ nth′) st y m₁ x)
            where
              fin : q₁ ≡ q′ → Down q (queuedRec N′ R₁ x a)
              fin refl = by (down F₁ m₁ (λ n₃ → subst (_< F₁) (sym (NT.nth-inj N′ n₃ nth′)) (≤-trans lt (≤-pred (h₁ nth)))) r₁z)
                where
                  eu = end-under R₁ N′ ⦃ LaneRec.ok R₁ ⦄ x
                  φ₁ = Rel.φ (Out.rel (LaneRec.lane R₁)) N′ c
                  φz : φ₁ ≼ z
                  φz = ≼-trans {φ₁} {endImageAt R₁ N′ c ⊕ [ ix 1 ]} {z} (proj₂ eu) (subst (_≼ z) (qd-stE N′ R₁ x) rz)
                  r₁z : LaneRec.stE R₁ ≼ z
                  r₁z = ≼-trans {LaneRec.stE R₁} {φ₁} {z} (proj₁ eu) φz
                  by : Down q₁ R₁ → Down q (queuedRec N′ R₁ x a)
                  by (x₁ , ok₁ , st₁ , (a≡ , s≡ , e≡) , _ , sb₁) = G.got ok (G.seat≡ (seat-behind N G.xo x₁ (st₁ , yN) G.se (trans (qd-stE N′ R₁ x) (cong (_⊕ [ ix 1 ]) im≡))))
                    where
                      pr = rel-pull (Out.rel (LaneRec.lane R₁)) ⦃ ok₁ ⦄ ⦃ LaneRec.ok R₁ ⦄ le x tt (nl-ev (Rel.corr (Out.rel (LaneRec.lane R₁)) N′ ⦃ LaneRec.ok R₁ ⦄) x (λ ()))
                             (λ {b} {g} y₁ → ≼-≺-≺ {φ₁} {z} {b} φz (cl (rec-jbd* R₁ sb₁ g y₁)))
                      cN : TR (Tab n (f (LaneRec.a R₁)) ρ (LaneRec.st R₁) N) c end
                      cN = proj₁ pr
                      im : endImageAt R₁ N c ≡ endImageAt R₁ N′ c
                      im = cong (λ w → (w ⊕ˡ (sub (readerR (LaneRec.stE R₁)) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ]) (proj₁ (proj₂ (proj₂ pr)))
                      yN : TR (LaneRec.tab (RCc N x₁)) c end
                      yN = tab-of N (RCc N x₁) (cong (_⊕ [ ix 1 ]) s≡) a≡ cN
                      im≡ : endImageAt R₁ N′ c ≡ lφ (RCc N x₁) c
                      im≡ = trans (sym im) (trans (cong₂ (λ w r → (w ⊕ˡ (sub (readerR r) ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ last ])
                              (φ≡ (canon-same (proj₁ (rc-canon N x₁)) (view-canon (view-of N′ m₁)) s≡ a≡ e≡ N c)) (sym e≡)) (sym (end-img (RCc N x₁) yN)))
                      ok : OkAt (LaneRec.Sl (queuedRec N′ R₁ x a)) N
                      ok = okAt (ok₁ , cN , trans (qSt-end R₁ N ⦃ ok₁ ⦄ cN) (trans (cong (_⊕ [ ix 1 ]) im) (sym (qd-stE N′ R₁ x))))

      -- A started value's record, at the shallower cut.
      rc-down : ∀ {q a} (xo′ : oM N′ q (out a)) → Started N′ xo′ → LaneRec.stE (RCc N′ xo′) ≼ z → Down q (RCc N′ xo′)
      rc-down xo′ st′@(i , _ , (nth , _) , _) = down (suc i) (rc-tag N′ xo′ st′) (λ n₃ → subst (_< suc i) (NT.nth-inj N′ nth n₃) ≤-refl)

      private
        -- A value's records read by its rows, whichever row places it.
        st-same : ∀ {q a a′} (x : oM N q (out a)) (x₀ : oM N q (out a′)) → a′ ≡ a → Started N x₀ → LaneRec.seat (RCc N x) ≡ LaneRec.seat (RCc N x₀)
        st-same x x₀ refl (_ , _ , sb , _) =
          ⊕-injˡ (LaneRec.seat (RCc N x)) (LaneRec.seat (RCc N x₀)) (trans (proj₁ (cc-rc-sub N x sb)) (sym (proj₁ (cc-rc-sub N x₀ sb))))

      module Lane {q a} (xo′ : oM N′ q (out a)) (st′ : Started N′ xo′) (rz : LaneRec.stE (RCc N′ xo′) ≼ z) where
        private
          R′ : LaneRec N′
          R′ = RCc N′ xo′
          a≡ : LaneRec.a R′ ≡ a
          a≡ = proj₂ (rc-canon N′ xo′)
          D : Down q R′
          D = rc-down xo′ st′ rz

          sbN : Subbed* N q (LaneRec.stE R′) a
          sbN = subst (Subbed* N q (LaneRec.stE R′)) a≡ (proj₂ (proj₂ (proj₂ (proj₂ D))))

        -- Its value there, its record's pair speaking for the cut, and its
        -- hangs there the merge's.
        there : oM N q (out a)
        there = subst (λ v → oM N q (out v)) a≡ (proj₁ D)

        speaks : OkAt (LaneRec.Sl R′) N
        speaks = proj₁ (proj₂ D)

        hangs* : ∀ {b} g → Rel.Bd* (Out.rel (LaneRec.lane R′)) N b g → jbd* (mergeᶠ (just k)) N b g
        hangs* = rec-jbd* R′ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ D)))))

        -- Started there, and its records alike.
        starts : (xo : oM N q (out a)) → Started N xo
        starts xo = cc-sub*-started N xo (proj₂ sbN)

        alike : (xo : oM N q (out a)) → Alike (RCc N xo) R′
        alike xo = trans (proj₂ (rc-canon N xo)) (sym a≡)
          , trans (st-same xo (proj₁ D) a≡ (proj₁ (proj₂ (proj₂ D)))) (proj₁ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ D))))))
          , cc-rc-sub* N xo (proj₂ sbN)

    -- A value's image lies before its lane's elaborated subscription: at
    -- its second child, or at a queued one past it.
    val-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → RO.φ N q ≼ laneX (LaneRec.stE (RCc N xo))
    val-sub N {q} {a} xo = ≼-trans {RO.φ N q} {val* N q} {laneX (LaneRec.stE R)} (⊑-≼ (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))) (at (rc-seat N xo))
      where
        R = RCc N xo
        at : SeatView N xo → val* N q ≼ laneX (LaneRec.stE R)
        at (inj₁ e) = ⊑-≼ (subst (λ w → val* N q ⊑ laneX w) (sym (own-stE N xo e)) (⊑-trans (⊑-snoc⁺ (val* N q)) (stE-⊑ (val* N q ⊕ [ ix 1 ]))))
        at (inj₂ (j , a₂ , nth , _ , sts , _)) =
          let sb = nth , sts
              a₂≡ = o-func (NT.nth-val N nth) xo
              st₀ : Started N xo
              st₀ = j , _ , subst (CB.BN.Sub N j q _) a₂≡ sb , sym (proj₁ (cc-rc-sub N xo (subst (CB.BN.Sub N j q _) a₂≡ sb)))
              (i , sb*) = cc-sub*-at N xo st₀
          in ≺→≼ {val* N q} {laneX (LaneRec.stE R)} (≺-≼-≺ {val* N q} {LaneRec.stE R} {laneX (LaneRec.stE R)} (sub-past N {i} {val* N q} {LaneRec.stE R} {a} sb*) (⊑-≼ (stE-⊑ (LaneRec.stE R))))
