{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S SEAT ORDER (`ccOrd`), read down its lanes' chains
-- (`ConcatChain`), and its end decided as its image's, its parts' ends
-- lying as their images (`SeatPoints`).
module sobs.proof.flatMap.concat.ConcatOrd where

open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; sub)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ended; _≺_; _≼_; out; end)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (⊑-refl; ⊑-≼; module InvAt)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.TableCorr using (nl-ev)
open import library.OkAt using (OkAt)
open import library.TableKit using (TR)
open import library.TablePos using (asRow; Twin; twin-ext; twin-sym)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Aligned; Admits)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*; maps; Out; rel-twin)
open import library.TableFair using (LinkedOn)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeParts using (module MergeParts)
open import sobs.proof.flatMap.SeatUnder using (module SeatUnder)
open import sobs.proof.flatMap.concat.ConcatSeat using (module ConcatSeat)
open import sobs.proof.flatMap.concat.ConcatSched using (module ConcatSched)
open import sobs.proof.flatMap.concat.ConcatJoin using (module ConcatJoin)
open import sobs.proof.flatMap.concat.ConcatChain using (module ConcatChain)
open import sobs.proof.flatMap.SeatChain using (module SeatChain)

module ConcatOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad*

  module Ord {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      using (oM; oM*; module RO; LaneRec; module LaneRec; ETab; lφ; val*; srcφ; o-func; each-func; each-row; mg-val←; each-end; each-end←; src-inv)
    open ConcatSeat.Seat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (module CB*; RCc; RTc; Started; LaneC; LaneC*; lane→c; →lane-c; rc-after; ccPlain)
    open ConcatSched.Sched n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (module SP; module Pt; module AG; val≺; end-row*; end-row←; cc-lane-at*; cc-lane-of*; cc-runs→; cc-runs←)
    open ConcatJoin.Join n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (ccSeat; ccJ)
    open ConcatChain.Chains n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k using (cc-chain; cc-hand-one)
    open MergeCorr.Joiners.Seated n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat using (RS)
    module CJ = MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    open CJ using (module MJ; module MJ*)

    ccOrd : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    ccOrd = SeatChain.Ord.ord n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
              cc-chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    open MergeParts.SeatParts n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ ccOrd using (srcZs; srcAt-ˡ)

    ----------------------------------------------------------------------
    -- ITS END, decided as its image's: at a position each of its parts
    -- ends by as its image does, whichever ends its outer or a lane.

    -- A lane's row, at its value's lane.
    lane-c : ∀ N {q q′ a a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → q ≡ q′ → RTc N xo′ c end → LaneC N q a c end
    lane-c N {q} {c = c} xo xo′ refl y = subst (λ b → LaneC N q b c end) (o-func xo′ xo) (→lane-c N xo′ y (rc-after N xo′ (proj₂ y)))

    -- A position its outer, its values and its lanes' ends lie against as
    -- their images lie against its image is one its end is decided alike at.
    done-by : ∀ N ⦃ _ : OkAt Sp N ⦄ {c c*}
            → (∀ {c₀} → oM N c₀ end → (c₀ ≼ c ⇔ srcφ N c₀ ≼ c*))
            → (∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ c*))
            → (∀ {q a c′} (xo : oM N q (out a)) → RTc N xo c′ end → (c′ ≼ c ⇔ lφ (RCc N xo) c′ ≼ c*))
            → MJ.J.Done N c ⇔ MJ*.J.Done N c*
    done-by N {c} {c*} src vals lane = mk⇔ to from
      where
        lane→ : ∀ {q a} → oM N q (out a) → Ended (LaneC N q a) c → Ended (LaneC* N (val* N q) a) c*
        lane→ xo (c′ , y , le) =
          let (y₁ , _) = lane→c N xo y in
          lφ (RCc N xo) c′ , cc-lane-at* N xo (proj₁ y₁) (end-row* (RCc N xo) ⦃ LaneRec.ok (RCc N xo) ⦄ (proj₂ y₁)) , Equivalence.to (lane xo y₁) le

        lane← : ∀ {q a} → oM N q (out a) → Ended (LaneC* N (val* N q) a) c* → Ended (LaneC N q a) c
        lane← {q} {a} xo (l , y* , le) = go (cc-lane-of* N (each-row xo) y*)
          where
            go : (Σ Pos λ q₁ → Σ A λ a₁ → Σ (oM N q₁ (out a₁)) λ xo₁ → (Started N xo₁ × TR (ETab (RCc N xo₁) N) l end) × val* N q ≡ val* N q₁) → Ended (LaneC N q a) c
            go (q₁ , a₁ , xo₁ , (st₁ , y₁) , e) = at (end-row← (RCc N xo₁) ⦃ LaneRec.ok (RCc N xo₁) ⦄ y₁)
              where
                q≡ : q ≡ q₁
                q≡ = Equivalence.from (AG.order-eq N {q} {val* N q} {q₁} {val* N q₁} (val≺ N xo xo₁) (val≺ N xo₁ xo)) e
                at : (Σ Pos λ c′ → l ≡ lφ (RCc N xo₁) c′ × TR (LaneRec.tab (RCc N xo₁)) c′ end) → Ended (LaneC N q a) c
                at (c′ , e′ , ty) = c′ , lane-c N xo xo₁ q≡ (st₁ , ty) , Equivalence.from (lane xo₁ (st₁ , ty)) (subst (_≼ c*) e′ le)

        to : MJ.J.Done N c → MJ*.J.Done N c*
        to ((c₀ , x₀ , le) , ls) = (srcφ N c₀ , each-end N (CJ.s*-end x₀) , Equivalence.to (src x₀) le) , λ x* r* lt* _ → go x* r* lt* (mg-val← N x*)
          where
            go : ∀ {q* a*} → oM* N q* (out a*) → CB*.BN.Indexed N q* → q* ≺ c* → (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ val* N q) → Ended (LaneC* N q* a*) c*
            go x* r* lt* (q , a , xo , refl) =
              subst (λ z → Ended (LaneC* N (val* N q) z) c*) (sym (each-func x* (each-row xo)))
                (lane→ xo (ls xo (cc-runs← N xo r*) (Equivalence.from (vals xo) lt*) (λ ())))

        from : MJ*.J.Done N c* → MJ.J.Done N c
        from ((l₀ , x₀* , le*) , ls*) = o-back (each-end← N x₀*)
          , λ xo r lt _ → lane← xo (ls* (each-row xo) (cc-runs→ N xo r) (Equivalence.to (vals xo) lt) (λ ()))
          where
            o-back : (Σ Pos λ c₀ → oM N c₀ end × l₀ ≡ srcφ N c₀) → Ended (oM N) c
            o-back (c₀ , x₀ , e) = c₀ , x₀ , Equivalence.from (src x₀) (subst (_≼ c*) e le*)

    -- The outer's end, against a lane's.
    src-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {c₀ q a c} → oM N c₀ end → (xo : oM N q (out a)) → RTc N xo c end → Twin c₀ (srcφ N c₀) c (lφ (RCc N xo) c)
    src-lane N {c₀} {c = c} x₀ xo y =
      SP.end-twin N xo (subst (SeatUnder.Over.SFair n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccPlain N xo asRow c₀) (sym (srcAt-ˡ N (RO.φ N c₀)))
        (SeatUnder.Over.SrcClear.rows (SeatChain.Over.chain-src n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccPlain N (cc-chain N xo)) [] (srcZs N (RO.φ N c₀)) x₀ tt (λ ())
          (nl-ev (RO.corr N) x₀ (λ ())))) y

    -- The outer ends once.
    src-one : ∀ N {c c′} → oM N c end → oM N c′ end → c ≡ c′
    src-one N {c} {c′} x x′ = go (≼-or-≻ c c′)
      where
        no : ∀ {a b} → oM N a end → oM N b end → ¬ a ≺ b
        no xa xb lt with InvAt.quiet (src-inv N) xa xb lt
        ... | _ , () , _
        go : c ≼ c′ ⊎ c′ ≺ c → c ≡ c′
        go (inj₂ lt) = ⊥-elim (no x′ x lt)
        go (inj₁ le) = [ (λ lt → ⊥-elim (no x x′ lt)) , (λ e → e) ]′ (≼-split {c} {c′} le)

    cc-done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
    cc-done-src N {c} x = done-by N src vals lane
      where
        no-out : ∀ {a₀ : A} → ¬ end ≡ out a₀
        no-out ()
        src : ∀ {c₀} → oM N c₀ end → (c₀ ≼ c ⇔ srcφ N c₀ ≼ srcφ N c)
        src x₀ = at (src-one N x₀ x)
          where
            at : ∀ {c₀} → c₀ ≡ c → (c₀ ≼ c ⇔ srcφ N c₀ ≼ srcφ N c)
            at refl = mk⇔ (λ _ → ⊑-≼ (⊑-refl (srcφ N c))) (λ _ → ⊑-≼ (⊑-refl c))
        vals : ∀ {q a} → oM N q (out a) → (q ≺ c ⇔ val* N q ≺ srcφ N c)
        vals {q} xo =
          subst (λ z → q ≺ c ⇔ val* N q ≺ z) (sym (srcAt-ˡ N (RO.φ N c)))
            (proj₁ (twin-ext {q} {RO.φ N q} {c} {RO.φ N c} [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (srcZs N (RO.φ N c))
              (rel-twin (Out.rest Os) N xo x tt tt (nl-ev (RO.corr N) xo (λ ())) (nl-ev (RO.corr N) x (λ ())) (λ e → no-out (RO.func (subst (λ z → oM N z end) (sym e) x) xo)))))
        lane : ∀ {q a c′} (xo : oM N q (out a)) → RTc N xo c′ end → (c′ ≼ c ⇔ lφ (RCc N xo) c′ ≼ srcφ N c)
        lane {c′ = c′} xo y = AG.order-≼ N {c′} {lφ (RCc N xo) c′} {c} {srcφ N c} (proj₁ (src-lane N x xo y))

    cc-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RTc N xo c end → RS N xo ≺ c
                 → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RCc N xo) c)
    cc-done-lane N {c = c} xo y _ = done-by N
      (λ {c₀} x₀ → AG.order-≼ N {c₀} {srcφ N c₀} {c} {c*} (proj₁ (twin-sym {c₀} {srcφ N c₀} {c} {c*} (src-lane N x₀ xo y))))
      (λ x₀ → Pt.mark-end N x₀ xo y)
      (λ {_} {_} {c′} xo′ y′ → AG.order-≼ N {c′} {lφ (RCc N xo′) c′} {c} {c*} (Pt.end-end N xo xo′ y y′))
      where c* = lφ (RCc N xo) c
