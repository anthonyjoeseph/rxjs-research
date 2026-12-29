{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S SEAT ORDER (`ccOrd`), read down its lanes' chains
-- (`ConcatChain`), and its end decided as its image's, its parts' ends
-- lying as their images (`SeatPoints`).
module simultaneous.ConcatOrd where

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
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; Twin; twin-ext; twin-sym)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps; Out; rel-twin)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatSched using (module ConcatSched)
open import simultaneous.ConcatJoin using (module ConcatJoin)
open import simultaneous.ConcatChain using (module ConcatChain)
open import simultaneous.SeatChain using (module SeatChain)

module ConcatOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module Ord (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
             (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk
      using (oM; oM*; module RO; LaneRec; module LaneRec; ETab; lφ; val*; srcφ; o-func; each-func; each-row; mg-val←; each-end; each-end←; src-inv)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
      using (module CB*; RCc; RTc; Started; LaneC; LaneC*; lane→c; →lane-c; rc-after; ccPlain)
    open ConcatSched.Sched n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
      using (module SP; module Pt; module AG; val≺; end-row*; end-row←; cc-lane-at*; cc-lane-of*; cc-runs→; cc-runs←)
    open ConcatJoin.Join n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (ccSeat; ccJ)
    open ConcatChain.Chains n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (cc-chain; cc-hand-one)
    open MergeCorr.Joiners.Seated n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat using (RS)
    module CJ = MergeCorr.Joiners.Seated.Joins n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat ccJ
    open CJ using (module MJ; module MJ*)

    ccOrd : MergeParts.SeatOrdOf.SeatOrd n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat ccJ
    ccOrd = SeatChain.Ord.ord n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat ccJ
              cc-chain (λ {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    open MergeParts.SeatParts n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccSeat ccJ ccOrd using (srcZs; srcAt-ˡ)

    ----------------------------------------------------------------------
    -- ITS END, decided as its image's: at a position each of its parts
    -- ends by as its image does, whichever ends its outer or a lane.

    -- A lane's row, at its value's lane.
    lane-c : ∀ {q q′ a a′ c} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → q ≡ q′ → RTc xo′ c end → LaneC q a c end
    lane-c {q} {c = c} xo xo′ refl y = subst (λ b → LaneC q b c end) (o-func xo′ xo) (→lane-c xo′ y (rc-after xo′ (proj₂ y)))

    -- A position its outer, its values and its lanes' ends lie against as
    -- their images lie against its image is one its end is decided alike at.
    done-by : ∀ {c c*}
            → (∀ {c₀} → oM c₀ end → (c₀ ≼ c ⇔ srcφ c₀ ≼ c*))
            → (∀ {q a} → oM q (out a) → (q ≺ c ⇔ val* q ≺ c*))
            → (∀ {q a c′} (xo : oM q (out a)) → RTc xo c′ end → (c′ ≼ c ⇔ lφ (RCc xo) c′ ≼ c*))
            → MJ.J.Done c ⇔ MJ*.J.Done c*
    done-by {c} {c*} src vals lane = mk⇔ to from
      where
        lane→ : ∀ {q a} → oM q (out a) → Ended (LaneC q a) c → Ended (LaneC* (val* q) a) c*
        lane→ xo (c′ , y , le) =
          let (y₁ , _) = lane→c xo y in
          lφ (RCc xo) c′ , cc-lane-at* xo (proj₁ y₁) (end-row* (RCc xo) (proj₂ y₁)) , Equivalence.to (lane xo y₁) le

        lane← : ∀ {q a} → oM q (out a) → Ended (LaneC* (val* q) a) c* → Ended (LaneC q a) c
        lane← {q} {a} xo (l , y* , le) = go (cc-lane-of* (each-row xo) y*)
          where
            go : (Σ Pos λ q₁ → Σ A λ a₁ → Σ (oM q₁ (out a₁)) λ xo₁ → (Started xo₁ × TR (ETab (RCc xo₁)) l end) × val* q ≡ val* q₁) → Ended (LaneC q a) c
            go (q₁ , a₁ , xo₁ , (st₁ , y₁) , e) = at (end-row← (RCc xo₁) y₁)
              where
                q≡ : q ≡ q₁
                q≡ = Equivalence.from (AG.order-eq {q} {val* q} {q₁} {val* q₁} (val≺ xo xo₁) (val≺ xo₁ xo)) e
                at : (Σ Pos λ c′ → l ≡ lφ (RCc xo₁) c′ × TR (LaneRec.tab (RCc xo₁)) c′ end) → Ended (LaneC q a) c
                at (c′ , e′ , ty) = c′ , lane-c xo xo₁ q≡ (st₁ , ty) , Equivalence.from (lane xo₁ (st₁ , ty)) (subst (_≼ c*) e′ le)

        to : MJ.J.Done c → MJ*.J.Done c*
        to ((c₀ , x₀ , le) , ls) = (srcφ c₀ , each-end (CJ.s*-end x₀) , Equivalence.to (src x₀) le) , λ x* r* lt* _ → go x* r* lt* (mg-val← x*)
          where
            go : ∀ {q* a*} → oM* q* (out a*) → CB*.BN.Indexed q* → q* ≺ c* → (Σ Pos λ q → Σ A λ a → oM q (out a) × q* ≡ val* q) → Ended (LaneC* q* a*) c*
            go x* r* lt* (q , a , xo , refl) =
              subst (λ z → Ended (LaneC* (val* q) z) c*) (sym (each-func x* (each-row xo)))
                (lane→ xo (ls xo (cc-runs← xo r*) (Equivalence.from (vals xo) lt*) (λ ())))

        from : MJ*.J.Done c* → MJ.J.Done c
        from ((l₀ , x₀* , le*) , ls*) = o-back (each-end← x₀*)
          , λ xo r lt _ → lane← xo (ls* (each-row xo) (cc-runs→ xo r) (Equivalence.to (vals xo) lt) (λ ()))
          where
            o-back : (Σ Pos λ c₀ → oM c₀ end × l₀ ≡ srcφ c₀) → Ended oM c
            o-back (c₀ , x₀ , e) = c₀ , x₀ , Equivalence.from (src x₀) (subst (_≼ c*) e le*)

    -- The outer's end, against a lane's.
    src-lane : ∀ {c₀ q a c} → oM c₀ end → (xo : oM q (out a)) → RTc xo c end → Twin c₀ (srcφ c₀) c (lφ (RCc xo) c)
    src-lane {c₀} {c = c} x₀ xo y =
      SP.end-twin xo (subst (SeatUnder.Over.SFair n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccPlain xo asRow c₀) (sym (srcAt-ˡ (RO.φ c₀)))
        (SeatUnder.Over.SrcClear.rows (SeatChain.Over.chain-src n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccPlain (cc-chain xo)) [] (srcZs (RO.φ c₀)) x₀ tt (λ ())
          (nl-ev RO.corr x₀ (λ ())))) y

    -- The outer ends once.
    src-one : ∀ {c c′} → oM c end → oM c′ end → c ≡ c′
    src-one {c} {c′} x x′ = go (≼-or-≻ c c′)
      where
        no : ∀ {a b} → oM a end → oM b end → ¬ a ≺ b
        no xa xb lt with InvAt.quiet src-inv xa xb lt
        ... | _ , () , _
        go : c ≼ c′ ⊎ c′ ≺ c → c ≡ c′
        go (inj₂ lt) = ⊥-elim (no x′ x lt)
        go (inj₁ le) = [ (λ lt → ⊥-elim (no x x′ lt)) , (λ e → e) ]′ (≼-split {c} {c′} le)

    cc-done-src : ∀ {c} → oM c end → MJ.J.Done c ⇔ MJ*.J.Done (srcφ c)
    cc-done-src {c} x = done-by src vals lane
      where
        no-out : ∀ {a₀ : A} → ¬ end ≡ out a₀
        no-out ()
        src : ∀ {c₀} → oM c₀ end → (c₀ ≼ c ⇔ srcφ c₀ ≼ srcφ c)
        src x₀ = at (src-one x₀ x)
          where
            at : ∀ {c₀} → c₀ ≡ c → (c₀ ≼ c ⇔ srcφ c₀ ≼ srcφ c)
            at refl = mk⇔ (λ _ → ⊑-≼ (⊑-refl (srcφ c))) (λ _ → ⊑-≼ (⊑-refl c))
        vals : ∀ {q a} → oM q (out a) → (q ≺ c ⇔ val* q ≺ srcφ c)
        vals {q} xo =
          subst (λ z → q ≺ c ⇔ val* q ≺ z) (sym (srcAt-ˡ (RO.φ c)))
            (proj₁ (twin-ext {q} {RO.φ q} {c} {RO.φ c} [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) [] (srcZs (RO.φ c))
              (rel-twin (Out.rest Os) xo x tt tt (nl-ev RO.corr xo (λ ())) (nl-ev RO.corr x (λ ())) (λ e → no-out (RO.func (subst (λ z → oM z end) (sym e) x) xo)))))
        lane : ∀ {q a c′} (xo : oM q (out a)) → RTc xo c′ end → (c′ ≼ c ⇔ lφ (RCc xo) c′ ≼ srcφ c)
        lane {c′ = c′} xo y = AG.order-≼ {c′} {lφ (RCc xo) c′} {c} {srcφ c} (proj₁ (src-lane x xo y))

    cc-done-lane : ∀ {q a c} (xo : oM q (out a)) → RTc xo c end → RS xo ≺ c
                 → MJ.J.Done c ⇔ MJ*.J.Done (lφ (RCc xo) c)
    cc-done-lane {c = c} xo y _ = done-by
      (λ {c₀} x₀ → AG.order-≼ {c₀} {srcφ c₀} {c} {c*} (proj₁ (twin-sym {c₀} {srcφ c₀} {c} {c*} (src-lane x₀ xo y))))
      (λ x₀ → Pt.mark-end x₀ xo y)
      (λ {_} {_} {c′} xo′ y′ → AG.order-≼ {c′} {lφ (RCc xo′) c′} {c} {c*} (Pt.end-end xo xo′ y y′))
      where c* = lφ (RCc xo) c
