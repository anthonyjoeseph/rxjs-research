{-# OPTIONS --guardedness #-}

-- THE BOUNDED MERGE'S SEAT ORDER (`ccOrd`): its seating is chained
-- (`SeatChain.Chain`).  A lane started under its value's row begins a
-- chain; a queued one is subscribed at the end of a lane of a lower
-- level, so its chain is that lane's, down the levels (`cc-chain`).  An
-- end frees one slot, so it starts one value's lane (`cc-hand-one`).
--
-- DEAD ROUTE: every lane's subscription under its chain's root value's
--   second child, and two lanes on one root one behind the other, fail
--   past a lane ending at a timer row: the row opens a new instant, so
--   the lane queued behind it lies under no source row.
module simultaneous.ConcatOrd where

open import Data.List using (List; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≮0; <-cmp)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function using (_⇔_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (_≺_; out; end; module Values)
open import denotation.Laws.Worlds using (⊑-refl; ⊕-injˡ; module InvAt; inW; nest⁼; not-up)
open import denotation.Laws.BoundedInv using (module BoundedI)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt)
open import simultaneous.TablePos using (Ren; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.SeatRecs using (no-just)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.SeatChain using (module SeatChain)

module ConcatOrd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Ord {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
             (k : ℕ) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; val*; LaneRec; lφ; srcφ; module RO)
    open ConcatSeat.Seat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk k
      using (module CB; module NT; module Lanes; RCc; RTc; SeatView; rc-seat; Waited; waited; sub-fun-at; rc-after; cc-unheld; cc-holder; ccSeat; ccJ)
    open MergeCorr.Joiners.Seated n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat using (RS; RS*)
    module CJ = MergeCorr.Joiners.Seated.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    open CJ using (module MJ; module MJ*)

    Chain : ∀ N {q a} → oM N q (out a) → Set
    Chain = SeatChain.Over.Chain n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ

    postulate
      -- a value's own lane elaborated under its image
      cc-own* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneRec.seat (RCc N xo) ≡ q
              → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ val* N q ⊕ˡ (ix 1 ∷ ls*)
      -- a queued lane elaborated under its waited-on end's image
      cc-behind* : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ c} (xo : oM N q (out a)) (xo′ : oM N q′ (out a′)) → LaneRec.seat (RCc N xo) ≡ c
                 → RTc N xo′ c end → CB.BN.Queued N c
                 → Σ (List Label) λ ls* → laneX (RS* N xo) ≡ lφ (RCc N xo′) c ⊕ˡ (ix 1 ∷ ls*)

    -- A record's subscription, its seat's second child, read over the
    -- record abstractly: read off a concrete seat, the listing is
    -- unfolded.
    st-at : ∀ {N} (R : LaneRec N) {c} → LaneRec.seat R ≡ c → LaneRec.st R ≡ c ⊕ [ ix 1 ]
    st-at R refl = refl

    own-chain : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → LaneRec.seat (RCc N xo) ≡ q → Chain N xo
    own-chain N xo e = SeatChain.Over.own (proj₁ X) (st-at (RCc N xo) e) (proj₂ X)
      where X = cc-own* N xo e

    opaque
      -- A lane's chain, down the levels of the lanes it waited on.
      chainF : ∀ F N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → (∀ {j a′} → Values.Nth (oM N) j q a′ → j < F) → Chain N xo
      chainF F N {q} xo h = view F h (rc-seat N xo)
        where
          view : ∀ F → (∀ {j a′} → Values.Nth (oM N) j q a′ → j < F) → SeatView N xo → Chain N xo
          view _       h₁ (inj₁ e) = own-chain N xo e
          view zero    h₁ (inj₂ (_ , _ , nth₂ , _)) = ⊥-elim (n≮0 (h₁ nth₂))
          view (suc F₁) h₁ (inj₂ (j , a₂ , nth₂ , c , sts₂ , es , k₀)) = from (waited N k₀)
            where
              from : Waited N j c → Chain N xo
              from (j′ , lt′ , q′ , a′ , nth′ , y , rs) =
                SeatChain.Over.queued (MergeParts.SeatOrdOf.mkBehind c y rs hd (st-at (RCc N xo) es) (proj₁ B*) (proj₂ B*))
                  (chainF F₁ N xo′ (λ n₃ → subst (_< F₁) (sym (NT.nth-inj N n₃ nth′)) (≤-trans lt′ (≤-pred (h₁ nth₂)))))
                where
                  xo′ = NT.nth-val N nth′
                  hd : CB.BN.Queued N c
                  hd = j , q , a₂ , nth₂ , sts₂
                  B* = cc-behind* N xo xo′ es y hd

      cc-chain : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → Chain N xo
      cc-chain N {q} xo = view (rc-seat N xo)
        where
          view : SeatView N xo → Chain N xo
          view (inj₁ e) = own-chain N xo e
          view (inj₂ (j , _ , nth₂ , _)) = chainF (suc j) N xo (λ n₃ → subst (_< suc j) (sym (NT.nth-inj N n₃ nth₂)) ≤-refl)

    -- A position starts one value's lane: of two levels' subscriptions
    -- the lanes lie in apart worlds, or the later under an end past the
    -- earlier's.
    start-one : ∀ N {i i′ q q′ w a a′} → CB.BN.Sub N i q w a → CB.BN.Sub N i′ q′ w a′ → q ≡ q′
    start-one N {i} {i′} {q} {q′} sb sb′ = go (<-cmp i i′)
      where
        no : ∀ {i i′ q q′ w a a′} → i < i′ → CB.BN.Sub N i q w a → CB.BN.Sub N i′ q′ w a′ → ⊥
        no lt b b′ with Lanes.rel N lt b b′
        ... | BoundedI.apart xr xr′ ne rw rw′ = Lanes.apart-ww N xr xr′ ne rw rw′
        ... | BoundedI.queued-in ac _ v =
          not-up (InvAt.real (Lanes.LI N b) (proj₁ ac)) (nest⁼ v (inW (InvAt.world (Lanes.LI N b) (proj₁ ac)))) (⊑-refl _)
        go : Tri (i < i′) (i ≡ i′) (i′ < i) → q ≡ q′
        go (tri< lt _ _) = ⊥-elim (no lt sb sb′)
        go (tri≈ _ e _)  = proj₁ (sub-fun-at N e sb sb′)
        go (tri> _ _ lt) = ⊥-elim (no lt sb′ sb)

    -- An end hands off to one value's lane.
    cc-hand-one : ∀ N {q a q′ a′ q₁ a₁ c} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
                → RTc N xo₁ c end → CB.BN.Queued N c → RS N xo ≡ c ⊕ [ ix 1 ] → RS N xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′
    cc-hand-one N {q} {q′ = q′} {c = c} {xo} {xo′} {xo₁} y _ e e′ = go (rc-seat N xo) (rc-seat N xo′)
      where
        s≡ : LaneRec.seat (RCc N xo) ≡ c
        s≡ = ⊕-injˡ (LaneRec.seat (RCc N xo)) c e
        s≡′ : LaneRec.seat (RCc N xo′) ≡ c
        s≡′ = ⊕-injˡ (LaneRec.seat (RCc N xo′)) c e′
        -- A lane's row is no value's.
        not-own : ∀ {b a₀} → oM N b (out a₀) → b ≡ c → ⊥
        not-own x refl = no-just (trans (sym (cc-unheld N x)) (cc-holder N xo₁ (proj₁ y) (proj₂ y) (rc-after N xo₁ (proj₂ y))))
        go : SeatView N xo → SeatView N xo′ → q ≡ q′
        go (inj₁ e₁) _ = ⊥-elim (not-own xo (trans (sym e₁) s≡))
        go (inj₂ _) (inj₁ e₁) = ⊥-elim (not-own xo′ (trans (sym e₁) s≡′))
        go (inj₂ (j , a₂ , nth₂ , c₂ , sts₂ , es , _)) (inj₂ (j′ , a₂′ , nth₂′ , c₂′ , sts₂′ , es′ , _)) =
          start-one N {j} {j′} (nth₂ , sts₂) (nth₂′ , subst (CB.BN.Starts N j′ q′ (CB.BN.Sched N j′)) (cong (_⊕ [ ix 1 ]) (trans (sym es′) (trans s≡′ (trans (sym s≡) es)))) sts₂′)

    ccOrd : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
    ccOrd = SeatChain.Over.Chained.ord n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk ccSeat ccJ
              cc-chain (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → cc-hand-one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})

    ----------------------------------------------------------------------
    -- ITS END, decided as its image's.
    postulate
      cc-done-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
      cc-done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → RTc N xo c end → RS N xo ≺ c
                   → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RCc N xo) c)
