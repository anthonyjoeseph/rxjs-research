{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S CHAINS: its seating is chained
-- (`SeatChain.Chain`).  A lane started under its value's row begins a
-- chain; a queued one is subscribed at the end of a lane of a lower
-- level, so its chain is that lane's, down the levels (`cc-chain`).  An
-- end frees one slot, so it starts one value's lane (`cc-hand-one`).
--
-- DEAD ROUTE: every lane's subscription under its chain's root value's
--   second child, and two lanes on one root one behind the other, fail
--   past a lane ending at a timer row: the row opens a new instant, so
--   the lane queued behind it lies under no source row.
module simultaneous.ConcatChain where

open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≮0; <-cmp)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (_≺_; out; end; module Values)
open import denotation.Laws.Worlds using (⊑-refl; ⊕-injˡ; module InvAt; inW; nest⁼; not-up)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import quickcheck.Tabled using (Table)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.SeatRecs using (no-just)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.SeatUnder using (module SeatUnder)
open import simultaneous.ConcatSeat using (module ConcatSeat)
open import simultaneous.ConcatRecs using (module ConcatRecs)
open import simultaneous.SeatChain using (module SeatChain)

module ConcatChain {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module Chains (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
              (k : ℕ) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk using (oM; val*; LaneRec; lφ)
    open ConcatRecs.Records n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k using (cc-own*; cc-behind*)
    open ConcatSeat.Seat n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk k
      using (module CB; module NT; module Lanes; RCc; RTc; SeatView; rc-seat; Waited; waited; sub-fun-at; rc-after; cc-unheld; cc-holder; ccPlain)

    Chain : ∀ {q a} → oM q (out a) → Set
    Chain = SeatChain.Over.Chain n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk ccPlain

    -- A record's subscription, its seat's second child, read over the
    -- record abstractly: read off a concrete seat, the listing is
    -- unfolded.
    st-at : ∀ (R : LaneRec) {c} → LaneRec.seat R ≡ c → LaneRec.st R ≡ c ⊕ [ ix 1 ]
    st-at R refl = refl

    own-chain : ∀ {q a} (xo : oM q (out a)) → LaneRec.seat (RCc xo) ≡ q → Chain xo
    own-chain xo e = SeatChain.Over.own (proj₁ X) (st-at (RCc xo) e) (proj₂ X)
      where X = cc-own* xo e

    -- A lane queued at a chained lane's end is chained behind it.
    wait-chain : ∀ {q a q′ a′ c} (xo : oM q (out a)) (xo′ : oM q′ (out a′)) → RTc xo′ c end → LaneRec.st (RCc xo′) ≺ c
               → CB.BN.Queued c → LaneRec.seat (RCc xo) ≡ c → Chain xo′ → Chain xo
    wait-chain {c = c} xo xo′ y rs hd es C =
      SeatChain.Over.queued (SeatUnder.Over.mkBehind c y rs hd (st-at (RCc xo) es) (proj₁ B*) (proj₂ B*)) C
      where B* = cc-behind* xo xo′ es y

    opaque
      -- A lane's chain, down the levels of the lanes it waited on.
      chainF : ∀ F {q a} (xo : oM q (out a)) → (∀ {j a′} → Values.Nth oM j q a′ → j < F) → Chain xo
      chainF F {q} xo h = view F h (rc-seat xo)
        where
          view : ∀ F → (∀ {j a′} → Values.Nth oM j q a′ → j < F) → SeatView xo → Chain xo
          view _       h₁ (inj₁ e) = own-chain xo e
          view zero    h₁ (inj₂ (_ , _ , nth₂ , _)) = ⊥-elim (n≮0 (h₁ nth₂))
          view (suc F₁) h₁ (inj₂ (j , a₂ , nth₂ , c , sts₂ , es , k₀)) = from (waited k₀)
            where
              from : Waited j c → Chain xo
              from (j′ , lt′ , q′ , a′ , nth′ , y , rs) =
                wait-chain xo (NT.nth-val nth′) y rs (j , q , a₂ , nth₂ , sts₂) es
                  (chainF F₁ (NT.nth-val nth′) (λ n₃ → subst (_< F₁) (sym (NT.nth-inj n₃ nth′)) (≤-trans lt′ (≤-pred (h₁ nth₂)))))

      cc-chain : ∀ {q a} (xo : oM q (out a)) → Chain xo
      cc-chain {q} xo = view (rc-seat xo)
        where
          view : SeatView xo → Chain xo
          view (inj₁ e) = own-chain xo e
          view (inj₂ (j , _ , nth₂ , _)) = chainF (suc j) xo (λ n₃ → subst (_< suc j) (sym (NT.nth-inj n₃ nth₂)) ≤-refl)

    -- A position starts one value's lane: of two levels' subscriptions
    -- the lanes lie in apart worlds, or the later under an end past the
    -- earlier's.
    start-one : ∀ {i i′ q q′ w a a′} → CB.BN.Sub i q w a → CB.BN.Sub i′ q′ w a′ → q ≡ q′
    start-one {i} {i′} {q} {q′} sb sb′ = go (<-cmp i i′)
      where
        no : ∀ {i i′ q q′ w a a′} → i < i′ → CB.BN.Sub i q w a → CB.BN.Sub i′ q′ w a′ → ⊥
        no lt b b′ with Lanes.rel lt b b′
        ... | BoundedI.apart xr xr′ ne rw rw′ = Lanes.apart-ww xr xr′ ne rw rw′
        ... | BoundedI.queued-in ac _ v =
          not-up (InvAt.real (Lanes.LI b) (proj₁ ac)) (nest⁼ v (inW (InvAt.world (Lanes.LI b) (proj₁ ac)))) (⊑-refl _)
        go : Tri (i < i′) (i ≡ i′) (i′ < i) → q ≡ q′
        go (tri< lt _ _) = ⊥-elim (no lt sb sb′)
        go (tri≈ _ e _)  = proj₁ (sub-fun-at e sb sb′)
        go (tri> _ _ lt) = ⊥-elim (no lt sb′ sb)

    -- An end hands off to one value's lane.
    cc-hand-one : ∀ {q a q′ a′ q₁ a₁ c} {xo : oM q (out a)} {xo′ : oM q′ (out a′)} {xo₁ : oM q₁ (out a₁)}
                → RTc xo₁ c end → CB.BN.Queued c → LaneRec.st (RCc xo) ≡ c ⊕ [ ix 1 ] → LaneRec.st (RCc xo′) ≡ c ⊕ [ ix 1 ] → q ≡ q′
    cc-hand-one {q} {q′ = q′} {c = c} {xo} {xo′} {xo₁} y _ e e′ = go (rc-seat xo) (rc-seat xo′)
      where
        s≡ : LaneRec.seat (RCc xo) ≡ c
        s≡ = ⊕-injˡ (LaneRec.seat (RCc xo)) c e
        s≡′ : LaneRec.seat (RCc xo′) ≡ c
        s≡′ = ⊕-injˡ (LaneRec.seat (RCc xo′)) c e′
        -- A lane's row is no value's.
        not-own : ∀ {b a₀} → oM b (out a₀) → b ≡ c → ⊥
        not-own x refl = no-just (trans (sym (cc-unheld x)) (cc-holder xo₁ (proj₁ y) (proj₂ y) (rc-after xo₁ (proj₂ y))))
        go : SeatView xo → SeatView xo′ → q ≡ q′
        go (inj₁ e₁) _ = ⊥-elim (not-own xo (trans (sym e₁) s≡))
        go (inj₂ _) (inj₁ e₁) = ⊥-elim (not-own xo′ (trans (sym e₁) s≡′))
        go (inj₂ (j , a₂ , nth₂ , c₂ , sts₂ , es , _)) (inj₂ (j′ , a₂′ , nth₂′ , c₂′ , sts₂′ , es′ , _)) =
          start-one {j} {j′} (nth₂ , sts₂) (nth₂′ , subst (CB.BN.Starts j′ q′ (CB.BN.Sched j′)) (cong (_⊕ [ ix 1 ]) (trans (sym es′) (trans s≡′ (trans (sym s≡) es)))) sts₂′)
