{-# OPTIONS --safe --guardedness #-}

-- A SEATED JOINER'S PINS ARE ITS LANES' (`GenPin.pin-at`), over any seated
-- joiner: a pin of the joiner is a running lane's, uncut at its connect,
-- inside it; placed where the lane places it, on the lane's own
-- elaborated pin one label down.

module simultaneous.JoinGenPin where

open import Data.Bool using (T)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_; inside)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (pin; _≺_; _≼_; out; module Joining)
open import denotation.Laws.Worlds using (⊑-≼; inside-⊑; module InvAt)
open import quickcheck.Tabled using (Table)
open import simultaneous.TableCorr using (Side; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits; tab-at)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.PlaceNear using (pin-inj)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)

module JoinGenPin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*

  module GenPin (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*)
                (Sg : MergeCorr.Joiners.Seating n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg) where
    open MergeCorr.Joiners n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC)
    open MergeParts.SeatOrdOf n f s ρ ρι ρ* env p p* ad ad* Os Ls al lk Sg J hiding (lput-xr; lput-x)

    private
      module RL′ (L : LaneRec) = RestAt (Out.rest (LaneRec.lane L))
      module LCo = LaneCorr.Over n f s ρ ρι ρ* env p p* ad ad* Os Ls

    record PinAt (k r l p′ : Pos) : Set where
      no-eta-equality ; pattern
      constructor mkPin
      field
        {q}  : Pos
        {a}  : A
        xo   : oM q (out a)
        row  : RT xo k (pin r)
        past : RS xo ≺ k
        run  : Runs q
        off  : ¬ Off q r
        ins  : T (inside r k)
        lp   : lPut (RC xo) k l
        l′   : Pos
        put  : Rel.Put (Out.rel (LaneRec.lane (RC xo))) k l′
        bnd  : laneX (RS* xo) ≼ l′
        row* : TR (LaneRec.tab* (RC xo)) l′ (pin p′)
        at   : l ≡ l′ ⊕ [ ix 0 ]

    -- A lane's pin lies inside its connect, and past its subscription.
    pin-in-lane : ∀ {q a k r} (xo : oM q (out a)) → RT xo k (pin r) → T (inside r k)
    pin-in-lane xo y = proj₂ (InvAt.pinned (tab-at n (f (LaneRec.a (RC xo))) (lw env) (LaneRec.adm (RC xo))) (rt-tab xo y))

    pin-lane : ∀ {q a k r l p′} (xo : oM q (out a)) → Runs q
             → RT xo k (pin r) → RS xo ≺ k → ¬ Off q r → Put′ k l → TR Q′ l (pin p′) → PinAt k r l p′
    pin-lane {q} {a} {k} {r} {l} {p′} xo rn y ly nr pl yq = go (lane-put→ xo y ly pl)
      where
        go : lPut (RC xo) k l → PinAt k r l p′
        go lp = mkPin xo y ly rn nr (pin-in-lane xo y) lp l′ pu (proj₁ (proj₂ (proj₂ Lp))) (subst (λ z → TR (LaneRec.tab* (RC xo)) l′ (pin z)) (sym p≡) yr′) at
          where
            Lp = proj₁ lp
            l′ = proj₁ Lp
            pu = proj₁ (proj₂ Lp)
            E = proj₂ (proj₂ (proj₂ (proj₂ Lp)))
            yr = proj₁ (proj₂ E)
            pn = proj₂ (proj₂ (proj₂ E))
            p₀ = proj₁ (pn (rt-tab xo y))
            yr′ : TR (LaneRec.tab* (RC xo)) l′ (pin p₀)
            yr′ = subst (TR (LaneRec.tab* (RC xo)) l′) (proj₁ (proj₂ (pn (rt-tab xo y)))) yr
            at : l ≡ l′ ⊕ [ ix 0 ]
            at = proj₂ (proj₂ (pn (rt-tab xo y)))
            row : TR Q′ l (pin p₀)
            row = subst (λ z → TR Q′ z (pin p₀)) (sym at)
                    (pin-row* xo rn y ly (inj₂ (pin-in-lane xo y , nr)) (subst (lPut (RC xo) k) at lp) (rt*-of xo y (LCo.lane-pin-row (RC xo) yr′))
                      (λ F′ lt → RL′.pin-fair (RC xo) F′ {k} {r} {l′} {p₀} (rt-tab xo y) pu yr′ lt))
            p≡ : p′ ≡ p₀
            p≡ = pin-inj (Side.func (core-side op) yq row)

    pin-at : ∀ {k r l p′} → TR (Pd op) k (pin r) → Put′ k l → TR Q′ l (pin p′) → PinAt k r l p′
    pin-at {k} {r} {l} {p′} x pl yq = go (j→ x)
      where
        go : MJ.Jc k (pin r) → PinAt k r l p′
        go (Joining.opin x₀)          = ⊥-elim (no-opin x x₀)
        go (Joining.lane xo rn yl nc _) = pin-lane xo rn y (proj₂ (lane→ xo yl))
          (λ o → nc (off-up o (⊑-≼ (inside-⊑ r k (pin-in-lane xo y))))) pl yq
          where y = proj₁ (lane→ xo yl)
        go (Joining.left xo rn yl nr _) = pin-lane xo rn (proj₁ (lane→ xo yl)) (proj₂ (lane→ xo yl)) nr pl yq
        go (Joining.run () _)
