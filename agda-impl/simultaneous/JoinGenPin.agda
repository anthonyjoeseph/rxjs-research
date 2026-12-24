{-# OPTIONS --guardedness #-}

-- A SEATED JOINER'S PINS ARE ITS LANES' (`GenPin.pin-at`), over any seated
-- joiner: a pin of the joiner is a running lane's, uncut at its connect,
-- inside it; placed where the lane places it, on the lane's own
-- elaborated pin one label down.

module simultaneous.JoinGenPin where

open import Data.Bool using (T)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_; inside)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (pin; _≺_; _≼_; Ev; out; module Joining)
open import denotation.Laws.Worlds using (⊑-≼; inside-⊑; module InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits; tab-at)
open import simultaneous.TableFair using (LinkedOn; lv-of)
open import simultaneous.TableEnv using (RestAt; EnvR; maps; lw; lw*; Out)
open import simultaneous.LaneEndSched using (laneX)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)

pin-inj : ∀ {X : Set} {x y : Pos} → _≡_ {A = Ev X} (pin x) (pin y) → x ≡ y
pin-inj refl = refl

module JoinGenPin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module GenPin {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk hiding (RS; RS*; HandAt; Joiner; module Joiner; module Joins; RC; rc-ok)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J hiding (lput-xr; lput-x; src-after; SFair; LParts)

    private
      module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))
      module LCo = LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

    record PinAt (N : ℕ) (k r l p′ : Pos) : Set where
      no-eta-equality ; pattern
      constructor mkPin
      field
        {q}  : Pos
        {a}  : A
        xo   : oM N q (out a)
        row  : RT N xo k (pin r)
        past : RS N xo ≺ k
        run  : Runs N q
        off  : ¬ Off N q r
        ins  : T (inside r k)
        lp   : lPut (RC N xo) k l
        l′   : Pos
        put  : Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′
        bnd  : laneX (RS* N xo) ≼ l′
        row* : TR (LaneRec.tab* (RC N xo)) l′ (pin p′)
        at   : l ≡ l′ ⊕ [ ix 0 ]

    -- A lane's pin lies inside its connect, and past its subscription.
    pin-in-lane : ∀ N {q a k r} (xo : oM N q (out a)) → RT N xo k (pin r) → T (inside r k)
    pin-in-lane N xo y = proj₂ (InvAt.pinned (tab-at n (f (LaneRec.a (RC N xo))) uρ (lw env) (LaneRec.adm (RC N xo)) N) (rt-tab N xo y))

    pin-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k r l p′} (xo : oM N q (out a)) → Runs N q
             → RT N xo k (pin r) → RS N xo ≺ k → ¬ Off N q r → Put′ N k l → TR (Q′ N) l (pin p′) → PinAt N k r l p′
    pin-lane N {q} {a} {k} {r} {l} {p′} xo rn y ly nr pl yq = go (lane-put→ xo y ly pl)
      where
        go : lPut (RC N xo) k l → PinAt N k r l p′
        go lp = mkPin xo y ly rn nr (pin-in-lane N xo y) lp l′ pu (proj₁ (proj₂ (proj₂ Lp))) (subst (λ z → TR (LaneRec.tab* (RC N xo)) l′ (pin z)) (sym p≡) yr′) at
          where
            Lp = proj₁ lp
            l′ = proj₁ Lp
            pu = proj₁ (proj₂ Lp)
            E = proj₂ (proj₂ (proj₂ (proj₂ Lp)))
            yr = proj₁ (proj₂ E)
            pn = proj₂ (proj₂ (proj₂ E))
            p₀ = proj₁ (pn (rt-tab N xo y))
            yr′ : TR (LaneRec.tab* (RC N xo)) l′ (pin p₀)
            yr′ = subst (TR (LaneRec.tab* (RC N xo)) l′) (proj₁ (proj₂ (pn (rt-tab N xo y)))) yr
            at : l ≡ l′ ⊕ [ ix 0 ]
            at = proj₂ (proj₂ (pn (rt-tab N xo y)))
            row : TR (Q′ N) l (pin p₀)
            row = subst (λ z → TR (Q′ N) z (pin p₀)) (sym at)
                    (pin-row* N xo rn y ly (inj₂ (pin-in-lane N xo y , nr)) (subst (lPut (RC N xo) k) at lp) (rt*-of N xo y (LCo.lane-pin-row (RC N xo) yr′))
                      (λ F′ lt → RL′.pin-fair (RC N xo) N ⦃ rc-ok N xo ⦄ F′ {k} {r} {l′} {p₀} (rt-tab N xo y) pu yr′ lt))
            p≡ : p′ ≡ p₀
            p≡ = pin-inj (core-func {op} yq row)

    pin-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l p′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′) → PinAt N k r l p′
    pin-at N {k} {r} {l} {p′} x pl yq = go (j→ x)
      where
        go : MJ.Jc N k (pin r) → PinAt N k r l p′
        go (Joining.opin x₀)          = ⊥-elim (no-opin x x₀)
        go (Joining.lane xo rn yl nc _) = pin-lane N xo rn y (proj₂ (lane→ N xo yl))
          (λ o → nc (off-up N o (⊑-≼ (inside-⊑ r k (pin-in-lane N xo y))))) pl yq
          where y = proj₁ (lane→ N xo yl)
        go (Joining.left xo rn yl nr _) = pin-lane N xo rn (proj₁ (lane→ N xo yl)) (proj₂ (lane→ N xo yl)) nr pl yq
        go (Joining.run () _)
