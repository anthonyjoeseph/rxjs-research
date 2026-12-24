{-# OPTIONS --guardedness #-}

-- AN OUTER BOUNDARY AGAINST A LANE'S ROWS.  A value's lane subscribes
-- under the value's row, so the boundary, seen as a creator, is fair to
-- the lane wherever it lies (`bd-lane`); and nothing the lane reaches is
-- a mark of the boundary's (`mark-out`).
module simultaneous.LaneOver where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; _≼_; _≺_; Ev; out)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≼-trans)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; ⊑-snoc⁺; W⁼; Hots; inW; plain-ix; module InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonTree using (bdP)
open import simultaneous.LaneEndSched using (laneX; laneXt)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Placed using (module Placing)
open import simultaneous.SibFair using (sib-twin)
open import simultaneous.OwnSib using (own-sib)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; admits-row; dbd; drow; w-mono⁼)
open import simultaneous.TableEnv using (EnvR; World; hot-at; Out; RestAt; lw; lw*; maps)
open import simultaneous.TableFair using (BdFair; Fair; LinkedOn)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TablePos using (asRow; asRoot; Ren; Twin; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; ⊕-ˡ; late; lt-up; twin-ext; ψ; π)
open import simultaneous.CutAlike using (env-cut-put)
open import simultaneous.TreeBounded using (env-lead; tree-bounded; tree-placed)
open import simultaneous.MergeCorr using (dec; module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using ()

module LaneOver {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; LM; RC; RL; rc-ok; mergeSeat; module LaneRec; st*; val*; st*-val)
    open MergeSeats.MergeSeat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (LFair; LS; lx-eq)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J using (lput-xr)
    private module RO = Rel (Out.rel Os)

    -- A value's elaborated lane subscribes under its elaborated value.
    lane-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
    lane-val N xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N xo))

    val*-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → val* N q ⊑ laneX (st* N q)
    val*-⊑-lane N {q} xo = subst (λ w → val* N q ⊑ laneX w) (sym (lane-val N xo))
      (⊑-trans (⊑-snoc⁺ (val* N q)) (⊑-⊕ˡ (val* N q ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (val* N q ⊕ [ ix 1 ]))))

    -- A value's other children, fair to its lane.
    lane-sib : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ j → ¬ j ≡ 1 → LFair N q asRow (q ⊕ [ ix j ]) (val* N q ⊕ [ ix j ])
    lane-sib N {q} xo j nj =
      subst (λ w → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) w asRow (q ⊕ [ ix j ]) (val* N q ⊕ [ ix j ])) (lx-eq N xo)
        (own-sib (Out.rest Os) N xo tt (nl-ev (RO.corr N) xo (λ ())) j (sub c₁) (ix 1 ∷ ix 0 ∷ ix j ∷ []) (ix 1) [] (sub c₁) (LS (st* N q)) tw)
      where
        v = val* N q
        tw : Twin (q ⊕ [ ix j ]) (v ⊕ [ ix j ]) (q ⊕ [ ix 1 ]) (RO.φ N q ⊕ˡ (sub c₁ ∷ LS (st* N q)))
        tw = subst (Twin (q ⊕ [ ix j ]) (v ⊕ [ ix j ]) (q ⊕ [ ix 1 ])) (trans (sym (subst (λ w → laneX (st* N q) ≡ laneX w) (lane-val N xo) refl)) (sym (lx-eq N xo)))
               (twin-ext [] [] [] (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])) (sib-twin q v nj))

    -- THE SOURCE'S BOUNDARY'S PAIR, as the source's record has it.
    OBd : ℕ → Pos → Pos → Set₁
    OBd N = BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N)

    BdO : ℕ → Pos → Tag → Set
    BdO N = bdP n s ρ uρ (dbd (lw env)) p N

    -- Fair to a value's lane, over the value's row or not.
    bd-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} → OBd N z z* → oM N q (out a) → LFair N q asRoot z z*
    bd-lane N {z} {z*} {q} bf xo =
      subst (λ w → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) w asRoot z z*) (lx-eq N xo)
        (BdFair.below bf (_ , xo , tt , nl-ev (RO.corr N) xo (λ ())) (ix 1) [] (sub c₁) (LS (st* N q)))

    -- NO MARK OF THE SOURCE'S LIES IN A LANE'S WORLD.
    mark-out : ∀ {N z q a} → Mark (BdO N) z → oM N q (out a) → ¬ World ρ N (q ⊕ [ ix 1 ]) z
    mark-out {N} {z} {q} (b , g , bd , at) xo w₀ =
      [ (λ own → Placing.Own.under own xo plain-ix w zb) , (λ e → env-lead (lw env) (admits-row n s uρ (lw env) ad {N} xo) e w zb) ]′ (tree-placed true n s ρ uρ (lw env) p ad bd)
      where
        w = w-mono⁼ (hot-at ρ (λ i r → drow (lw env) i r)) w₀

        zb : z ⊑ b
        zb = [ (λ eq → subst (z ⊑_) eq (⊑-refl z)) , (λ { refl → Cuts.Bounded.held-under (tree-bounded true n s ρ uρ (lw env) p ad) bd }) ]′ at
