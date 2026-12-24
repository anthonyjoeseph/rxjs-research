{-# OPTIONS --guardedness #-}

-- AN OUTER BOUNDARY OVER A LANE'S ROWS.  A value's lane subscribes under
-- the value's row, so a connect's burst holding over the row holds over
-- the lane; and a lane's row may lie in a hot row's lane, the hot row
-- under the boundary.  In no other world does a lane's row lie under a
-- boundary of the source's, and either way its image lies under the
-- boundary's.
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
open import simultaneous.OwnSib using (under-first; past-over; own-sib)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev)
open import simultaneous.TableDen using (Admits; Aligned; admits-row; dbd; den; dlist; tab-at; under-w)
open import simultaneous.TableEnv using (EnvCut; EnvR; Out; RestAt; lw; lw*; maps)
open import simultaneous.TableFair using (BdFair; Fair; LinkedOn; fair-ord; fresh-ext; Fresh)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TablePos using (asRow; Ren; Twin; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; ⊕-ˡ; late; lt-up; twin-ext; ψ; π)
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
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J using (lput-xr; src-fresh)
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

    -- A value's child leads no hot row.
    kid-fresh : ∀ {N q a} j → oM N q (out a) → Fresh (maps env) ρ N (q ⊕ [ ix j ])
    kid-fresh j xo = fresh-ext (ix j ∷ []) (src-fresh xo)

    -- THE SOURCE'S BOUNDARY'S PAIR, as the source's record has it.
    OBd : ℕ → Pos → Pos → Set₁
    OBd N = BdFair (maps env) ρ N p sp* (oM N) (RO.φ N) (RO.Late N)

    BdO : ℕ → Pos → Tag → Set
    BdO N = bdP n s ρ uρ (dbd (lw env)) p N

    -- Over a value's row: its image over the elaborated value.
    bd-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} → OBd N z z* → oM N q (out a) → z ⊑ q → z* ⊑ val* N q
    bd-val N {q = q} bf xo zq = ⊑-trans (BdFair.over bf (_ , xo , tt , nl-ev (RO.corr N) xo (λ ())) zq) (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))

    -- Over none: fair to its lane.
    bd-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a} → OBd N z z* → oM N q (out a) → ¬ z ⊑ q → LFair N q asRow z z*
    bd-lane N {z} {z*} {q} bf xo nz =
      subst (λ w → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) w asRow z z*) (lx-eq N xo)
        (BdFair.below bf (_ , xo , tt , nl-ev (RO.corr N) xo (λ ())) nz (ix 1) [] (sub c₁) (LS (st* N q)))

    -- WHERE A LANE'S ROW LIES UNDER A BOUNDARY OF THE SOURCE'S: under the
    -- lane's subscription, the boundary over the value's row; or in the
    -- lane of a hot row under the boundary.
    data Below (N : ℕ) (q z k : Pos) : Set₁ where
      by-row : z ⊑ q → (q ⊕ [ ix 1 ]) ⊑ k → Below N q z k
      by-hot : ∀ {X} (i : X ∈ Γ) {h e′ v ys} → Rows (lookup (ρ N) i) h e′ → z ⊑ h → k ≡ h ⊕ˡ (sub v ∷ ys) → Below N q z k

    below-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a k e} → Mark (BdO N) z → OBd N z z* → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N k e → z ⊑ k → Below N q z k
    below-at N {z} {z*} {q} {a} {k} mz bf xo y zk =
      [ row , [ (λ w → ⊥-elim (off mz w)) , hot ]′ ]′ (under-w (inW (InvAt.world (tab-at n (f a) uρ (lw env) adq N) y)) zk)
      where
        adq = admits-row n s uρ (lw env) ad {N} xo

        off : Mark (BdO N) z → W⁼ (Hots (den (lw env) N)) (q ⊕ [ ix 1 ]) z → ⊥
        off (b , g , bd , at) w =
          [ (λ own → Placing.Own.under own xo plain-ix w zb) , (λ e → env-lead (lw env) adq e w zb) ]′ (tree-placed true n s ρ uρ (lw env) p ad bd)
          where
            zb : z ⊑ b
            zb = [ (λ eq → subst (z ⊑_) eq (⊑-refl z)) , (λ { refl → Cuts.Bounded.held-under (tree-bounded true n s ρ uρ (lw env) p ad) bd }) ]′ at

        row : (q ⊕ [ ix 1 ]) ⊑ k → Below N q z k
        row qk = dec (⊑? z q) (λ zq → by-row zq qk) no
          where
            no : ¬ z ⊑ q → Below N q z k
            no nz = let (_ , _ , a₁ , a₂ , _) = fair-ord (bd-lane N bf xo nz) in ⊥-elim ([ a₁ , a₂ ]′ (⊑-cmp zk qk))

        hot : (Σ Pos λ h → Σ Pos λ v → Hots (den (lw env) N) h × z ⊑ h × (h ⊕ [ sub v ]) ⊑ k) → Below N q z k
        hot (h , v , hh , zh , us , eq) =
          let (_ , i , _ , r) = dlist (lw env) {N} hh in by-hot i {h} {_} {v} {us} r zh (trans eq (⊕-ˡ (h ⊕ [ sub v ]) us))

    -- A LIVE ROW'S IMAGE UNDER THE BOUNDARY'S.
    lane-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a k e} → Mark (BdO N) z → OBd N z z* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
              → Unpinned e → ¬ RL (RC N xo) k → z ⊑ k → z* ⊑ Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k
    lane-over N {z} {z*} {q} {k = k} mz bf xo y un nl zk = go (below-at N mz bf xo y zk)
      where
        R = Out.rel (LaneRec.lane (RC N xo))
        go : Below N q z k → z* ⊑ Rel.φ R N k
        go (by-row zq qk) = ⊑-trans (bd-val N bf xo zq) (past-over {q} {val* N q} {k} {Rel.φ R N k} tw (λ _ → k2)
                              (≼-trans {val* N q} {laneX (st* N q)} {Rel.φ R N k} (⊑-≼ (val*-⊑-lane N xo)) (Rel.after-φ R ⦃ rc-ok N xo ⦄ y un nl))
                              (⊑-trans (⊑-snoc⁺ q) qk))
          where
            k2 : k ≺ (q ⊕ [ ix 2 ])
            k2 = under-first 1 2 (s≤s (s≤s z≤n)) qk
            tw = RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (lane-sib N xo 2 (λ ())) (inj₁ (lt-up {k} {q ⊕ [ ix 2 ]} k2)) y un nl
        go (by-hot i {h} {_} {v} {ys} r zh eq) =
          let (lv , u) = RestAt.lanes (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ y un nl i {h} {_} {v} {ys} r eq
          in ⊑-trans (BdFair.hots bf i lv zh) u

    -- A PLACEMENT NEVER BEFORE THE BOUNDARY'S IMAGE, its row under it.
    lane-put-over : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a k e l} → Mark (BdO N) z → EnvCut (maps env) ρ N z z* → OBd N z z* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
                  → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l → laneX (st* N q) ≼ l → z ⊑ k → ¬ l ≺ z*
    lane-put-over N {z} {z*} {q} {k = k} {l = l} mz ec bf xo y pl af zk lt = go (below-at N mz bf xo y zk)
      where
        over : z* ⊑ l → ⊥
        over u = ≺-irrefl {l} (≺-≼-≺ {l} {z*} {l} lt (⊑-≼ u))

        put : ∀ {X} (i : X ∈ Γ) {h e′} → Rows (lookup (ρ N) i) h e′ → z ⊑ h → late (maps env i N) h × (Σ Pos λ l₀ → π (maps env i N) h l₀ × l₀ ⊑ l) → ⊥
        put i {h} r zh (_ , l₀ , pt , u) =
          ≺-irrefl {h} (≺-≼-≺ {h} {z} {h} (env-cut-put (maps env) ρ N ec i r pt (≼-≺-≺ {l₀} {l} {z*} (⊑-≼ u) lt)) (⊑-≼ zh))

        go : Below N q z k → ⊥
        go (by-row zq _) =
          ≺-irrefl {l} (≺-≼-≺ {l} {z*} {l} lt (≼-trans {z*} {laneX (st* N q)} {l} (⊑-≼ (⊑-trans (bd-val N bf xo zq) (val*-⊑-lane N xo))) af))
        go (by-hot i {h} {_} {v} {ys} r zh eq) =
          [ (λ (lv , u) → over (⊑-trans (BdFair.hots bf i lv zh) u)) , put i r zh ]′
          (RestAt.put-lanes (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ y pl i {h} {_} {v} {ys} r eq)
