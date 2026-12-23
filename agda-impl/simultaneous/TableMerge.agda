{-# OPTIONS --guardedness #-}

-- THE PLAIN MERGE'S HANGS (`Over.mergeH`): every value's lane subscribed
-- under its row, every lane row shown; `simultaneous.TableJoin` hangs its
-- core by them.  Its hangs are a joiner's (`JoinHang.HangBy`), owing
-- nothing a lane's cut would: every lane runs and none is cut.
module simultaneous.TableMerge where

open import Data.Bool using (false)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; no)

open import Tree using (Obs; mergeᶠ)
open import Data.Maybe using (nothing)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (end; out; _≼_; _≺_)
open import denotation.Laws.Modulus using (≺→≼; AgreeTo; upto)
open import simultaneous.Horizon using (module Cuts; held)
open import simultaneous.TreeBounded using (tree-bounded)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableEnv using (LinkedOn; Ren; Aligned; EnvR; maps; lw; lw*; Admits; admits-row)
open import simultaneous.HorizonJoin using (module JoinBd)
open JoinBd using (outerB)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (fresh)
open import simultaneous.JoinHang using (module JoinHang)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.JoinRest using (module JoinRest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

module MergeTab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  -- A JOIN'S ELABORATED COMPLETION SETTLES BEFORE ITS HANGS, whatever its
  -- joiner, where its runs and cuts do: its outer and each running lane
  -- agree there.
  module AgreeBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                 (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
      open JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

      -- Two cuts agreeing up to `z` on the outer and on every running lane
      -- uncut there run the same lanes there, and cut them alike.
      RunsAgree : Set
      RunsAgree = ∀ {N N′ z q*} → AgreeTo z (oM* N) (oM* N′)
                → (∀ {q a} → oM* N q (out a) → Runs* N q → ¬ Off* N q z → AgreeTo z (LM* a (q ⊕ [ ix 1 ]) N) (LM* a (q ⊕ [ ix 1 ]) N′))
                → q* ≼ z → (Runs* N q* → Runs* N′ q*) × (Runs* N′ q* → Runs* N q*)

      CutsAgree : Set
      CutsAgree = ∀ {N N′ z q*} → AgreeTo z (oM* N) (oM* N′) → q* ≼ z → (Off* N q* z → Off* N′ q* z) × (Off* N′ q* z → Off* N q* z)

      -- A running lane uncut at `z` clear where the joiner is.
      LaneCl : Set
      LaneCl = ∀ {N z q* a*} → CQ N z → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z → ∀ {b g} → BdLM* N q* a* b g → z ≺ b

      -- A lane's held boundary lies past what holds it.
      lane-held-in : ∀ {N q* a* b r} → oM* N q* (out a*) → BdLM* N q* a* b (held r) → r ≺ b
      lane-held-in {N} {q*} {a*} x* b₀ =
        Cuts.Bounded.held-in (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a*) k′ c′)) ρ*c uρ*c Dc (q* ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x*)) b₀

      -- How the joiner reads its pair's elaborated boundaries.
      module AgreeVia (bd*→ : ∀ N {b g} → JP.JBd* N b g → jbd* op N b g) where

        -- A shallower cut clear up to `z` agrees there on the outer and on
        -- every running lane uncut there.
        outer-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → AgreeTo z (oM* N) (oM* N′)
        outer-agree {N} {N′} {z} le cl = Cuts.Bounded.fwd (tree-bounded false n eachS ρ*c uρ*c Dc c₁ ad₁) {N} {z} (λ b₀ → cl (bd*→ N (outerB b₀))) le

        lanes-agree : LaneCl → ∀ {N N′ z q* a*} → N ≤ N′ → CQ N z → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z
                    → AgreeTo z (LM* a* (q* ⊕ [ ix 1 ]) N) (LM* a* (q* ⊕ [ ix 1 ]) N′)
        lanes-agree lc {N} {N′} {z} {q*} {a*} le cl x* r nc =
          Cuts.Bounded.fwd (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a*) k′ c′)) ρ*c uρ*c Dc (q* ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x*))
            {N} {z} (lc cl x* r nc) le

        done*-agree : LaneCl → RunsAgree → CutsAgree
                    → ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
        done*-agree lc ra ca {N} {N′} {z} le cl = to , from
          where
            oa : AgreeTo z (oM* N) (oM* N′)
            oa = outer-agree le cl

            la : ∀ {q* a*} → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z → AgreeTo z (LM* a* (q* ⊕ [ ix 1 ]) N) (LM* a* (q* ⊕ [ ix 1 ]) N′)
            la {q*} {a*} x* = lanes-agree lc {N} {N′} {z} {q*} {a*} le cl x*

            to : MJ*.J.Done N z → MJ*.J.Done N′ z
            to ((c₀ , x₀ , c₀z) , ls) =
              (c₀ , proj₁ (upto oa {c₀} {end} c₀z) x₀ , c₀z)
              , λ {q*} {a*} x*′ r′ lt nc′ →
                  let qz = ≺→≼ {q*} {z} lt
                      x* = proj₂ (upto oa {q*} {out a*} qz) x*′
                      r = proj₂ (ra oa la qz) r′
                      nc = λ c → nc′ (proj₁ (ca oa qz) c)
                      (c₂ , (y , ly) , cz) = ls x* r lt nc
                  in c₂ , (proj₁ (upto (la x* r nc) {c₂} {end} cz) y , ly) , cz

            from : MJ*.J.Done N′ z → MJ*.J.Done N z
            from ((c₀ , x₀′ , c₀z) , ls′) =
              (c₀ , proj₂ (upto oa {c₀} {end} c₀z) x₀′ , c₀z)
              , λ {q*} {a*} x* r lt nc →
                  let qz = ≺→≼ {q*} {z} lt
                      x*′ = proj₁ (upto oa {q*} {out a*} qz) x*
                      (c₂ , (y′ , ly) , cz) = ls′ x*′ (proj₁ (ra oa la qz) r) lt (λ c′ → nc (proj₂ (ca oa qz) c′))
                  in c₂ , (proj₂ (upto (la x* r nc) {c₂} {end} cz) y′ , ly) , cz

  module Over {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
      open JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (MergeCorr.Joiners.mergeJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk)
      open MergeParts.PartsOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (done-src; done-lane)
      open AgreeBy Os Ls Lc al lk (MergeCorr.Joiners.mergeJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) using (RunsAgree; CutsAgree; module AgreeVia)

      -- Every lane runs and none is cut.
      done*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
      done*-agree = AgreeVia.done*-agree (λ N b → b) (λ cl x* _ _ b₀ → cl (mg-laneB* x* b₀)) ra ca
        where
          ra : RunsAgree
          ra _ _ _ = (λ _ → tt) , (λ _ → tt)
          ca : CutsAgree
          ca _ _ = (λ c → c) , (λ c → c)

      mergeH : Hangs
      mergeH = record
        { bd→ = λ N b → b ; bd← = λ N b → b ; bd*→ = λ N b → b ; bd*← = λ N b → b
        ; off*-up = λ N ()
        ; cut→ = λ N _ _ _ _ _ () ; cut← = λ N _ _ _ _ _ ()
        ; done-src = λ N {c} → done-src N {c} ; done-lane = λ N {q} {a} {c} → done-lane N {q} {a} {c}
        ; done*-agree = λ {N} {N′} {z} → done*-agree {N} {N′} {z}
        ; lane-clear = λ {N} {N′} {q} {a} {k} {e} {m} {z} _ xo xo′ st≡ _ _ _ _ _ _ _ _ cl →
            tt , (λ ()) , lane-clear-by {N} {N′} {q} {a} {z} xo xo′ st≡ (λ {b} {g} y → mg-laneB* (each-row xo) y) cl
        ; off? = λ _ _ _ → no (λ ())
        ; left-cut = λ { _ _ _ _ _ _ _ () _ _ } }

  -- The merge's core with its order facts, by the joiner's assembly.
  -- Over abstract hangs, then applied: the concrete hangs passed straight
  -- to `RestBy` exhaust the heap (`docs/agda-traps.md`).
  merge-by : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
            → JoinHang.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (MergeCorr.Joiners.mergeJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* (mergeᶠ nothing) Sp
  merge-by Os Ls Lc al lk H = JoinRest.RestBy.joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk (MergeCorr.Joiners.mergeJ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) H

  merge-joined : ∀ {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → JoinRest.Joined n f s ρ uρ ρι ρ* uρ* env p p* ad ad* (mergeᶠ nothing) Sp
  merge-joined Os Ls Lc al lk = merge-by Os Ls Lc al lk (Over.mergeH Os Ls Lc al lk)
