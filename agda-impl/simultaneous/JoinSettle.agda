{-# OPTIONS --guardedness #-}

-- THE PLAIN SEATING'S ROWS SETTLE ACROSS CUTS (`JoinGenCut.GenCut.Settles`)
-- for any joiner at it, given what its runs and cuts owe (`Owes`): the
-- same lanes run and are cut in two cuts agreeing on the outer and on
-- every running lane; and a row hung where its elaborated lane is uncut
-- is uncut.
--
-- Whatever its runs and cuts, a value settled before the cut's hangs seats
-- its lane alike; and a running lane's boundary up to where it is uncut
-- is the joiner's, so the lane is clear where the joiner is.

module simultaneous.JoinSettle where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Function using (_⇔_; Equivalence)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; inside; _⊕_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; skip; _≼_; _≺_; Ev; out; end; Superseded)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼)
open import denotation.Laws.Modulus using (≼-trans; ≺-trans; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; ≼-split; ≼-refl; ≺→≼; ≺-irrefl; AgreeTo)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonJoin using (module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.LaneEndSched using (laneX)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; rel-pull)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; _⊕ˡ_; ⊑-⊕ˡ)
open import simultaneous.TableDen using (Aligned; Admits; admits-row; dbd)
open import simultaneous.TableFair using (LinkedOn; lv-of; Fair)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeSeats using (module MergeSeats)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.LaneOver using (module LaneOver)
open import simultaneous.LaneBd using (module LaneBd)
open import simultaneous.JoinGen using (module JoinGen)
open import simultaneous.JoinGenCut using (module JoinGenCut)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.JoinMerge using (module JoinMerge)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (laneˢ; laneSrc)

------------------------------------------------------------------------
-- The first value past a position, among a list's, at or before one given.
module _ {X : Set} (q : Pos) where

  FirstIn : List (Tb.Row X) → List (Tb.Row X) → Pos → Set
  FirstIn all rs c = Σ Pos λ q₁ → Σ X λ a₁ → (q₁ , out a₁) ∈ all × q ≺ q₁ × q₁ ≼ c × (∀ {q₂ a₂} → (q₂ , out a₂) ∈ rs → q ≺ q₂ → q₂ ≺ q₁ → ⊥)

  first-in : ∀ {all : List (Tb.Row X)} rs → (∀ {r} → r ∈ rs → r ∈ all) → ∀ {c b} → (c , out b) ∈ all → q ≺ c → FirstIn all rs c
  first-in [] _ {c} m lt = c , _ , m , lt , ≼-refl {c} , λ ()
  first-in {all} ((y , e) ∷ rs) sb {c} m lt = pick e (sb (here refl)) (first-in rs (λ x → sb (there x)) m lt)
    where
      pick : ∀ e′ → (y , e′) ∈ all → FirstIn all rs c → FirstIn all ((y , e′) ∷ rs) c
      pick (out d) my r₀@(q₁ , a₁ , m₁ , l₁ , le , mn) with T? (q <ᵖ y) | T? (y <ᵖ q₁)
      ... | yes qy | yes yq = y , d , my , qy , ≼-trans {y} {q₁} {c} (≺→≼ {y} {q₁} yq) le
                            , λ { (here refl) _ yy → ≺-irrefl {y} yy ; {q₂} (there x) h h′ → mn x h (≺-trans {q₂} {y} {q₁} h′ yq) }
      ... | no nq  | _      = q₁ , a₁ , m₁ , l₁ , le , λ { (here refl) h _ → nq h ; (there x) → mn x }
      ... | yes _  | no ny  = q₁ , a₁ , m₁ , l₁ , le , λ { (here refl) _ h → ny h ; (there x) → mn x }
      pick end     _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }
      pick skip    _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }
      pick (pin _) _ (q₁ , a₁ , m₁ , l₁ , le , mn) = q₁ , a₁ , m₁ , l₁ , le , λ { (here ()) ; (there x) → mn x }

  first-after : ∀ (m : Maybe (Tb.Listed X)) {q′ a′} → TR m q′ (out a′) → q ≺ q′
              → Σ Pos λ q₁ → Σ X λ a₁ → TR m q₁ (out a₁) × q ≺ q₁ × q₁ ≼ q′ × (∀ {q₂ a₂} → TR m q₂ (out a₂) → q ≺ q₂ → q₂ ≺ q₁ → ⊥)
  first-after (just L) (_ , refl , m) lt =
    let (q₁ , a₁ , m₁ , l₁ , le , mn) = first-in (Tb.rows L) (λ x → x) m lt
    in q₁ , a₁ , (L , refl , m₁) , l₁ , le , λ { (_ , refl , x) → mn x }

module JoinSettle {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  module Plain {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (LaneRec; module LaneRec; lφ; lPut)
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      using (oM; oM*; LM; LM*; RC; RL; rc-ok; rc-ok<; mg-lane-same; mergeSeat; mg-val←; st*; val*; st*-val; each-row; module Joiner; module Joins)
    open Joiner J using (op; Runs; Off; Runs*; Off*; runs→; runs←; off-up; img-on; put-on; left-pin*)
    open Joins J using (Put′; Late′; Q′; module MJ*; lane-put→; lane-put←; lane-late→)

    -- The names applied in full: a copy of either module at the plain
    -- seating is slower to make than these are to compare.
    mergeOrd : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J
    mergeOrd = MergeSeats.MergeSeat.mergeOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

    BdL* : A → Pos → ℕ → Pos → Tag → Set
    BdL* a w = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) w

    BdLM BdLM* : ℕ → Pos → A → Pos → Tag → Set
    BdLM  N q a = bdP n (f a) ρ uρ (dbd (lw env)) (q ⊕ [ ix 1 ]) N
    BdLM* N q a = BdL* a (q ⊕ [ ix 1 ]) N

    CQ : ℕ → Pos → Set
    CQ = JoinGenCut.GenCut.CQ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    LClear LClear₀ : ℕ → ∀ {N′} → LaneRec N′ → Pos → Set
    LClear = JoinGenCut.GenCut.LClear n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J
    LClear₀ = JoinGenCut.GenCut.LClear₀ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    LHeld : ℕ → ∀ {N′} → LaneRec N′ → Pos → Pos → Set
    LHeld = JoinGenCut.GenCut.LHeld n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    ZRow : ∀ N {q a} → oM N q (out a) → Pos → Ev B → Pos → Set
    ZRow = JoinGenCut.GenCut.ZRow n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    SeatSame : ∀ {N N′} → LaneRec N → LaneRec N′ → Set
    SeatSame = JoinGenCut.GenCut.SeatSame n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    Live : ∀ N {q a} → oM N q (out a) → Set
    Live = JoinGenCut.GenCut.Live n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    KeptPulled : ∀ N N′ → Pos → A → Pos → Pos → Pos → Set
    KeptPulled = JoinGenCut.GenCut.KeptPulled n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J

    clear-≼ : ∀ {N} z w → z ≼ w → CQ N w → CQ N z
    clear-≼ z w h cl bd = ≼-≺-≺ {z} {w} h (cl bd)

    st-sv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
    st-sv N xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N xo))

    val*-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → val* N q ⊑ laneX (st* N q)
    val*-⊑-lane N xo = LaneOver.Over.val*-⊑-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J N xo

    -- What holds a lane's boundary lies before it.
    held-in-l : ∀ {N q a b r} → oM N q (out a) → BdLM N q a b (held r) → r ≺ b
    held-in-l {N} {q} {a} xo b₀ = Cuts.Bounded.held-in (tree-bounded true n (f a) ρ uρ (lw env) (q ⊕ [ ix 1 ]) (admits-row n s uρ (lw env) ad xo)) b₀

    held-in-l* : ∀ {N q a b r} → oM* N q (out a) → BdLM* N q a b (held r) → r ≺ b
    held-in-l* {N} {q} {a} xo b₀ =
      Cuts.Bounded.held-in (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c Dc (q ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ xo)) b₀

    private
      module RO = Rel (Out.rel Os)
      module LCo = LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

    HRow : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
    HRow = MergeSeats.PartsOrd.HRow n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk

    -- What a plain-seated joiner owes its rows' settling: its lanes'
    -- running and cuts decided alike in agreeing cuts, a lane's cut read off
    -- its image's, and its kept pins pulled.
    RunsAgree* : Set
    RunsAgree* = ∀ {N N′ z q*} → AgreeTo z (oM* N) (oM* N′)
        → (∀ {q a} → oM* N q (out a) → Runs* N q → ¬ Off* N q z → AgreeTo z (LM* a (q ⊕ [ ix 1 ]) N) (LM* a (q ⊕ [ ix 1 ]) N′))
        → q* ≼ z → (Runs* N q* → Runs* N′ q*) × (Runs* N′ q* → Runs* N q*)

    CutsAgree* : Set
    CutsAgree* = ∀ {N N′ z q*} → AgreeTo z (oM* N) (oM* N′) → q* ≼ z → (Off* N q* z → Off* N′ q* z) × (Off* N′ q* z → Off* N q* z)

    CutsAgree : Set
    CutsAgree = ∀ {N N′ z q} → AgreeTo z (oM N) (oM N′) → q ≼ z → Off N q z → Off N′ q z

    OffBack : Set
    OffBack = ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
        → HRow N xo k z → ¬ Off* N (val* N q) z → ¬ Off N q k

    Off? : Set
    Off? = ∀ N q k → Dec (Off N q k)

    KeptPull : Set
    KeptPull = ∀ {N N′ q a k r l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
        → LM a (q ⊕ [ ix 1 ]) N′ k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → Runs N′ q → ¬ Off N′ q r → T (inside r k) → Off N′ q k
        → Put′ N′ k l → CQ N l → KeptPulled N N′ q a k r l

    record Owes : Set₁ where
      field
        runs-agree* : RunsAgree*
        cuts-agree* : CutsAgree*
        cuts-agree  : CutsAgree
        off?        : Off?
        kept-pull   : KeptPull

    module On (H : JoinMerge.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J) where
      open JoinGen.GenBase.Pairs.Hangs H using (bd→; bd*→; off*-up)

      -- A shallower cut agrees with a deeper one on the outer up to where it
      -- is clear.
      outer-agree* : ∀ {N N′ z} → N ≤ N′ → CQ N z → AgreeTo z (oM* N) (oM* N′)
      outer-agree* {N} {N′} {z} le cl = Cuts.Bounded.fwd (tree-bounded false n eachS ρ*c uρ*c Dc c₁ ad₁) {N} {z} (λ b₀ → cl (bd*→ N (outerB b₀))) le

      -- Cut off by `y`, cut off by all past it.
      off*-≼ : ∀ N {q y z} → Off* N q y → y ≼ z → Off* N q z
      off*-≼ N {q} {y} {z} c yz = [ off*-up N c , (λ eq → subst (Off* N q) eq c) ]′ (≼-split {y} {z} yz)

      -- A running lane uncut at `z` is clear there where the joiner is.
      lane-cl* : ∀ {N z q* a* b g} → CQ N z → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z → BdLM* N q* a* b g → z ≺ b
      lane-cl* {N} {z} {q*} {a*} {b} {g} cl x* rn nc b₀ = [ (λ bz → at g b₀ bz) , (λ lt → lt) ]′ (≼-or-≻ b z)
        where
          at : ∀ g → BdLM* N q* a* b g → b ≼ z → z ≺ b
          at free     b₁ bz = cl (bd*→ N (laneB x* rn b₁ (λ c → nc (off*-≼ N c bz))))
          at (held r) b₁ bz = cl (bd*→ N (laneH x* rn b₁ (λ c → nc (off*-≼ N c (≺→≼ {r} {z} (≺-≼-≺ {r} {b} {z} (held-in-l* x* b₁) bz))))))

      lanes-agree* : ∀ {N N′ z q* a*} → N ≤ N′ → CQ N z → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z
                   → AgreeTo z (LM* a* (q* ⊕ [ ix 1 ]) N) (LM* a* (q* ⊕ [ ix 1 ]) N′)
      lanes-agree* {N} {N′} {z} {q*} {a*} le cl x* r nc =
        Cuts.Bounded.fwd (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a*) k′ c′)) ρ*c uρ*c Dc (q* ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x*))
          {N} {z} (lane-cl* cl x* r nc) le

      -- The plain side alike.
      PQ : ℕ → Pos → Set
      PQ N z = Cuts.Clear (λ M → TR (Pd op M)) (jbd op) N z

      outer-agree : ∀ {N N′ z} → N ≤ N′ → PQ N z → AgreeTo z (oM N) (oM N′)
      outer-agree {N} {N′} {z} le cl = Cuts.Bounded.fwd (tree-bounded _ n s ρ uρ (lw env) p ad) {N} {z} (λ b₀ → cl (bd→ N (outerB b₀))) le

      lane-cl : ∀ {N z q a b g} → PQ N z → oM N q (out a) → Runs N q → ¬ Off N q z → BdLM N q a b g → z ≺ b
      lane-cl {N} {z} {q} {a} {b} {g} cl x rn nc b₀ = [ (λ bz → at g b₀ bz) , (λ lt → lt) ]′ (≼-or-≻ b z)
        where
          at : ∀ g → BdLM N q a b g → b ≼ z → z ≺ b
          at free     b₁ bz = cl (bd→ N (laneB x rn b₁ (λ c → nc (off-up N c bz))))
          at (held r) b₁ bz = cl (bd→ N (laneH x rn b₁ (λ c → nc (off-up N c (≺→≼ {r} {z} (≺-≼-≺ {r} {b} {z} (held-in-l x b₁) bz))))))

      -- A value's elaborated value lies before its lane's subscription.
      val*-≼ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → val* N q ≼ laneX (st* N q)
      val*-≼ N xo = ⊑-≼ (val*-⊑-lane N xo)

      val-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → RO.φ N q ≼ laneX (st* N q)
      val-sub N {q} xo = ⊑-≼ (⊑-trans (⊑-⊕ˡ (RO.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (val*-⊑-lane N xo))

      -- A deeper cut's value, imaged before the shallower one's hangs, is
      -- the shallower's, imaged alike.
      src-pull : ∀ {N N′ q a z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N′ q (out a) → RO.φ N′ q ≼ z → CQ N z
               → oM N q (out a) × ¬ RO.Late N q × RO.φ N q ≡ RO.φ N′ q × Cuts.Clear oM RO.Bd N q
      src-pull {N} {N′} {q} {z = z} le xo′ qz cl =
        rel-pull (Out.rel Os) le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
          (λ {b} {g} bd → clear-≼ (RO.φ N′ q) z qz cl
            (bd*→ N (outerB (JoinGen.GenBase.g-each-bd← n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd N (SameBd.to (Out.bd-pin* Os) bd)))))

      val-same : ∀ {N N′ q} → RO.φ N q ≡ RO.φ N′ q → val* N q ≡ val* N′ q
      val-same = cong (_⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))

      ------------------------------------------------------------------
      -- A VALUE'S LANE AT TWO CUTS, the shallower clear past the lane's
      -- elaborated subscription: seated alike.
      module Seat {N N′ q a z} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (xo′ : oM N′ q (out a))
                  (bnd : laneX (st* N′ q) ≼ z) (cl : CQ N z) where

        pl : oM N q (out a) × ¬ RO.Late N q × RO.φ N q ≡ RO.φ N′ q × Cuts.Clear oM RO.Bd N q
        pl = src-pull {z = z} le xo′ (≼-trans {RO.φ N′ q} {laneX (st* N′ q)} {z} (val-sub N′ xo′) bnd) cl

        xo₀ : oM N q (out a)
        xo₀ = proj₁ pl

        v≡ : val* N q ≡ val* N′ q
        v≡ = val-same (proj₁ (proj₂ (proj₂ pl)))

        st≡ : st* N q ≡ st* N′ q
        st≡ = trans (st-sv N xo₀) (trans (cong (_⊕ [ ix 1 ]) v≡) (sym (st-sv N′ xo′)))

        vz : val* N′ q ≼ z
        vz = ≼-trans {val* N′ q} {laneX (st* N′ q)} {z} (val*-≼ N′ xo′) bnd

        -- The deeper record's elaborated boundaries at the shallower cut.
        bdl* : ∀ {b g} → Rel.Bd* (Out.rel (LaneRec.lane (RC N′ xo′))) N b g → BdLM* N (val* N q) a b g
        bdl* {b} {g} y = subst (λ w → BdL* a w N b g) (trans (sym st≡) (st-sv N xo₀)) (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane (RC N′ xo′))) y))
          where module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) a (st* N′ q) (LaneRec.adm* (RC N′ xo′))

        ok : OkAt (LaneRec.Sl (RC N′ xo′)) N
        ok = rc-ok< xo′ xo₀ st≡

      ------------------------------------------------------------------
      -- A JOINER RUNNING EVERY LANE, EACH CUT OFF WHERE THE NEXT VALUE
      -- ARRIVES (`Superseded`): a pin kept inside its connect's burst, its
      -- lane cut at the pin and not at its connect.  Placed before a
      -- shallower cut's hangs, the superseding value is that cut's too; its
      -- first superseding value, fair to the lane, bounds the lane's hangs
      -- on both sides, so the pin's connects lie before them, and the pin
      -- settles as its lane's (`JoinGenCut.GenCut.lpin-pull`).
      module Superseding (run : ∀ N q → Runs N q) (run* : ∀ N q → Runs* N q)
                         (off→ : ∀ {N q k} → Off N q k → Superseded (oM N) q k) (off← : ∀ {N q k} → Superseded (oM N) q k → Off N q k)
                         (off*→ : ∀ {N q k} → Off* N q k → Superseded (oM* N) q k) where

        val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
        val≺ N xo x = MergeSeats.PartsOrd.val≺ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x

        LFair : ℕ → Pos → Pos → Pos → Set₁
        LFair N q = Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) asRow

        val-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) → oM N q′ (out a′) → ¬ q′ ≡ q → LFair N q q′ (val* N q′)
        val-fair N xo x ne = MergeSeats.PartsOrd.val-fair-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x ne

        -- Another value before a lane's row is imaged before where it hangs.
        hang-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → HRow N xo k z
                    → oM N q₂ (out a₂) → ¬ q₂ ≡ q → q₂ ≺ k → val* N q₂ ≺ z
        hang-before N xo = MergeSeats.PartsOrd.hang-before n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo

        off-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
                 → HRow N xo k z → ¬ Superseded (oM* N) (val* N q) z → ¬ Off N q k
        off-back N {q} xo y h nc c =
          let (q′ , a′ , x , l₁ , l₂) = off→ c in nc (val* N q′ , a′ , each-row x , Equivalence.to (val≺ N xo x) l₁ , hang-before N xo y h x (λ { refl → ≺-irrefl {q} l₁ }) l₂)
