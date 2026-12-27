{-# OPTIONS --safe --guardedness #-}

-- THE PLAIN SEATING'S ROWS SETTLE ACROSS CUTS, WITH NO HANG MATCHED TO
-- ANOTHER: `simultaneous.JoinSettle`, but for the two places it read a
-- part's plain hangs off its elaborated ones.
--
-- The shallower cut's first value superseding a lane is the deeper cut's
-- (`scratch.NextRow.Up`), by the outer's rows alone.
--
-- A lane cut at a kept pin is clear at the pin's connect (`lc₀`): a hang
-- there would be a lane row a deeper cut adds (`scratch.NextRow.None`),
-- imaged or placed before the superseding value's image, as the lane's
-- rows are fair to that value, where the elaborated lane is settled.
--
-- Asked of the lanes: that a deeper cut adds a row at each plain hang
-- (`nextL`), and that no lane hang lies over a pin's connect (`offL`).
module scratch.JoinSettleNext where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; _≤_; _<_; _+_)
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Function using (_⇔_; Equivalence)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; inside; _⊕_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (pin; skip; Unpinned; _≼_; _≺_; Ev; out; end; Superseded; EmissionSet)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-snoc⁺; ⊑-trans; ⊑-≼; module InvAt; world-after⁼; inside-⊑; Real; real-init)
open import denotation.Laws.Modulus using (≼-trans; ≺-trans; ≼-≺-≺; ≺-≼-≺; ≼-or-≻; ≼-split; ≼-refl; ≺→≼; ≺-irrefl; AgreeTo; upto)
open import simultaneous.PosDown using (as-ah)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonJoin using (module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.HorizonTree using (bd; bdP)
open import simultaneous.LaneEndSched using (laneX)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Stable; Same)
open import scratch.NextRow using (Next; module Up; module None)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (asRow; Ren; _⊕ˡ_; ⊑-⊕ˡ; Ahead; Tab)
open import simultaneous.TableDen using (Aligned; Admits; admits-row; tab-at; dbd)
open import simultaneous.TableFair using (LinkedOn; lv-of; Fair)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; Out; RestAt)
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

  module Plain {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) using (LaneRec; module LaneRec; lφ; lPut)
    open MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      using (oM; oM*; LM; LM*; RC; RL; rc-ok; rc-ok<; mg-lane-same; mergeSeat; mg-val←; st*; val*; st*-val; each-row; Joiner; module Joiner; module Joins)

    module _ (J : Joiner) where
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

      -- Where a lane's row hangs at a cut: at its image, shown, or where its
      -- lane places it.
      HRow : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
      HRow N xo k z = (z ≡ Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k × (Σ (Ev B) λ e → TR (LaneRec.tab (RC N xo)) k e × Unpinned e) × ¬ RL (RC N xo) k)
                    ⊎ Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k z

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

      -- A joiner running every lane, each cut off where the next value
      -- arrives.
      record Supersedes : Set where
        field
          run  : ∀ N q → Runs N q
          run* : ∀ N q → Runs* N q
          off→ : ∀ {N q k} → Off N q k → Superseded (oM N) q k
          off← : ∀ {N q k} → Superseded (oM N) q k → Off N q k
          off*→ : ∀ {N q k} → Off* N q k → Superseded (oM* N) q k
          off*← : ∀ {N q k} → Superseded (oM* N) q k → Off* N q k
          off?  : Off?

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
                 → oM N q (out a) × ¬ RO.Late N q × RO.φ N q ≡ RO.φ N′ q
        src-pull {N} {N′} {q} {z = z} le xo′ qz cl =
          Stable.pull RO.stable le xo′ tt (nl-ev (RO.corr N′) xo′ (λ ()))
            (λ {b} {g} bd → clear-≼ (RO.φ N′ q) z qz cl
              (bd*→ N (outerB (JoinGen.GenBase.g-each-bd← n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd N bd))))

        -- A shallower cut's value, imaged before its hangs, is the deeper's.
        src-up : ∀ {N N′ q a z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N q (out a) → RO.φ N q ≼ z → CQ N z
               → oM N′ q (out a) × ¬ RO.Late N′ q × RO.φ N q ≡ RO.φ N′ q
        src-up {N} {N′} {q} {z = z} le xo qz cl =
          Up.val-up (Out.rel Os) le xo
            (λ {b} {g} bd → clear-≼ (RO.φ N q) z qz cl
              (bd*→ N (outerB (JoinGen.GenBase.g-each-bd← n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J mergeOrd N bd))))

        val-same : ∀ {N N′ q} → RO.φ N q ≡ RO.φ N′ q → val* N q ≡ val* N′ q
        val-same = cong (_⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))

        ------------------------------------------------------------------
        -- A VALUE'S LANE AT TWO CUTS, the shallower clear past the lane's
        -- elaborated subscription: seated alike.
        module Seat {N N′ q a z} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (xo′ : oM N′ q (out a))
                    (bnd : laneX (st* N′ q) ≼ z) (cl : CQ N z) where

          pl : oM N q (out a) × ¬ RO.Late N q × RO.φ N q ≡ RO.φ N′ q
          pl = src-pull {z = z} le xo′ (≼-trans {RO.φ N′ q} {laneX (st* N′ q)} {z} (val-sub N′ xo′) bnd) cl

          xo₀ : oM N q (out a)
          xo₀ = proj₁ pl

          v≡ : val* N q ≡ val* N′ q
          v≡ = val-same (proj₂ (proj₂ pl))

          st≡ : st* N q ≡ st* N′ q
          st≡ = trans (st-sv N xo₀) (trans (cong (_⊕ [ ix 1 ]) v≡) (sym (st-sv N′ xo′)))

          vz : val* N′ q ≼ z
          vz = ≼-trans {val* N′ q} {laneX (st* N′ q)} {z} (val*-≼ N′ xo′) bnd

          -- The deeper record's elaborated boundaries at the shallower cut.
          bdl* : ∀ {b g} → Rel.Bd* (Out.rel (LaneRec.lane (RC N′ xo′))) N b g → BdLM* N (val* N q) a b g
          bdl* {b} {g} y = subst (λ w → BdL* a w N b g) (trans (sym st≡) (st-sv N xo₀)) (LA.lane-bd← y)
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
        module Superseding (Su : Supersedes)
          (nextL : ∀ {M} (R : LaneRec M) → Next (λ K → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) K)) (Rel.Bd (Out.rel (LaneRec.lane R))))
          (offL : ∀ {M} (R : LaneRec M) {N N′ b g y r} → Rel.Bd (Out.rel (LaneRec.lane R)) N b g → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) N′) y (pin r) → ¬ b ⊑ r)
          where
          open Supersedes Su

          val≺ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} → oM N q (out a) → oM N q′ (out a′) → (q ≺ q′ ⇔ val* N q ≺ val* N q′)
          val≺ N xo x = MergeSeats.PartsOrd.val≺ n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x

          LFair : ℕ → Pos → Pos → Pos → Set₁
          LFair N q = Fair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) asRow

          val-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′} (xo : oM N q (out a)) → oM N q′ (out a′) → ¬ q′ ≡ q → LFair N q q′ (val* N q′)
          val-fair N xo x ne = MergeSeats.PartsOrd.val-fair-lane n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk N xo x ne

          -- Another value before a lane's row is imaged before where it hangs.
          hang-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z q₂ a₂} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → HRow N xo k z
                      → oM N q₂ (out a₂) → ¬ q₂ ≡ q → q₂ ≺ k → val* N q₂ ≺ z
          hang-before N {q} {k = k} {z = z} {q₂} xo y (inj₁ (eq , (_ , y₁ , un) , nl)) x ne lt =
            subst (val* N q₂ ≺_) (sym eq) (Equivalence.to (proj₁ (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (val-fair N xo x ne) y₁ un nl)) lt)
          hang-before N {q} {a} {k} {e} {z} {q₂} {a₂} xo y (inj₂ P) x ne lt = go (≼-or-≻ z (val* N q₂))
            where
              ah : Ahead k z q₂ (val* N q₂)
              ah = as-ah (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (val-fair N xo x ne) y P)
              go : z ≼ val* N q₂ ⊎ val* N q₂ ≺ z → val* N q₂ ≺ z
              go (inj₂ h) = h
              go (inj₁ h) = ⊥-elim ([ (λ zv → ≺-irrefl {k} (≺-trans {k} {q₂} {k} (Equivalence.from (proj₁ ah) zv) lt))
                                    , (λ e → proj₁ (proj₂ ah) (subst (z ⊑_) e (⊑-refl z))) ]′ (≼-split {z} {val* N q₂} h))

          off-back : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e
                   → HRow N xo k z → ¬ Superseded (oM* N) (val* N q) z → ¬ Off N q k
          off-back N {q} {a} {k} {e} {z} xo y h nc c = go (off→ c)
            where
              go : Superseded (oM N) q k → ⊥
              go (q′ , a′ , x , l₁ , l₂) =
                nc (val* N q′ , a′ , each-row x , Equivalence.to (val≺ N xo x) l₁
                   , hang-before N {q} {a} {k} {e} {z} {q′} {a′} xo y h x (λ eq → ≺-irrefl {q} (subst (q ≺_) eq l₁)) l₂)

          module Kept {N N′ q a k r l} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (xo′ : oM N′ q (out a))
                      (y′ : LM a (q ⊕ [ ix 1 ]) N′ k (pin r)) (nr′ : ¬ Off N′ q r) (cl : CQ N l) (lp : lPut (RC N′ xo′) k l) where

            R′ : LaneRec N′
            R′ = RC N′ xo′
            l′ : Pos
            l′ = proj₁ (proj₁ lp)
            P′ = proj₁ (proj₂ (proj₁ lp))
            bnd : laneX (st* N′ q) ≼ l′
            bnd = proj₁ (proj₂ (proj₂ (proj₁ lp)))
            E = proj₂ (proj₂ (proj₂ (proj₂ (proj₁ lp))))
            spin = proj₂ (proj₂ (proj₂ E)) y′
            r* = proj₁ spin
            at : l ≡ l′ ⊕ [ ix 0 ]
            at = proj₂ (proj₂ spin)
            yr : TR (LaneRec.tab* R′) l′ (pin r*)
            yr = subst (TR (LaneRec.tab* R′) l′) (proj₁ (proj₂ spin)) (proj₁ (proj₂ E))
            l′l : l′ ≼ l
            l′l = subst (l′ ≼_) (sym at) (⊑-≼ (⊑-snoc⁺ l′))

            module S₂ = Seat {N} {N′} {q} {a} {l} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ (≼-trans {laneX (st* N′ q)} {l′} {l} bnd l′l) cl
            xo = S₂.xo₀

            -- The deeper cut's superseding value, the shallower's too.
            module Sup {q′ a′} (x′ : oM N′ q′ (out a′)) (qq′ : q ≺ q′) (q′k : q′ ≺ k) where

              v′l : val* N′ q′ ≼ l
              v′l′ : val* N′ q′ ≺ l′
              v′l′ = hang-before N′ {q} {a} {k} {pin r} {l′} {q′} {a′} xo′ y′ (inj₂ P′) x′ (λ e → ≺-irrefl {q} (subst (q ≺_) e qq′)) q′k
              v′l = ≺→≼ {val* N′ q′} {l} (≺-≼-≺ {val* N′ q′} {l′} {l} v′l′ l′l)
              φv : ∀ {M} w → RO.φ M w ≼ val* M w
              φv {M} w = ⊑-≼ (⊑-⊕ˡ (RO.φ M w) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []))
              p₁ = src-pull {z = l} le x′ (≼-trans {RO.φ N′ q′} {val* N′ q′} {l} (φv q′) v′l) cl
              v′≡ : val* N q′ ≡ val* N′ q′
              v′≡ = val-same (proj₂ (proj₂ p₁))

              -- The shallower cut's first value superseding the lane.
              module First (lt : N < N′) {q₁ a₁} (x₁ : oM N q₁ (out a₁)) (qq₁ : q ≺ q₁) (q₁q′ : q₁ ≼ q′)
                           (mn : ∀ {q₂ a₂} → oM N q₂ (out a₂) → q ≺ q₂ → q₂ ≺ q₁ → ⊥) where

                ne₁ : ¬ q₁ ≡ q
                ne₁ e = ≺-irrefl {q} (subst (q ≺_) e qq₁)
                V = val* N q₁

                val-≼ : V ≼ val* N q′
                val-≼ = [ (λ h → ≺→≼ {V} {val* N q′} (Equivalence.to (val≺ N x₁ (proj₁ p₁)) h)) , (λ e → subst (λ w → V ≼ val* N w) e (≼-refl {V})) ]′ (≼-split {q₁} {q′} q₁q′)
                Vl : V ≼ l
                Vl = ≼-trans {V} {val* N q′} {l} val-≼ (subst (_≼ l) (sym v′≡) v′l)
                up₁ = src-up {z = l} le x₁ (≼-trans {RO.φ N q₁} {V} {l} (φv q₁) Vl) cl
                x₁′ : oM N′ q₁ (out a₁)
                x₁′ = proj₁ up₁

                -- Uncut on both sides up to it.
                rq₁ : r ≼ q₁
                rq₁ = [ (λ h → h) , (λ h → ⊥-elim (nr′ (off← (q₁ , a₁ , x₁′ , qq₁ , h)))) ]′ (≼-or-≻ r q₁)
                nr : ¬ Off N q r
                nr c = let (w , _ , x₂ , m₁ , m₂) = off→ c in mn x₂ m₁ (≺-≼-≺ {w} {r} {q₁} m₂ rq₁)
                unc : ∀ {w} → w ≼ V → ¬ Off* N (val* N q) w
                unc {w} wV c = let (v , _ , x* , m₁ , m₂) = off*→ c in go (mg-val← N x*) m₁ (≺-≼-≺ {v} {w} {V} m₂ wV)
                  where
                    go : ∀ {v} → (Σ Pos λ q₂ → Σ A λ a₂ → oM N q₂ (out a₂) × v ≡ val* N q₂) → val* N q ≺ v → v ≺ V → ⊥
                    go (_ , _ , x₂ , refl) h₁ h₂ = mn x₂ (Equivalence.from (val≺ N xo x₂) h₁) (Equivalence.from (val≺ N x₂ x₁) h₂)

                lcV : LClear N R′ V
                lcV {b} {g} y = lane-cl* {N} {V} {val* N q} {a} {b} {g} (clear-≼ V l Vl cl) (each-row xo) (run* N (val* N q)) (unc (≼-refl {V})) (S₂.bdl* y)

                V≡ : val* N q₁ ≡ val* N′ q₁
                V≡ = val-same (proj₂ (proj₂ up₁))

                RL′ = Out.rel (LaneRec.lane R′)
                fl′ = val-fair N′ xo′ x₁′ ne₁

                img : ∀ {y e} → LM a (q ⊕ [ ix 1 ]) N′ y e → Unpinned e → ¬ RL R′ y → y ≺ q₁ → Rel.φ RL′ N′ y ≼ V
                img {y} xy un nl yq h =
                  ≺-irrefl {y} (≺-trans {y} {q₁} {y} yq (Equivalence.from (proj₁ (RestAt.twin (Out.rest (LaneRec.lane R′)) N′ ⦃ rc-ok N′ xo′ ⦄ fl′ xy un nl)) (subst (_≺ Rel.φ RL′ N′ y) V≡ h)))

                put : ∀ {y e l₁} → LM a (q ⊕ [ ix 1 ]) N′ y e → Rel.Put RL′ N′ y l₁ → y ≺ q₁ → l₁ ≼ V
                put {y} {l₁ = l₁} xy pu yq =
                  ≺→≼ {l₁} {V} (subst (l₁ ≺_) (sym V≡) (Equivalence.to (proj₁ (RestAt.put-ahead (Out.rest (LaneRec.lane R′)) N′ ⦃ rc-ok N′ xo′ ⦄ fl′ xy pu)) yq))

                lc₀ : LClear₀ N R′ r
                lc₀ = None.clear RL′ lt ⦃ S₂.ok ⦄ ⦃ rc-ok N′ xo′ ⦄ (nextL R′) (offL R′) q₁ V lcV img (λ xy _ pu _ yq → put xy pu yq) (λ xy pu _ yq → put xy pu yq)
                        {r} rq₁ (λ bd → offL R′ bd y′)

                r*V : r* ≼ V
                r*V = [ (λ h → h)
                      , (λ h → ⊥-elim (≺-irrefl {q₁} (≺-≼-≺ {q₁} {r} {q₁}
                          (RestAt.pin-fair (Out.rest (LaneRec.lane R′)) N′ ⦃ rc-ok N′ xo′ ⦄ (val-fair N′ xo′ x₁′ ne₁) y′ P′ yr (subst (_≺ r*) V≡ h)) rq₁))) ]′ (≼-or-≻ r* V)

                lc : LClear N R′ r*
                lc {b} {g} y = ≼-≺-≺ {r*} {V} {b} r*V (lcV {b} {g} y)

                lh : LHeld N R′ r* l′
                lh {b} y = ≼-≺-≺ {l′} {l} {b} l′l (cl (bd*→ N (laneH (each-row xo) (run* N (val* N q)) (S₂.bdl* y) (unc r*V))))

                pp : TR (LaneRec.tab (RC N xo)) k (pin r) × lPut (RC N xo) k l
                pp = JoinGenCut.GenCut.lpin-pull n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J (RC N xo) R′ ⦃ S₂.ok ⦄ ⦃ rc-ok N′ xo′ ⦄
                       (refl , refl , S₂.st≡) (mg-lane-same xo xo′ S₂.st≡) le y′ lp P′ bnd at yr lc₀ lc lh

          kept-pull : ∀ {N N′ q a k r l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
                    → LM a (q ⊕ [ ix 1 ]) N′ k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → ¬ Off N′ q r → Off N′ q k
                    → Put′ N′ k l → CQ N l → KeptPulled N N′ q a k r l
          kept-pull {N} {N′} {q} {a} {k} {r} {l} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ y′ ly nr′ ck pl cl = go (m≤n⇒m<n∨m≡n le)
            where
              module K = Kept {N} {N′} {q} {a} {k} {r} {l} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ y′ nr′ cl (lane-put→ xo′ y′ ly pl)

              done : ¬ Off N q r → LM a (q ⊕ [ ix 1 ]) N k (pin r) × lPut (RC N K.xo) k l → KeptPulled N N′ q a k r l
              done nr (y , lp) =
                K.xo , y , ly , lane-put← K.xo y ly lp , run N q , nr
                , (λ l₀ → ⊥-elim (nl-ev (Rel.corr (Out.rel (LaneRec.lane (RC N′ xo′))) N′ ⦃ rc-ok N′ xo′ ⦄) y′ (λ ()) (lane-late→ xo′ y′ ly l₀)))

              sup : N < N′ → Superseded (oM N′) q k → KeptPulled N N′ q a k r l
              sup lt (q′ , a′ , x′ , qq′ , q′k) = first (first-after q (listC (3 + N) n s (ρ N) p) (proj₁ (K.Sup.p₁ x′ qq′ q′k)) qq′)
                where
                  first : (Σ Pos λ q₁ → Σ A λ a₁ → oM N q₁ (out a₁) × q ≺ q₁ × q₁ ≼ q′ × (∀ {q₂ a₂} → oM N q₂ (out a₂) → q ≺ q₂ → q₂ ≺ q₁ → ⊥))
                        → KeptPulled N N′ q a k r l
                  first (q₁ , a₁ , x₁ , qq₁ , q₁q′ , mn) = done F.nr F.pp
                    where module F = K.Sup.First x′ qq′ q′k lt x₁ qq₁ q₁q′ mn

              go : N < N′ ⊎ N ≡ N′ → KeptPulled N N′ q a k r l
              go (inj₁ lt) = sup lt (off→ ck)
              go (inj₂ refl) = xo′ , y′ , ly , pl , run N q , nr′ , (λ l₀ → l₀)

          -- Two cuts agreeing up to a row supersede a value before it alike.
          sup-agree : ∀ {X : Set} {o o′ : EmissionSet X} {z q} → AgreeTo z o o′ → (Superseded o q z → Superseded o′ q z) × (Superseded o′ q z → Superseded o q z)
          sup-agree oa = (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₁ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })
                       , (λ { (q′ , a′ , x , l₁ , l₂) → q′ , a′ , proj₂ (upto oa {q′} {out a′} (≺→≼ {q′} l₂)) x , l₁ , l₂ })

          -- What such a joiner owes, built here once: at a concrete joiner the
          -- record's fields are compared by unfolding it.
          owes : Owes
          owes = record
            { runs-agree* = λ {_} {_} {_} {q*} _ _ _ → (λ _ → run* _ q*) , (λ _ → run* _ q*)
            ; cuts-agree* = λ {_} {_} {_} {q*} oa _ → (λ c → off*← {q = q*} (proj₁ (sup-agree {q = q*} oa) (off*→ c))) , (λ c → off*← {q = q*} (proj₂ (sup-agree {q = q*} oa) (off*→ c)))
            ; cuts-agree = λ {_} {_} {_} {q} oa _ c → off← {q = q} (proj₁ (sup-agree {q = q} oa) (off→ c))
            ; off? = off?
            ; kept-pull = λ le xo′ y′ ly _ nr _ ck pl cl → kept-pull le xo′ y′ ly nr ck pl cl }

          -- Its cuts, read off its images'.
          backs : OffBack
          backs N {q} {a} {k} {e} {z} xo y _ h nc = off-back N {q} {a} {k} {e} {z} xo y h (λ c → nc (off*← c))

        module Settle (Ow : Owes) (off-back : OffBack) where
          open Owes Ow

          done*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
          done*-agree {N} {N′} {z} le cl = to , from
            where
              oa : AgreeTo z (oM* N) (oM* N′)
              oa = outer-agree* le cl

              la : ∀ {q* a*} → oM* N q* (out a*) → Runs* N q* → ¬ Off* N q* z → AgreeTo z (LM* a* (q* ⊕ [ ix 1 ]) N) (LM* a* (q* ⊕ [ ix 1 ]) N′)
              la {q*} {a*} x* = lanes-agree* {N} {N′} {z} {q*} {a*} le cl x*

              to : MJ*.J.Done N z → MJ*.J.Done N′ z
              to ((c₀ , x₀ , c₀z) , ls) =
                (c₀ , proj₁ (upto oa {c₀} {end} c₀z) x₀ , c₀z)
                , λ {q*} {a*} x*′ r′ lt nc′ →
                    let qz = ≺→≼ {q*} {z} lt
                        x* = proj₂ (upto oa {q*} {out a*} qz) x*′
                        r = proj₂ (runs-agree* oa la qz) r′
                        nc = λ c → nc′ (proj₁ (cuts-agree* oa qz) c)
                        (c₂ , (y , ly) , cz) = ls x* r lt nc
                    in c₂ , (proj₁ (upto (la x* r nc) {c₂} {end} cz) y , ly) , cz

              from : MJ*.J.Done N′ z → MJ*.J.Done N z
              from ((c₀ , x₀′ , c₀z) , ls′) =
                (c₀ , proj₂ (upto oa {c₀} {end} c₀z) x₀′ , c₀z)
                , λ {q*} {a*} x* r lt nc →
                    let qz = ≺→≼ {q*} {z} lt
                        x*′ = proj₁ (upto oa {q*} {out a*} qz) x*
                        (c₂ , (y′ , ly) , cz) = ls′ x*′ (proj₁ (runs-agree* oa la qz) r) lt (λ c′ → nc (proj₂ (cuts-agree* oa qz) c′))
                    in c₂ , (proj₂ (upto (la x* r nc) {c₂} {end} cz) y′ , ly) , cz

          ------------------------------------------------------------------
          -- A VALUE'S LANE AT TWO CUTS, the shallower clear past the lane's
          -- elaborated subscription: seated alike, and running alike.
          module Two {N N′ q a z} ⦃ o : OkAt Sp N ⦄ ⦃ o′ : OkAt Sp N′ ⦄ (le : N ≤ N′) (xo′ : oM N′ q (out a))
                     (bnd : laneX (st* N′ q) ≼ z) (cl : CQ N z) where

            open Seat {N} {N′} {q} {a} {z} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ bnd cl public

            rn*′ : Runs N′ q → Runs* N (val* N′ q)
            rn*′ rn′ = proj₂ (runs-agree* (outer-agree* le cl) (λ {q₁} {a₁} x* → lanes-agree* {N} {N′} {z} {q₁} {a₁} le cl x*) vz) (runs→ N′ xo′ rn′)

            rn* : Runs N′ q → Runs* N (val* N q)
            rn* rn′ = subst (Runs* N) (sym v≡) (rn*′ rn′)

            nc* : ¬ Off* N′ (val* N′ q) z → ¬ Off* N (val* N q) z
            nc* nc′ c = nc′ (proj₁ (cuts-agree* (outer-agree* le cl) vz) (subst (λ w → Off* N w z) v≡ c))

            lcl : Runs N′ q → ¬ Off* N′ (val* N′ q) z → LClear N (RC N′ xo′) z
            lcl rn′ nc′ {b} {g} y = lane-cl* {N} {z} {val* N q} {a} {b} {g} cl (each-row xo₀) (rn* rn′) (nc* nc′) (bdl* y)

          seat-settle : ∀ {N N′ q a k e z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a))
                      → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Runs N′ q → ¬ Off N′ q k
                      → ZRow N′ xo′ k e z → laneX (st* N′ q) ≼ z → CQ N z
                      → Runs N q × ¬ Off N q k × LClear N (RC N′ xo′) z × SeatSame (RC N xo) (RC N′ xo′) × Live N xo × OkAt (LaneRec.Sl (RC N′ xo′)) N
          seat-settle {N} {N′} {q} {a} {k} {e} {z} ⦃ o ⦄ ⦃ o′ ⦄ le xo xo′ y′ ly rn′ nc′ zz bnd cl =
            rn , proj₂ (hr zz) , lc , (refl , refl , T₂.st≡) , (λ y → y) , T₂.ok
            where
              module T₂ = Two {N} {N′} {q} {a} {z} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ bnd cl
              R′ = RC N′ xo′
              rn : Runs N q
              rn = runs← N xo (T₂.rn* rn′)
              nc*′ : ¬ Off* N′ (val* N′ q) z
              nc*′ = go zz
                where
                  go : ZRow N′ xo′ k e z → ¬ Off* N′ (val* N′ q) z
                  go (inj₁ (eq , un , nl)) c =
                    img-on N′ xo′ rn′ y′ ly un nl nc′
                      (off*-≼ N′ c (subst (_≼ lφ R′ k) (sym eq) (⊑-≼ (subst (Rel.φ (Out.rel (LaneRec.lane R′)) N′ k ⊑_) (sym (LCo.lφ-ˡ R′ k)) (⊑-⊕ˡ (Rel.φ (Out.rel (LaneRec.lane R′)) N′ k) (LCo.lZs R′ k))))))
                  go (inj₂ (l , lp , refl)) c = put-on N′ xo′ rn′ y′ ly nc′ lp (off*-≼ N′ c (z≼ lp))
                    where
                      z≼ : (lp : lPut R′ k l) → proj₁ (proj₁ lp) ≼ l
                      z≼ ((l′ , _ , _ , fm , _) , _) = by fm
                        where
                          by : ∀ {xs ys} → l ≡ l′ ⊕ xs ⊎ l ≡ l′ ⊕ ys → l′ ≼ l
                          by {xs} (inj₁ eq) = subst (l′ ≼_) (sym eq) (⊑-≼ {l′} {l′ ⊕ xs} (xs , refl))
                          by {ys = ys} (inj₂ eq) = subst (l′ ≼_) (sym eq) (⊑-≼ {l′} {l′ ⊕ ys} (ys , refl))
              lc : LClear N R′ z
              lc = T₂.lcl rn′ nc*′
              sm : ∀ M y → Same (Out.rel (LaneRec.lane R′)) (Out.rel (LaneRec.lane (RC N xo))) M y
              sm = mg-lane-same xo xo′ T₂.st≡
              back : ∀ {e₀} → LM a (q ⊕ [ ix 1 ]) N k e₀ → HRow N xo k z → ¬ Off N q k
              back y h = off-back N xo y ly h (T₂.nc* nc*′)
              hr : ZRow N′ xo′ k e z → Σ (HRow N xo k z) λ _ → ¬ Off N q k
              hr (inj₁ (eq , un , nl)) = h , back (proj₁ pr) h
                where
                  pr = Stable.pull (Rel.stable (Out.rel (LaneRec.lane R′))) ⦃ T₂.ok ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ un nl (λ {b} {g} bd → subst (_≺ b) eq (lc bd))
                  h : HRow N xo k z
                  h = inj₁ (trans eq (trans (sym (proj₂ (proj₂ pr))) (Same.φ≡ (sm N k))) , (e , proj₁ pr , un) , Same.nl→ (sm N k) (proj₁ (proj₂ pr)))
              hr (inj₂ (l , lp , eq)) = h , back (proj₂ (proj₁ pp)) h
                where
                  pp = Stable.put-pull (Rel.stable (Out.rel (LaneRec.lane R′))) ⦃ T₂.ok ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ (proj₁ (proj₂ (proj₁ lp))) (λ {b} {g} bd → subst (_≺ b) eq (lc bd))
                  h : HRow N xo k z
                  h = inj₂ (subst (Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k) (sym eq) (Same.put→ (sm N k) (proj₁ (proj₂ pp))))

          pin-settle : ∀ {N N′ q a k r l′ r*} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
                     → LM a (q ⊕ [ ix 1 ]) N′ k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → Runs N′ q → ¬ Off N′ q r → T (inside r k)
                     → Rel.Put (Out.rel (LaneRec.lane (RC N′ xo′))) N′ k l′ → TR (LaneRec.tab* (RC N′ xo′)) l′ (pin r*)
                     → PQ N r → CQ N r* → Cuts.HeldClear (λ M → TR (Q′ M)) (jbd* op) N r* l′
                     → Σ (oM N q (out a)) λ xo → Runs N q × ¬ Off N q r × LClear₀ N (RC N′ xo′) r × LClear N (RC N′ xo′) r* × LHeld N (RC N′ xo′) r* l′
                       × SeatSame (RC N xo) (RC N′ xo′) × Live N xo × OkAt (LaneRec.Sl (RC N′ xo′)) N
          pin-settle {N} {N′} {q} {a} {k} {r} {l′} {r*} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ y′ ly rn′ nr′ ins P′ yr cp cq hc =
            xo , rn , nr
            , (λ {b} {g} y → lane-cl {N} {r} {q} {a} {b} {g} cp xo rn nr y)
            , T₂.lcl rn′ nc*′
            , (λ {b} y → hc (bd*→ N (laneH (each-row xo) (T₂.rn* rn′) (T₂.bdl* y) (T₂.nc* nc*′))))
            , (refl , refl , T₂.st≡) , (λ y → y) , T₂.ok
            where
              R′ = RC N′ xo′
              bnd : laneX (st* N′ q) ≼ r*
              bnd = Rel.pin-after* (Out.rel (LaneRec.lane R′)) yr
              module T₂ = Two {N} {N′} {q} {a} {r*} ⦃ o ⦄ ⦃ o′ ⦄ le xo′ bnd cq
              xo = T₂.xo₀
              rn : Runs N q
              rn = runs← N xo (T₂.rn* rn′)
              LT = tab-at n (f (LaneRec.a R′)) uρ (lw env) (LaneRec.adm R′) N′
              rr : Real r
              rr = let (ys , eq) = inside-⊑ r k ins in real-init r ys (subst Real eq (InvAt.real LT y′))
              qr : q ≼ r
              qr = ≼-trans {q} {q ⊕ [ ix 1 ]} {r} (⊑-≼ {q} {q ⊕ [ ix 1 ]} ([ ix 1 ] , refl)) (world-after⁼ (proj₁ (InvAt.pinned LT y′)) rr)
              nr : ¬ Off N q r
              nr c = nr′ (cuts-agree (outer-agree le cp) qr c)
              nc*′ : ¬ Off* N′ (val* N′ q) r*
              nc*′ = left-pin* N′ xo′ rn′ y′ ly ins nr′
                       (λ F lt → RestAt.pin-fair (Out.rest (LaneRec.lane R′)) N′ ⦃ rc-ok N′ xo′ ⦄ F y′ P′ yr lt)

          settles : JoinGenCut.GenCut.Settles n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk mergeSeat J
          settles = record
            { done*-agree = done*-agree
            ; hand*-agree = λ _ _ → (λ ()) , (λ ())
            ; val-sub = val-sub
            ; seat-settle = seat-settle
            ; off? = off?
            ; kept-pull = kept-pull
            ; pin-settle = pin-settle }

        -- A superseding joiner's rows settle.  No type stated, and joined
        -- here: its owings handed to `Settle` from another module are
        -- compared by unfolding.
        module SupSettles (Su : Supersedes)
          (nextL : ∀ {M} (R : LaneRec M) → Next (λ K → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) K)) (Rel.Bd (Out.rel (LaneRec.lane R))))
          (offL : ∀ {M} (R : LaneRec M) {N N′ b g y r} → Rel.Bd (Out.rel (LaneRec.lane R)) N b g → TR (Tab n (f (LaneRec.a R)) ρ (LaneRec.st R) N′) y (pin r) → ¬ b ⊑ r)
          where
          sup-settles = Settle.settles (Superseding.owes Su nextL offL) (Superseding.backs Su nextL offL)
