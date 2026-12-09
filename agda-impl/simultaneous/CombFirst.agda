{-# OPTIONS --guardedness #-}

-- A LANE OF THE REAL FLATMAP KEEPS ITS PROGRAM'S FIRST BEGINS outside its
-- subscribe instant (`lane-first`).  A lane is its value's elaboration at
-- one subscription (`LaneIdle.lane-sub`), and there a take of its parts'
-- merge: a begin of the take is the merge's, which is the frame's reading
-- of the share's, which is the program's, one `sub` above.  The program's
-- first begin (`IH.first`) comes back the same way: shown by the share,
-- read by the frame, merged, and kept by the take below a kept row.
module simultaneous.CombFirst where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.All using (_∷_)

open import Tree using (Obs; FlatOp; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; instant; cascade; fired; _▸_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; hot; enter; out; end; _≺_; _≼_; Ev)
open import denotation.Laws.Modulus using (≼-split; ≺→≼; ≼-refl; ≺-trans; ≺-ext; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ok-step; InvAt; W; ⊑-snoc⁺; ⊑-inside; ⊑-trans; _⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Truth using (instant-⊕; instant-⊑)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; valuesOf)
open import simultaneous.Routed using (exI-ext; exI-root; cnt; Held; Early; Placed; ExI; atI; pastI; Sync; Ex; ex-exI; nameOf)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh; FirstBegun; Keeps; Took; lv-out; lv-end; Ann; ann-hot-end; ev-undone; eh-u; exI-at; Bound; Rows; Outside)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneIdle using (module LaneIdle; ev-take)
open import simultaneous.LaneOnce using (module LaneOnce)
open import simultaneous.ColdRuns using (beg-open)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.LaneChain using (module Chains)
open import simultaneous.LaneRooted using (module Roots)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Reach using (module Reached)
open import simultaneous.Layers using (run-row)
open import simultaneous.Counts using (module Alike; Shuts; s-value; s-done; shuts-carried)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.Relations using (Met)
open import denotation.Read using (Visible)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.Shut using (r₀)
open import simultaneous.TimerFirst using (name-eq; inst-name)
open import simultaneous.Readings using (rootOf; instantOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; undone; count; each; laneˢ)

-- A begin moves its route, so it is no frame mark.
begin-moves : ∀ {B} n → (∀ r → count {B} r (instEmit (mark begin) n) ≡ r) → ⊥
begin-moves {B} n h with beg-open {B} (n , 0) n
... | k , e with trans (sym e) (h (n , 0))
...   | ()

module CombFirst (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₂; ad₂; fr₁; eh₄)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at; ro-row; done-ends; fL)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-end-done)

  ρ₄ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ ⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ
  ρ₄ i = there (there (there (there (ρ i))))

  private
    module LO = LaneOnce m {Fr = Fresh eh} op f ρ₄ σ₂ σ₁ env₀ g₂ L₁
                  (λ r → Held.early H₁ (proj₁ r)) (λ r → Held.ends H₁ (proj₁ r)) tp ad₂ cs
                  (λ a {t} L → IH.holds (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))
                  (λ a {t} L → IH.placed (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))

    module LI = LaneIdle m {Fr = Fresh eh} op f ρ₄ σ₂ σ₁ env₀ g₂ L₁
                  (λ r → Held.early H₁ (proj₁ r)) (λ r → Held.ends H₁ (proj₁ r)) tp ad₂ cs
                  (λ a {t} L → IH.holds (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))
                  (λ a {t} L → IH.placed (hf a ρ₄) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons L g₂) (eh₄ {t}))
                  (λ a {t} → ev-undone m ρ₄ (f a) (hot t ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) (eh-u (eh₄ {t})))

  -- THE LANE AT ONE SUBSCRIPTION KEEPS ITS PROGRAM'S FIRST BEGINS.
  module Sub (a : A) (s′ : Pos) (oks : Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) s′) (fs : Fresh eh s′) (es : Early s′) where
    open LI.Rows a s′ oks fs es
    open LO.Share a s′ oks fs es using (tS; Lt)

    Ln : EmissionSet (IE B)
    Ln = enter (LO.fL a) s′

    -- A begin of the take is its merge's, before any failure.
    take-in : ∀ {b n} → Ln b (out (instEmit (mark begin) n)) → Mg b (out (instEmit (mark begin) n)) × Nl.¬ TB.Failed b
    take-in x = go (proj₁ (subst (λ d → enter d s′ _ _) (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀)) x))
      where
        go : ∀ {b n} → TB.TakeT b (out (instEmit (mark begin) n)) → Mg b (out (instEmit (mark begin) n)) × Nl.¬ TB.Failed b
        go (TB.pass mx _ nF)  = mx , nF
        go (TB.fail _ () _ _)

    -- Below a kept row, a row of the merge is the take's.
    take-out : ∀ {b w e} → Nl.¬ TB.Failed b → Mg w e → w ≺ b → Ln w e
    take-out nF mw wb = subst (λ d → enter d s′ _ _) (sym (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀))) (TB.below nF mw wb)

    -- A BEGIN OF THE LANE IS NAMED FOR ITS INSTANT: it is its program's,
    -- one `sub` up.
    begin-named : ∀ {b n} → Ln b (out (instEmit (mark begin) n)) → n ≡ nameOf b
    begin-named {b} {n} x =
      [ (λ rd → let (k₀ , eb , σk₀) = HR.src-vis (proj₁ rd) tt
                    (eS , okS , fS) = runs-at (proj₂ prog-runs)
                in trans (Held.named (IH.holds (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS)
                                     (sh-vis (proj₂ prog-runs) (proj₁ σk₀)))
                         (inst-name {k₀} {b} (trans (sym (instant-⊕ k₀ [ sub z ])) (cong instant (sym eb)))))
      , (λ (sv , _) → ⊥-elim (begin-moves {B} n sv)) ]′ (rows-vis (proj₁ (take-in x)))

    -- A `laneDone` OUTSIDE THE LANE'S BURST AND EVERY EXEMPTION FOLLOWS A
    -- BEGIN OF ITS NAME: the run met up to it holds a route of its name.
    done-begun : ∀ {y kd n′} → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ Sync s′ y → Nl.¬ Ex cs y
               → Nl.¬ Nl.¬ Σ Pos λ w → Ln w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
    done-begun {y} x ns nx κ = Reached.reach (LO.fL a) s′ (LO.Il a s′ oks) x tt λ (rs , run) →
      let (j , eq) = LI.done-sub a s′ oks fs es rs run ns nx in
      [ (λ (w , i) → let i′ = subst (λ n → (w , out (instEmit (mark begin) n)) ∈ rs) (cong proj₁ eq) i
                     in κ (w , proj₁ (run-row run (∈-++⁺ˡ i′)) , run-before rs run i′))
      , (λ { (_ , _ , ()) }) ]′ (cnt-begin r₀ rs (cong proj₂ eq))

    -- A program row shows one `sub` up, in the merge.
    shift-≼ : ∀ {w k e e′} → Sh w e → Sh k e′ → w ≼ k → HR.shift w ≼ HR.shift k
    shift-≼ {w} {k} sw sk wk = [ (λ lt → ≺→≼ {HR.shift w} {HR.shift k} (HR.down sw sk lt)) , (λ eq → subst (λ z → HR.shift w ≼ HR.shift z) eq (≼-refl {HR.shift w})) ]′ (≼-split {w} {k} wk)

    -- No program row lies over a binder's end.
    off : ∀ {w e} → Prog C0.s₁ w e → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
    off pw J aE wE = proj₂ (proj₁ (proj₂ (runs-at (proj₂ prog-runs)))) (inj₂ (inj₂ (inj₂ (inj₂ (ann-hot-end eh J aE))))) (InvAt.world I₁ pw) (⊑-inside wE)

    first : FirstBegun eh Ln s′
    first {b} {n} x nx J wt {yE} aE iy iE κ =
      let (mx , nF) = take-in x in
      [ (λ rd → let (k₀ , eb , σk₀) = HR.src-vis (proj₁ rd) tt in at k₀ eb (proj₁ σk₀) nF)
      , (λ (sv , _) → ⊥-elim (begin-moves {B} n sv)) ]′ (rows-vis mx)
      where
        at : ∀ k₀ → b ≡ HR.shift k₀ → Sh k₀ (out (instEmit (mark begin) n)) → Nl.¬ TB.Failed b → ⊥
        at k₀ eb sk₀ nF =
          let (eS , okS , fS) = runs-at (proj₂ prog-runs)
              nx′ : Nl.¬ ExI (C0.s₁ ∷ cs) k₀
              nx′ e = nx (subst (ExI (s′ ∷ cs)) (sym eb) ([ atI , pastI ]′ (exI-move e)))
              ik₀ : instant k₀ ≡ instant b
              ik₀ = trans (sym (instant-⊕ k₀ [ sub z ])) (cong instant (sym eb))
          in IH.first (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS
               (sh-vis (proj₂ prog-runs) sk₀) nx′ J wt aE (trans ik₀ iy) iE λ (w , pw , wk₀ , wE , iw) →
             let sw = sh-shown (proj₂ prog-runs) pw
                 le : HR.shift w ≼ b
                 le = subst (HR.shift w ≼_) (sym eb) (shift-≼ sw sk₀ wk₀)
             in rows-shown (HR.lift-vis sw tt) λ mw →
                  κ ( HR.shift w
                    , [ (λ lt → take-out nF mw lt) , (λ eq → subst (λ y → Ln y (out (instEmit (mark begin) n))) (sym eq) x) ]′ (≼-split {HR.shift w} {b} le)
                    , le
                    , past-sub (⊑-snoc⁺ w) (≺→≼ {w} {yE} wE) (off pw J aE)
                    , trans (instant-⊕ w [ sub z ]) (trans iw ik₀) )

    postulate
      -- A RUN OF THE TAKE UP TO A ROW IT SHUTS ON IS ITS MERGE'S: the take
      -- passes every row before one it passes.
      run-take : ∀ rs {y x} → Met Ln (rs ++ [ (y , out x) ]) → Shuts x → Met Mg (rs ++ [ (y , out x) ])
      -- A RUN OF THE MERGE, READ FOR ITS FRAME'S ROWS, IS THE FRAME'S RUN:
      -- its other rows move no route (`rows-vis`), a carried row or a begin
      -- is the frame's (`rows-carried`, `begin-moves`), and a frame row is
      -- the merge's (`rows-shown`).
      run-frame : ∀ rs₁ rs₂ {y x} → Met Mg ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → Shuts x → ∀ {yb n} → (yb , out (instEmit (mark begin) n)) ∈ rs₁
                → Nl.¬ Nl.¬ Σ (List (Pos × Ev (IE B))) λ qs₁ → Σ (List (Pos × Ev (IE B))) λ qs₂
                  → Met HR.Rd ((qs₁ ++ qs₂) ++ [ (y , out x) ]) × cnt qs₁ ≡ cnt rs₁ × (yb , out (instEmit (mark begin) n)) ∈ qs₁
      -- A RUN OF THE FRAME IS ITS PROGRAM'S, one `sub` up: the frame reads
      -- the share, whose rows short of its end are the program's
      -- (`sh-vis`, `sh-shown`), in order (`HR.down`).
      run-unshift : ∀ qs₁ qs₂ {y x} → Met HR.Rd ((qs₁ ++ qs₂) ++ [ (y , out x) ]) → ∀ {yb n} → (yb , out (instEmit (mark begin) n)) ∈ qs₁
                  → Σ (List (Pos × Ev (IE B))) λ ps₁ → Σ (List (Pos × Ev (IE B))) λ ps₂ → Σ Pos λ k₀ → Σ Pos λ kb
                    → Met (Prog C0.s₁) ((ps₁ ++ ps₂) ++ [ (k₀ , out x) ]) × cnt ps₁ ≡ cnt qs₁
                    × (kb , out (instEmit (mark begin) n)) ∈ ps₁
                    × Prog C0.s₁ k₀ (out x) × Prog C0.s₁ kb (out (instEmit (mark begin) n))
                    × y ≡ HR.shift k₀ × yb ≡ HR.shift kb

    -- A LANE RUN SHUT BACK TO NOTHING PAST A BEGIN, ON A VALUE OR A
    -- COMPLETION, IS ITS PROGRAM'S, one `sub` up.
    run-shuts : ∀ rs₁ rs₂ {y x} → Met Ln ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → Shuts x → proj₂ (cnt rs₁) ≡ 0
              → ∀ {yb} → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁
              → Nl.¬ Nl.¬ Σ (List (Pos × Ev (IE B))) λ qs₁ → Σ (List (Pos × Ev (IE B))) λ qs₂ → Σ Pos λ k₀ → Σ Pos λ kb
                → Met (Prog C0.s₁) ((qs₁ ++ qs₂) ++ [ (k₀ , out x) ]) × proj₂ (cnt qs₁) ≡ 0
                × (kb , out (instEmit (mark begin) (proj₁ (cnt qs₁)))) ∈ qs₁
                × Prog C0.s₁ k₀ (out x) × Prog C0.s₁ kb (out (instEmit (mark begin) (proj₁ (cnt qs₁))))
                × y ≡ HR.shift k₀ × yb ≡ HR.shift kb
    run-shuts rs₁ rs₂ mt sx zc bi κ =
      run-frame rs₁ rs₂ (run-take (rs₁ ++ rs₂) mt sx) sx bi λ (qs₁ , qs₂ , mq , cq , bq) →
        let (ps₁ , ps₂ , k₀ , kb , mp , cp , bp , pk , pb , ey , eb) = run-unshift qs₁ qs₂ mq bq
            c = trans cp cq
        in κ ( ps₁ , ps₂ , k₀ , kb , mp , trans (cong proj₂ c) zc
             , subst (λ r → (kb , out (instEmit (mark begin) (proj₁ r))) ∈ ps₁) (sym c) bp , pk
             , subst (λ r → Prog C0.s₁ kb (out (instEmit (mark begin) (proj₁ r)))) (sym c) pb , ey , eb )

    postulate
      -- A binder's row and a program row one `sub` up, on one path, put
      -- the binder's row under the program row in place: no program row
      -- lies on a binder's row or above it.
      shift-under : ∀ {w e} → Prog C0.s₁ w e → ∀ {Y} (J : Y ∈ Γ) {h e′} → Ann (EnvHeld.bound eh J) h e′
                  → ∀ {e₁ v} → (h ⊕ [ sub e₁ ]) ⊑ v → HR.shift w ⊑ v → (h ⊕ [ sub e₁ ]) ⊑ w
      -- A SHARE ENDING IN THE LANE'S SUBSCRIBE BURST, one `sub` below a
      -- path through a binder's row, ends past the program's end, which
      -- lies under that row, in its instant: the lane's subscription
      -- lies under the binder's row, never above it (`Fresh`), and the
      -- program's rows of that instant lie under the subscription.
      burst-under : ∀ {E} (se : Sh E end) → Sync s′ E → ∀ {Y} (J : Y ∈ Γ) {h e′} → Ann (EnvHeld.bound eh J) h e′
                  → ∀ {e₁ v} → (h ⊕ [ sub e₁ ]) ⊑ v → HR.shift E ⊑ v
                  → (h ⊕ [ sub e₁ ]) ⊑ proj₁ (sh-prog-end se) × rootOf (proj₁ (sh-prog-end se)) ≡ rootOf E

    -- THE SHARE'S END, ON A PATH THROUGH A BINDER'S ROW, PUTS THE
    -- PROGRAM'S END UNDER IT, in the share's end's instant: the program's
    -- end is the share's, or the share ends in the lane's burst.
    end-under : ∀ {E} (se : Sh E end) → ∀ {Y} (J : Y ∈ Γ) {h e′} → Ann (EnvHeld.bound eh J) h e′
              → ∀ {e₁ v} → (h ⊕ [ sub e₁ ]) ⊑ v → HR.shift E ⊑ v
              → (h ⊕ [ sub e₁ ]) ⊑ proj₁ (sh-prog-end se) × rootOf (proj₁ (sh-prog-end se)) ≡ rootOf E
    end-under se J aH hv Ev =
      [ (λ eq → shift-under (proj₁ (proj₂ (sh-prog-end se))) J aH hv (subst (λ w → HR.shift w ⊑ _) eq Ev) , cong rootOf (sym eq))
      , (λ sE → burst-under se sE J aH hv Ev) ]′ (proj₂ (proj₂ (proj₂ (sh-prog-end se))))

    -- WHAT THE PROGRAM KEEPS of a held binder's instant, at its run.
    keeps-prog : Keeps (eh₄ {tS}) (Prog C0.s₁)
    keeps-prog = let (eS , okS , fS) = runs-at (proj₂ prog-runs) in
      IH.keeps (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS

    -- THE LANE KEEPS WHAT ITS PROGRAM KEEPS, read one `sub` down.
    keeps-shuts : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y x} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Shuts x → Nl.¬ ExI cs y
                → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁) → instant h₁ ≡ instant h → ∀ {yb} → (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
                → ∀ rs₁ rs₂ → Met Ln ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
                → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
    keeps-shuts Js aH {y = y} hz sx nx a1 i1 {yb} h1 rs₁ rs₂ mt zc bi =
      run-shuts rs₁ rs₂ mt sx zc bi λ (qs₁ , qs₂ , k₀ , kb , mq , zq , bq , pk , pb , ey , eb) →
      keeps-prog Js aH (shift-under pk Js aH hz (subst (λ w → w ⊑ _) ey (⊑-snoc⁺ y))) (lv-out sx)
        (λ e → nx (subst (ExI cs) (sym ey) (exI-ext [ sub z ] e)))
        a1 i1 (shift-under pb Js a1 h1 (subst (λ w → w ⊑ _) eb (⊑-snoc⁺ yb))) qs₁ qs₂ mq zq bq

    keeps-done : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y kd n} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Nl.¬ ExI cs y
               → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁) → instant h₁ ≡ instant h → ∀ {yb} → (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
               → ∀ rs₁ rs₂ → Met Ln ((rs₁ ++ rs₂) ++ [ (y , out (instEmit (mark (laneDone kd)) n)) ]) → proj₂ (cnt rs₁) ≡ 0
               → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
    keeps-done Js aH {y = y} hz nx a1 i1 {yb} h1 rs₁ rs₂ mt zc bi =
      ld-prog rs₁ rs₂ mt bi λ (E , se , Ey , rY , rp₁ , rp₂ , mpE , ce , q₀ , r₀q , bp) →
        let (hc , rc) = end-under se Js aH hz (⊑-trans Ey (⊑-snoc⁺ y))
            pq₀ = proj₁ (run-row mpE (∈-++⁺ˡ (∈-++⁺ˡ bp)))
        in keeps-prog Js aH hc lv-end
             (λ e → nx (exI-root (trans rc (sym rY)) e))
             a1 i1 (shift-under pq₀ Js a1 h1 (subst (λ w → w ⊑ _) r₀q (⊑-snoc⁺ yb)))
             rp₁ rp₂ mpE (trans (cong proj₂ (sym ce)) zc)
             (subst (λ k → (q₀ , out (instEmit (mark begin) k)) ∈ rp₁) (cong proj₁ ce) bp)

    postulate
      -- A LANE WHOSE PROGRAM IS SUBSCRIBED UNDER A READER'S ROW OF A
      -- BINDER'S END took that instant all the same.  The program's own
      -- `Took` exempts it: a lane queued behind another's end there
      -- (`Bounded.queued`, concat) can read a binder long done and shut
      -- with no begin of its own, the lane ahead of it having taken the
      -- begin.  A refutation target: the begin the consumers need may lie
      -- in an earlier lane, not this one.
      took-queued : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y x} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ])
                  → (h ⊕ [ sub e₁ ]) ⊑ C0.s₁ → (Shuts x ⊎ Σ ℕ λ kd → Σ _ λ n → x ≡ instEmit (mark (laneDone kd)) n) → Ln y (out x) → Nl.¬ ExI cs y
                  → Nl.¬ Nl.¬ Σ Pos λ yb → Ln yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                       × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])

    -- WHAT THE PROGRAM TOOK from a held binder's reader, at its run.
    took-prog : Took (eh₄ {tS}) (Prog C0.s₁) C0.s₁
    took-prog = let (eS , okS , fS) = runs-at (proj₂ prog-runs) in
      IH.took (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS

    -- A row of the take that shuts is its merge's, before any failure.
    take-shuts : ∀ {b x} → Ln b (out x) → Shuts x → Mg b (out x) × Nl.¬ TB.Failed b
    take-shuts x sx = go sx (proj₁ (subst (λ d → enter d s′ _ _) (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀)) x))
      where
        go : ∀ {b x} → Shuts x → TB.TakeT b (out x) → Mg b (out x) × Nl.¬ TB.Failed b
        go _       (TB.pass mx _ nF) = mx , nF
        go s-value (TB.fail _ () _ _)
        go s-done  (TB.fail _ () _ _)

    -- THE LANE TOOK WHAT ITS PROGRAM TOOK, read one `sub` down: a row it
    -- shuts on is its program's, and the program's begin before it shows
    -- below it.
    took-shuts : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y x} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Shuts x
               → Ln y (out x) → Nl.¬ ExI cs y
               → Nl.¬ Nl.¬ Σ Pos λ yb → Ln yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                    × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
    took-shuts Js {h} aH {e₁} {j} {y} hz sx ly nx κ = outside λ ns →
      let (my , nF) = take-shuts ly sx
          (k₀ , ey , σk₀) = HR.src-vis (proj₁ (rows-carried my (shuts-carried sx))) tt
          pk = sh-vis (proj₂ prog-runs) (proj₁ σk₀)
          nm : nameOf k₀ ≡ nameOf y
          nm = trans (sym (nameOf-rl {HR.shift k₀} {k₀} ([ sub z ] , refl))) (cong nameOf (sym ey))
      in took-prog Js aH (shift-under pk Js aH hz (subst (λ w → w ⊑ _) ey (⊑-snoc⁺ y))) ns (lv-out sx) pk
           (λ e → nx (subst (ExI cs) (sym ey) (exI-ext [ sub z ] e))) λ (kb , pb , kbk , h₁ , a₁ , a1 , i1 , hb) →
         let sb = sh-shown (proj₂ prog-runs) pb
             lt : HR.shift kb ≺ y
             lt = subst (HR.shift kb ≺_) (sym ey) (HR.down sb (proj₁ σk₀) kbk)
         in rows-shown (HR.lift-vis sb tt) λ mb →
              κ ( HR.shift kb
                , subst (λ n → Ln (HR.shift kb) (out (instEmit (mark begin) n))) nm (take-out nF mb lt)
                , lt , h₁ , a₁ , a1 , i1
                , ⊑-trans hb (⊑-trans (⊑-snoc⁺ kb) (⊑-snoc⁺ (HR.shift kb))) )
      where
        outside : (Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ C0.s₁ → ⊥) → ⊥
        outside k = k λ hs → took-queued Js aH hz hs (inj₁ sx) ly nx κ

    -- A `laneDone` of the take is its merge's, before any failure, read
    -- at or past it.
    take-done : ∀ {b kd n} → Ln b (out (instEmit (mark (laneDone kd)) n))
              → Σ Pos λ v₂ → Mg v₂ (out (instEmit (mark (laneDone kd)) n)) × Nl.¬ TB.Failed v₂ × v₂ ⊑ b
    take-done x = go (proj₁ (subst (λ d → enter d s′ _ _) (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀)) x))
      where
        go : ∀ {b kd n} → TB.TakeT b (out (instEmit (mark (laneDone kd)) n))
           → Σ Pos λ v₂ → Mg v₂ (out (instEmit (mark (laneDone kd)) n)) × Nl.¬ TB.Failed v₂ × v₂ ⊑ b
        go {b} (TB.pass mx _ nF)   = b , mx , nF , ⊑-refl b
        go (TB.fail {q} mx _ nF _) = q , mx , nF , ⊑-snoc⁺ q

    -- A LANE'S `laneDone` UNDER A READER'S ROW OF A BINDER'S END, outside
    -- the exempt instants, FOLLOWS A BEGIN OF ITS NAME UNDER THAT READER'S
    -- ROW OF AN EMIT OF THE INSTANT: the `laneDone` answers its program's
    -- end under that row (`end-under`), which took the begin
    -- (`took-prog`), shown in the merge ahead of the `laneDone`.
    took-done : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y kd n′} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ])
              → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI cs y
              → Nl.¬ Nl.¬ Σ Pos λ yb → Ln yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                   × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
    took-done Js {h} aH {e₁} {j} {y} {kd} {n′} hz ly nx κ = outside λ ns →
      let (v₂ , mv , nF , vy) = take-done ly in
      ld-past mv λ (E , se , l , zs′ , ev) →
      let c  = proj₁ (sh-prog-end se)
          pc = proj₁ (proj₂ (sh-prog-end se))
          cE = proj₁ (proj₂ (proj₂ (sh-prog-end se)))
          Ev : HR.shift E ⊑ y
          Ev = ⊑-trans (l ∷ zs′ , ev) vy
          iy : instant y ≡ instant E
          iy = instant-⊑ (⊑-trans (⊑-snoc⁺ E) Ev)
          hr = end-under se Js aH hz (⊑-trans Ev (⊑-snoc⁺ y))
          ic : instant c ≡ instant y
          ic = trans (cong instant (proj₂ hr)) (sym iy)
      in took-prog Js aH (proj₁ hr) ns lv-end pc (λ e → nx (exI-root (cong (_∙ []) ic) e)) λ (kb , pb , kbk , h₁ , a₁ , a1 , i1 , hb) →
         let sb = sh-shown (proj₂ prog-runs) pb
             lt : HR.shift kb ≺ v₂
             lt = subst (HR.shift kb ≺_) (sym ev)
                    (≺-trans {HR.shift kb} {HR.shift E} (HR.down sb se (≺-≼-≺ {kb} {c} {E} kbk cE)) (≺-ext (HR.shift E) {l} zs′))
         in rows-shown (HR.lift-vis sb tt) λ mb →
              κ ( HR.shift kb
                , subst (λ k → Ln (HR.shift kb) (out (instEmit (mark begin) k))) (inst-name {c} {y} ic) (take-out nF mb lt)
                , ≺-≼-≺ {HR.shift kb} {v₂} {y} lt (⊑-≼ vy)
                , h₁ , a₁ , a1 , i1
                , ⊑-trans hb (⊑-trans (⊑-snoc⁺ kb) (⊑-snoc⁺ (HR.shift kb))) )
      where
        outside : (Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ C0.s₁ → ⊥) → ⊥
        outside k = k λ hs → took-queued Js aH hz hs (inj₂ (kd , n′ , refl)) ly nx κ

  ep₁ : Early (p₀₀ ⊕ [ ix 1 ])
  ep₁ = early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))

  lane-first : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → FirstBegun eh (RV.Lane op Q a) (sub-at xo l)
  lane-first {Q} {a} xo l =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    subst (FirstBegun eh (RV.Lane op Q a)) (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l)
      λ x nx J wt aE iy iE κ → Sub.first a s′ oks fs es (to x) nx J wt aE iy iE λ (w , iw , wb , wE , ii) → κ (w , from iw , wb , wE , ii)

  -- A LANE KEEPS A HELD BINDER'S INSTANT from a begin it took from the
  -- binder's row to a row it leaves on under the binder's end.
  lane-keeps-shuts : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                   → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y x} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Shuts x → Nl.¬ ExI cs y
                   → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁) → instant h₁ ≡ instant h → ∀ {yb} → (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
                   → ∀ rs₁ rs₂ → Met (RV.Lane op Q a) ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → proj₂ (cnt rs₁) ≡ 0
                   → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  lane-keeps-shuts {Q} {a} xo l Js aH hz sx nx a1 i1 h1 rs₁ rs₂ mt =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.keeps-shuts a s′ oks fs es Js aH hz sx nx a1 i1 h1 rs₁ rs₂ (Alike.run to from mt)

  lane-keeps-done : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                  → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y kd n} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Nl.¬ ExI cs y
                  → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁) → instant h₁ ≡ instant h → ∀ {yb} → (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
                  → ∀ rs₁ rs₂ → Met (RV.Lane op Q a) ((rs₁ ++ rs₂) ++ [ (y , out (instEmit (mark (laneDone kd)) n)) ]) → proj₂ (cnt rs₁) ≡ 0
                  → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  lane-keeps-done {Q} {a} xo l Js aH hz nx a1 i1 h1 rs₁ rs₂ mt =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.keeps-done a s′ oks fs es Js aH hz nx a1 i1 h1 rs₁ rs₂ (Alike.run to from mt)

  -- A LANE TOOK A HELD BINDER'S INSTANT FROM ITS READER: a row it leaves
  -- on under the reader's row of the binder's end follows a begin of its
  -- name under that reader's row of an emit of the instant.
  lane-took-shuts : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                  → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y x} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ]) → Shuts x
                  → RV.Lane op Q a y (out x) → Nl.¬ ExI cs y
                  → Nl.¬ Nl.¬ Σ Pos λ yb → RV.Lane op Q a yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                       × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
  lane-took-shuts {Q} {a} xo l Js aH hz sx ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.took-shuts a s′ oks fs es Js aH hz sx (to ly) nx λ (yb , lb , rest) → κ (yb , from lb , rest)

  lane-took-done : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                 → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ j y kd n′} → (h ⊕ [ sub e₁ ]) ⊑ (y ⊕ [ sub j ])
                 → RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI cs y
                 → Nl.¬ Nl.¬ Σ Pos λ yb → RV.Lane op Q a yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y
                      × Σ Pos λ h₁ → Σ (AIE Y) λ a₁ → Ann (EnvHeld.bound eh Js) h₁ (out a₁) × instant h₁ ≡ instant h × (h₁ ⊕ [ sub e₁ ]) ⊑ (yb ⊕ [ sub j ])
  lane-took-done {Q} {a} xo l Js aH hz ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.took-done a s′ oks fs es Js aH hz (to ly) nx λ (yb , lb , rest) → κ (yb , from lb , rest)

  -- A LANE'S BEGIN IS NAMED FOR ITS INSTANT.
  lane-named : ∀ {Q a b n} (xo : RO Q (out a)) → RV.Lane op Q a b (out (instEmit (mark begin) n)) → n ≡ nameOf b
  lane-named {Q} {a} xo l = let (s′ , oks , fs , es , to , _) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.begin-named a s′ oks fs es (to l)

  -- A LANE'S `laneDone`, OUTSIDE ITS BURST AND EVERY EXEMPTION, FOLLOWS A
  -- BEGIN OF ITS NAME.
  lane-done-begun : ∀ {Q a y kd n′} (xo : RO Q (out a)) (ld : RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)))
                  → Nl.¬ Sync (sub-at xo ld) y → Nl.¬ Ex cs y
                  → Nl.¬ Nl.¬ Σ Pos λ w → RV.Lane op Q a w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
  lane-done-begun {Q} {a} {y} xo ld ns nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo ld in
    Sub.done-begun a s′ oks fs es (to ld) (subst (λ c → Nl.¬ Sync c y) (sym (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo ld)) ns) nx
      λ (w , lw , wy) → κ (w , from lw , wy)

  -- A LANE'S SHOWN ROW IS MET AT THE END OF A RUN of the lane,
  -- classically: the lane's rows are its take's past one subscription.
  lane-reach : ∀ {Q a y e} (xo : RO Q (out a)) (l : RV.Lane op Q a y e) → Visible e
             → Nl.¬ Nl.¬ Σ _ λ rs → Met (RV.Lane op Q a) (rs ++ [ (y , e) ])
  lane-reach {Q} {a} xo l v κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Reached.reach (LO.fL a) s′ (LO.Il a s′ oks) (to l) v λ (rs , run) → κ (rs , Alike.run from to run)

  -- The real flatMap's chains of lane ends.
  module CH = Chains (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
    (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
    (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂)
  module CR = Roots (ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀)) fL
    (inv-ev m (each valuesOf (connected (there (here refl)))) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂) (λ a → inv-ev m (laneˢ (g a)) (hot σ₂ ∷ hot σ₁ ∷ env₀) g₂)
    (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂)

  -- A lane's rows follow its subscription.
  sub-past : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → sub-at xo l ≺ k
  sub-past = CR.sub-before op

  -- What a lane's subscription leans on in its instant: a value of the
  -- instant before it, or a begin of the instant's name, before it and
  -- before a binder's end, in a run, uncut lane.
  SubLean : Pos → Pos → Set
  SubLean S yE = (Σ Pos λ v → Σ A λ a′ → Σ Pos λ k → σ₁ v (out (instEmit (value a′) k)) × v ≺ S × instant v ≡ instant S)
               ⊎ (Σ Pos λ q₀ → Σ A λ a₀ → Σ Pos λ w → RO q₀ (out a₀) × RV.Runs op q₀ × (∀ {y} → Nl.¬ RV.CutAt op q₀ y)
                  × RV.Lane op q₀ a₀ w (out (instEmit (mark begin) (nameOf S))) × w ≺ S × w ≺ yE)

  -- A LANE SUBSCRIBED IN A BINDER TIMER'S INSTANT, outside the exempt
  -- instants, LEANS ON IT: the lane hangs from a value of the instant, or
  -- from the end there of a lane subscribed in another instant, whose
  -- `laneDone` follows a begin of the instant, which that lane, subscribed
  -- before the instant, keeps from its first.
  sub-lean : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → Nl.¬ ExI ((p₀₀ ⊕ [ ix 1 ]) ∷ cs) (sub-at xo l)
           → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
           → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant (sub-at xo l) ≡ instant yE → instant yE ≡ cascade tm ev′ l′
           → Nl.¬ Nl.¬ SubLean (sub-at xo l) yE
  sub-lean xo l nx J wt {yE} aE iy iE = from (CR.rooted op xo l)
    where
      S = sub-at xo l

      from : CR.Rooted op S → Nl.¬ Nl.¬ SubLean S yE
      from (CR.by-value {q} x iq qS) κ =
        let (r , k , σr , qe) = ro-row x in
        κ (inj₁ (r , _ , k , σr , ≺-trans {r} {q} {S} (subst (r ≺_) (sym qe) (≺-ext r (ix 1 ∷ ix 0 ∷ []))) qS
                , trans (sym (instant-⊕ r _)) (trans (cong instant (sym qe)) iq)))
      from (CR.by-end {q₀} {a₀} {c₀} x₀ l₀ rn nc nr ic c₀S) κ =
        let (y₀ , kd , n₀ , ld₀ , y₀c₀) = lane-end-done x₀ l₀
            (c′ , lc′ , ic′ , _) = done-ends x₀ ld₀
            iy₀ : instantOf y₀ ≡ instantOf S
            iy₀ = trans (sym ic′) (trans (cong instantOf (CH.end-one op x₀ lc′ l₀)) ic)
            rc₀ : ∀ {z} → instantOf z ≡ instantOf S → rootOf z ≡ rootOf c₀
            rc₀ e = cong (λ i → i ∙ []) (trans e (sym ic))
            ns : Nl.¬ Sync (sub-at x₀ ld₀) y₀
            ns (_ , rt) = nr (trans (cong rootOf (CH.sub-one op x₀ l₀ ld₀)) (trans (sym rt) (rc₀ {y₀} iy₀)))
            nx₀ : Nl.¬ Ex cs y₀
            nx₀ ex = nx (exI-at {y = S} {y₀} (sym iy₀) (pastI (ex-exI ex)))
        in lane-done-begun x₀ ld₀ ns nx₀ λ (w , lw , wy₀) →
             let nw = lane-named x₀ lw
                 iw : instant w ≡ instant S
                 iw = trans (sym (name-eq {y₀} {w} nw)) iy₀
                 ne : Nl.¬ rootOf w ≡ rootOf (sub-at x₀ lw)
                 ne r = nr (trans (cong rootOf (CH.sub-one op x₀ l₀ lw)) (trans (sym r) (rc₀ {w} iw)))
             in lane-first x₀ lw lw (λ { (atI r) → ne r ; (pastI x) → nx (pastI (exI-at {y = S} {w} (sym iw) x)) }) J wt aE (trans iw iy) iE
                  λ (w′ , lw′ , w′w , w′E , _) →
                    κ (inj₂ (q₀ , a₀ , w′ , x₀ , rn , nc
                            , subst (λ z → RV.Lane op q₀ a₀ w′ (out (instEmit (mark begin) z))) (inst-name {y₀} {S} iy₀) lw′
                            , ≼-≺-≺ {w′} {w} {S} w′w (≺-trans {w} {y₀} {S} wy₀ (≺-trans {y₀} {c₀} {S} y₀c₀ c₀S))
                            , w′E))
