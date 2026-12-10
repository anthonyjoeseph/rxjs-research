{-# OPTIONS --guardedness #-}

-- A FLATMAP OWNS WHAT ITS SCAN OWNS of a held binder's instant, read past
-- the four connects that share its outer (`own-conn`).  A leaving row of
-- the scan lies under a source row that leaves its branch, and a reader
-- joined above that row is a reader of the branch's own world
-- (`reader-moves`): the outer's, which owns it (`own-trigger`), or the
-- lane's, which owns it (`CombFirst.lane-own-shuts`).  The branch's begin
-- comes before the binder's end, and the scan passes it on.
module simultaneous.FlatOwn where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; empty; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; instant; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv; out; end; _≺_; _≼_; at-end)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-≺-≺; ≼-trans; ≺-irrefl)
open import simultaneous.SObs using (lone; module Elaborate; Flat; Branch; outerB; laneB; closeB)
open import simultaneous.Relations using (Met)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Project using (run-prefix)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.CombRun using (comb-run)
open import simultaneous.Routed using (Held; Early; Placed; ExI; exI-ext; nameOf; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldComb using (ev; init; past; outRows; Laid; laid; ended; laid-in; lay)
open import simultaneous.FlatSim using (react-sent)
open import simultaneous.EndDrop using (sent-opens)
open import simultaneous.FlatBegun using (module CombBegun; eh-there)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done; open-mark; open-value)
open import simultaneous.CombSent using (Closing; closing-mark; closing-value)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.RealView using (join-end)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.LaneDead using (module LaneDead)
open import simultaneous.BeginRead using (module BeginRead)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.WorldInst using (w-map)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub≢last; sub-up; reader-moves)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Own; OwnD; BEx; Leaves; lv-out; lv-end; ann-hot-end; root-inst;
  fresh-adm; sandwich; binder; module Binds)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; react; combined)

-- A row below a step lies below what the step hangs on, unless it hangs
-- on the step's own row.
drop-sub : ∀ {h e₁} y₀ {l} → Nl.¬ y₀ ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ l ]) → (h ⊕ [ sub e₁ ]) ⊑ y₀
drop-sub {h} y₀ nh hz with ⊑-snoc y₀ hz
... | inj₁ h0 = h0
... | inj₂ eq = ⊥-elim (nh (subst (y₀ ⊑_) (⊕-injˡ y₀ h (sym eq)) (⊑-refl y₀)))

-- Rows sharing a root share an instant.
inst-root : ∀ {a b} → rootOf a ≡ rootOf b → instant a ≡ instant b
inst-root {_ ∙ _} {_ ∙ _} refl = refl

-- A row between two rows of one instant is of that instant.
root-mid : ∀ {a b c} → a ≺ b → b ≺ c → rootOf c ≡ rootOf a → rootOf b ≡ rootOf a
root-mid {a} {b} {c} ab bc ca = root-inst {b} {a} (sandwich {a} {b} {c} ab bc (inst-root {c} {a} ca))

-- An empty source's one row ends it where it is subscribed.
empty-row : ∀ m {Δ} (env : DenEnv Δ) q {h e} → enter (ev m (empty {A = ⊤}) env) q h e → h ≡ q ⊕ [ last ]
empty-row nothing  _ q (at-end , _) = refl
empty-row (just _) _ q (at-end , _) = refl

shuts-lv : ∀ {B} {v : IE B} → Leaves (out v) → Shuts v
shuts-lv (lv-out s) = s

vis-lv : ∀ {B} {e : _} → Leaves {B} e → Visible e
vis-lv (lv-out _) = tt
vis-lv lv-end     = tt

shuts-of : ∀ {B} {x : IE B} → Opens x → Shuts x
shuts-of o-value = s-value
shuts-of o-done  = s-done

-- A closing row opens nothing.
closing-opens : ∀ {B} {x : IE B} → Closing x → Opens x → ⊥
closing-opens cl o-value = closing-value cl
closing-opens cl o-done  = closing-mark cl (λ ()) (λ ())

-- THE TRIGGER OWNS WHAT ITS SOURCE OWNS: its visible rows are its second
-- lane's, the source, subscribed at `s₁`, and a reader of the flatMap's
-- world joined above a source row is a reader of the source's world: the
-- join lies under no hot row, the empty's end being the trigger's own.
module TrigOwn (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
               (g : GoodEnv env) (ok : Ok (Hots env) p) (ep : Early p) (eh : EnvHeld ρ env cs) (fr : Fresh eh p) where
  open Trig m ρ s env cs p g ok ep (fresh-adm eh) fr
  open Spots p

  module Ct = Cat G P cb Bk sb≺cb q₁≺cb e₁≺cb (λ y → world-after (InvAt.world I₁ y) (InvAt.real I₁ y)) (λ y → proj₂ (InvAt.pinned I₁ y))

  rw : ∀ {y e} → Leaves e → Ct.C y e → Ct.In y e
  rw (lv-out _) x = Ct.row x
  rw lv-end     x = Ct.end-row x

  rs₁ : rootOf s₁ ≡ rootOf p
  rs₁ = trans (cong rootOf eq-s₁) (rootOf-ext p (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []))

  own : OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → Own eh Ct.C p
  own od Js {h} aH {e₁} w lt {y} {e} hy ry lv x nx κ =
    od s₁ ok₁ fr₁ ep₁ Js aH w₁ lt hy (trans ry (sym rs₁)) lv y₁ nx λ (yb , xb , yby , ybh , kp) →
      κ (yb , Ct.lift xb , yby , ybh , λ r₁ r₂ mt → kp r₁ r₂ (Ct.back mt))
    where
      y₁ = rw lv x
      hv : Hots env h
      hv = ann-hot-end eh Js aH
      wj : W (Hots env) p (h ⊕ [ sub e₁ ])
      wj = join (inj₁ hv) w lt
      rp = proj₁ ok

      off : ∀ {v} → W (Hots env) p v → Nl.¬ (h ≡ v)
      off v refl = proj₂ ok hv v (⊑-inside (⊑-refl h))

      w₁₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁₁) plain-last

      -- The join lies under nothing below the empty's end.
      under-e : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ ((p ⊕ [ ix 1 ]) ⊕ [ last ]))
      under-e he = off-world rp w lt (sub-up h p (sub-up h (p ⊕ [ ix 1 ]) he sub≢last) sub≢ix)

      nh : ∀ {h′} → Hots env′ h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh (inj₁ (_ , x₀)) le = under-e (subst ((h ⊕ [ sub e₁ ]) ⊑_) (empty-row m env (p ⊕ [ ix 1 ]) (proj₁ x₀)) le)
      nh (inj₂ hv′)      le = proj₂ ok hv′ wj (⊑-inside le)

      nr : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ s₁)
      nr hs with ⊑-snoc cb hs
      ... | inj₂ eq = sub≢ix (⊕-injʳ h cb eq)
      ... | inj₁ hc with ⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc
      ...   | inj₂ eq = off wₑ (⊕-injˡ h ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)
      ...   | inj₁ he = under-e he

      w₁ : W⁼ (Hots env′) s₁ e₁
      w₁ with reader-moves (inW (InvAt.world I₁ y₁)) hy nh
      ... | inj₁ hs = ⊥-elim (nr hs)
      ... | inj₂ v  = v

own-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
            → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
            → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
              OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
            → Own eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                            ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                     p
own-trigger nothing  ρ s env cs p g ok ep eh fr od = TrigOwn.own nothing ρ s env cs p g ok ep eh fr od
own-trigger (just n) ρ s env cs p g ok ep eh fr od = TrigOwn.own (just n) ρ s env cs p g ok ep eh fr od

module OwnComb (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
                (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                           ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                (TO : Own eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) p)
                (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                          (FlatHots.p₀₀ m ρ op f s env p))
                (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (g₃; I-M; I₁; I₃; ok₀′; mq′; toM; m-rows; under; done; b-lane; b-close; outer-shown; lane-shown; module OS; module LS; module CD; close-sent; close-marks; end-free; named; done-before-end)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; fL; σ₃-lane; sub-at; shown-at)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before; σ-join; lane-end-at)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (ro-under)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-own-shuts)
  open CombBegun m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (begin-src; off-σ₁; mono-o; mono-l; tg-inj; begun-out)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (bh-lh; lane-ok; lane-reads)
  open BeginRead m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (sub-late)

  -- What a source row of the scan owes: a branch's begin of its name
  -- before it, and before the binder's end.
  Begun : Pos → Pos → Set
  Begun h q = Σ Pos λ qb → Σ Branch λ br → M qb (out (just (inj₁ (br , instEmit (mark begin) (nameOf q))))) × qb ≺ q × qb ≺ h

  postulate
    -- A LANE SUBSCRIBED UNDER A JOIN OF A BINDER'S END, its row leaving
    -- in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE
    -- END: the outer row the lane answers lies under the join too, and
    -- the outer took a begin of the instant before the end.
    own-queue : ∀ {Q a′ y x} (xo : RO Q (out a′)) (l : RV.Lane op Q a′ y (out x)) → Shuts x
              → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l → rootOf y ≡ rootOf p → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y ⊕ [ sub LS.J ])
              → Nl.¬ Nl.¬ Begun h (y ⊕ [ sub LS.J ])

    -- A LANE ENDING THE LANES, ITS `laneDone` UNDER A JOIN OF A BINDER'S
    -- END in the flatMap's own instant, LEAVES THE SOURCE'S END FOLLOWING
    -- A BRANCH'S BEGIN BEFORE THE END: the lane was subscribed under the
    -- join (`own-queue`), or its `laneDone` owns its begin
    -- (`lane-own-done`), which the source shows before the `laneDone`
    -- (`lane-shown`), shown before the source's end where that end is
    -- unexempt (`lane-before-end`).
    own-lane-done : ∀ {Q a′ w₀ kd n} (xo : RO Q (out a′)) → RV.Runs op Q → RV.Lane op Q a′ (w₀ ⊕ [ ix 0 ]) (out (instEmit (mark (laneDone kd)) n))
                  → σ₃ (w₀ ⊕ [ last ]) end
                  → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                  → (h ⊕ [ sub e₁ ]) ⊑ w₀ → ∀ {q} → (w₀ ⊕ [ last ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q

    -- A BRANCH'S BEGIN BEFORE A BINDER'S END, ahead of a source row under
    -- a join of that end, NEVER FINDS THE SCAN SPENT in the flatMap's own
    -- instant.
    own-spent : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → ∀ r₁ {qb br rest q e₀} → qb ≺ h → (q , e₀) ∈ rest → (h ⊕ [ sub e₁ ]) ⊑ q
              → Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) (Flat.at (proj₁ (past op init r₁))))))) ∷ rest)
              → Flat.spent (proj₁ (past op init r₁)) ≡ true → rootOf qb ≡ rootOf p → ⊥

    -- THE SCAN'S COUNT NEVER FALLS TO NOTHING past a begin before a
    -- binder's end and ahead of a row leaving under a join of that end,
    -- in the flatMap's own instant.  `CombDrop.shut` exempts that instant.
    -- DEAD ROUTE: exempting the subscription's instant in `Own` itself.
    --   It only moves this to the lane level, where a lane program
    --   subscribed in the instant a binder ends there is a real run.
    -- DEAD ROUTE: narrowing the shut's exemption to the subscription's
    --   burst.  Its dead ends read the whole instant (`exI-root`).
    -- DEAD ROUTE: re-running the shut on the binder's rows past the
    --   subscription's burst.  Its zero branch needs only the source
    --   rows' bursts, but its re-begin branch reaches the trigger's and
    --   lanes' rows of the instant through `Held.shut`, which exempts
    --   their subscription's whole instant.
    kept-own : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → ∀ {yb} → yb ≺ h
             → ∀ {rx} → Met M rx → ∀ r₁ r₂ → outRows op init rx ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
             → (yb , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → (y , e) ∈ r₂ → ⊥

  hot-M : ∀ {h} → Hots env h → Hots env′ h
  hot-M hv = inj₂ (inj₂ (inj₂ (inj₂ hv)))

  -- A source row of the scan lies under no binder's row.
  off-M : ∀ {q e₀} → M q e₀ → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Nl.¬ q ⊑ h
  off-M mq Js aH le = proj₂ ok₃ (hot-M (ann-hot-end eh Js aH)) (InvAt.world I-M mq) (⊑-inside le)

  -- The scan's own subscription lies under no join of a reader of the
  -- flatMap's world: the join would lead the flatMap, or lie under a
  -- binder's end.
  off-P : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
        → ∀ zs → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ (P ⊕ zs)
  off-P Js {h} aH {e₁} w lt zs hz with ⊑-cmp (h ⊕ [ sub e₁ ]) P hz (zs , refl)
  ... | inj₁ hP = off-world (proj₁ ok) w lt (sub-up h p (sub-up h c (sub-up h p₀ (sub-up h p₀₀ hP sub≢ix) sub≢ix) sub≢ix) sub≢ix)
  ... | inj₂ Ph with ⊑-snoc h Ph
  ...   | inj₂ eq  = sub≢ix (sym (⊕-injʳ p₀₀ h eq))
  ...   | inj₁ Ph′ = proj₂ ok (ann-hot-end eh Js aH) (step here⁼ plain-ix)
                       (⊑-inside (⊑-trans {c} (⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))) Ph′))

  -- The outer's end lies under no binder's end.
  off-end : ∀ {w} → σ₁ w end → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-end xw J aE wE = proj₂ (ok-step c ok₀′) (inj₂ (ann-hot-end eh J aE)) (InvAt.world I₁ (proj₁ xw)) (⊑-inside wE)

  -- The lanes' end lies under no binder's end.
  off-σ₃-end : ∀ {w} → σ₃ w end → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-σ₃-end xw J aE wE = proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ (ann-hot-end eh J aE)))) (InvAt.world I₃ (proj₁ xw)) (⊑-inside wE)

  -- A join over a row read one `sub` below `y`, at no binder's end, lies
  -- over `y`.
  join-over : ∀ {h e₁} y {s′ q} → Nl.¬ y ⊑ h → (h ⊕ [ sub e₁ ]) ⊑ q → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ y
  join-over {h} {e₁} y {s′} nh hz yq with ⊑-cmp (h ⊕ [ sub e₁ ]) (y ⊕ [ sub s′ ]) hz yq
  ... | inj₁ a = drop-sub y nh a
  ... | inj₂ b with ⊑-snoc h b
  ...   | inj₁ r  = ⊥-elim (nh (⊑-trans {y} (⊑-snoc⁺ y) r))
  ...   | inj₂ eq = drop-sub y nh (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym eq) (⊑-refl (h ⊕ [ sub e₁ ])))

  -- THE SCAN'S SOURCE, ENDING UNDER A READING OF THE OUTER'S END UNDER A
  -- JOIN OF A BINDER'S END in the flatMap's own instant, FOLLOWS A
  -- BRANCH'S BEGIN BEFORE THE END: the join lies over the outer's end,
  -- which the trigger owns; the closer's `outerDone`, before the source's
  -- end, shows the outer's begin.
  outer-end-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                  → ∀ {y s′ q} → σ₁ y end → (y ⊕ [ sub s′ ]) ⊑ q → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end
                  → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  outer-end-begun Js {h} aH {e₁} w lt {y} {s′} {q} ry sq hz rq mq nx κ =
    let yq : y ⊑ q
        yq = ⊑-trans {y} (⊑-snoc⁺ y) sq
        ry′ : rootOf y ≡ rootOf p
        ry′ = trans (sym (rootOf-ext y (proj₁ yq))) (trans (cong rootOf (sym (proj₂ yq))) rq)
    in TO Js aH w lt (join-over y (off-end ry Js aH) hz sq) ry′ lv-end (proj₁ ry)
         (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym (proj₂ yq)) (exI-ext (proj₁ yq) e)))
         λ (yb , tb , yby , ybh , _) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y)))
        σyb = tb , λ {c″} ce → ≼-trans {yb} {y} {c″} (≺→≼ {yb} {y} yby) (proj₂ ry ce)
    in [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hz))
       , (λ nn → nn λ (z , n , mz , zq) →
           let (z₁ , w₂ , σz₁ , zeq) = close-sent mz
               bz : (yb ⊕ [ sub OS.J ]) ≼ z
               bz = subst ((yb ⊕ [ sub OS.J ]) ≼_) (sym zeq)
                      (≺→≼ {yb ⊕ [ sub OS.J ]} {z₁ ⊕ [ sub w₂ ]} (CD.before-done σyb (proj₁ σz₁) (n , refl) OS.J w₂))
           in outer-shown σyb (mq′ mz) bz λ (_ , _ , mo , _ , _ , pn) →
           κ ( yb ⊕ [ sub OS.J ] , outerB
             , subst (λ x → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) x))))) (sym (nameOf-rl yq)) (shown-at (toM mo) (pn refl))
             , ≼-≺-≺ {yb ⊕ [ sub OS.J ]} {z} {q} bz zq , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH))) ]′
       (done-before-end mq)

  -- THE CLOSER'S READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the closer ends under the outer's end.
  own-close-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → ∀ {c′ w′} → σ₂ c′ end → ∀ zs → (h ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-close-end Js aH w lt {c′} σc zs hz rq mq nx =
    let (y , ry , yc) = CD.end-under (proj₁ σc)
    in outer-end-begun Js aH w lt ry (⊑-trans {y ⊕ [ sub CD.s₁ ]} yc (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl))) hz rq mq nx

  -- THE LANES' READER, ENDING THE SCAN'S SOURCE UNDER A JOIN OF A
  -- BINDER'S END in the flatMap's own instant, FOLLOWS A BRANCH'S BEGIN
  -- BEFORE THE END: the lanes end at the outer's reading, under its end,
  -- or at a lane's end, beside its `laneDone`.
  own-lanes-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
                → ∀ {c′ w′} → σ₃ c′ end → ∀ zs → (h ⊕ [ sub e₁ ]) ⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)
                → rootOf ((c′ ⊕ [ sub w′ ]) ⊕ zs) ≡ rootOf p → M ((c′ ⊕ [ sub w′ ]) ⊕ zs) end
                → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) ((c′ ⊕ [ sub w′ ]) ⊕ zs) → Nl.¬ Nl.¬ Begun h ((c′ ⊕ [ sub w′ ]) ⊕ zs)
  own-lanes-end Js {h} aH {e₁} w lt {c′} {w′} σc zs hz rq mq nx with join-end op fL RO (σ-join σc)
  ... | inj₁ oe = λ κ →
        [ (λ (us , eq) → off-P Js aH w lt us (subst ((h ⊕ [ sub e₁ ]) ⊑_) eq hz))
        , (λ nn → nn λ (z , n , mz , _) →
            let (z₁ , _ , σz₁ , _) = close-sent mz
                (y , ry , _) = CD.done-under (proj₁ σz₁) (n , refl)
            in outer-end-begun Js aH w lt ry (subst (_⊑ ((c′ ⊕ [ sub w′ ]) ⊕ zs)) (proj₂ (ro-under ry oe)) (⊑-trans {c′} (⊑-snoc⁺ c′) (zs , refl)))
                 hz rq mq nx κ) ]′
        (done-before-end mq)
  ... | inj₂ (_ , _ , xo , rn , l , _) with lane-end-at xo l
  ...   | w₀ , kd , n , ld , refl =
          own-lane-done xo rn ld σc Js aH w lt
            (sub-up h w₀ (join-over (w₀ ⊕ [ last ]) (off-σ₃-end σc Js aH) hz (zs , refl)) sub≢last)
            (⊑-trans {w₀ ⊕ [ last ]} (⊑-snoc⁺ (w₀ ⊕ [ last ])) (zs , refl)) rq mq nx

  -- THE SCAN'S SOURCE, ENDING UNDER A JOIN OF A BINDER'S END in the
  -- flatMap's own instant, FOLLOWS A BRANCH'S BEGIN BEFORE THE END: it
  -- ends past the lanes' or the closer's end, never under its own
  -- subscription.
  own-src-end : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → ∀ {q} → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p → M q end → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q
              → Nl.¬ Nl.¬ Begun h q
  own-src-end Js aH w lt hz rq mq nx with m-rows mq tt
  ... | under {zs}                        = ⊥-elim (off-P Js aH w lt zs hz)
  ... | done {zs = zs} (b-lane σc)  = own-lanes-end Js aH w lt σc zs hz rq mq nx
  ... | done {zs = zs} (b-close σc) = own-close-end Js aH w lt σc zs hz rq mq nx

  -- A lane row lies under no binder's end.
  off-lane : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → Nl.¬ k ⊑ h
  off-lane xo l Js aH le = proj₂ (lane-ok xo l) (bh-lh (binder Γ BR Js (end , ann-proper (EnvHeld.bound eh Js) aH tt)))
                             (w-map bh-lh (lane-reads xo l)) (⊑-inside le)

  p⊑ : p ⊑ (p₀₀ ⊕ [ ix 1 ])
  p⊑ = ⊑-trans {p} (⊑-snoc⁺ p) (⊑-trans {c} (⊑-snoc⁺ c) (⊑-trans {p₀} (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀)))

  -- AN OUTER ROW LEAVING UNDER A JOIN OF A BINDER'S END IS THE OUTER'S
  -- COMPLETION, which the trigger owns; the source shows the outer's
  -- begin.
  outer-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
              → ∀ {y₀ x₀ x′} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub OS.J ]) → rootOf (y₀ ⊕ [ sub OS.J ]) ≡ rootOf p
              → σ₁ y₀ (out x₀) → M (y₀ ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , x′))))
              → Leaves {A} (out x₀) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub OS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub OS.J ])
  outer-begun Js {h} aH w lt {y₀} hz rq σy₀ mq lv nx κ =
    TO Js aH w lt (drop-sub y₀ (off-σ₁ σy₀ Js aH) hz) (trans (sym (rootOf-ext y₀ [ sub OS.J ])) rq) lv (proj₁ σy₀)
      (λ e → nx (exI-ext [ sub OS.J ] e)) λ (yb , tb , yby₀ , ybh , _) →
    let σyb : σ₁ yb (out (instEmit (mark begin) (nameOf y₀)))
        σyb = tb , λ {c′} ce → ≼-trans {yb} {y₀} {c′} (≺→≼ {yb} {y₀} yby₀) (proj₂ σy₀ ce)
    in outer-shown σyb (mq′ mq) (mono-o σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
    κ ( yb ⊕ [ sub OS.J ] , outerB
      , subst (λ z → M (yb ⊕ [ sub OS.J ]) (out (just (inj₁ (outerB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
      , OS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-σ₁ σyb Js aH))

  -- A LANE ROW LEAVING UNDER A JOIN OF A BINDER'S END FOLLOWS ITS LANE'S
  -- BEGIN, which the lane owns and the source shows, or its lane is
  -- subscribed under the join.
  lane-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
             → ∀ {y₀ x} → (h ⊕ [ sub e₁ ]) ⊑ (y₀ ⊕ [ sub LS.J ]) → rootOf (y₀ ⊕ [ sub LS.J ]) ≡ rootOf p
             → σ₃ y₀ (out x) → M (y₀ ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x)))) → Shuts x
             → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) (y₀ ⊕ [ sub LS.J ]) → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
  lane-begun Js {h} aH {e₁} w lt {y₀} {x} hz rq σy₀ mq sx nx =
    let (Q , a , xo , rn , l , nc) = σ₃-lane σy₀
        hz₀ = drop-sub y₀ (off-lane xo l Js aH) hz
        ry₀ : rootOf y₀ ≡ rootOf p
        ry₀ = trans (sym (rootOf-ext y₀ [ sub LS.J ])) rq
        nh : ∀ {h′} → BH h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
        nh = λ b le → proj₂ ok (bh-env b) (join (inj₁ (ann-hot-end eh Js aH)) w lt) (⊑-inside le)
    in go xo rn l nc hz₀ ry₀ (reader-moves (inW (lane-reads xo l)) hz₀ nh)
    where
      nx₀ : Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y₀
      nx₀ e = nx (exI-ext [ sub LS.J ] e)

      go : ∀ {Q a} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a y₀ (out x)) → Nl.¬ RV.CutAt op Q y₀
         → (h ⊕ [ sub e₁ ]) ⊑ y₀ → rootOf y₀ ≡ rootOf p
         → (h ⊕ [ sub e₁ ]) ⊑ sub-at xo l ⊎ W⁼ BH (sub-at xo l) e₁ → Nl.¬ Nl.¬ Begun h (y₀ ⊕ [ sub LS.J ])
      go xo rn l nc hz₀ ry₀ (inj₁ hq) = own-queue xo l sx Js aH w lt hq ry₀ nx
      go xo rn l nc hz₀ ry₀ (inj₂ w′) κ =
        lane-own-shuts xo l Js aH w′ lt hz₀ ry-sub sx l nx₀ λ (yb , lb , yby₀ , ybh , _) →
        let σyb = σ₃-before xo rn lb nc yby₀ σy₀ (λ ()) in
        lane-shown σyb (mq′ mq) (mono-l σyb σy₀ (≺→≼ {yb} {y₀} yby₀)) λ (_ , _ , mo , _ , _ , pn) →
        κ ( yb ⊕ [ sub LS.J ] , laneB
          , subst (λ z → M (yb ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , instEmit (mark begin) z))))) (sym (nameOf-rl (⊑-snoc⁺ y₀))) (shown-at (toM mo) (pn refl))
          , LS.mono σyb σy₀ yby₀ , past-sub (⊑-snoc⁺ yb) (≺→≼ {yb} {h} ybh) (off-lane xo lb Js aH))
        where
          ps : p ≺ sub-at xo l
          ps = ≼-≺-≺ {p} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} (⊑-≼ p⊑) (sub-late xo l)
          sy : sub-at xo l ≺ y₀
          sy = world-after (lane-reads xo l) (Lawful.real L₃ σy₀)
          ry-sub : rootOf y₀ ≡ rootOf (sub-at xo l)
          ry-sub = trans ry₀ (sym (root-mid {p} {sub-at xo l} {y₀} ps sy ry₀))

  -- A SOURCE ROW THE SCAN LEAVES ON, UNDER A JOIN OF A BINDER'S END,
  -- FOLLOWS A BRANCH'S BEGIN OF ITS NAME before the end: its branch took
  -- one.
  m-begun : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
          → ∀ {q b x′} → (h ⊕ [ sub e₁ ]) ⊑ q → rootOf q ≡ rootOf p
          → M q (out (just (inj₁ (b , x′)))) → Opens x′ → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) q → Nl.¬ Nl.¬ Begun h q
  m-begun Js aH w lt {b = outerB} hz rq mq o-value nx with OS.split (mq′ mq)
  ... | _ , ex , _ , refl , _ , _ = ⊥-elim (open-value (tg-inj ex))
  m-begun Js aH w lt {b = outerB} hz rq mq o-done nx with OS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with open-mark {A} {B} (tg-inj ex) (λ ())
  ...   | refl = outer-begun Js aH w lt hz rq σy₀ mq (lv-out s-done) nx
  m-begun Js aH w lt {b = laneB} hz rq mq ox nx with LS.split (mq′ mq)
  ... | _ , ex , y₀ , refl , σy₀ , _ with tg-inj ex
  ...   | refl = lane-begun Js aH w lt hz rq σy₀ mq (shuts-of ox) nx
  m-begun Js aH w lt {b = closeB} hz rq mq ox nx with close-sent mq
  ... | _ , _ , σc , _ = ⊥-elim (closing-opens (close-marks σc) ox)

  -- A BRANCH'S BEGIN BEFORE A SOURCE ROW OVER A LEAVING ROW IS PASSED ON:
  -- the scan sends it, or is spent at its instant.
  scan-own : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
           → ∀ {y e} → rootOf y ≡ rootOf p
           → ∀ rx₁ {q e₀ rx₂} → Met M (rx₁ ++ (q , e₀) ∷ rx₂) → M q e₀ → (h ⊕ [ sub e₁ ]) ⊑ q → q ⊑ y
           → (y , e) ∈ outRows op init (rx₁ ++ (q , e₀) ∷ rx₂)
           → Begun h q → Nl.¬ Nl.¬ Σ Pos λ yb → scanned yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × yb ≺ h
  scan-own Js {h} aH {e₁} w lt {y} {e} ry rx₁ {q} {e₀} {rx₂} mx mq hq qy yi (qb , br , mqb , qbq , qbh) κ
    with run-catch rx₁ mx mqb tt tt qbq
  ... | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mx (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mqb
  ...   | refl = pick (begun-out br n st)
    where
      n  = nameOf q
      st = proj₁ (past op init r₁)
      eb = out (just (inj₁ (br , instEmit (mark begin) n)))
      tl = r₂ ++ (q , e₀) ∷ rx₂

      mx′ : Met M (r₁ ++ (qb , eb) ∷ tl)
      mx′ = subst (Met M) (++-assoc r₁ ((qb , eb) ∷ r₂) ((q , e₀) ∷ rx₂)) mx

      mt₁ : Met M (r₁ ++ (qb , eb) ∷ [])
      mt₁ = run-prefix (r₁ ++ (qb , eb) ∷ []) (subst (Met M) (sym (++-assoc r₁ [ (qb , eb) ] tl)) mx′)

      noend : ∀ {c′} → (c′ , end) ∈ r₁ → ⊥
      noend = end-free r₁ mx′

      rows : outRows op init (r₁ ++ (qb , eb) ∷ []) ≡ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
      rows = trans (outRows-++ op init r₁ ((qb , eb) ∷ []) noend)
                   (cong (outRows op init r₁ ++_) (++-identityʳ (lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n))))))))

      sh : ∀ {v′ x′} → (v′ , out x′) ∈ outRows op init r₁ ++ lay qb 0 (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))))
         → scanned v′ (out x′)
      sh i = proj₁ (run-row∈ (comb-in m op src env′ P g₃ ok₃ mt₁) (subst (_ ∈_) (sym rows) i))

      qb-apart : Nl.¬ qb ⊑ q
      qb-apart ([] , refl)    = ≺-irrefl {qb} (subst (qb ≺_) (⊕-identityʳ qb) qbq)
      qb-apart (_ ∷ _ , refl) = InvAt.flat I-M mqb mq

      iqy : rootOf y ≡ rootOf q
      iqy = trans (cong rootOf (proj₂ qy)) (rootOf-ext q (proj₁ qy))

      pick : (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (react op (past op init r₁) (just (inj₁ (br , instEmit (mark begin) n)))) ≡ instEmit (mark begin) n ∷ [])
           → ⊥
      pick (inj₂ eo) =
        κ ( v
          , subst (λ z → scanned v (out (instEmit (mark begin) z))) (sym (nameOf-rl qy))
              (sh (∈-++⁺ʳ (outRows op init r₁) (subst (λ zs → (v , out (instEmit (mark begin) n)) ∈ lay qb 0 zs) (sym eo) (here refl))))
          , ≺-≼-≺ {v} {q} {y} (past-sub {qb} {v} {q} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {q} qbq) qb-apart) (⊑-≼ qy)
          , past-sub {qb} {v} {h} (ix 1 ∷ ix 0 ∷ [] , refl) (≺→≼ {qb} {h} qbh) (off-M mqb Js aH))
        where
          v = qb ⊕ (ix 1 ∷ ix 0 ∷ [])
      pick (inj₁ (na , sp)) =
        own-spent Js aH w lt r₁ qbh (∈-++⁺ʳ r₂ (here refl)) hq
          (subst (λ z → Met M (r₁ ++ (qb , out (just (inj₁ (br , instEmit (mark begin) z)))) ∷ tl)) na mx′) sp
          (trans (root-inst {qb} {q} (name-eq {qb} {q} (sym (named mqb)))) (trans (sym iqy) ry))

  -- What the scan leaves on, it left on under a source row.
  own-at : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁} → W⁼ (Hots env) p e₁ → e₁ ≺ h
         → ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
         → ∀ {rx} → Met M rx → (y , e) ∈ outRows op init rx → Laid op init rx y e
         → Nl.¬ Nl.¬ Σ Pos λ yb → scanned yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × yb ≺ h
  own-at Js {h} aH {e₁} w lt hy ry lv nx mx yi (laid rx₁ {q} {x₁} rx₂ {j} refl vi) =
    let (b , x′ , ex₁ , ox) = sent-opens (react-sent op (past op init rx₁) x₁ vi) (shuts-lv lv)
        mq₀ = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl)))
        mq  = subst (λ z → M q (out z)) ex₁ mq₀
        hz  = sub-up h q (sub-up h (q ⊕ [ ix 1 ]) (subst ((h ⊕ [ sub e₁ ]) ⊑_) (sym (⊕-assoc q [ ix 1 ] [ ix j ])) hy) (λ ())) (λ ())
        rq  = trans (sym (rootOf-ext q (ix 1 ∷ ix j ∷ []))) ry
    in λ κ → m-begun Js aH w lt hz rq mq ox (λ e → nx (exI-ext (ix 1 ∷ ix j ∷ []) e)) λ bg →
       scan-own Js aH w lt ry rx₁ mx mq₀ hz (ix 1 ∷ ix j ∷ [] , refl) yi bg κ
  own-at Js aH w lt hy ry lv nx mx yi (ended rx₁ {q} rx₂ refl) κ =
    let mq = proj₁ (run-row∈ mx (∈-++⁺ʳ rx₁ (here refl))) in
    own-src-end Js aH w lt hy ry mq nx λ bg → scan-own Js aH w lt ry rx₁ mx mq hy (⊑-refl q) yi bg κ

  own-comb : Own eh scanned p
  own-comb Js {h} aH {e₁} w lt {y} {e} hy ry lv x nx κ =
    Reached.reach (ev m (combined op tk) env′) P (inv-ev m (combined op tk) env′ g₃ P ok₃) x (vis-lv lv) λ (rs , mt) →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
        let yi = subst ((y , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl))) in
        own-at Js aH w lt hy ry lv nx mx yi (laid-in op init rx yi) λ (yb , sb , yby , ybh) →
          κ (yb , sb , yby , ybh , keep ybh)
    where
      keep : ∀ {yb} → yb ≺ h → ∀ rs₁ rs₂ → Met scanned ((rs₁ ++ rs₂) ++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0
           → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
      keep ybh rs₁ rs₂ mt zc bi =
        comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
          kept-own Js aH w lt hy ry lv ybh mx rs₁ ((rs₂ ++ [ (y , e) ]) ++ ext) (eq′ {rx} ext eq) zc bi (∈-++⁺ˡ (∈-++⁺ʳ rs₂ (here refl)))
        where
          eq′ : ∀ {rx} ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx → outRows op init rx ≡ rs₁ ++ ((rs₂ ++ [ (y , e) ]) ++ ext)
          eq′ ext eq = trans (sym eq) (trans (cong (_++ ext) (++-assoc rs₁ rs₂ [ (y , e) ])) (++-assoc rs₁ (rs₂ ++ [ (y , e) ]) ext))
