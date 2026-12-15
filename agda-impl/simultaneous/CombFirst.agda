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
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T; not)
open import Data.List.Properties using (∷ʳ-injectiveʳ; ++-assoc; ∷-injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁻)
open import Data.List.Relation.Unary.All using (_∷_)

open import Tree using (Obs; FlatOp; connected; empty)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; instant; cascade; fired; _▸_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; hot; enter; out; end; skip; pin; at-end; _≺_; _≼_; Ev)
open import denotation.Laws.Modulus using (≼-split; ≺→≼; ≼-refl; ≺-trans; ≺-ext; ≼-≺-≺; ≺-≼-≺; ≼-trans)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ok-step; InvAt; W; ⊑-snoc⁺; ⊑-inside; ⊑-trans; _⊑_; ⊑-refl; ⊑-≼)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Truth using (instant-⊕; instant-⊑)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin; laneDone; value; valuesOf)
open import simultaneous.Routed using (exI-ext; exI-root; cnt; Held; Early; Placed; ExI; atI; pastI; Sync; Ex; ex-exI; nameOf)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh; FirstBegun; Own; OwnH; HeldRow; Begins; Before; shown-ext; before-up;
  before-grow; EarlyFor; early-sub; Leaves; BEx; lv-out; lv-end; Ann; ann-hot-end; End;
  end-hot; ev-undone; eh-u; exI-at; Bound; Rows; Outside)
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
open import simultaneous.LiveRuns using (pre-noend)
open import simultaneous.Counts using (module Alike; Shuts; s-value; s-done; shuts-carried)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.Relations using (Met; values)
open import denotation.Read using (Visible)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.LastBegin using (kept-last)
open import simultaneous.Shut using (r₀)
open import simultaneous.TimerFirst using (name-eq; inst-name)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldBase using (module Binds; UnlistedAt; Listed; listed-≼; KeptTo)
open import denotation.Laws.Modulus using (≺-irrefl)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Laws.Worlds using (W⁼; ⊕-injˡ; ⊕-injʳ; ⊑-snoc; ⊑-cmp; step; join; inW; plain-ix; plain-last) renaming (here to here⁼)
open import simultaneous.ReaderMoves using (reader-moves; off-world; sub-up; sub≢ix; sub≢last)
open import simultaneous.WorldInst using (w-map⁼)
open import denotation.Laws.BoundedInv using (end-uniq)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; undone; count; each; laneˢ)

-- An empty source's one row ends it where it is subscribed.
empty-row : ∀ m {Δ} (env : DenEnv Δ) q {h e} → enter (ev m (empty {A = ⊤}) env) q h e → h ≡ q ⊕ [ last ]
empty-row nothing  _ q (at-end , _) = refl
empty-row (just _) _ q (at-end , _) = refl

-- A row moved by `sh`.
mv : ∀ {X : Set} → (Pos → Pos) → Pos × Ev X → Pos × Ev X
mv sh r = sh (proj₁ r) , proj₂ r

-- Moving rows moves no value.
values-mv : ∀ {X : Set} (sh : Pos → Pos) (rs : List (Pos × Ev X)) → values (L.map (mv sh) rs) ≡ values rs
values-mv sh []                  = refl
values-mv sh ((_ , out x) ∷ rs)  = cong (x ∷_) (values-mv sh rs)
values-mv sh ((_ , end) ∷ rs)    = values-mv sh rs
values-mv sh ((_ , skip) ∷ rs)   = values-mv sh rs
values-mv sh ((_ , pin _) ∷ rs)  = values-mv sh rs

-- A list mapped onto two parts is two parts, mapped.
map-split : ∀ {X Y : Set} (f : X → Y) xs ys zs → L.map f xs ≡ ys ++ zs
          → Σ (List X) λ xs₁ → Σ (List X) λ xs₂ → xs ≡ xs₁ ++ xs₂ × L.map f xs₁ ≡ ys × L.map f xs₂ ≡ zs
map-split f xs       []       zs eq = [] , xs , refl , refl , eq
map-split f []       (_ ∷ _)  zs ()
map-split f (x ∷ xs) (y ∷ ys) zs eq with ∷-injective eq
... | refl , eq′ with map-split f xs ys zs eq′
...   | xs₁ , xs₂ , refl , refl , e₂ = x ∷ xs₁ , xs₂ , refl , refl , e₂

-- A RUN MOVED ROW BY ROW, CUT AT A ROW OF ITS FIRST PART AND AT ITS LAST
-- ROW, IS ITS SOURCE'S, CUT THE SAME WAY.
unmove : ∀ {X : Set} (sh : Pos → Pos) (rs : List (Pos × Ev X)) qs₁ qs₂ {y x yb e}
       → (qs₁ ++ qs₂) ++ [ (y , out x) ] ≡ L.map (mv sh) rs → (yb , e) ∈ qs₁
       → Σ (List (Pos × Ev X)) λ ps₁ → Σ (List (Pos × Ev X)) λ ps₂ → Σ Pos λ k₀ → Σ Pos λ kb
         → rs ≡ (ps₁ ++ ps₂) ++ [ (k₀ , out x) ] × qs₁ ≡ L.map (mv sh) ps₁ × (kb , e) ∈ ps₁ × y ≡ sh k₀ × yb ≡ sh kb
unmove sh rs qs₁ qs₂ eq i with map-split (mv sh) rs (qs₁ ++ qs₂) _ (sym eq)
... | ps₁₂ , (k₀ , e₀) ∷ [] , refl , m₁₂ , refl with map-split (mv sh) ps₁₂ qs₁ qs₂ m₁₂
...   | ps₁ , ps₂ , refl , refl , refl with ∈-map⁻ (mv sh) i
...     | (kb , _) , ib , refl = ps₁ , ps₂ , k₀ , kb , refl , refl , ib , refl , refl
unmove sh rs qs₁ qs₂ eq i | _ , [] , _ , _ , ()
unmove sh rs qs₁ qs₂ eq i | _ , _ ∷ _ ∷ _ , _ , _ , ()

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
    open LO.Share a s′ oks fs es using (tS; Lt; Q) renaming (P to Pₛ)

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
    -- BEGIN OF ITS NAME KEPT TO IT: the run met up to it holds a route of
    -- its name, from the last begin of the name (`kept-last`).
    done-kept : ∀ {y kd n′} → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ Sync s′ y → Nl.¬ Ex cs y
              → Nl.¬ Nl.¬ Σ Pos λ w → Ln w (out (instEmit (mark begin) (nameOf y))) × w ≺ y × KeptTo Ln w y (out (instEmit (mark (laneDone kd)) n′))
    done-kept {y} x ns nx κ = Reached.reach (LO.fL a) s′ (LO.Il a s′ oks) x tt λ (rs , run) →
      let (_ , eq) = LI.done-sub a s′ oks fs es rs run ns nx
          (w , i , kp) = kept-last (λ x₁ _ y₁ _ → InvAt.func (LO.Il a s′ oks) x₁ y₁) run eq
      in κ (w , proj₁ (run-row run (∈-++⁺ˡ i)) , run-before rs run i , kp)

    -- A program row shows one `sub` up, in the merge.
    shift-≼ : ∀ {w k e e′} → Sh w e → Sh k e′ → w ≼ k → HR.shift w ≼ HR.shift k
    shift-≼ {w} {k} sw sk wk = [ (λ lt → ≺→≼ {HR.shift w} {HR.shift k} (HR.down sw sk lt)) , (λ eq → subst (λ z → HR.shift w ≼ HR.shift z) eq (≼-refl {HR.shift w})) ]′ (≼-split {w} {k} wk)

    -- No program row lies over a hot row, a binder's end among them.
    off-hot : ∀ {w e} → Prog C0.s₁ w e → ∀ {u} → Hots env u → Nl.¬ w ⊑ u
    off-hot pw uh wE = proj₂ (proj₁ (proj₂ (runs-at (proj₂ prog-runs)))) (inj₂ (inj₂ (inj₂ (inj₂ uh)))) (InvAt.world I₁ pw) (⊑-inside wE)

    off : ∀ {w e} → Prog C0.s₁ w e → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
    off pw J aE = off-hot pw (ann-hot-end eh J aE)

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

    -- A BEGIN OF THE LANE LIES UNDER NO POSITION LISTED FOR IT: it is its
    -- program's, one `sub` up, and what is listed for the lane is listed
    -- for the program, subscribed under it.
    unlisted : UnlistedAt eh Ln s′
    unlisted {b} {n} x {k} L kb =
      [ (λ rd → at (proj₁ (HR.src-vis (proj₁ rd) tt)) (proj₁ (proj₂ (HR.src-vis (proj₁ rd) tt)))
                   (proj₁ (proj₂ (proj₂ (HR.src-vis (proj₁ rd) tt)))))
      , (λ (sv , _) → begin-moves {B} n sv) ]′ (rows-vis (proj₁ (take-in x)))
      where
        s⊑P : s′ ⊑ Pₛ
        s⊑P = ⊑-trans (⊑-snoc⁺ s′ {ix 0}) (⊑-snoc⁺ (s′ ⊕ [ ix 0 ]) {ix 1})
        s⊑Q : s′ ⊑ Q
        s⊑Q = ⊑-trans (⊑-trans s⊑P (⊑-snoc⁺ Pₛ {ix 0})) (⊑-snoc⁺ (Pₛ ⊕ [ ix 0 ]) {ix 1})
        s⊑s₁ : s′ ⊑ C0.s₁
        s⊑s₁ = ⊑-trans (⊑-trans (⊑-trans (⊑-trans s⊑P (⊑-snoc⁺ Pₛ {ix 1})) (⊑-snoc⁺ (Pₛ ⊕ [ ix 1 ]) {last}))
                                (⊑-snoc⁺ ((Pₛ ⊕ [ ix 1 ]) ⊕ [ last ]) {sub SP.sb}))
                      (⊑-snoc⁺ SP.cb {ix 1})
        lst : Listed (eh₄ {tS}) C0.s₁ k
        lst = [ inj₁ , (λ (ks , nh) → inj₂ (⊑-trans ks s⊑s₁ , λ {X} → nh {X})) ]′ L
        at : ∀ k₀ → b ≡ HR.shift k₀ → Sh k₀ (out (instEmit (mark begin) n)) → ⊥
        at k₀ eb sk₀ with ⊑-snoc k₀ (subst (k ⊑_) eb kb)
        ... | inj₁ kk₀ =
          IH.unlisted (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁
            (proj₁ (proj₂ (runs-at (proj₂ prog-runs)))) (proj₂ (proj₂ (runs-at (proj₂ prog-runs)))) (proj₁ (runs-at (proj₂ prog-runs)))
            (sh-vis (proj₂ prog-runs) sk₀) lst kk₀
        ... | inj₂ k≡ = ≺-irrefl {k} (≼-≺-≺ {k} {Q} {k} (≼-trans {k} {s′} {Q} (listed-≼ eh fs L) (⊑-≼ s⊑Q))
                                    (subst (Q ≺_) (sym k≡) (≺-trans {Q} {k₀} {k₀ ⊕ [ sub z ]} (sh-aft sk₀) (≺-ext k₀ []))))

    -- A RUN OF THE TAKE UP TO A ROW IT SHUTS ON IS ITS MERGE'S: read
    -- back, it is the merge's run, or one cut at a failing value, which
    -- ends in that value or an end, neither a row the take shuts on.
    run-take : ∀ rs {y x} → Met Ln (rs ++ [ (y , out x) ]) → Shuts x → Met Mg (rs ++ [ (y , out x) ])
    run-take rs {y} {x} mt sx =
      [ proj₁ , (λ ct → ⊥-elim (cut-off ct)) ]′
        (TB.back TB.c-none (subst (λ d → Met (enter d s′) (rs ++ [ (y , out x) ])) (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀)) mt))
      where
        kept : ∀ {x′} → Shuts x′ → T (not (undone x′)) → ⊥
        kept s-value ()
        kept s-done  ()

        val-off : ∀ {q a′} → (y , out x) ≡ (q , out a′) → T (not (undone a′)) → ⊥
        val-off refl nk = kept sx nk

        end-off : ∀ {q} → (y , out x) ≢ (q , end)
        end-off ()

        cut-off : TB.Cut nothing (rs ++ [ (y , out x) ]) → ⊥
        cut-off (TB.cut {rs₀} sp _ _ nk _ (TB.tl-v _) _) = val-off (∷ʳ-injectiveʳ rs rs₀ sp) nk
        cut-off (TB.cut {rs₀} {f = f} {a = a′} sp _ _ _ _ (TB.tl-ve _) _) =
          end-off (∷ʳ-injectiveʳ rs (rs₀ ++ [ (f ⊕ [ ix 0 ] , out a′) ])
                     (trans sp (sym (++-assoc rs₀ [ (f ⊕ [ ix 0 ] , out a′) ] [ (f ⊕ [ last ] , end) ]))))
        cut-off (TB.cut {rs₀} sp _ _ _ _ TB.tl-e _) = end-off (∷ʳ-injectiveʳ rs rs₀ sp)

    -- A RUN OF THE MERGE, READ FOR ITS FRAME'S ROWS, IS THE FRAME'S RUN:
    -- thinned of the rows that move no route (`MT.thin`), it keeps the
    -- row it shuts on, which is carried, and a begin (`MT.begun`).
    run-frame : ∀ rs₁ rs₂ {y x} → Met Mg ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → Shuts x → ∀ {yb n} → (yb , out (instEmit (mark begin) n)) ∈ rs₁
              → Nl.¬ Nl.¬ Σ (List (Pos × Ev (IE B))) λ qs₁ → Σ (List (Pos × Ev (IE B))) λ qs₂
                → Met HR.Rd ((qs₁ ++ qs₂) ++ [ (y , out x) ]) × cnt qs₁ ≡ cnt rs₁ × (yb , out (instEmit (mark begin) n)) ∈ qs₁
    run-frame rs₁ rs₂ {y} {x} mg sx {yb} {n} bq κ = frame (MT.thin mg ne)
      where
        Rw : Set
        Rw = Pos × Ev (IE B)

        ne : ∀ {k} → (k , end) ∈ ((rs₁ ++ rs₂) ++ [ (y , out x) ]) → ⊥
        ne i = [ pre-noend (rs₁ ++ rs₂) mg , (λ { (here ()) ; (there ()) }) ]′ (∈-++⁻ (rs₁ ++ rs₂) i)

        my : Mg y (out x)
        my = proj₁ (run-row mg (∈-++⁺ʳ (rs₁ ++ rs₂) (here refl)))

        mb : Mg yb (out (instEmit (mark begin) n))
        mb = proj₁ (run-row mg (∈-++⁺ˡ (∈-++⁺ˡ bq)))

        cut : ∀ r₁′ → Met HR.Rd (r₁′ ++ [ (y , out x) ])
            → (Σ (List Rw) λ a → Σ (List Rw) λ b → r₁′ ≡ a ++ b × MT.Thin rs₁ a) → ⊥
        cut _ mr (a , b , refl , th₁) = κ (a , b , mr , sym (MT.fold th₁ r₀) , MT.kept th₁ bq (MT.begun mb))

        last′ : ∀ rs′ → Met HR.Rd rs′ → (Σ (List Rw) λ r₁′ → rs′ ≡ r₁′ ++ [ (y , out x) ] × MT.Thin (rs₁ ++ rs₂) r₁′) → ⊥
        last′ _ mr (r₁′ , refl , th′) = cut r₁′ mr (MT.split rs₁ th′)

        frame : Σ (List Rw) (MT.Thin ((rs₁ ++ rs₂) ++ [ (y , out x) ])) → ⊥
        frame (rs′ , th) = last′ rs′ (proj₁ (MT.run {c′ = nothing} mg th (λ a′ → a′) (λ _ a′ → a′)))
                                 (MT.snoc (rs₁ ++ rs₂) th (rows-carried my (shuts-carried sx)))

    -- A run of the program a frame's run unshifts to, its begin `e` kept.
    Unshifted : List (Pos × Ev (IE B)) → Pos → IE B → Pos → Ev (IE B) → Set
    Unshifted qs₁ y x yb e = Σ (List (Pos × Ev (IE B))) λ ps₁ → Σ (List (Pos × Ev (IE B))) λ ps₂ → Σ Pos λ k₀ → Σ Pos λ kb
      → Met (Prog C0.s₁) ((ps₁ ++ ps₂) ++ [ (k₀ , out x) ]) × cnt ps₁ ≡ cnt qs₁
      × (kb , e) ∈ ps₁ × Prog C0.s₁ k₀ (out x) × Prog C0.s₁ kb e
      × y ≡ HR.shift k₀ × yb ≡ HR.shift kb

    -- A RUN OF THE FRAME IS ITS PROGRAM'S, one `sub` up (`rd-prog`).
    run-unshift : ∀ qs₁ qs₂ {y x} → Met HR.Rd ((qs₁ ++ qs₂) ++ [ (y , out x) ]) → ∀ {yb n} → (yb , out (instEmit (mark begin) n)) ∈ qs₁
                → Unshifted qs₁ y x yb (out (instEmit (mark begin) n))
    run-unshift qs₁ qs₂ {y} {x} mq {yb} {n} bq = from-rd (rd-prog mq)
      where
        E = out (instEmit (mark begin) n)

        from-um : ∀ {rs} → Met (Prog C0.s₁) rs
                → (Σ (List (Pos × Ev (IE B))) λ ps₁ → Σ (List (Pos × Ev (IE B))) λ ps₂ → Σ Pos λ k₀ → Σ Pos λ kb
                   → rs ≡ (ps₁ ++ ps₂) ++ [ (k₀ , out x) ] × qs₁ ≡ L.map (mv HR.shift) ps₁ × (kb , E) ∈ ps₁ × y ≡ HR.shift k₀ × yb ≡ HR.shift kb)
                → Unshifted qs₁ y x yb E
        from-um mp (ps₁ , ps₂ , k₀ , kb , refl , eq₁ , ib , ey , eb) =
          ps₁ , ps₂ , k₀ , kb , mp , sym (trans (cong cnt eq₁) (cong (L.foldl count r₀) (values-mv HR.shift ps₁))) , ib
          , proj₁ (run-row mp (∈-++⁺ʳ (ps₁ ++ ps₂) (here refl))) , proj₁ (run-row mp (∈-++⁺ˡ (∈-++⁺ˡ ib))) , ey , eb

        from-rd : (Σ _ λ rs → Met (Prog C0.s₁) rs × (qs₁ ++ qs₂) ++ [ (y , out x) ] ≡ L.map HR.shR rs) → Unshifted qs₁ y x yb E
        from-rd (rs , mp , eq) = from-um mp (unmove HR.shift rs qs₁ qs₂ eq bq)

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

    -- A binder's end and a program row one `sub` up, on one path, put
    -- the binder's end under the program row in place: no program row
    -- lies on a binder's end or above it (`off`).
    shift-under : ∀ {w e} → Prog C0.s₁ w e → ∀ {h} → Hots env h → ∀ {e₁ v} → (h ⊕ [ sub e₁ ]) ⊑ v → HR.shift w ⊑ v → (h ⊕ [ sub e₁ ]) ⊑ w
    shift-under {w} pw {h} uh {e₁} hv sv =
      [ (λ hs → [ (λ hw → hw) , (λ eq → ⊥-elim (off-hot pw uh (subst (w ⊑_) (sym (⊕-injˡ h w eq)) (⊑-refl w)))) ]′ (⊑-snoc w hs))
      , (λ sh → ⊥-elim ([ (λ wh → off-hot pw uh (⊑-trans (⊑-snoc⁺ w) wh))
                        , (λ eq → off-hot pw uh (subst (w ⊑_) (⊕-injˡ w h eq) (⊑-refl w))) ]′ (⊑-snoc h sh))) ]′
      (⊑-cmp (h ⊕ [ sub e₁ ]) (HR.shift w) hv sv)

    -- The hots the lane reads, the binders' rows among them.
    LH : Pos → Set
    LH = Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)

    bh-lh : ∀ {h} → Binds.BH eh h → LH h
    bh-lh b = inj₂ (inj₂ (inj₂ (Binds.bh-env eh b)))

    -- The lane's part, and that part's share's subscription.
    Pl Ql : Pos
    Pl = (s′ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
    Ql = (Pl ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

    -- THE SHARE'S END, ON A PATH THROUGH A BINDER'S END, PUTS THE
    -- PROGRAM'S END UNDER IT, in the share's end's instant: the program's
    -- end is the share's, or the share ends at its outer's end, a plain
    -- step past the lane's subscription, which no such path passes.
    end-under : ∀ {E} (se : Sh E end) → ∀ {h} → Hots env h
              → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ h → ∀ {v} → (h ⊕ [ sub e₁ ]) ⊑ v → HR.shift E ⊑ v
              → (h ⊕ [ sub e₁ ]) ⊑ proj₁ (sh-prog-end se) × rootOf (proj₁ (sh-prog-end se)) ≡ rootOf E
    end-under {E} se {h} uh {e₁} w lt {v} hv Ev =
      [_,_]′ {C = (h ⊕ [ sub e₁ ]) ⊑ proj₁ (sh-prog-end se) × rootOf (proj₁ (sh-prog-end se)) ≡ rootOf E}
        (λ eq → shift-under (proj₁ (proj₂ (sh-prog-at se))) uh hv (subst (λ y → HR.shift y ⊑ _) eq Ev) , cong rootOf (sym eq))
        (λ eq → ⊥-elim (burst-off (subst (λ y → HR.shift y ⊑ _) eq Ev))) (proj₂ (proj₂ (proj₂ (sh-prog-at se))))
      where
        Qe : Pos
        Qe = Ql ⊕ [ last ]

        wQ : W LH s′ Qe
        wQ = step (inW (step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix)) plain-last

        clear-Q : Nl.¬ (Qe ⊑ h)
        clear-Q le = proj₂ oks (inj₂ (inj₂ (inj₂ uh))) wQ (⊑-inside le)

        under-Q : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ Qe)
        under-Q le = off-world (proj₁ oks) (w-map⁼ bh-lh w) lt
          (sub-up h s′ (sub-up h (s′ ⊕ [ ix 0 ]) (sub-up h Pl (sub-up h (Pl ⊕ [ ix 0 ]) (sub-up h Ql le sub≢last) sub≢ix) sub≢ix) sub≢ix) sub≢ix)

        burst-off : Nl.¬ (HR.shift Qe ⊑ v)
        burst-off qv =
          [ (λ hq → [ under-Q , (λ eq → clear-Q (subst (Qe ⊑_) (sym (⊕-injˡ h Qe eq)) (⊑-refl Qe))) ]′ (⊑-snoc Qe hq))
          , (λ qh → [ (λ qh′ → clear-Q (⊑-trans (⊑-snoc⁺ Qe) qh′)) , (λ eq → clear-Q (subst (Qe ⊑_) (⊕-injˡ Qe h eq) (⊑-refl Qe))) ]′ (⊑-snoc h qh)) ]′
          (⊑-cmp (h ⊕ [ sub e₁ ]) (HR.shift Qe) hv qv)

    -- An end under the lane's environment is one under the program's,
    -- whose binders are the lane's.
    end-4 : ∀ {Y} {Js : Y ∈ Γ} {h} → End eh Js h → End (eh₄ {tS}) Js h
    end-4 E = record { K = End.K E ; ends = End.ends E ; clear = End.clear E ; via = End.via E }

    -- WHAT THE PROGRAM OWNS of a held binder's instant, at its run.
    own-prog : Own (eh₄ {tS}) (Prog C0.s₁) C0.s₁
    own-prog = let (eS , okS , fS) = runs-at (proj₂ prog-runs) in
      IH.own (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS

    -- WHAT THE PROGRAM OWNS of a held binder's row's instant, at its run.
    own-held-prog : OwnH (eh₄ {tS}) (Prog C0.s₁) C0.s₁
    own-held-prog = let (eS , okS , fS) = runs-at (proj₂ prog-runs) in
      IH.own-held (hf a ρ₄) (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) cs (good-cons Lt g₂) (eh₄ {tS}) C0.s₁ okS fS eS

    -- The program is subscribed below the lane.
    early-prog : ∀ {s₀ h} {hr : HeldRow eh s₀ h} → EarlyFor hr s′ → EarlyFor hr C0.s₁
    early-prog {hr = hr} e =
      early-sub {hr = hr} {S = c₅} [ ix 1 ] (early-sub {hr = hr} {S = c₄} [ sub SP.sb ] (early-sub {hr = hr} {S = c₃} [ last ]
        (early-sub {hr = hr} {S = c₂} [ ix 1 ] (early-sub {hr = hr} {S = c₁} [ ix 1 ] (early-sub {hr = hr} {S = s′} [ ix 0 ] e)))))
      where
        c₁ c₂ c₃ c₄ c₅ : Pos
        c₁ = s′ ⊕ [ ix 0 ]
        c₂ = c₁ ⊕ [ ix 1 ]
        c₃ = c₂ ⊕ [ ix 1 ]
        c₄ = c₃ ⊕ [ last ]
        c₅ = c₄ ⊕ [ sub SP.sb ]

    -- The program is subscribed under the lane.
    prog-under₀ : (s′ ⊕ [ ix 0 ]) ⊑ C0.s₁
    prog-under₀ = ⊑-trans {c₁} (⊑-snoc⁺ c₁) (⊑-trans {c₂} (⊑-snoc⁺ c₂)
                    (⊑-trans {c₃} (⊑-snoc⁺ c₃) (⊑-trans {c₄} (⊑-snoc⁺ c₄) (⊑-snoc⁺ c₅))))
      where
        c₁ c₂ c₃ c₄ c₅ : Pos
        c₁ = s′ ⊕ [ ix 0 ]
        c₂ = c₁ ⊕ [ ix 1 ]
        c₃ = c₂ ⊕ [ ix 1 ]
        c₄ = c₃ ⊕ [ last ]
        c₅ = c₄ ⊕ [ sub SP.sb ]

    prog-under : s′ ⊑ C0.s₁
    prog-under = ⊑-trans {s′} (⊑-snoc⁺ s′) prog-under₀

    -- Past the lane is past the program.
    under-prog : ∀ {s₀} → s₀ ≼ s′ → s₀ ≼ C0.s₁
    under-prog {s₀} sp = ≼-trans {s₀} {s′} {C0.s₁} sp (⊑-≼ prog-under)

    -- A held row, for the program subscribed before it.
    row-prog : ∀ {s₀ h} (hr : HeldRow eh s₀ h) → s₀ ≼ C0.s₁ → EarlyFor hr C0.s₁ → HeldRow (eh₄ {tS}) C0.s₁ h
    row-prog {s₀} {h} hr sp (ph , py) = record
      { k = HeldRow.k hr ; g = HeldRow.g hr ; row = HeldRow.row hr ; g-hot = inj₂ (inj₂ (inj₂ (inj₂ (HeldRow.g-hot hr)))) ; e₀ = HeldRow.e₀ hr
      ; under = HeldRow.under hr ; before = ph
      ; owns = λ gl sg lv k → HeldRow.owns hr gl sg lv λ (yb , b , c , d , _ , e) → k (yb , b , c , before-grow eh {C0.s₁} {s₀} {h} {yb} sp d , py gl sg lv b c e , e) }

    -- What the program owes at a row under a join `Z`, of a binder's end `h`.
    ProgBegins : ∀ {Y} → Y ∈ Γ → Pos → Pos → Set
    ProgBegins Js h Z = ∀ {y e} → Z ⊑ y → rootOf y ≡ rootOf C0.s₁ → Leaves e → Prog C0.s₁ y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
      → Nl.¬ Nl.¬ Begins eh C0.s₁ (Prog C0.s₁) y e h

    -- A READER OF THE LANE'S WORLD, JOINED AT A BINDER'S END ABOVE A
    -- PROGRAM ROW, IS OF THE PROGRAM'S WORLD: the program row's world
    -- leads the join from the program's subscription, which lies below
    -- the lane's past the blocker's end, under no join of the lane's
    -- world; or from a hot row: the blocker's end, under none either, or
    -- one the lane's world keeps clear of.
    prog-world : ∀ {w e} → Prog C0.s₁ w e → ∀ {h} → Hots env h
               → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ h → (h ⊕ [ sub e₁ ]) ⊑ w
               → W⁼ (Hots (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀)) C0.s₁ e₁
    prog-world pw {h} uh {e₁} w₀ lt hz =
      [ (λ hs → ⊥-elim (nr hs)) , (λ v → v) ]′ (reader-moves (inW (InvAt.world I₁ pw)) hz nh)
      where
        e₀ : Pos
        e₀ = (Pl ⊕ [ ix 1 ]) ⊕ [ last ]

        wL : W⁼ LH s′ e₁
        wL = w-map⁼ bh-lh w₀

        hv : LH h
        hv = inj₂ (inj₂ (inj₂ uh))

        wj : W LH s′ (h ⊕ [ sub e₁ ])
        wj = join (inj₁ hv) wL lt

        wₑ : W LH s′ e₀
        wₑ = step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-last

        -- The join lies under nothing below the blocker's end.
        under-e : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ e₀)
        under-e he = off-world (proj₁ oks) wL lt
          (sub-up h s′ (sub-up h (s′ ⊕ [ ix 0 ]) (sub-up h Pl (sub-up h (Pl ⊕ [ ix 1 ]) he sub≢last) sub≢ix) sub≢ix) sub≢ix)

        nh : ∀ {h′} → Hots (hot tS ∷ hot σ₂ ∷ hot σ₁ ∷ env₀) h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
        nh (inj₁ (_ , x₀)) le = under-e (subst ((h ⊕ [ sub e₁ ]) ⊑_) (empty-row m _ (Pl ⊕ [ ix 1 ]) (proj₁ x₀)) le)
        nh (inj₂ hl)       le = proj₂ oks hl wj (⊑-inside le)

        nr : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ C0.s₁)
        nr hs with ⊑-snoc SP.cb hs
        ... | inj₂ eq = sub≢ix (⊕-injʳ h SP.cb eq)
        ... | inj₁ hc with ⊑-snoc e₀ hc
        ...   | inj₂ eq = proj₂ oks (subst LH (⊕-injˡ h e₀ eq) hv) wₑ (⊑-inside (⊑-refl e₀))
        ...   | inj₁ he = under-e he

    -- A row of the take that shuts is its merge's, before any failure.
    take-shuts : ∀ {b x} → Ln b (out x) → Shuts x → Mg b (out x) × Nl.¬ TB.Failed b
    take-shuts x sx = go sx (proj₁ (subst (λ d → enter d s′ _ _) (ev-take m undone (LI.merged a) (hot σ₂ ∷ hot σ₁ ∷ env₀)) x))
      where
        go : ∀ {b x} → Shuts x → TB.TakeT b (out x) → Mg b (out x) × Nl.¬ TB.Failed b
        go _       (TB.pass mx _ nF) = mx , nF
        go s-value (TB.fail _ () _ _)
        go s-done  (TB.fail _ () _ _)

    -- What the lane owes at a row it leaves on.
    LnOwn : ∀ {Y} → Y ∈ Γ → Pos → Pos → Ev (IE B) → Set
    LnOwn Js h y e = Begins eh s′ Ln y e h

    -- THE LANE OWNS WHAT ITS PROGRAM OWNS, read one `sub` down: a row it
    -- shuts on is its program's, the program's begin before it shows
    -- below it, and a run of the lane shut past that begin is the
    -- program's (`run-shuts`).
    own-shuts-at : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {u} → Hots env u → ∀ {e₁} → ProgBegins Js h (u ⊕ [ sub e₁ ])
                 → ∀ {y x} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Shuts x → Ln y (out x) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                 → Nl.¬ Nl.¬ LnOwn Js h y (out x)
    own-shuts-at Js {h} E uh {e₁} po {y} {x} hz ry sx ly nx κ =
      let (my , nF) = take-shuts ly sx
          (k₀ , ey , σk₀) = HR.src-vis (proj₁ (rows-carried my (shuts-carried sx))) tt
          pk = sh-vis (proj₂ prog-runs) (proj₁ σk₀)
          nm : nameOf k₀ ≡ nameOf y
          nm = trans (sym (nameOf-rl {HR.shift k₀} {k₀} ([ sub z ] , refl))) (cong nameOf (sym ey))
          hk = shift-under pk uh hz (subst (λ v → v ⊑ y) ey (⊑-refl y))
          rk : rootOf k₀ ≡ rootOf C0.s₁
          rk = trans (sym (rootOf-ext k₀ [ sub z ])) (trans (cong rootOf (sym ey)) (trans ry (sym root-s₁)))
      in po hk rk (lv-out sx) pk
           (λ e → nx (subst (ExI (BEx (EnvHeld.bound eh Js))) (sym ey) (exI-ext [ sub z ] e))) λ (kb , pb , kbk , kbh , kp) →
         let sb = sh-shown (proj₂ prog-runs) pb
             lt′ : HR.shift kb ≺ y
             lt′ = subst (HR.shift kb ≺_) (sym ey) (HR.down sb (proj₁ σk₀) kbk)
         in rows-shown (HR.lift-vis sb tt) λ mb →
              κ (( HR.shift kb
                , subst (λ n → Ln (HR.shift kb) (out (instEmit (mark begin) n))) nm (take-out nF mb lt′)
                , lt′ , [ (λ kh → inj₁ (past-sub (⊑-snoc⁺ kb) (≺→≼ {kb} {h} kh) (off pb (End.K E) (End.ends E)))) , (λ sb′ → inj₂ (shown-ext eh {s′} {kb} [ sub z ] sb′)) ]′ (before-up eh {LH} {s′} {C0.s₁} 0 (λ q → inj₂ (inj₂ (inj₂ q))) (proj₂ oks) prog-under₀ kbh)
                , λ rs₁ rs₂ mt zc bi → run-shuts rs₁ rs₂ mt sx zc bi λ (qs₁ , qs₂ , k₀′ , kb′ , mq , zq , bq , _ , _ , ey′ , eb′) →
                    let k₀q = ⊕-injˡ k₀′ k₀ (trans (sym ey′) ey)
                        kbq = ⊕-injˡ kb′ kb (sym eb′)
                    in kp qs₁ qs₂ (subst (λ v → Met (Prog C0.s₁) ((qs₁ ++ qs₂) ++ [ (v , out x) ])) k₀q mq) zq
                          (subst (λ v → (v , out (instEmit (mark begin) (proj₁ (cnt qs₁)))) ∈ qs₁) kbq bq) ))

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

    -- A LANE'S `laneDone` OWNS WHAT ITS PROGRAM'S END OWNS: the
    -- `laneDone` answers the program's end under the binder's end
    -- (`end-under`), whose begin shows in the merge ahead of the
    -- `laneDone`, and a run of the lane to it is the program's to its
    -- one end (`ld-prog`, `end-uniq`).
    own-done-at : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {u} → Hots env u → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ u
                → ProgBegins Js h (u ⊕ [ sub e₁ ])
                → ∀ {y kd n′} → (u ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                → Nl.¬ Nl.¬ LnOwn Js h y (out (instEmit (mark (laneDone kd)) n′))
    own-done-at Js {h} E uh {e₁} w lt po {y} {kd} {n′} hz ry ly nx κ =
      let (v₂ , mv , nF , vy) = take-done ly in
      ld-past mv λ (E₀ , se , l , zs′ , ev) →
      let c  = proj₁ (sh-prog-end se)
          pc = proj₁ (proj₂ (sh-prog-end se))
          cE = proj₁ (proj₂ (proj₂ (sh-prog-end se)))
          Ev : HR.shift E₀ ⊑ y
          Ev = ⊑-trans (l ∷ zs′ , ev) vy
          iy : instant y ≡ instant E₀
          iy = instant-⊑ (⊑-trans (⊑-snoc⁺ E₀) Ev)
          hr = end-under se uh w lt hz Ev
          ic : instant c ≡ instant y
          ic = trans (cong instant (proj₂ hr)) (sym iy)
          rc : rootOf c ≡ rootOf y
          rc = cong (_∙ []) ic
      in po (proj₁ hr) (trans rc (trans ry (sym root-s₁))) lv-end pc
           (λ e → nx (exI-root rc e)) λ (kb , pb , kbc , kbh , kp) →
         let sb = sh-shown (proj₂ prog-runs) pb
             lt′ : HR.shift kb ≺ v₂
             lt′ = subst (HR.shift kb ≺_) (sym ev)
                     (≺-trans {HR.shift kb} {HR.shift E₀} (HR.down sb se (≺-≼-≺ {kb} {c} {E₀} kbc cE)) (≺-ext (HR.shift E₀) {l} zs′))
         in rows-shown (HR.lift-vis sb tt) λ mb →
              κ (( HR.shift kb
                , subst (λ k → Ln (HR.shift kb) (out (instEmit (mark begin) k))) (inst-name {c} {y} ic) (take-out nF mb lt′)
                , ≺-≼-≺ {HR.shift kb} {v₂} {y} lt′ (⊑-≼ vy)
                , [ (λ kh → inj₁ (past-sub (⊑-snoc⁺ kb) (≺→≼ {kb} {h} kh) (off pb (End.K E) (End.ends E)))) , (λ sb′ → inj₂ (shown-ext eh {s′} {kb} [ sub z ] sb′)) ]′ (before-up eh {LH} {s′} {C0.s₁} 0 (λ q → inj₂ (inj₂ (inj₂ q))) (proj₂ oks) prog-under₀ kbh)
                , λ rs₁ rs₂ mt zc bi → ld-prog rs₁ rs₂ mt bi λ (E′ , se′ , _ , _ , rp₁ , rp₂ , mpE , ce , q₀ , r₀q , bp) →
                    let cq = end-uniq I₁ (proj₁ (proj₂ (sh-prog-end se′))) pc
                        kbq = ⊕-injˡ q₀ kb (sym r₀q)
                    in kp rp₁ rp₂ (subst (λ v → Met (Prog C0.s₁) ((rp₁ ++ rp₂) ++ [ (v , end) ])) cq mpE) (trans (cong proj₂ (sym ce)) zc)
                          (subst (λ v → (v , out (instEmit (mark begin) (proj₁ (cnt rp₁)))) ∈ rp₁) kbq
                            (subst (λ k → (q₀ , out (instEmit (mark begin) k)) ∈ rp₁) (cong proj₁ ce) bp)) ))


    -- THE LANE OWNS WHAT ITS PROGRAM OWNS of a binder's end, or of a held
    -- row its program was subscribed before.
    own-shuts : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ h
              → ∀ {y x} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Shuts x → Ln y (out x) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
              → Nl.¬ Nl.¬ LnOwn Js h y (out x)
    own-shuts Js E w lt = own-shuts-at Js E (end-hot eh E)
      λ hk rk lv pk → own-prog Js (end-4 E) (prog-world pk (end-hot eh E) w lt hk) lt hk rk lv pk

    own-done : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ h
             → ∀ {y kd n′} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
             → Nl.¬ Nl.¬ LnOwn Js h y (out (instEmit (mark (laneDone kd)) n′))
    own-done Js E w lt = own-done-at Js E (end-hot eh E) w lt
      λ hk rk lv pk → own-prog Js (end-4 E) (prog-world pk (end-hot eh E) w lt hk) lt hk rk lv pk

    own-shuts-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {s₀} (hr : HeldRow eh s₀ h) → s₀ ≼ C0.s₁ → EarlyFor hr C0.s₁
                → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ HeldRow.g hr
                → ∀ {y x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Shuts x → Ln y (out x) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                → Nl.¬ Nl.¬ LnOwn Js h y (out x)
    own-shuts-h Js E hr sp ea w lt = own-shuts-at Js E (HeldRow.g-hot hr)
      λ hk rk lv pk → own-held-prog Js (end-4 E) (row-prog hr sp ea) ea (prog-world pk (HeldRow.g-hot hr) w lt hk) lt hk rk lv pk

    own-done-h : ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {s₀} (hr : HeldRow eh s₀ h) → s₀ ≼ C0.s₁ → EarlyFor hr C0.s₁
               → ∀ {e₁} → W⁼ (Binds.BH eh) s′ e₁ → e₁ ≺ HeldRow.g hr
               → ∀ {y kd n′} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s′ → Ln y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
               → Nl.¬ Nl.¬ LnOwn Js h y (out (instEmit (mark (laneDone kd)) n′))
    own-done-h Js E hr sp ea w lt = own-done-at Js E (HeldRow.g-hot hr) w lt
      λ hk rk lv pk → own-held-prog Js (end-4 E) (row-prog hr sp ea) ea (prog-world pk (HeldRow.g-hot hr) w lt hk) lt hk rk lv pk
  ep₁ : Early (p₀₀ ⊕ [ ix 1 ])
  ep₁ = early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))

  lane-unlisted : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → UnlistedAt eh (RV.Lane op Q a) (sub-at xo l)
  lane-unlisted {Q} {a} xo l =
    let (s′ , oks , fs , es , to , _) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    subst (UnlistedAt eh (RV.Lane op Q a)) (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l)
      λ x → Sub.unlisted a s′ oks fs es (to x)

  lane-first : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → FirstBegun eh (RV.Lane op Q a) (sub-at xo l)
  lane-first {Q} {a} xo l =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    subst (FirstBegun eh (RV.Lane op Q a)) (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l)
      λ x nx J wt aE iy iE κ → Sub.first a s′ oks fs es (to x) nx J wt aE iy iE λ (w , iw , wb , wE , ii) → κ (w , from iw , wb , wE , ii)

  -- A LANE OWNS WHAT ITS PROGRAM OWNS of a held binder's instant, at a
  -- row it shuts on or its `laneDone`, read by its own world.
  LaneOwn : ∀ {Q a} → RO Q (out a) → Pos → Pos → Pos → Ev (IE B) → Set
  LaneOwn {Q} {a} xo s₀ h y e = Begins eh s₀ (RV.Lane op Q a) y e h

  lane-own-shuts : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                 → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Binds.BH eh) (sub-at xo l) e₁ → e₁ ≺ h
                 → ∀ {y x} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf (sub-at xo l) → Shuts x → RV.Lane op Q a y (out x) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                 → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y (out x)
  lane-own-shuts {Q} {a} xo l Js {h} E {e₁} w lt {y} hz ry sx ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l
        eq = LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.own-shuts a s′ oks fs es Js E (subst (λ c → W⁼ (Binds.BH eh) c e₁) (sym eq) w) lt hz (trans ry (cong rootOf (sym eq))) sx (to ly) nx
      λ (wb , lb , wy , wh , kp) → κ (wb , from lb , wy , subst (λ c → Before eh c h wb) eq wh , λ rs₁ rs₂ mt → kp rs₁ rs₂ (Alike.run to from mt))

  lane-own-done : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {e₁} → W⁼ (Binds.BH eh) (sub-at xo l) e₁ → e₁ ≺ h
                → ∀ {y kd n′} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf (sub-at xo l)
                → RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y (out (instEmit (mark (laneDone kd)) n′))
  lane-own-done {Q} {a} xo l Js {h} E {e₁} w lt {y} hz ry ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l
        eq = LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.own-done a s′ oks fs es Js E (subst (λ c → W⁼ (Binds.BH eh) c e₁) (sym eq) w) lt hz (trans ry (cong rootOf (sym eq))) (to ly) nx
      λ (wb , lb , wy , wh , kp) → κ (wb , from lb , wy , subst (λ c → Before eh c h wb) eq wh , λ rs₁ rs₂ mt → kp rs₁ rs₂ (Alike.run to from mt))

  lane-own-shuts-h : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                   → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {s₀} (hr : HeldRow eh s₀ h) → s₀ ≼ sub-at xo l → EarlyFor hr (sub-at xo l)
                   → ∀ {e₁} → W⁼ (Binds.BH eh) (sub-at xo l) e₁ → e₁ ≺ HeldRow.g hr
                   → ∀ {y x} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf (sub-at xo l) → Shuts x → RV.Lane op Q a y (out x)
                   → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y (out x)
  lane-own-shuts-h {Q} {a} xo l Js {h} E hr sp ea {e₁} w lt {y} hz ry sx ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l
        eq = LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.own-shuts-h a s′ oks fs es Js E hr (Sub.under-prog a s′ oks fs es (subst (_ ≼_) (sym eq) sp))
      (Sub.early-prog a s′ oks fs es {hr = hr} (subst (EarlyFor hr) (sym eq) ea))
      (subst (λ c → W⁼ (Binds.BH eh) c e₁) (sym eq) w) lt hz (trans ry (cong rootOf (sym eq))) sx (to ly) nx
      λ (wb , lb , wy , wh , kp) → κ (wb , from lb , wy , subst (λ c → Before eh c h wb) eq wh , λ rs₁ rs₂ mt → kp rs₁ rs₂ (Alike.run to from mt))

  lane-own-done-h : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e)
                  → ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → ∀ {s₀} (hr : HeldRow eh s₀ h) → s₀ ≼ sub-at xo l → EarlyFor hr (sub-at xo l)
                  → ∀ {e₁} → W⁼ (Binds.BH eh) (sub-at xo l) e₁ → e₁ ≺ HeldRow.g hr
                  → ∀ {y kd n′} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf (sub-at xo l)
                  → RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)) → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
                  → Nl.¬ Nl.¬ LaneOwn xo (sub-at xo l) h y (out (instEmit (mark (laneDone kd)) n′))
  lane-own-done-h {Q} {a} xo l Js {h} E hr sp ea {e₁} w lt {y} hz ry ly nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l
        eq = LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.own-done-h a s′ oks fs es Js E hr (Sub.under-prog a s′ oks fs es (subst (_ ≼_) (sym eq) sp))
      (Sub.early-prog a s′ oks fs es {hr = hr} (subst (EarlyFor hr) (sym eq) ea))
      (subst (λ c → W⁼ (Binds.BH eh) c e₁) (sym eq) w) lt hz (trans ry (cong rootOf (sym eq))) (to ly) nx
      λ (wb , lb , wy , wh , kp) → κ (wb , from lb , wy , subst (λ c → Before eh c h wb) eq wh , λ rs₁ rs₂ mt → kp rs₁ rs₂ (Alike.run to from mt))

  -- A LANE'S BEGIN IS NAMED FOR ITS INSTANT.
  lane-named : ∀ {Q a b n} (xo : RO Q (out a)) → RV.Lane op Q a b (out (instEmit (mark begin) n)) → n ≡ nameOf b
  lane-named {Q} {a} xo l = let (s′ , oks , fs , es , to , _) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    Sub.begin-named a s′ oks fs es (to l)

  -- A LANE'S `laneDone`, OUTSIDE ITS BURST AND EVERY EXEMPTION, FOLLOWS A
  -- BEGIN OF ITS NAME, KEPT TO IT.
  lane-done-kept : ∀ {Q a y kd n′} (xo : RO Q (out a)) (ld : RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)))
                 → Nl.¬ Sync (sub-at xo ld) y → Nl.¬ Ex cs y
                 → Nl.¬ Nl.¬ Σ Pos λ w → RV.Lane op Q a w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
                                         × KeptTo (RV.Lane op Q a) w y (out (instEmit (mark (laneDone kd)) n′))
  lane-done-kept {Q} {a} {y} xo ld ns nx κ =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo ld in
    Sub.done-kept a s′ oks fs es (to ld) (subst (λ c → Nl.¬ Sync c y) (sym (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo ld)) ns) nx
      λ (w , lw , wy , kp) → κ (w , from lw , wy , λ rs₁ rs₂ mt → kp rs₁ rs₂ (Alike.run to from mt))

  lane-done-begun : ∀ {Q a y kd n′} (xo : RO Q (out a)) (ld : RV.Lane op Q a y (out (instEmit (mark (laneDone kd)) n′)))
                  → Nl.¬ Sync (sub-at xo ld) y → Nl.¬ Ex cs y
                  → Nl.¬ Nl.¬ Σ Pos λ w → RV.Lane op Q a w (out (instEmit (mark begin) (nameOf y))) × w ≺ y
  lane-done-begun xo ld ns nx κ = lane-done-kept xo ld ns nx λ (w , lw , wy , _) → κ (w , lw , wy)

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
