{-# OPTIONS --guardedness #-}

-- A LANE OF THE REAL FLATMAP KEEPS ITS PROGRAM'S FIRST BEGINS outside its
-- subscribe instant (`lane-first`).  A lane is its value's elaboration at
-- one subscription (`LaneIdle.lane-sub`), and there a take of its parts'
-- merge: a begin of the take is the merge's, which is the frame's reading
-- of the share's, which is the program's, one `sub` above.  The program's
-- first begin (`IH.first`) comes back the same way: shown by the share,
-- read by the frame, merged, and kept by the take below a kept row.
module simultaneous.LaneFirst where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
import Relation.Nullary as Nl
open import Data.List.Relation.Unary.Any using (there)
open import Data.List.Relation.Unary.All using (_∷_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; hot; enter; out; end; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-split; ≺→≼; ≼-refl)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ok-step; InvAt; ⊑-snoc⁺; ⊑-inside; _⊑_)
open import denotation.Laws using (good-cons)
open import denotation.Laws.Truth using (instant-⊕)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh; FirstBegun; Ann; ann-hot-end; ev-undone; eh-u)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneIdle using (module LaneIdle; ev-take)
open import simultaneous.LaneOnce using (module LaneOnce)
open import simultaneous.ColdRuns using (beg-open)
open import simultaneous.Horizon using (past-sub)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; undone; count)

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
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; sub-at)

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

  lane-first : ∀ {Q a k e} (xo : RO Q (out a)) (l : RV.Lane op Q a k e) → FirstBegun eh (RV.Lane op Q a) (sub-at xo l)
  lane-first {Q} {a} xo l =
    let (s′ , oks , fs , es , to , from) = LI.lane-sub op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l in
    subst (FirstBegun eh (RV.Lane op Q a)) (LI.sub-is op (p₀₀ ⊕ [ ix 1 ]) (ok-step p₀₀ ok₂) fr₁ ep₁ xo l)
      λ x nx J wt aE iy iE κ → Sub.first a s′ oks fs es (to x) nx J wt aE iy iE λ (w , iw , wb , wE , ii) → κ (w , from iw , wb , wE , ii)
    where ep₁ = early-inst [ ix 1 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] (early-inst [ ix 0 ] ep)))
