{-# OPTIONS --guardedness #-}

-- NO ROW OF A JOINER OVER AN `each` OF A HOT LIES UNDER THE JOINER'S
-- SUBSCRIPTION (`core-off`), where every hot row in scope lies off it and
-- the hot shows rows only after it.  The `each` rejoins the hot below the
-- hot's own rows, a lane starts below one of those, and nothing in the
-- world of a position past the subscription and off it lies under it: a
-- timer fires past its creator, and a join names an earlier position.
module simultaneous.RowOff where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap; of; connected; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; sub; _∙_; _⊕_; _▸_; fired; tick)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out; EmissionSet; Den; DenEnv; hot; enter; shown; heard; ended; late; LaneOf; Ended;
  Superseded; _≺_; module Joining; module Values; module Bounded; module Exhaust; module Op)
open import denotation.Laws.Cut using (capprox; each-cut; listed-cut)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺; ≺-ext)
open import denotation.Laws.Reads using (row-is)
open import denotation.Laws.Worlds using (W; W⁼; here; inW; step; timer; join; plain-ix; Real; Ok; InvAt; InvD; _⊑_; ⊑-snoc;
  nest; ok-in; real-snoc; real-init; real-last; real-▸; timer-after; world-after⁼)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.SchedGood using (module SchedGood)
open import simultaneous.InvReads using (inv-capproxʳ; Vars; Reads)
open import simultaneous.TableDen using (w-mono; ok-mono)

private
  -- A timer's step is led by itself only.
  step-only : ∀ c {t e l} → c ⊑ (fired t e ▸ l) → fired t e ▸ l ≡ c
  step-only (_ ∙ [])      ([] , refl) = refl
  step-only (_ ∙ [])      (_ ∷ _ , ())
  step-only (_ ∙ (_ ∷ _)) (_ , ())

-- Subscribed at `c₁` under the hot rows `H`, none of them under it.
module Off (H : Pos → Set) (c₁ : Pos) (ok : Ok H c₁) (hot-off : ∀ {h} → H h → ¬ c₁ ⊑ h) where

  -- Past the subscription, and off it.
  Past : Pos → Set
  Past s = c₁ ≺ s × ¬ c₁ ⊑ s

  off-snoc : ∀ {x l} → Past x → Past (x ⊕ [ l ])
  off-snoc {x} {l} (lt , nl) = ≺-trans {c₁} {x} {x ⊕ [ l ]} lt (≺-ext x []) ,
    λ le → [ nl , (λ eq → ≺-irrefl {c₁} (subst (c₁ ≺_) (sym eq) (≺-trans {c₁} {x} {x ⊕ [ l ]} lt (≺-ext x [])))) ]′ (⊑-snoc x le)

  private
    off-timer : ∀ {e l} t → c₁ ≺ e → tick e < t → Past (fired t e ▸ l)
    off-timer {e} {l} t lt h = past , λ le → ≺-irrefl {c₁} (subst (c₁ ≺_) (step-only c₁ le) past)
      where
        past : c₁ ≺ (fired t e ▸ l)
        past = ≺-trans {c₁} {e} {fired t e ▸ l} lt (timer-after e l h)

  -- THE WORLD OF A POSITION past the subscription and off it holds
  -- nothing under it.
  mutual
    world-off : ∀ {H′ s k} → (∀ {h} → H′ h → H h) → Past s → Real s → W H′ s k → Real k → Past k
    world-off i ps rs (step {x} w _) r = off-snoc (world-off⁼ i ps rs w (real-init x _ r))
    world-off {s = s} i ps rs (timer {e} t w lt _) (re , _ , _) = off-timer t (≺-≼-≺ {c₁} {s} {e} (proj₁ ps) (world-after⁼ w re)) lt
    world-off {s = s} i ps rs (join {h} {e} (inj₁ hh) w eh) r = joined i ps w eh r (hot-off (i hh))
    world-off {s = s} i ps rs (join {h} {e} (inj₂ v) w eh) r = joined i ps w eh r (proj₂ (world-off i ps rs v (real-init h _ r)))

    world-off⁼ : ∀ {H′ s k} → (∀ {h} → H′ h → H h) → Past s → Real s → W⁼ H′ s k → Real k → Past k
    world-off⁼ i ps rs here    _ = ps
    world-off⁼ i ps rs (inW w) r = world-off i ps rs w r

    -- A row joined where the world reaches.
    joined : ∀ {H′ s h e} → (∀ {h} → H′ h → H h) → Past s → W⁼ H′ s e → e ≺ h → Real (h ⊕ [ sub e ]) → ¬ c₁ ⊑ h → Past (h ⊕ [ sub e ])
    joined {s = s} {h} {e} i ps w eh r nl = off-snoc (≺-trans {c₁} {e} {h} (≺-≼-≺ {c₁} {s} {e} (proj₁ ps) (world-after⁼ w (real-last h r))) eh , nl)

  -- In the world, reachable, past the subscription and off it.
  Good : Pos → Set
  Good s = W⁼ H c₁ s × Real s × Past s

  kid-good : ∀ {q i} → Good q → Good (q ⊕ [ ix i ])
  kid-good {q} (w , r , ps) = inW (step w plain-ix) , real-snoc q plain-ix r , off-snoc ps

  private
    ok-at : ∀ {s} → W⁼ H c₁ s → Real s → Ok H s
    ok-at here    _ = ok
    ok-at (inW v) r = ok-in ok v r

  -- A LANE SUBSCRIBED WHERE GOOD stays good.
  lane-good : ∀ {Z H′} {d : Den Z} → (∀ {h} → H′ h → H h) → InvD H′ d → ∀ {s k e} → Good s → enter d s k e → Good k
  lane-good i I {s} (w , r , ps) x = inW (nest w (w-mono i (InvAt.world J x))) , InvAt.real J x , world-off i ps r (InvAt.world J x) (InvAt.real J x)
    where J = I s (ok-mono i (ok-at w r))

  -- A JOINER whose outer's rows and lanes are good shows good rows only.
  module JoinOff {X Y : Set} (Lane : Pos → X → EmissionSet Y) (o : EmissionSet X) (Over Runs : Pos → Set)
                 (Cut : Pos → Pos → Set) (Hand : Pos → Set)
                 (o-good : ∀ {q e} → o q e → Good q)
                 (lg : ∀ {q a k e} → o q (out a) → Lane q a k e → Good k) where
    module J = Joining Lane o (λ _ _ → ⊥) Over Runs Cut Hand

    good : ∀ {r e} → J.JoinT r e → Good r
    good (J.val x)             = kid-good (o-good x)
    good (J.step x)            = o-good x
    good (J.opin x)            = o-good x
    good (J.oend x _)          = o-good x
    good (J.opass x _)         = o-good x
    good (J.lane x _ l _ _)    = lg x l
    good (J.lend x _ l _ _ _)  = lg x l
    good (J.lpass x _ l _ _ _) = lg x l
    good (J.hand x _ l _ _)    = kid-good (lg x l)
    good (J.left x _ l _ _)    = lg x l
    good (J.run () _)
    good (J.rend () _ _)
    good (J.rpass () _ _)
    good (J.rhand () _)

  -- THE JOINER over an `each` of a hot showing rows only after the
  -- subscription, its lanes reading hots in scope.
  module CoreOff {X Y Z : Set} (t : EmissionSet X) (g : X → List Y) (F : Y → Den Z) {H′ : Pos → Set}
                 (t-off : ∀ {h e} → t h e → H h) (t-past : ∀ {h e} → t h e → c₁ ≺ h)
                 (It : InvD H (hot t)) (i₁ : ∀ {h} → H′ h → H h) (IF : ∀ a → InvD H′ (F a)) where
    private
      o₀ : EmissionSet X
      o₀ = enter (hot t) c₁

      after : ∀ {h e} → t h e → Past h
      after y = t-past y , hot-off (t-off y)

      good₀ : ∀ {q e} → o₀ q e → Good q
      good₀ x = inW (InvAt.world (It c₁ ok) x) , InvAt.real (It c₁ ok) x , go x
        where
          go : ∀ {q e} → o₀ q e → Past q
          go (shown y _ _ , _) = off-snoc (after y)
          go (heard y _ , _)   = off-snoc (after y)
          go (ended y _ , _)   = off-snoc (after y)
          go (late {c} y le , _) = ⊥-elim (≺-irrefl {c₁} (≺-≼-≺ {c₁} {c} {c₁} (t-past y) le))

      og : Den Y
      og = Op.flatMap (mergeᶠ nothing) (λ x → Op.of (g x)) (hot t)

      o : EmissionSet Y
      o = enter og c₁

    good₁ : ∀ {q e} → o q e → Good q
    good₁ x = JoinOff.good (LaneOf (λ x → Op.of (g x))) o₀ (Ended o₀) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) good₀
                (λ {_} {a} y l → lane-good {H′ = λ _ → ⊥} {d = Op.of (g a)} (λ ()) (of-inv (g a)) (kid-good (good₀ y)) (proj₁ l)) (proj₁ x)

    private
      lg : ∀ {q a k e} → o q (out a) → LaneOf F q a k e → Good k
      lg {a = a} x l = lane-good {d = F a} i₁ (IF a) (kid-good (good₁ x)) (proj₁ l)

      module V = Values o

      nth-o : ∀ {i q a} → V.Nth i q a → o q (out a)
      nth-o (V.first x _)    = x
      nth-o (V.next _ x _ _) = x

    -- A bounded merge's lanes start at a value's child or a lane's end's.
    module BoundedGood (m : ℕ) where
      private
        module SG = SchedGood m F o Good kid-good (λ _ n → good₁ (nth-o n))
                      (λ i {a = a} _ _ gs aft → lane-good {d = F a} i₁ (IF a) gs (proj₁ aft))

      lg-b : ∀ {q a k e} → o q (out a) → Bounded.Lane m F o q a k e → Good k
      lg-b {a = a} _ (i , _ , (n , st) , l , _) = lane-good {d = F a} i₁ (IF a) (SG.starts i n st) l

    core-off : ∀ op {l e} → enter (Op.flatMap op F og) c₁ l e → ¬ c₁ ⊑ l
    core-off op x = proj₂ (proj₂ (proj₂ (go op x)))
      where
        go : ∀ op {l e} → enter (Op.flatMap op F og) c₁ l e → Good l
        go (mergeᶠ nothing)  x = JoinOff.good (LaneOf F) o (Ended o) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) good₁ lg (proj₁ x)
        go (mergeᶠ (just m)) x = JoinOff.good (Bounded.Lane m F o) o (Ended o) (Bounded.Indexed m F o) (λ _ _ → ⊥) (Bounded.Queued m F o)
                                   good₁ (BoundedGood.lg-b m) (proj₁ x)
        go switchᶠ           x = JoinOff.good (LaneOf F) o (Ended o) (λ _ → ⊤) (Superseded o) (λ _ → ⊥) good₁ lg (proj₁ x)
        go exhaustᶠ          x = JoinOff.good (LaneOf F) o (Ended o) (Exhaust.Run F o) (λ _ _ → ⊥) (λ _ → ⊥) good₁ lg (proj₁ x)

-- THE SAME, the joiner's branches read off the tree: a branch function
-- spelled at the use meets the tree's own only by unfolding the
-- denotation, so the branches are never spelled.
core-off-at : ∀ {Γ X Y Z} (H : Pos → Set) (c₁ : Pos) (ok : Ok H c₁) (hot-off : ∀ {h} → H h → ¬ c₁ ⊑ h) K n
                {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
            → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
            → (ρ : DenEnv Γ) (t : EmissionSet X) → lookup ρ i ≡ hot t
            → {H′ : Pos → Set} → (∀ {h e} → t h e → H h) → (∀ {h e} → t h e → c₁ ≺ h) → InvD H (hot t)
            → (∀ {h} → H′ h → H h)
            → (U : Vars Γ) → (∀ a → Reads n U (g a)) → (∀ {W} (j : W ∈ Γ) → U j → InvD H′ (lookup ρ j))
            → ∀ {l e} → enter (capprox K n o ρ) c₁ l e → ¬ c₁ ⊑ l
core-off-at H c₁ ok hot-off K n {op = op} {g = g} {i} gv refl ρ t eq to tp It i₁ U rg ux {l} {e} x =
  Off.CoreOff.core-off H c₁ ok hot-off t gv (λ a → capprox K n (g a) ρ) to tp It i₁ (λ a → inv-capproxʳ K n (g a) ρ U (rg a) ux) op
    (subst (λ d → enter (Op.flatMap op (λ a → capprox K n (g a) ρ) (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (gv x)) d)) c₁ l e) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x))

-- THE `each` ITSELF shows rows only past the subscription and off it.
each-off-at : ∀ {Γ X Y} (H : Pos → Set) (c₁ : Pos) (ok : Ok H c₁) (hot-off : ∀ {h} → H h → ¬ c₁ ⊑ h) K n
                {i : X ∈ Γ} (gv : X → List Y)
            → (ρ : DenEnv Γ) (t : EmissionSet X) → lookup ρ i ≡ hot t
            → (∀ {h e} → t h e → H h) → (∀ {h e} → t h e → c₁ ≺ h) → InvD H (hot t)
            → ∀ {l e} → enter (capprox K n (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i)) ρ) c₁ l e → c₁ ≺ l × ¬ c₁ ⊑ l
each-off-at H c₁ ok hot-off K n {i} gv ρ t eq to tp It {l} {e} x =
  proj₂ (proj₂ (Off.CoreOff.good₁ H c₁ ok hot-off t gv (λ a → Op.of (a ∷ [])) {H′ = λ _ → ⊥} to tp It (λ ()) (λ a → of-inv (a ∷ []))
    (subst (λ d → enter (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (gv x)) d) c₁ l e) eq (row-is (listed-cut K n (mergeᶠ nothing) gv i ρ) x))))
