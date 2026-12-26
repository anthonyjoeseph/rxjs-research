{-# OPTIONS --safe --guardedness #-}

-- WHAT LIES UNDER A HOT'S END (`core-under`): a joiner over an `each` of
-- a lawful hot, subscribed where the hot's end is no position of its
-- world, shows nothing under that end but the `each`'s reading of it, one
-- `sub` down.  The `each` rejoins the hot one `sub` below its rows, and a
-- value's rows lie under the value; a lane's rows lie in its own world,
-- joined only to hots no row of which the end leads.
module simultaneous.RowUnder where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.EmissionSet using (Ev; out; end; EmissionSet; Den; hot; enter; shown; heard; ended; late; LaneOf; Ended;
  Superseded; _≺_; module Joining; module Values; module Bounded; module Exhaust; module Op)
open import denotation.Laws.Worlds using (W⁼; here; inW; step; plain-ix; Real; Ok; InvAt; InvD; Lawful; _⊑_; ⊑-cmp; ⊑-≼; ⊑-snoc;
  ⊕-identityʳ; nest; ok-in; real-snoc; Lead; lead; l-root; l-in; l-hot)
open import denotation.Laws.Worlds.Leaves using (of-inv)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.SchedGood using (module SchedGood)
open import simultaneous.TableDen using (w-mono; ok-mono)

-- Not a value.
NotOut : ∀ {X : Set} → Ev X → Set
NotOut e = ∀ {a} → e ≡ out a → ⊥

-- Subscribed at `c₁` under the hot rows `H`, the hot's end `es` no
-- position of the world.
module Under (H : Pos → Set) (c₁ es : Pos) (ok : Ok H c₁) (no-c₁ : W⁼ H c₁ es → ⊥) where

  -- In the world, reachable, and led by no end.
  Good : Pos → Set
  Good s = W⁼ H c₁ s × Real s × ¬ es ⊑ s

  off : ∀ {s} → Good s → ¬ es ⊑ s
  off g = proj₂ (proj₂ g)

  -- A good position's child is good: the end is no world position.
  kid-good : ∀ {q i} → Good q → Good (q ⊕ [ ix i ])
  kid-good {q} (w , r , nl) =
    inW (step w plain-ix) , real-snoc q plain-ix r ,
    λ le → [ nl , (λ eq → no-c₁ (subst (W⁼ H c₁) (sym eq) (inW (step w plain-ix)))) ]′ (⊑-snoc q le)

  private
    ok-at : ∀ {s} → W⁼ H c₁ s → Real s → Ok H s
    ok-at here    _ = ok
    ok-at (inW v) r = ok-in ok v r

  -- A LANE SUBSCRIBED WHERE GOOD stays good, its hots no row of which the
  -- end leads: an end in the lane's world lies in the subscription's.
  lane-off : ∀ {Z H′} {d : Den Z} → (∀ {h} → H′ h → H h) → (∀ {h} → H′ h → ¬ es ⊑ h) → InvD H′ d
           → ∀ {s k e} → Good s → enter d s k e → Good k
  lane-off {H′ = H′} i₁ i₂ I {s} (w , r , nl) x = inW (nest w (w-mono i₁ (InvAt.world J x))) , InvAt.real J x , λ le → go (lead (inW (InvAt.world J x)) le)
    where
      J = I s (ok-mono i₁ (ok-at w r))
      go : Lead H′ s es → ⊥
      go (l-root le′)   = nl le′
      go (l-in v)       = no-c₁ (inW (nest w (w-mono i₁ v)))
      go (l-hot hh le′) = i₂ hh le′

  -- An outer's values are good where it shows nothing under the end but
  -- its reading of it.
  good-of : ∀ {X} {o : EmissionSet X} → InvAt H c₁ o → (∀ {r e} → o r e → es ⊑ r → r ≡ es ⊕ [ sub c₁ ] × NotOut e)
          → ∀ {q a} → o q (out a) → Good q
  good-of I u x = inW (InvAt.world I x) , InvAt.real I x , λ le → proj₂ (u x le) refl

  -- A JOINER over such an outer, its lanes good, shows nothing under the
  -- end but the outer's reading of it.
  module JoinUnder {X Y : Set} (Lane : Pos → X → EmissionSet Y) (o : EmissionSet X) (Over Runs : Pos → Set)
                   (Cut : Pos → Pos → Set) (Hand : Pos → Set)
                   (o-under : ∀ {r e} → o r e → es ⊑ r → r ≡ es ⊕ [ sub c₁ ] × NotOut e)
                   (o-good : ∀ {q a} → o q (out a) → Good q)
                   (lane-good : ∀ {q a k e} → o q (out a) → Lane q a k e → Good k) where
    module J = Joining Lane o (λ _ _ → ⊥) Over Runs Cut Hand

    under : ∀ {r e} → J.JoinT r e → es ⊑ r → r ≡ es ⊕ [ sub c₁ ] × NotOut e
    under (J.val x)             le = ⊥-elim (off (kid-good (o-good x)) le)
    under (J.step x)            le = proj₁ (o-under x le) , λ ()
    under (J.opin x)            le = proj₁ (o-under x le) , λ ()
    under (J.oend x _)          le = proj₁ (o-under x le) , λ ()
    under (J.opass x _)         le = proj₁ (o-under x le) , λ ()
    under (J.lane x _ l _ _)    le = ⊥-elim (off (lane-good x l) le)
    under (J.lend x _ l _ _ _)  le = ⊥-elim (off (lane-good x l) le)
    under (J.lpass x _ l _ _ _) le = ⊥-elim (off (lane-good x l) le)
    under (J.hand x _ l _ _)    le = ⊥-elim (off (kid-good (lane-good x l)) le)
    under (J.left x _ l _ _)    le = ⊥-elim (off (lane-good x l) le)
    under (J.run () _)
    under (J.rend () _ _)
    under (J.rpass () _ _)
    under (J.rhand () _)

  -- A LAWFUL HOT ending at `es`, rejoined at `c₁` before its end: what it
  -- shows under the end is the end, one `sub` down.
  module RejoinUnder {X : Set} (t : EmissionSet X) (L : Lawful t) (te : t es end) (lp : (c₁ ⊕ [ last ]) ≺ es) where
    -- The end leads no row of the hot but itself.
    hl : ∀ {h e zs} → t h e → es ⊑ (h ⊕ zs) → h ≡ es
    hl {h} {e} {zs} y le with ⊑-cmp es h le (zs , refl)
    ... | inj₁ ([] , eq)        = trans eq (⊕-identityʳ es)
    ... | inj₁ ((_ ∷ _) , eq) = ⊥-elim (Lawful.flat L te (subst (λ z → t z e) eq y))
    ... | inj₂ ([] , eq)        = sym (trans eq (⊕-identityʳ h))
    ... | inj₂ ((_ ∷ _) , eq) = ⊥-elim (Lawful.flat L y (subst (λ z → t z end) eq te))

    notout : ∀ {e} → t es e → NotOut e
    notout y eq with trans (sym eq) (Lawful.func L y te)
    ... | ()

    rj-under : ∀ {r e} → enter (hot t) c₁ r e → es ⊑ r → r ≡ es ⊕ [ sub c₁ ] × NotOut e
    rj-under (shown y _ _ , _) le with hl y le
    ... | refl = refl , notout y
    rj-under (heard y _ , _) le with hl y le
    ... | refl = refl , λ ()
    rj-under (ended y _ , _) le with hl y le
    ... | refl = refl , λ ()
    rj-under (late _ _ , _) le = ⊥-elim (⊑-≼ {es} {c₁ ⊕ [ last ]} le lp)

  -- AN `each` over the hot: its values' rows lie under the values.
  module EachUnder {X Y : Set} (t : EmissionSet X) (g : X → List Y) (L : Lawful t) (te : t es end) (lp : (c₁ ⊕ [ last ]) ≺ es)
                   (It : InvD H (hot t)) where
    open RejoinUnder t L te lp using (rj-under)

    private
      o : EmissionSet X
      o = enter (hot t) c₁
      og : ∀ {q a} → o q (out a) → Good q
      og = good-of {o = o} (It c₁ ok) rj-under
      module JU = JoinUnder (LaneOf (λ x → Op.of (g x))) o (Ended o) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) rj-under og
                    (λ {_} {a} x l → lane-off {H′ = λ _ → ⊥} {d = Op.of (g a)} (λ ()) (λ ()) (of-inv (g a)) (kid-good (og x)) (proj₁ l))

    each-under : ∀ {r e} → enter (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (g x)) (hot t)) c₁ r e → es ⊑ r → r ≡ es ⊕ [ sub c₁ ] × NotOut e
    each-under x = JU.under (proj₁ x)

  -- THE JOINER over the `each`, its lanes reading hots no row of which
  -- the end leads.
  module CoreUnder {X Y Z : Set} (t : EmissionSet X) (g : X → List Y) (F : Y → Den Z) {H′ : Pos → Set} (L : Lawful t) (te : t es end)
                   (lp : (c₁ ⊕ [ last ]) ≺ es) (It : InvD H (hot t)) (i₁ : ∀ {h} → H′ h → H h) (i₂ : ∀ {h} → H′ h → ¬ es ⊑ h)
                   (IF : ∀ a → InvD H′ (F a)) where
    open EachUnder t g L te lp It using (each-under)

    private
      O : Den Y
      O = Op.flatMap (mergeᶠ nothing) (λ x → Op.of (g x)) (hot t)
      o : EmissionSet Y
      o = enter O c₁
      og : ∀ {q a} → o q (out a) → Good q
      og = good-of {o = o} (flatMap-inv (mergeᶠ nothing) {f = λ x → Op.of (g x)} {s = hot t} It (λ a → of-inv (g a)) c₁ ok) each-under

      lg : ∀ {q a k e} → o q (out a) → LaneOf F q a k e → Good k
      lg {a = a} x l = lane-off {d = F a} i₁ i₂ (IF a) (kid-good (og x)) (proj₁ l)

      module V = Values o

      nth-o : ∀ {i q a} → V.Nth i q a → o q (out a)
      nth-o (V.first x _)    = x
      nth-o (V.next _ x _ _) = x

    -- A bounded merge's lanes start at a value's child or a lane's end's.
    module BoundedGood (m : ℕ) where
      private
        module SG = SchedGood m F o Good kid-good (λ _ n → og (nth-o n))
                      (λ i {a = a} _ _ gs aft → lane-off {d = F a} i₁ i₂ (IF a) gs (proj₁ aft))

      lg-b : ∀ {q a k e} → o q (out a) → Bounded.Lane m F o q a k e → Good k
      lg-b {a = a} _ (i , _ , (n , st) , l , _) = lane-off {d = F a} i₁ i₂ (IF a) (SG.starts i n st) l

    core-under : ∀ op {l e} → enter (Op.flatMap op F O) c₁ l e → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
    core-under (mergeᶠ nothing) x le =
      proj₁ (JoinUnder.under (LaneOf F) o (Ended o) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) each-under og lg (proj₁ x) le)
    core-under (mergeᶠ (just m)) x le =
      proj₁ (JoinUnder.under (Bounded.Lane m F o) o (Ended o) (Bounded.Indexed m F o) (λ _ _ → ⊥) (Bounded.Queued m F o)
               each-under og (BoundedGood.lg-b m) (proj₁ x) le)
    core-under switchᶠ x le =
      proj₁ (JoinUnder.under (LaneOf F) o (Ended o) (λ _ → ⊤) (Superseded o) (λ _ → ⊥) each-under og lg (proj₁ x) le)
    core-under exhaustᶠ x le =
      proj₁ (JoinUnder.under (LaneOf F) o (Ended o) (Exhaust.Run F o) (λ _ _ → ⊥) (λ _ → ⊥) each-under og lg (proj₁ x) le)
