{-# OPTIONS --safe --guardedness #-}

-- A FLATMAP'S JOINER, READ THROUGH ITS POLICY: each value's lane, which
-- values run one, and which are cut by a later value; and each lane read
-- as its value's own rows at the one subscription the schedule gives it.
module simultaneous.LaneView where

open import Data.Empty using (⊥)
open import Data.List using ([]; [_])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (Ev; EmissionSet; Den; out; end; Superseded; Work; enter; _≺_; module Joining; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import denotation.Laws.Worlds using (InvD; Ok; InvAt; ok-step; ok-in)
open import denotation.Laws.BoundedInv using (module BoundedI)
import adequacy.Cursor as AC
open import adequacy.Settle using (jlane)

-- A lane starts past its value.
starts-after : ∀ {A B} {n : ℕ} {f : A → Den B} {o : EmissionSet A} {i q ls′ s} → Bounded.Starts n f o i q ls′ s → q ≺ s
starts-after {q = q} (Bounded.room _)                    = ≺-ext q []
starts-after {q = q} (Bounded.freed _ _)                 = ≺-ext q []
starts-after {q = q} (Bounded.queued {c} _ qc _ _ _)     = ≺-trans {q} {c} {c ⊕ [ ix 1 ]} qc (≺-ext c [])

module View {A B : Set} (f : A → Den B) (o : EmissionSet A) where

  -- The value at `q`'s lane, and whether it runs one: adequacy's policy.
  Lane : FlatOp → Pos → A → EmissionSet B
  Lane op = AC.Pol.Lane (AC.polF op f o)

  Runs : FlatOp → Pos → Set
  Runs op = AC.Pol.Runs (AC.polF op f o)

  -- A later value cuts the value at `q`'s lane.
  Cut : FlatOp → Pos → Set
  Cut switchᶠ q = Σ Pos λ q′ → Σ A λ a′ → o q′ (out a′) × q ≺ q′
  Cut _       _ = ⊥

  -- A later value has cut the value at `q`'s lane by `k`.
  CutAt : FlatOp → Pos → Pos → Set
  CutAt switchᶠ = Superseded o
  CutAt _       = λ _ _ → ⊥

  -- The joiner itself.
  Join : FlatOp → EmissionSet B
  Join op = AC.JoinF op f o

-- A JOINER'S VALUE IS A LANE'S, run and not yet cut there.
join-out : ∀ {A B} op (f : A → Den B) (o : EmissionSet A) {k b} → View.Join f o op k (out b)
         → Σ Pos λ q → Σ A λ a → o q (out a) × View.Runs f o op q × View.Lane f o op q a k (out b) × ¬ View.CutAt f o op q k
join-out (mergeᶠ nothing)  f o (Joining.lane x r l nc _) = _ , _ , x , r , l , nc
join-out (mergeᶠ nothing)  f o (Joining.run () _)
join-out (mergeᶠ (just n)) f o (Joining.lane x r l nc _) = _ , _ , x , r , l , nc
join-out (mergeᶠ (just n)) f o (Joining.run () _)
join-out switchᶠ           f o (Joining.lane x r l nc _) = _ , _ , x , r , l , nc
join-out switchᶠ           f o (Joining.run () _)
join-out exhaustᶠ          f o (Joining.lane x r l nc _) = _ , _ , x , r , l , nc
join-out exhaustᶠ          f o (Joining.run () _)

-- A JOINER'S END IS ITS OUTER'S, or a lane's, run and not yet cut there.
opaque
  join-end : ∀ {A B} op (f : A → Den B) (o : EmissionSet A) {k} → View.Join f o op k end
           → o k end ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × View.Runs f o op q × View.Lane f o op q a k end × ¬ View.CutAt f o op q k
  join-end (mergeᶠ nothing)  f o (Joining.oend x _)          = inj₁ x
  join-end (mergeᶠ nothing)  f o (Joining.lane _ _ _ _ ())
  join-end (mergeᶠ nothing)  f o (Joining.lend x r l nc _ _) = inj₂ (_ , _ , x , r , l , nc)
  join-end (mergeᶠ nothing)  f o (Joining.run () _)
  join-end (mergeᶠ nothing)  f o (Joining.rend () _ _)
  join-end (mergeᶠ (just n)) f o (Joining.oend x _)          = inj₁ x
  join-end (mergeᶠ (just n)) f o (Joining.lane _ _ _ _ ())
  join-end (mergeᶠ (just n)) f o (Joining.lend x r l nc _ _) = inj₂ (_ , _ , x , r , l , nc)
  join-end (mergeᶠ (just n)) f o (Joining.run () _)
  join-end (mergeᶠ (just n)) f o (Joining.rend () _ _)
  join-end switchᶠ           f o (Joining.oend x _)          = inj₁ x
  join-end switchᶠ           f o (Joining.lane _ _ _ _ ())
  join-end switchᶠ           f o (Joining.lend x r l nc _ _) = inj₂ (_ , _ , x , r , l , nc)
  join-end switchᶠ           f o (Joining.run () _)
  join-end switchᶠ           f o (Joining.rend () _ _)
  join-end exhaustᶠ          f o (Joining.oend x _)          = inj₁ x
  join-end exhaustᶠ          f o (Joining.lane _ _ _ _ ())
  join-end exhaustᶠ          f o (Joining.lend x r l nc _ _) = inj₂ (_ , _ , x , r , l , nc)
  join-end exhaustᶠ          f o (Joining.run () _)
  join-end exhaustᶠ          f o (Joining.rend () _ _)

-- A kill before `k` is a cut by `k`.
kill-cut : ∀ {A B} op (f : A → Den B) (o : EmissionSet A) {q q′ k} → AC.Pol.Kill (AC.polF op f o) q q′ → q′ ≺ k → View.CutAt f o op q k
kill-cut switchᶠ    f o (a′ , x , lt) lt′ = _ , a′ , x , lt , lt′
kill-cut (mergeᶠ nothing)  f o ()
kill-cut (mergeᶠ (just _)) f o ()
kill-cut exhaustᶠ   f o ()

-- and each lane's working row, run and not cut there, is one.
join-in : ∀ {A B} op (f : A → Den B) (o : EmissionSet A) {q a k e} → o q (out a) → View.Runs f o op q
        → View.Lane f o op q a k e → ¬ View.CutAt f o op q k → Work e → View.Join f o op k e
join-in op f o x r l nc w = jlane op x r l (λ kl lt → nc (kill-cut op f o kl lt)) w

-- A CUT BY A ROW IS A CUT BY EVERY LATER ROW.
cutat-up : ∀ {A B} op (f : A → Den B) (o : EmissionSet A) {q k k′} → k ≺ k′ → View.CutAt f o op q k → View.CutAt f o op q k′
cutat-up switchᶠ f o {k = k} {k′} kk (q′ , a′ , x , lt , lt′) = q′ , a′ , x , lt , ≺-trans {q′} {k} {k′} lt′ kk
cutat-up (mergeᶠ _) f o kk ()
cutat-up exhaustᶠ   f o kk ()

-- A LANE'S ROW IS ITS VALUE'S OWN ROW PAST A SUBSCRIPTION THE INVARIANT
-- HOLDS AT, and any row of that subscription past it is the lane's.
lane-at : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
        → ∀ {q a k e} → enter d p q (out a) → View.Lane f (enter d p) op q a k e
        → Σ Pos λ s → Ok H s × enter (f a) s k e × s ≺ k × (∀ {c e′} → enter (f a) s c e′ → s ≺ c → View.Lane f (enter d p) op q a c e′)
lane-at (mergeᶠ nothing)  d f Id If p ok {q} x (r , sk) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , sk , _,_
lane-at (mergeᶠ (just n)) d f Id If p ok x (i , s , sb , r , sk) = s , okS sb , r , sk , λ r′ sc → i , s , sb , r′ , sc
  where open BoundedI ok n f If (Id p ok) using (okS)
lane-at switchᶠ           d f Id If p ok {q} x (r , sk) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , sk , _,_
lane-at exhaustᶠ          d f Id If p ok {q} x (r , sk) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , sk , _,_

-- That subscription lies past the lane's value.
lane-sub : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
         → ∀ {q a k e} (x : enter d p q (out a)) (l : View.Lane f (enter d p) op q a k e) → q ≺ proj₁ (lane-at op d f Id If p ok x l)
lane-sub (mergeᶠ nothing)  d f Id If p ok {q} x (r , sk)                  = ≺-ext q []
lane-sub (mergeᶠ (just n)) d f Id If p ok x (i , s , (_ , st) , r , sk) = starts-after st
lane-sub switchᶠ           d f Id If p ok {q} x (r , sk)                  = ≺-ext q []
lane-sub exhaustᶠ          d f Id If p ok {q} x (r , sk)                  = ≺-ext q []

-- Any other row of the lane is its value's row at that same subscription.
lane-fwd : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
         → ∀ {q a k e k′ e′} (x : enter d p q (out a)) (l : View.Lane f (enter d p) op q a k e) → View.Lane f (enter d p) op q a k′ e′
         → enter (f a) (proj₁ (lane-at op d f Id If p ok x l)) k′ e′
lane-fwd (mergeᶠ nothing)  d f Id If p ok x (r , _) (r′ , _) = r′
lane-fwd switchᶠ           d f Id If p ok x (r , _) (r′ , _) = r′
lane-fwd exhaustᶠ          d f Id If p ok x (r , _) (r′ , _) = r′
lane-fwd (mergeᶠ (just n)) d f Id If p ok x (i , s , sb , r , _) (i′ , s′ , sb′ , r′ , _) with BoundedI.sub-same ok n f If (Id p ok) sb sb′
... | refl = r′
