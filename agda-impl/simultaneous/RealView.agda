{-# OPTIONS --safe --guardedness #-}

-- A FLATMAP'S JOINER, READ THROUGH ITS POLICY: each value's lane, which
-- values run one, and which are cut by a later value.  The joiner has
-- ended by an instant once its outer has and every lane run and never
-- cut has (`real-ends`).
module simultaneous.RealView where

open import denotation.Laws.Instants using (Finite)
open import simultaneous.CutEnv using (full; ∈-stable)
open import Data.Empty using (⊥)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_)
open import Data.Unit using (⊤)
open import Relation.Nullary using (¬_)

open import Data.List using (List)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (DenEnv; enter)
open import denotation.Laws.Worlds using (InvD; Ok; InvAt; ⊕-injˡ; ok-step; ok-in; ⊑-refl)
import denotation.Laws.JoinInv as JoinInv
import adequacy.Cursor as AC
open import adequacy.Settle using (jlane)
open import Data.Nat.Properties using (<-cmp)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import simultaneous.CutEnv using (upto; ev)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import denotation.Position using (ix; _⊕_)
open import denotation.EmissionSet using (Ev; Ended; Superseded; _≼_; Work; module Joining; module Values)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≼-or-≻; ≺→≼; ≺-trans; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Count using (em)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Up using (up; up-⊕)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (EmissionSet; Den; out; end; After; LaneOf; _≺_; Truncate; module Bounded; module Exhaust)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Instants using (_≺ⁱ_)
open import simultaneous.LaneLayers using (starts-after)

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

  -- The outer has ended by the instant `I`,
  OuterBy : _ → Set
  OuterBy I = Σ Pos λ c → o c end × ¬ (I ≺ⁱ instantOf c)

  -- and so has every lane run and never cut.
  LanesBy : FlatOp → _ → Set
  LanesBy op I = ∀ {q a} → o q (out a) → Runs op q → ¬ Cut op q → ¬ ¬ Σ Pos λ c → Lane op q a c end × ¬ (I ≺ⁱ instantOf c)

-- An elaborated flatMap's policy's joiner, read past finitely many rows, is a row of it.
real-from : ∀ m op {Γ A B} (F : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (E : DenEnv Γ) p {k e}
          → Truncate (View.Join (λ a → ev m (F a) E) (enter (ev m s E) p) op) k e → enter (ev m (flatMap op F s) E) p k e
real-from (upto _ _) (mergeᶠ nothing)  F s E p x = x
real-from (upto _ _) (mergeᶠ (just _)) F s E p x = x
real-from (upto _ _) switchᶠ           F s E p x = x
real-from (upto _ _) exhaustᶠ          F s E p x = x

-- and an elaborated flatMap's row is its policy's joiner's.
real-to : ∀ m op {Γ A B} (F : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (E : DenEnv Γ) p {k e}
        → enter (ev m (flatMap op F s) E) p k e → Truncate (View.Join (λ a → ev m (F a) E) (enter (ev m s E) p) op) k e
real-to (upto _ _) (mergeᶠ nothing)  F s E p x = x
real-to (upto _ _) (mergeᶠ (just _)) F s E p x = x
real-to (upto _ _) switchᶠ           F s E p x = x
real-to (upto _ _) exhaustᶠ          F s E p x = x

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

-- Two rows of one lane are its value's own rows at one subscription.
lane-at₂ : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
         → ∀ {q a k e k′ e′} → enter d p q (out a) → View.Lane f (enter d p) op q a k e → View.Lane f (enter d p) op q a k′ e′
         → Σ Pos λ s → Ok H s × enter (f a) s k e × enter (f a) s k′ e′
lane-at₂ (mergeᶠ nothing)  d f Id If p ok {q} x (r , _) (r′ , _) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , r′
lane-at₂ switchᶠ           d f Id If p ok {q} x (r , _) (r′ , _) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , r′
lane-at₂ exhaustᶠ          d f Id If p ok {q} x (r , _) (r′ , _) = _ , ok-step q (ok-in ok (InvAt.world (Id p ok) x) (InvAt.real (Id p ok) x)) , r , r′
lane-at₂ (mergeᶠ (just n)) d f Id If p ok x (i , s , sb , r , _) (i′ , s′ , sb′ , r′ , _) with BoundedI.sub-same ok n f If (Id p ok) sb sb′
... | refl = s , BoundedI.okS ok n f If (Id p ok) sb , r , r′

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

private
  out-end : ∀ {B : Set} {b : B} → _≡_ {A = Ev B} (out b) end → ⊥
  out-end ()

-- TWO LANES WITH A VALUE AT ONE POSITION ARE ONE OUTER VALUE'S.
lane-one : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
         → ∀ {q q′ a a′ y b b′} → enter d p q (out a) → enter d p q′ (out a′)
         → View.Lane f (enter d p) op q a y (out b) → View.Lane f (enter d p) op q′ a′ y (out b′) → q ≡ q′
lane-one (mergeᶠ nothing)  d f Id If p ok x x′ l l′ = JoinInv.Join.one-lane ok f If (Id p ok) x x′ l l′
lane-one switchᶠ           d f Id If p ok x x′ l l′ = JoinInv.Join.one-lane ok f If (Id p ok) x x′ l l′
lane-one exhaustᶠ          d f Id If p ok x x′ l l′ = JoinInv.Join.one-lane ok f If (Id p ok) x x′ l l′
lane-one (mergeᶠ (just n)) d f Id If p ok {y = y} x x′ (i , s , sb , l) (i′ , s′ , sb′ , l′) with <-cmp i i′
... | tri< lt _ _ = ⊥-elim (BI.x-lead sb sb′ (BI.rel lt sb sb′) (row sb l) (row sb′ l′) (⊑-refl y))
  where module BI = BoundedI ok n f If (Id p ok)
        row : ∀ {i q s a b} → Bounded.Sub n f (enter d p) i q s a → After (f a) s y (out b) → BI.Lr a s y
        row sb l = BI.lr-row l (λ l″ _ → out-end (InvAt.func (BI.LI sb) (proj₁ l) (proj₁ l″)))
... | tri≈ _ refl _ = proj₁ (BI.sub-fun sb sb′)
  where module BI = BoundedI ok n f If (Id p ok)
... | tri> _ _ gt = ⊥-elim (BI.x-lead sb′ sb (BI.rel gt sb′ sb) (row sb′ l′) (row sb l) (⊑-refl y))
  where module BI = BoundedI ok n f If (Id p ok)
        row : ∀ {i q s a b} → Bounded.Sub n f (enter d p) i q s a → After (f a) s y (out b) → BI.Lr a s y
        row sb l = BI.lr-row l (λ l″ _ → out-end (InvAt.func (BI.LI sb) (proj₁ l) (proj₁ l″)))

-- The latest of finitely many positions where `P` holds.
nn-max : ∀ (P : Pos → Set) (L : List Pos) → (∀ {c} → P c → c ∈ L) → ∀ {c₀} → P c₀
       → ¬ ¬ Σ Pos λ c → P c × (∀ {c′} → P c′ → c′ ≼ c)
nn-max P L inL {c₀} p₀ ¬g = go L λ where
    (inj₁ (c , pc , _ , mx)) → ¬g (c , pc , λ pc′ → mx pc′ (inL pc′))
    (inj₂ none)              → none p₀ (inL p₀)
  where
    Res : List Pos → Set
    Res L′ = (Σ Pos λ c → P c × c ∈ L′ × (∀ {c′} → P c′ → c′ ∈ L′ → c′ ≼ c)) ⊎ (∀ {c′} → P c′ → c′ ∈ L′ → ⊥)

    yes : ∀ {x L′} → P x → Res L′ → Res (x ∷ L′)
    yes {x} px (inj₁ (c , pc , ci , mx)) with ≼-or-≻ c x
    ... | inj₁ cx = inj₁ (x , px , here refl , λ { pc′ (here refl) → ≼-refl {x} ; pc′ (there i) → ≼-trans {_} {c} {x} (mx pc′ i) cx })
    ... | inj₂ xc = inj₁ (c , pc , there ci , λ { pc′ (here refl) → ≺→≼ {x} {c} xc ; pc′ (there i) → mx pc′ i })
    yes {x} px (inj₂ none) = inj₁ (x , px , here refl , λ { pc′ (here refl) → ≼-refl {x} ; pc′ (there i) → ⊥-elim (none pc′ i) })

    no : ∀ {x L′} → ¬ P x → Res L′ → Res (x ∷ L′)
    no ¬px (inj₁ (c , pc , ci , mx)) = inj₁ (c , pc , there ci , λ { pc′ (here refl) → ⊥-elim (¬px pc′) ; pc′ (there i) → mx pc′ i })
    no ¬px (inj₂ none)               = inj₂ λ { pc′ (here refl) → ¬px pc′ ; pc′ (there i) → none pc′ i }

    go : ∀ L′ → ¬ Res L′ → ⊥
    go []       k = k (inj₂ λ _ ())
    go (x ∷ L′) k = go L′ λ r → k (no (λ px → k (yes px r)) r)

-- What holds of each of finitely many values, at one value per position,
-- holds of all of them.
nn-all : ∀ {A : Set} (R P : Pos → A → Set) (ks : List Pos)
       → (∀ {q a} → R q a → (q ⊕ [ ix 0 ]) ∈ ks) → (∀ {q a a′} → R q a → R q a′ → a ≡ a′)
       → (∀ {q a} → R q a → ¬ ¬ P q a) → ¬ ¬ (∀ {q a} → R q a → P q a)
nn-all {A} R P ks mem func each ¬all = go ks λ g → ¬all λ r → g r (mem r)
  where
    Gs : List Pos → Set
    Gs ks′ = ∀ {q a} → R q a → (q ⊕ [ ix 0 ]) ∈ ks′ → P q a

    go : ∀ ks′ → ¬ Gs ks′ → ⊥
    go []         κ = κ λ _ ()
    go (k₀ ∷ ks′) κ = go ks′ λ g → em {P = Σ Pos λ q → Σ A λ a → k₀ ≡ q ⊕ [ ix 0 ] × R q a}
      (λ (q₀ , a₀ , eq , r₀) ¬G → each r₀ λ p₀ → ¬G λ where
        {q} r (here e) → yes r r₀ p₀ (⊕-injˡ q q₀ (trans e eq))
        r (there i)    → g r i)
      (λ no ¬G → ¬G λ where
        {q} {a} r (here e) → ⊥-elim (no (q , a , sym e , r))
        r (there i)        → g r i)
      κ
      where
        yes : ∀ {q a q₀ a₀} → R q a → R q₀ a₀ → P q₀ a₀ → q ≡ q₀ → P q a
        yes r r₀ p₀ refl with func r r₀
        ... | refl = p₀

-- A FINITE JOINER HAS ENDED BY AN INSTANT once
-- its outer and every lane run and never cut have: at the last of those
-- ends every part running has ended, and nothing is handed on past it.
module Ends {A B : Set} (Lane : Pos → A → EmissionSet B) (o : EmissionSet A) (Bg : EmissionSet B)
            (Runs : Pos → Set) (Cut : Pos → Pos → Set) (Hand : Pos → Set)
            (CutV : Pos → Set) (cut-v : ∀ {q c} → Cut q c → CutV q) where
  open Joining Lane o Bg (Ended o) Runs Cut Hand

  Rel : Pos → A → Set
  Rel q a = o q (out a) × Runs q × ¬ CutV q

  module _ {I c₀} (oc : o c₀ end) (ic₀ : ¬ (I ≺ⁱ instantOf c₀))
           (lanes : ∀ {q a} → Rel q a → Σ Pos λ c → Lane q a c end × ¬ (I ≺ⁱ instantOf c))
           (cut-late : ∀ {q c} → CutV q → c₀ ≼ c → Cut q c)
           (hand-past : ∀ {c} → Hand c → Σ Pos λ q → Σ A λ a → Rel q a × (∀ {c′} → Lane q a c′ end → c ≺ c′)) where

    -- Where the outer ends, or a lane run and never cut, by `I`.
    Cand : Pos → Set
    Cand c = ((c ≡ c₀) ⊎ (Σ Pos λ q → Σ A λ a → Rel q a × Lane q a c end)) × ¬ (I ≺ⁱ instantOf c)

    at-max : ∀ {c} → Cand c → (∀ {c′} → Cand c′ → c′ ≼ c) → JoinT c end
    at-max {c} cc mx with proj₁ cc
    ... | inj₁ refl                       = oend oc done
      where
        done : Done c
        done = (c₀ , oc , mx (inj₁ refl , ic₀)) , λ {q} {a} x r _ nct →
          let (c′ , l′ , i′) = lanes (x , r , λ cv → nct (cut-late cv (mx (inj₁ refl , ic₀)))) in
          c′ , l′ , mx (inj₂ (q , a , (x , r , λ cv → nct (cut-late cv (mx (inj₁ refl , ic₀)))) , l′) , i′)
    ... | inj₂ (q , a , (x , r , nv) , l) = lend x r l (λ ct → nv (cut-v ct)) nh done
      where
        done : Done c
        done = (c₀ , oc , mx (inj₁ refl , ic₀)) , λ {q′} {a′} x′ r′ _ nct →
          let (c′ , l′ , i′) = lanes (x′ , r′ , λ cv → nct (cut-late cv (mx (inj₁ refl , ic₀)))) in
          c′ , l′ , mx (inj₂ (q′ , a′ , (x′ , r′ , λ cv → nct (cut-late cv (mx (inj₁ refl , ic₀)))) , l′) , i′)
        nh : ¬ Hand c
        nh h with hand-past h
        ... | q′ , a′ , rl , aft with lanes rl
        ...   | c′ , l′ , i′ = mx (inj₂ (q′ , a′ , rl , l′) , i′) (aft l′)

    -- Each candidate is where the joiner has a row, or one step down.
    ev-at : ∀ {c} → Cand c → ¬ ¬ ((Σ (Ev B) λ e → JoinT c e) ⊎ (Σ (Ev B) λ e → JoinT (c ⊕ [ ix 0 ]) e))
    ev-at {c} cc with proj₁ cc
    ... | inj₁ refl = em (λ d ¬r → ¬r (inj₁ (_ , oend oc d))) (λ nd ¬r → ¬r (inj₁ (_ , opass oc nd)))
    ... | inj₂ (q , a , (x , r , nv) , l) =
      em (λ h ¬r → ¬r (inj₂ (_ , hand x r l (λ ct → nv (cut-v ct)) h)))
         (λ nh → em (λ d ¬r → ¬r (inj₁ (_ , lend x r l (λ ct → nv (cut-v ct)) nh d)))
                    (λ nd ¬r → ¬r (inj₁ (_ , lpass x r l (λ ct → nv (cut-v ct)) nh nd))))

    ends : Finite JoinT → ¬ ¬ Σ Pos λ y → Truncate JoinT y end × ¬ (I ≺ⁱ instantOf y)
    ends F@(ks , h) ¬g = nn-max Cand (ks ++ L.map up ks) inL (inj₁ refl , ic₀) λ (c , cc , mx) → ¬g (c , full F (at-max cc mx) , proj₂ cc)
      where
        inL : ∀ {c} → Cand c → c ∈ ks ++ L.map up ks
        inL {c} cc = ∈-stable λ ¬i → ev-at cc λ where
          (inj₁ (_ , j)) → ¬i (∈-++⁺ˡ (h j))
          (inj₂ (_ , j)) → ¬i (∈-++⁺ʳ ks (subst (_∈ L.map up ks) (up-⊕ c (ix 0)) (∈-map⁺ up (h j))))

  -- The same, each lane known to end by `I` only up to double negation:
  -- the outer's values are finitely many rows of it.
  ends¬ : ∀ {I c₀} → o c₀ end → ¬ (I ≺ⁱ instantOf c₀)
        → (∀ {q a} → Rel q a → ¬ ¬ Σ Pos λ c → Lane q a c end × ¬ (I ≺ⁱ instantOf c))
        → (∀ {q c} → CutV q → c₀ ≼ c → Cut q c)
        → (∀ {c} → Hand c → Σ Pos λ q → Σ A λ a → Rel q a × (∀ {c′} → Lane q a c′ end → c ≺ c′))
        → (∀ {q a a′} → o q (out a) → o q (out a′) → a ≡ a′)
        → Finite JoinT → ¬ ¬ Σ Pos λ y → Truncate JoinT y end × ¬ (I ≺ⁱ instantOf y)
  ends¬ {I} oc ic₀ ln cl hp func F ¬g =
    nn-all Rel (λ q a → Σ Pos λ c → Lane q a c end × ¬ (I ≺ⁱ instantOf c)) (proj₁ F) (λ (x , _) → proj₂ F (val x))
      (λ (x , _) (x′ , _) → func x x′) ln λ lanes → ends oc ic₀ lanes cl hp F ¬g

-- The i-th value is a value.
nth-out : ∀ {A} {o : EmissionSet A} {i q a} → Values.Nth o i q a → o q (out a)
nth-out (Values.first x _)       = x
nth-out (Values.next _ x _ _)    = x

-- One value at a position.
o-func : ∀ {A H} {d : Den A} → InvD H d → ∀ p → Ok H p → ∀ {q a a′} → enter d p q (out a) → enter d p q (out a′) → a ≡ a′
o-func Id p ok x x′ with InvAt.func (Id p ok) x x′
... | refl = refl

-- EACH POLICY'S JOINER, FINITE, HAS ENDED BY AN INSTANT once its outer and every lane run and never cut have.
real-ends : ∀ {A B H} op (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) p (ok : Ok H p)
          → (∀ {q a c} → enter d p q (out a) → enter d p c end → q ≺ c) → Finite (View.Join f (enter d p) op) → ∀ {I}
          → View.OuterBy f (enter d p) I → View.LanesBy f (enter d p) op I
          → ¬ ¬ Σ Pos λ y → Truncate (View.Join f (enter d p) op) y end × ¬ (I ≺ⁱ instantOf y)
real-ends (mergeᶠ nothing) d f Id If p ok be F (c₀ , oc , ic) ln =
  Ends.ends¬ (LaneOf f) (enter d p) (λ _ _ → ⊥) (λ _ → ⊤) (λ _ _ → ⊥) (λ _ → ⊥) (λ _ → ⊥) (λ ())
    oc ic (λ (x , r , nv) → ln x r nv) (λ ()) (λ ()) (o-func {d = d} Id p ok) F
real-ends (mergeᶠ (just n)) d f Id If p ok be F (c₀ , oc , ic) ln =
  Ends.ends¬ (Bounded.Lane n f o) o (λ _ _ → ⊥) (Bounded.Indexed n f o) (λ _ _ → ⊥) (Bounded.Queued n f o) (λ _ → ⊥) (λ ())
    oc ic (λ (x , r , nv) → ln x r nv) (λ ()) hp (o-func {d = d} Id p ok) F
  where
    o = enter d p
    open BoundedI ok n f If (Id p ok) using (sub-same)
    hp : ∀ {c} → Bounded.Queued n f o c → Σ Pos λ q → Σ _ λ a → Ends.Rel (Bounded.Lane n f o) o (λ _ _ → ⊥) (Bounded.Indexed n f o)
           (λ _ _ → ⊥) (Bounded.Queued n f o) (λ _ → ⊥) (λ ()) q a × (∀ {c′} → Bounded.Lane n f o q a c′ end → c ≺ c′)
    hp {c} (i , q , a , sb) = q , a , (nth-out (proj₁ sb) , (i , a , proj₁ sb) , λ ()) ,
      λ { {c′} (_ , s′ , sb′ , (_ , lt)) → ≺-trans {c} {c ⊕ [ ix 1 ]} {c′} (≺-ext c []) (subst (_≺ c′) (sym (sub-same sb sb′)) lt) }
real-ends switchᶠ d f Id If p ok be F (c₀ , oc , ic) ln =
  Ends.ends¬ (LaneOf f) (enter d p) (λ _ _ → ⊥) (λ _ → ⊤) (Superseded (enter d p)) (λ _ → ⊥) (View.Cut f (enter d p) switchᶠ)
    (λ (q′ , a′ , x , lt , _) → q′ , a′ , x , lt)
    oc ic (λ (x , r , nv) → ln x r nv) (λ (q′ , a′ , x , lt) c₀c → q′ , a′ , x , lt , ≺-≼-≺ {q′} {c₀} {_} (be x oc) c₀c) (λ ())
    (o-func {d = d} Id p ok) F
real-ends exhaustᶠ d f Id If p ok be F (c₀ , oc , ic) ln =
  Ends.ends¬ (LaneOf f) (enter d p) (λ _ _ → ⊥) (Exhaust.Run f (enter d p)) (λ _ _ → ⊥) (λ _ → ⊥) (λ _ → ⊥) (λ ())
    oc ic (λ (x , r , nv) → ln x r nv) (λ ()) (λ ()) (o-func {d = d} Id p ok) F

