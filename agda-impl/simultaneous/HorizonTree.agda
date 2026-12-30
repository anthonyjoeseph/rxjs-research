{-# OPTIONS --safe --guardedness #-}

-- WHERE A PROGRAM'S CUTS HANG, READ OFF ITS TREE.  A program's cut at
-- `N` is its listing at depth `N` (`Cut`), and its boundaries there are
-- a function of the tree alone (`bd`): nobody chooses them.  A leaf
-- that never moves has none; a spin has its next tick; a one-to-one
-- former keeps its child's, a take those no failing value precedes
-- (`TakeBd`); a connect keeps its body's and its source's as the body
-- lives (`ConnBd`), the body reading the source's as its hot's; a
-- reader has its hot's (`BdEnv`).
--
-- The plain program and its elaboration are both trees, so each has
-- its boundaries by this one function, and one proof bounds both
-- (`simultaneous.TreeBounded`) — but for one former.  The elaborated
-- flatMap's scan watches every connect in scope until its own branches
-- are done, so it hangs wherever a hot in scope does; the plain flatMap
-- watches nothing.  So the plain reading (`bdP`) hangs a flatMap at its
-- scope's hots too, until it ends (`FlatW`), and the elaborated (`bd`)
-- reads the watch off its tree.  And an elaborated hot's source is
-- annotated, the annotation holding its burst: so a body reads its hot's
-- boundaries as its reading has them (`HotTag.hot-bd`).
module simultaneous.HorizonTree where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline; start; seat; tape)
open import denotation.EmissionSet using (EmissionSet; Ev; end; _≺_; InE; At; Superseded; module ExhaustOn; module Bounded)
open import denotation.Laws.ColdInv using (depth)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.Horizon using (Tag; free; hold; module SpinB; module TakeBd; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd; module CcJ)
open import simultaneous.HotTag using (hot-bd)

------------------------------------------------------------------------
-- A program's cuts

-- The cut at `N`: the listing at depth `N`, three rows deep at least.
Cut : ∀ {Γ A} → ℕ → Obs Timeline Γ A → (ℕ → All Tb.Listed Γ) → Pos → ℕ → EmissionSet A
Cut n o ρ p N = TR (listC (3 + N) n o (ρ N) p)

-- A connect's source, listed in full under the connect's second label.
srcL : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → Pos → ℕ → Tb.Listed A
srcL n s uρ p N = proj₁ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))

-- The scope a connect's body reads: the source's hot, then the rest.
bodyρ : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} → (∀ N → UncutEnv (ρ N)) → Pos → ℕ → All Tb.Listed (A ∷ Γ)
bodyρ n s {ρ} uρ p N = hotOf (srcL n s uρ p N) ∷ ρ N

bodyU : ∀ {Γ A} n (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) p → ∀ N → UncutEnv (bodyρ n s uρ p N)
bodyU n s uρ p N = proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , uρ N

------------------------------------------------------------------------
-- Boundaries, per hot and per tree

-- Each hot in scope has its boundaries: its source's.
BdEnv : List Set → Set₁
BdEnv Γ = ∀ {X : Set} → X ∈ Γ → ℕ → Pos → Tag → Set

infixr 5 _∷ᵇ_
_∷ᵇ_ : ∀ {Γ} {A : Set} → (ℕ → Pos → Tag → Set) → BdEnv Γ → BdEnv (A ∷ Γ)
(B ∷ᵇ β) (here refl) = B
(B ∷ᵇ β) (there i)   = β i

-- Some hot's in scope.
EnvB : ∀ {Γ} → BdEnv Γ → ℕ → Pos → Tag → Set
EnvB {[]}    β N b g = ⊥
EnvB {_ ∷ Γ} β N b g = β (here refl) N b g ⊎ EnvB {Γ} (λ {X} i → β {X} (there i)) N b g

-- A join's boundaries, from its outer's cuts and boundaries and each
-- lane's, by the lane's value and subscription.
JoinBdT : Set₁
JoinBdT = ∀ {A B : Set} → Pos
        → (ℕ → EmissionSet A) → (ℕ → Pos → Tag → Set)
        → (A → Pos → ℕ → EmissionSet B) → (A → Pos → ℕ → Pos → Tag → Set)
        → ℕ → Pos → Tag → Set

-- A CONCURRENCY-BOUNDED MERGE'S: its outer's, and every lane's at the
-- subscription its queue gives it.
cc-bd : ℕ → JoinBdT
cc-bd k p o Bdo L BdL N = JoinBd.JBd (o N) (Bounded.Indexed k (CcJ.fD k o L N) (o N)) (λ _ _ → ⊥) (Bdo N) (CcJ.LBd k o L BdL N)

-- A COLD'S BOUNDARY at `N`: the row its listing at `N` stops short of,
-- the stream's next.
cold-bd : ∀ {A} → Timeline A → Pos → ℕ → Pos → Tag → Set
cold-bd {A} c p N b g = g ≡ free × Σ (Ev A) λ e → Σ (InE (start (seat c p) (tape c)) b e) λ x → depth x ≡ 3 + N

-- A MERGE'S BOUNDARIES: its outer's, and every value's lane's, subscribed
-- under the value's row.
merge-bd : JoinBdT
merge-bd p o Bdo L BdL N = JoinBd.JBd (o N) (λ _ → ⊤) (λ _ _ → ⊥) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N)

-- A SWITCH'S: its outer's, and every lane's before the next value.
sw-bd : JoinBdT
sw-bd p o Bdo L BdL N = JoinBd.JBd (o N) (λ _ → ⊤) (Superseded (o N)) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N)

-- AN EXHAUST'S: its outer's, and every running lane's.
ex-bd : JoinBdT
ex-bd p o Bdo L BdL N = JoinBd.JBd (o N) (ExhaustOn.Run (At (λ a s → L a s N)) (o N)) (λ _ _ → ⊥) (Bdo N) (λ q a → BdL a (q ⊕ [ ix 1 ]) N)

join-bd : FlatOp → JoinBdT
join-bd (mergeᶠ nothing)  = merge-bd
join-bd (mergeᶠ (just k)) = cc-bd k
join-bd switchᶠ           = sw-bd
join-bd exhaustᶠ          = ex-bd

-- A PLAIN FLATMAP'S WATCHED BOUNDARIES: its own, and every hot's in
-- scope held no later than its end.
module FlatW {A : Set} {Γ} (c : ℕ → EmissionSet A) (β : BdEnv Γ) (Own : ℕ → Pos → Tag → Set) where

  -- An end of the flatMap lies before `w`.
  Ended : ℕ → Pos → Set
  Ended N w = Σ Pos λ e → c N e end × e ≺ w

  data FBd (N : ℕ) : Pos → Tag → Set where
    ownB   : ∀ {b g} → Own N b g → FBd N b g
    watchB : ∀ {b g} → EnvB β N b g → ¬ Ended N (hold g b) → FBd N b g

-- The elaborated flatMap's boundaries are its tree's; the plain one's
-- watch its scope.
flat-bd : Bool → ∀ {Γ A} → (ℕ → EmissionSet A) → BdEnv Γ → (ℕ → Pos → Tag → Set) → ℕ → Pos → Tag → Set
flat-bd false c β J = J
flat-bd true  c β J = FlatW.FBd c β J

-- A TREE'S BOUNDARIES, subscribed at `p` in a scope of hots: plainly
-- read (`true`) or as an elaboration (`false`).
bdM : Bool → ∀ {Γ A} → ℕ → (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) → (∀ N → UncutEnv (ρ N)) → BdEnv Γ → Pos → ℕ → Pos → Tag → Set
bdM m n       (cold c)          ρ uρ β p = cold-bd c p
bdM m n       empty             ρ uρ β p = λ _ _ _ → ⊥
bdM m n       (of xs)           ρ uρ β p = λ _ _ _ → ⊥
bdM m n       (map f s)         ρ uρ β p = bdM m n s ρ uρ β p
bdM m n       (scan f z s)      ρ uρ β p = bdM m n s ρ uρ β p
bdM m n       (takeWhile i q s) ρ uρ β p = TakeBd.Bd′ i q (Cut n s ρ p) (bdM m n s ρ uρ β p)
bdM m n       (flatMap op f s)  ρ uρ β p =
  flat-bd m (Cut n (flatMap op f s) ρ p) β
    (join-bd op p (Cut n s ρ p) (bdM m n s ρ uρ β p) (λ a q → Cut n (f a) ρ q) (λ a q → bdM m n (f a) ρ uρ β q))
bdM m n       (connect s b)     ρ uρ β p =
  ConnBd.CBd p (Cut n s ρ (p ⊕ [ ix 1 ])) (Cut n b (bodyρ n s uρ p) (p ⊕ [ ix 0 ]))
    (bdM m n s ρ uρ β (p ⊕ [ ix 1 ]))
    (bdM m n b (bodyρ n s uρ p) (bodyU n s uρ p) (hot-bd m (p ⊕ [ ix 1 ]) (bdM m n s ρ uρ β (p ⊕ [ ix 1 ])) ∷ᵇ β) (p ⊕ [ ix 0 ]))
bdM m n       (connected i)     ρ uρ β p = β i
bdM m {A = A} zero (defer l)      ρ uρ β p = SpinB.Bd {A} p
bdM m (suc n) (defer l)         ρ uρ β p = bdM m n (Later.force l) ρ uρ β (p ⊕ [ ix 1 ])

bd bdP : ∀ {Γ A} → ℕ → (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) → (∀ N → UncutEnv (ρ N)) → BdEnv Γ → Pos → ℕ → Pos → Tag → Set
bd  = bdM false
bdP = bdM true
