{-# OPTIONS --safe --guardedness #-}

-- A LANE SUBSCRIBED IN AN INSTANT HANGS FROM IT (`rooted`): from a value
-- of the instant before it, or from the end, in the instant before it, of
-- a run, uncut lane subscribed in another instant.  A bounded merge's
-- queued lane is subscribed at an earlier lane's end; down the lane index,
-- the ends stay in the instant until one lane was subscribed outside it,
-- or at its value's `ix 1`.
module simultaneous.LaneRooted where

open import Data.List using ([]; [_])
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _<_)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (Den; out; end; _≺_; module Bounded)
open import denotation.Laws.Worlds using (InvD; Ok)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.RealView using (module View; lane-at)
open import simultaneous.LaneChain using (module Chains)

module Roots {A B H} (d : Den A) (f : A → Den B) (Id : InvD H d) (If : ∀ a → InvD H (f a)) (p : Pos) (ok : Ok H p) where
  open Chains d f Id If p ok using (O; subOf)
  open View f O using (Lane; Runs; CutAt)

  -- A lane's rows follow its subscription.
  sub-before : ∀ op {q a k e} (x : O q (out a)) (l : Lane op q a k e) → subOf op x l ≺ k
  sub-before op x l = proj₁ (proj₂ (proj₂ (proj₂ (lane-at op d f Id If p ok x l))))

  data Rooted (op : FlatOp) (s : Pos) : Set where
    by-value : ∀ {q a} → O q (out a) → instantOf q ≡ instantOf s → q ≺ s → Rooted op s
    by-end   : ∀ {q₀ a₀ c₀} (x₀ : O q₀ (out a₀)) (l₀ : Lane op q₀ a₀ c₀ end) → Runs op q₀ → (∀ {y} → ¬ CutAt op q₀ y)
             → ¬ rootOf (subOf op x₀ l₀) ≡ rootOf c₀ → instantOf c₀ ≡ instantOf s → c₀ ≺ s → Rooted op s

  rooted-up : ∀ {op s′ s} → Rooted op s′ → instantOf s′ ≡ instantOf s → s′ ≺ s → Rooted op s
  rooted-up {s′ = s′} {s} (by-value {q} x i qs) e lt = by-value x (trans i e) (≺-trans {q} {s′} {s} qs lt)
  rooted-up {s′ = s′} {s} (by-end {c₀ = c₀} x₀ l₀ rn nc nr i cs) e lt = by-end x₀ l₀ rn nc nr (trans i e) (≺-trans {c₀} {s′} {s} cs lt)

  -- Down the lane index of a bounded merge.
  module Down (n : ℕ) where
    open Bounded n f O using (Sub; room; freed; queued)
    open BoundedI ok n f If (Id p ok) using (kth-lane; ending)
    open Nths O using (nth-val)

    rooted : ∀ i → Acc _<_ i → ∀ {q s a} → Sub i q s a → Rooted (mergeᶠ (just n)) s
    rooted i _ {q} (ni , room _)    = by-value (nth-val ni) (sym (inst-⊕ q [ ix 1 ])) (≺-ext q [])
    rooted i _ {q} (ni , freed _ _) = by-value (nth-val ni) (sym (inst-⊕ q [ ix 1 ])) (≺-ext q [])
    rooted i (acc rs) (ni , queued {c} n≤i qc kc kl nk) with kth-lane i kc
    ... | ending {j} j<i (qj , aj , sj , nj , stj , ac) refl with rootOf sj ≟ᵖ rootOf c
    ...   | no nr = by-end (nth-val nj) (j , sj , (nj , stj) , ac) (j , aj , nj) (λ ()) nr (sym (inst-⊕ c [ ix 1 ])) (≺-ext c [])
    ...   | yes r = rooted-up (rooted j (rs j<i) (nj , stj)) (trans (cong instantOf r) (sym (inst-⊕ c [ ix 1 ])))
                      (≺-trans {sj} {c} {c ⊕ [ ix 1 ]} (proj₂ ac) (≺-ext c []))

  -- A LANE IS ROOTED IN ITS SUBSCRIPTION'S INSTANT.
  rooted : ∀ op {q a k e} (x : O q (out a)) (l : Lane op q a k e) → Rooted op (subOf op x l)
  rooted (mergeᶠ nothing)  {q} x l = by-value x (sym (inst-⊕ q [ ix 1 ])) (≺-ext q [])
  rooted switchᶠ           {q} x l = by-value x (sym (inst-⊕ q [ ix 1 ])) (≺-ext q [])
  rooted exhaustᶠ          {q} x l = by-value x (sym (inst-⊕ q [ ix 1 ])) (≺-ext q [])
  rooted (mergeᶠ (just n)) x (i , s , sb , r) = Down.rooted n i (<-wellFounded i) sb
