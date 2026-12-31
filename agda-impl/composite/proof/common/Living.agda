{-# OPTIONS --safe --guardedness #-}

-- WHAT NEVER HANGS: `of`, and a `mergeMap` whose source's values are
-- listed and whose lanes never hang.  Up to any tick, finitely many rows.
module composite.proof.common.Living where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-concatMap⁺)
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Tree using (of)
open import denotation.Position using (Pos; ix; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (out; enter; Few; LaneOf; module Joining)
open import denotation.Laws.Worlds.Leaves using (of-rows; of-in)
open import denotation.Laws.Worlds using (InvAt; Ok)
open import composite.proof.common.Ticks using (tick-≺)
open import sobs.implementation.SObs using (Unbatched)
open import composite.proof.flatMap.Flatten using (live-at)
open import composite.proof.common.Merged using (module Merged; Value; Covers)
open import composite.proof.Runs using (Live)

live-of : ∀ {A} (xs : List A) → Live (of xs)
live-of xs _ = of-rows root 0 xs , λ (x , _) _ → of-in root 0 xs x

module _ {A B : Set} (f : A → Unbatched [] B) (s : Unbatched [] A) {p : Pos} (ok : Ok (λ _ → ⊥) p) where
  open Merged f s ok

  live-merged : Live s → (∀ {q a} → o q (out a) → Live (f a)) → (vs : List (Value s p)) → Covers s vs
              → ∀ T → Σ (List Pos) λ ks → ∀ {k e} → JoinT k e → tick k ≤ T → k ∈ ks
  live-merged lvs lvf vs cov T = os ++ L.map (_⊕ [ ix 0 ]) os ++ L.concatMap lane vs , row
    where
      os : List Pos
      os = proj₁ (live-at s lvs ok T)

      lane : Value s p → List Pos
      lane (q , a , x) = proj₁ (live-at (f a) (lvf x) (ok-lane x) T)

      src : ∀ {k e} → o k e → tick k ≤ T → k ∈ os ++ L.map (_⊕ [ ix 0 ]) os ++ L.concatMap lane vs
      src x le = ∈-++⁺ˡ (proj₂ (live-at s lvs ok T) x le)

      in-lane : ∀ {q a k e} → o q (out a) → LaneOf F q a k e → tick k ≤ T → k ∈ os ++ L.map (_⊕ [ ix 0 ]) os ++ L.concatMap lane vs
      in-lane {k = k} x (y , _) le = ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (found (cov x) x y))
        where
          found : ∀ {q a e} → (Σ (Value s p) λ v → v ∈ vs × proj₁ v ≡ q) → o q (out a) → enter (F a) (q ⊕ [ ix 1 ]) k e → k ∈ L.concatMap lane vs
          found ((_ , a′ , x′) , i , refl) x y with InvAt.func io x x′
          ... | refl = ∈-concatMap⁺ lane (Any.map (λ { refl → proj₂ (live-at (f a′) (lvf x′) (ok-lane x′) T) y le }) i)

      row : ∀ {k e} → JoinT k e → tick k ≤ T → k ∈ os ++ L.map (_⊕ [ ix 0 ]) os ++ L.concatMap lane vs
      row (Joining.val {q = q} x) le =
        ∈-++⁺ʳ os (∈-++⁺ˡ (∈-map⁺ (_⊕ [ ix 0 ]) (proj₂ (live-at s lvs ok T) x (≤-trans (≤-reflexive (sym (effect-tick q [ ix 0 ]))) le))))
      row (Joining.step x) le             = src x le
      row (Joining.opin x) le             = src x le
      row (Joining.oend x _) le           = src x le
      row (Joining.opass x _) le          = src x le
      row (Joining.lane x _ l _ _) le     = in-lane x l le
      row (Joining.lend x _ l _ _ _) le   = in-lane x l le
      row (Joining.lpass x _ l _ _ _) le  = in-lane x l le
      row (Joining.left x _ l _ _) le     = in-lane x l le
      row (Joining.hand _ _ _ _ ()) _
      row (Joining.run () _) _
      row (Joining.rend () _ _) _
      row (Joining.rpass () _ _) _
      row (Joining.rhand () _) _

  few-by-tick : (∀ T → Σ (List Pos) λ ks → ∀ {k e} → JoinT k e → tick k ≤ T → k ∈ ks) → ∀ v → Few JoinT v
  few-by-tick h v = let (ks , g) = h (tick v) in ks , λ {k} x lt → g x (tick-≺ {k} {v} lt)
