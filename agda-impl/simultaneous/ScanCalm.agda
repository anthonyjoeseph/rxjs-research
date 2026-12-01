{-# OPTIONS --guardedness #-}

-- A CALM RUN KEEPS THE SCAN'S OUTER ROUTES: a row of no outer, with no
-- over and no `outerDone`, whose begins name the scan's instant, keeps
-- the instant and never lowers the outer counter; and an `outerDone`
-- with no lane running or queued keeps everything.
module simultaneous.ScanCalm where

open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; _⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin)
open import simultaneous.InstEmit using (Mark; instEmit; value; mark; begin; stop; over; outerDone)
open import simultaneous.SObs using (Flat; Branch; outerB; isZero; lone; module Elaborate)
open import simultaneous.HeldComb using (past)
open import simultaneous.FlatLanes using (bump-at; bump-other)
open import simultaneous.ScanAbove using (Keeps; keeps; quiet-keeps; unpark-keeps; stopped-cases; begun-cases)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (Out; Input; react; left; share; setAt)

-- The scan at the name, holding an outer route.
Up : Pos → Flat Pos → Set
Up N s = Flat.at s ≡ N × Σ ℕ λ k → Flat.outer s ≡ suc k

-- A row that keeps it.
data Calm {B : Set} (N : Pos) : Maybe (Input B) → Set where
  c-none  : Calm N nothing
  c-track : ∀ {x} → Calm N (just (inj₂ x))
  c-value : ∀ {b v n} → Calm N (just (inj₁ (b , instEmit (value v) n)))
  c-begin : ∀ {b} → ¬ b ≡ outerB → Calm N (just (inj₁ (b , instEmit (mark begin) N)))
  c-stop  : ∀ {b n} → ¬ b ≡ outerB → Calm N (just (inj₁ (b , instEmit (mark stop) n)))
  c-mark  : ∀ {b m n} → ¬ m ≡ begin → ¬ m ≡ stop → ¬ m ≡ over → ¬ m ≡ outerDone → Calm N (just (inj₁ (b , instEmit (mark m) n)))

up-keeps : ∀ {N s s′} → Keeps s s′ → Up N s → Up N s′
up-keeps (keeps a _ o) (a′ , k , o′) = trans a a′ , k , trans o o′

react-up : ∀ {B N} op (o : Out B) {x} → Calm N x → Up N (proj₁ o) → Up N (proj₁ (react op o x))
react-up op (s , _) c-none u = u
react-up {B} op (s , _) (c-track {x}) u = up-keeps (unpark-keeps {B} _ (record s { live = setAt (proj₁ x) (proj₂ x) (Flat.live s) })) u
react-up op (s , _) c-value u = u
react-up op (s , _) (c-mark nb ns no nd) u = up-keeps (quiet-keeps op _ _ _ s nb ns no nd) u
react-up {B} op (s , _) (c-stop {b} {n} nb) (a , k , o) with stopped-cases {B} b n s (if Flat.spent s then 0 else share b s)
... | inj₁ e = subst (Up _) (sym e) (a , k , o)
... | inj₂ e = subst (Up _) (sym e) (trans (bump-at b _ s) a , k , trans (bump-other outerB b _ s nb) o)
react-up {B} op (s , _) (c-begin {b} nb) (a , k , o) with begun-cases {B} b _ s
... | inj₁ (_ , _ , e) = subst (Up _) (sym e) (a , k , o)
... | inj₂ (inj₁ (_ , _ , e)) = subst (Up _) (sym e) (trans (bump-at b suc s) a , k , trans (bump-other outerB b suc s nb) o)
... | inj₂ (inj₂ (ne , _)) = ⊥-elim (ne (sym a))

-- THE OUTER'S END, with no lane running or queued, keeps the scan.
left-keep : ∀ {B} n s → (isZero (Flat.active s) ∧ isZero (Flat.queue s)) ≡ true → proj₁ (left {B} n s) ≡ s
left-keep n s h with isZero (Flat.active s) ∧ isZero (Flat.queue s)
left-keep n s h  | true = refl
left-keep n s () | false

done-up : ∀ {B N} op (o : Out B) {b} n → (isZero (Flat.active (proj₁ o)) ∧ isZero (Flat.queue (proj₁ o))) ≡ true
        → Up N (proj₁ o) → Up N (proj₁ (react op o (just (inj₁ (b , instEmit (mark outerDone) n)))))
done-up op (s , _) n h u = subst (Up _) (sym (left-keep n (record s { finished = true }) h)) u

past-up : ∀ {B N} op (o : Out B) rs → (∀ {k x} → (k , out x) ∈ rs → Calm N x) → Up N (proj₁ o) → Up N (proj₁ (past op o rs))
past-up op o []                 c u = u
past-up op o ((q , out x) ∷ rs) c u = past-up op (react op o x) rs (λ i → c (there i)) (react-up op o (c (here refl)) u)
past-up op o ((q , end) ∷ rs)   c u = u
past-up op o ((q , skip) ∷ rs)  c u = past-up op o rs (λ i → c (there i)) u
past-up op o ((q , pin _) ∷ rs) c u = past-up op o rs (λ i → c (there i)) u
