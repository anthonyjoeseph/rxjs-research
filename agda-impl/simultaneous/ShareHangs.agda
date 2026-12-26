{-# OPTIONS --safe --guardedness #-}

-- WHERE THE FLATMAP'S OUTER LAYERS HANG: where its combined run does.
-- The closer wraps the run (`close-only`, `close-keeps`), the share the
-- closer (`share-only`, `share-keeps`), and each layer's source hangs only
-- where the lanes' flatMap does, its outer being that flatMap's: so a
-- layer adds no hang.  Neither source holds a burst open: the closer's
-- hangs lie under nothing of the body's, the shared run's past the source's
-- subscription.
module simultaneous.ShareHangs where

open import Data.Empty using (⊥-elim)
open import Data.List using (_∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (T; false)
open import Data.Nat using (ℕ)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; connect; empty; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Worlds using (here; inside-⊑; ⊑-snoc⁺; ⊑-trans; world-after)
import quickcheck.Tabled as Tb
open import simultaneous.CombHangs using (module CombHangs)
open import simultaneous.Horizon using (Tag; module ConnBd)
open import simultaneous.HorizonTree using (bd)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Placed using (module Placing)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (Admits; admits-step; dbd)
open import simultaneous.TableEnv using (EnvR; lw; lw*)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.TablePos using (Ren; wk)
open import simultaneous.TreeBounded using (env-in; env-lead; tree-placed)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)

module ShareHangs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open CombHangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (InBd; closer-outer; outer-core; keeps)
  open ShareBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (shp; share-bd→; share-bd←)
  open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (shp-off)

  -- The closer's hangs, over the combined run.
  CloseBd : ℕ → Pos → Tag → Set
  CloseBd = bd n (body op) ρ*h uρ*h (dbd Dh) c₃

  private
    outer-in : ∀ {N b g} → dbd Dh (here refl) N b g → InBd N b g
    outer-in x = keeps (outer-core op x)

  opaque
    unfolding cl-tab uρ*c clD

    close-keeps : ∀ {N b g} → InBd N b g → CloseBd N b g
    close-keeps = ConnBd.bodyB

    close-only : ∀ {N b g} → CloseBd N b g → InBd N b g
    close-only (ConnBd.bodyB x)               = x
    close-only {N} {b} {g} (ConnBd.burstB {g = g₀} x ins) =
      ⊥-elim (env-lead Dh ad₃ (env-in (dbd Dh) (here refl) {N} {b} {g₀} (closer-outer x)) here (⊑-trans (⊑-snoc⁺ c₃) (inside-⊑ (c₃ ⊕ [ ix 1 ]) b ins)))
    close-only (ConnBd.echoB x _ _)           = outer-in (closer-outer x)
    close-only (ConnBd.keptB x _ _)           = outer-in (closer-outer x)

  -- The shared run hangs nothing under its subscription: at a hang of the
  -- source's own, past the source's, or at a hot's in scope.
  shared-off : ∀ {N b g} → bd n shared ρ*s uρ*s (dbd Ds) shp N b g → ¬ T (inside shp b)
  shared-off {N} {b} x ins = [ (λ own → shp-off (past own) ins) , (λ e → env-lead Ds (admits-step Ds ad₄) e here (inside-⊑ shp b ins)) ]′
      (tree-placed false n (elab (wk ρι) s) ρ*s uρ*s Ds sp* adS (share-bd→ N x))
    where
      past : Placing.Own _ _ sp* _ N b _ → sp* ≺ b
      past own = world-after (Placing.Own.world own) (Placing.Own.real own)

  -- What a program hangs under the share's trigger, and at the share's own
  -- place.
  Under : Obs Timeline (⊤ ∷ Δ) (IE B) → ℕ → Pos → Tag → Set
  Under o = bd n o ρ*s uρ*s (dbd Ds) (p* ⊕ [ ix 0 ])

  Whole : Obs Timeline Δ (IE B) → ℕ → Pos → Tag → Set
  Whole o = bd n o ρ* uρ* (dbd (lw* env)) p*

  -- The share's body: the closer over the shared run.
  mid : Obs Timeline (⊤ ∷ Δ) (IE B)
  mid = connect shared (body op)

  opaque
    unfolding sh-tab uρ*h shD

    mid-keeps : ∀ {N b g} → CloseBd N b g → Under mid N b g
    mid-keeps = ConnBd.bodyB

    mid-only : ∀ {N b g} → Under mid N b g → CloseBd N b g
    mid-only (ConnBd.bodyB x)      = x
    mid-only (ConnBd.burstB x ins) = ⊥-elim (shared-off x ins)
    mid-only (ConnBd.echoB x _ _)  = close-keeps (outer-in x)
    mid-only (ConnBd.keptB x _ _)  = close-keeps (outer-in x)

  -- The trigger, an empty source, hangs nothing, over any body.
  opaque
    unfolding tt-tab uρ*s ttD

    trig-keeps : ∀ (o : Obs Timeline (⊤ ∷ Δ) (IE B)) {N b g} → Under o N b g → Whole (connect (empty {A = ⊤}) o) N b g
    trig-keeps _ = ConnBd.bodyB

    trig-only : ∀ (o : Obs Timeline (⊤ ∷ Δ) (IE B)) {N b g} → Whole (connect (empty {A = ⊤}) o) N b g → Under o N b g
    trig-only _ (ConnBd.bodyB x) = x

  -- The share is its trigger's connect over that body.
  share-is : elab ρι (flatMap op f s) ≡ connect (empty {A = ⊤}) mid
  share-is = refl

  share-keeps : ∀ {N b g} → CloseBd N b g → Whole (elab ρι (flatMap op f s)) N b g
  share-keeps {N} {b} {g} x = subst (λ o → Whole o N b g) (sym share-is) (trig-keeps mid {N} {b} {g} (mid-keeps {N} {b} {g} x))

  share-only : ∀ {N b g} → Whole (elab ρι (flatMap op f s)) N b g → CloseBd N b g
  share-only {N} {b} {g} x = mid-only {N} {b} {g} (trig-only mid {N} {b} {g} (subst (λ o → Whole o N b g) share-is x))

  opaque
    unfolding sh-tab uρ*h shD tt-tab uρ*s ttD

    -- The source's elaboration hangs where the shared run does, so where
    -- the share does.
    src-keeps : ∀ {N b g} → bd n (elab (wk ρι) s) ρ*s uρ*s (dbd Ds) sp* N b g → Whole (elab ρι (flatMap op f s)) N b g
    src-keeps {N} x = share-keeps (close-keeps (outer-in (share-bd← N x)))
