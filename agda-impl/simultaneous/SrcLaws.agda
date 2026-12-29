{-# OPTIONS --safe --guardedness #-}

-- WHAT A BINDER'S SOURCE SATISFIES where the binder subscribes it.
module simultaneous.SrcLaws where

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_])
open import Relation.Binary.PropositionalEquality using (_≡_; trans; subst)

open import denotation.Position using (Pos; ix; _⊕_; _≟ᵖ_)
open import denotation.EmissionSet using (Den; end; _≺_; _≼_)
open import denotation.Events using (<ᵖ-apart)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Worlds using (InvAt; Hots; ok-step; ⊕-identityʳ)
open import simultaneous.Routed using (Held)
open import simultaneous.Layers using (pinby-vis; from≺; to≺)
open import simultaneous.CutEnv using (inv-ev)
open import simultaneous.HeldBase using (Bound)
open import simultaneous.HeldRead using (held-src)
open import simultaneous.HeldBase using (Src; s₀)
open import denotation.Events using (Timeline; fresh)
open import denotation.Position using (root)
open import simultaneous.SObs using (lone; module Elaborate)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE)

module SrcLaws {X} {d : Den (AIE X)} {cs} (b : Bound d cs) where

  HS : Held (Src b) (s₀ b ∷ Bound.outer b)
  HS = held-src b

  IS : InvAt (Hots (Bound.env b)) (s₀ b) (Src b)
  IS = inv-ev (Bound.m b) (Bound.src b) (Bound.env b) (Bound.good b) (s₀ b)
         (ok-step (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b)))

  -- Below a row of the source, before a later one.
  past : ∀ {k y e e′} zs → Src b k e → Src b y e′ → k ≺ y → (k ⊕ zs) ≺ y
  past {k} {y} zs sk sy ky = to≺ (k ⊕ zs) y (<ᵖ-apart k y zs (from≺ k y ky) apart)
    where
      apart : ∀ ys → y ≡ k ⊕ ys → ⊥
      apart [] eq = ≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) ky)
      apart (l ∷ ls)    eq = InvAt.flat IS sk (subst (λ z → Src b z _) eq sy)

  -- A visible row of the source lies before every end.
  live : ∀ {k e} → Src b k e → Visible e → ∀ {c} → Src b c end → k ≼ c
  live sk v sc ck = pinby-vis v (InvAt.quiet IS sc sk ck)
