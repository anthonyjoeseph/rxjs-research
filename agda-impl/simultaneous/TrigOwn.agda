{-# OPTIONS --guardedness #-}

module simultaneous.TrigOwn where

open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; flatMap; mergeᶠ; empty; of)
open import denotation.Position using (root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Routed using (Early)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatBegun using (eh-there)
open import simultaneous.CombFirst using (empty-row)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub≢last; sub-up; reader-moves)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Own; OwnD; Leaves; lv-out; lv-end; ann-hot-end; fresh-adm)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; elab; srcLane)

-- THE TRIGGER OWNS WHAT ITS SOURCE OWNS: its visible rows are its second
-- lane's, the source, subscribed at `s₁`, and a reader of the flatMap's
-- world joined above a source row is a reader of the source's world: the
-- join lies under no hot row, the empty's end being the trigger's own.
module TrigOwn (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
               (g : GoodEnv env) (ok : Ok (Hots env) p) (ep : Early p) (eh : EnvHeld ρ env cs) (fr : Fresh eh p) where
  open Trig m ρ s env cs p g ok ep (fresh-adm eh) fr
  open Spots p

  module Ct = Cat G P cb Bk sb≺cb q₁≺cb e₁≺cb (λ y → world-after (InvAt.world I₁ y) (InvAt.real I₁ y)) (λ y → proj₂ (InvAt.pinned I₁ y))

  rw : ∀ {y e} → Leaves e → Ct.C y e → Ct.In y e
  rw (lv-out _) x = Ct.row x
  rw lv-end     x = Ct.end-row x

  rs₁ : rootOf s₁ ≡ rootOf p
  rs₁ = trans (cong rootOf eq-s₁) (rootOf-ext p (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []))

  own : OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → Own eh Ct.C p
  own od Js {h} aH {e₁} w lt {y} {e} hy ry lv x nx κ =
    od s₁ ok₁ fr₁ ep₁ Js aH w₁ lt hy (trans ry (sym rs₁)) lv y₁ nx λ (yb , xb , yby , ybh , kp) →
      κ (yb , Ct.lift xb , yby , ybh , λ r₁ r₂ mt → kp r₁ r₂ (Ct.back mt))
    where
      y₁ = rw lv x
      hv : Hots env h
      hv = ann-hot-end eh Js aH
      wj : W (Hots env) p (h ⊕ [ sub e₁ ])
      wj = join (inj₁ hv) w lt
      rp = proj₁ ok

      off : ∀ {v} → W (Hots env) p v → Nl.¬ (h ≡ v)
      off v refl = proj₂ ok hv v (⊑-inside (⊑-refl h))

      w₁₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁₁) plain-last

      -- The join lies under nothing below the empty's end.
      under-e : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ ((p ⊕ [ ix 1 ]) ⊕ [ last ]))
      under-e he = off-world rp w lt (sub-up h p (sub-up h (p ⊕ [ ix 1 ]) he sub≢last) sub≢ix)

      nh : ∀ {h′} → Hots env′ h′ → (h ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh (inj₁ (_ , x₀)) le = under-e (subst ((h ⊕ [ sub e₁ ]) ⊑_) (empty-row m env (p ⊕ [ ix 1 ]) (proj₁ x₀)) le)
      nh (inj₂ hv′)      le = proj₂ ok hv′ wj (⊑-inside le)

      nr : Nl.¬ ((h ⊕ [ sub e₁ ]) ⊑ s₁)
      nr hs with ⊑-snoc cb hs
      ... | inj₂ eq = sub≢ix (⊕-injʳ h cb eq)
      ... | inj₁ hc with ⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc
      ...   | inj₂ eq = off wₑ (⊕-injˡ h ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)
      ...   | inj₁ he = under-e he

      w₁ : W⁼ (Hots env′) s₁ e₁
      w₁ with reader-moves (inW (InvAt.world I₁ y₁)) hy nh
      ... | inj₁ hs = ⊥-elim (nr hs)
      ... | inj₂ v  = v

own-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
            → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
            → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
              OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
            → Own eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                            ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                     p
own-trigger nothing  ρ s env cs p g ok ep eh fr od = TrigOwn.own nothing ρ s env cs p g ok ep eh fr od
own-trigger (just n) ρ s env cs p g ok ep eh fr od = TrigOwn.own (just n) ρ s env cs p g ok ep eh fr od
