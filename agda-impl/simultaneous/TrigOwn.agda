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
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv; EmissionSet)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; W; W⁼; world-after; _⊑_; ⊑-inside; ⊑-cmp; ⊑-trans; ⊑-snoc; ⊑-snoc⁺;
  ⊑-refl; ⊑-≼; ok-step; ⊕-injˡ; ⊕-injʳ; ⊕-assoc; ⊕-identityʳ; inW; step; join; plain-ix; plain-last; plain-sub; step≢root; lead; l-root; l-in; l-hot;
  shape; sh-root; sh-plain; sh-sub; sh-timer) renaming (here to here⁼)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.Routed using (Early)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (ev)
open import simultaneous.FlatBegun using (eh-there; end-there)
open import simultaneous.CombFirst using (empty-row)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)
open import simultaneous.ReaderMoves using (off-world; sub≢ix; sub≢last; sub-up; reader-moves)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Own; OwnD; Leaves; lv-out; lv-end; end-hot; fresh-adm; OwnH; OwnHD; HeldRow; Prior; prior-sub; EarlyFor; early-sub; before-grow; before-up)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; elab; srcLane)

-- A held row, for an environment with a hot more and a subscription below.
row-trig : ∀ {Γ Δ X} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ} {env : DenEnv Δ} {cs} {eh : EnvHeld ρ env cs} (t : EmissionSet X) {s s′ h} ys
         → s′ ≡ s ⊕ ys → HeldRow eh s h → HeldRow (eh-there t eh) s′ h
row-trig {eh = eh} t {s} {s′} {h} ys eq hr = record
  { k = HeldRow.k hr ; g = HeldRow.g hr ; row = HeldRow.row hr ; g-hot = inj₂ (HeldRow.g-hot hr) ; e₀ = HeldRow.e₀ hr ; under = HeldRow.under hr
  ; before = subst (λ z → Prior z h) (sym eq) (prior-sub {s} {h} ys (HeldRow.before hr))
  ; owns   = λ gl sg lv k → HeldRow.owns hr gl sg lv λ (yb , a , b , c , d , e) → k (yb , a , b , before-grow eh {s′} {s} (⊑-≼ {s} {s′} (ys , eq)) c , subst (λ z → Prior z yb) (sym eq) (prior-sub {s} {yb} ys d) , e) }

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

  s₁-under : (p ⊕ [ ix 1 ]) ⊑ s₁
  s₁-under = last ∷ sub sb ∷ ix 1 ∷ [] , trans eq-s₁ (sym (⊕-assoc p [ ix 1 ] (last ∷ sub sb ∷ ix 1 ∷ [])))

  rs₁ : rootOf s₁ ≡ rootOf p
  rs₁ = trans (cong rootOf eq-s₁) (rootOf-ext p (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []))

  own : OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → Own eh Ct.C p
  own od Js {h} E {e₁} w lt {y} {e} hy ry lv x nx κ =
    od s₁ ok₁ fr₁ ep₁ Js (end-there σ₀ E) w₁ lt hy (trans ry (sym rs₁)) lv y₁ nx λ (yb , xb , yby , ybh , kp) → κ (yb , Ct.lift xb , yby , before-up eh {Hots env} {p} {s₁} 1 (λ q → q) (proj₂ ok) s₁-under ybh , λ r₁ r₂ mt → kp r₁ r₂ (Ct.back mt))
    where
      y₁ = rw lv x
      hv : Hots env h
      hv = end-hot eh E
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
      nr hs = [ (λ hc → [ under-e , (λ eq → off wₑ (⊕-injˡ h ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)) ]′ (⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc))
              , (λ eq → sub≢ix (⊕-injʳ h cb eq)) ]′ (⊑-snoc cb hs)

      w₁ : W⁼ (Hots env′) s₁ e₁
      w₁ = [ (λ hs → ⊥-elim (nr hs)) , (λ v → v) ]′ (reader-moves (inW (InvAt.world I₁ y₁)) hy nh)

  -- So for a held row, whose join lies under no hot row either.
  own-h : OwnHD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → OwnH eh Ct.C p
  own-h od Js {h} E hr ea {e₁} w lt {y} {e} hy ry lv x nx κ =
    od s₁ ok₁ fr₁ ep₁ Js (end-there σ₀ E) (row-trig σ₀ (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []) eq-s₁ hr)
      (subst (EarlyFor hr) (sym eq-s₁) (early-sub {hr = hr} {S = p} (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ []) ea)) w₁ lt hy (trans ry (sym rs₁)) lv y₁ nx
      λ (yb , xb , yby , ybh , kp) → κ (yb , Ct.lift xb , yby , before-up eh {Hots env} {p} {s₁} 1 (λ q → q) (proj₂ ok) s₁-under ybh , λ r₁ r₂ mt → kp r₁ r₂ (Ct.back mt))
    where
      gr = HeldRow.g hr
      y₁ = rw lv x
      hv : Hots env gr
      hv = HeldRow.g-hot hr
      wj : W (Hots env) p (gr ⊕ [ sub e₁ ])
      wj = join (inj₁ hv) w lt
      rp = proj₁ ok

      off : ∀ {v} → W (Hots env) p v → Nl.¬ (gr ≡ v)
      off v refl = proj₂ ok hv v (⊑-inside (⊑-refl gr))

      w₁₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁₁) plain-last

      under-e : Nl.¬ ((gr ⊕ [ sub e₁ ]) ⊑ ((p ⊕ [ ix 1 ]) ⊕ [ last ]))
      under-e he = off-world rp w lt (sub-up gr p (sub-up gr (p ⊕ [ ix 1 ]) he sub≢last) sub≢ix)

      nh : ∀ {h′} → Hots env′ h′ → (gr ⊕ [ sub e₁ ]) ⊑ h′ → ⊥
      nh (inj₁ (_ , x₀)) le = under-e (subst ((gr ⊕ [ sub e₁ ]) ⊑_) (empty-row m env (p ⊕ [ ix 1 ]) (proj₁ x₀)) le)
      nh (inj₂ hv′)      le = proj₂ ok hv′ wj (⊑-inside le)

      nr : Nl.¬ ((gr ⊕ [ sub e₁ ]) ⊑ s₁)
      nr hs = [ (λ hc → [ under-e , (λ eq → off wₑ (⊕-injˡ gr ((p ⊕ [ ix 1 ]) ⊕ [ last ]) eq)) ]′ (⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc))
              , (λ eq → sub≢ix (⊕-injʳ gr cb eq)) ]′ (⊑-snoc cb hs)

      w₁ : W⁼ (Hots env′) s₁ e₁
      w₁ = [ (λ hs → ⊥-elim (nr hs)) , (λ v → v) ]′ (reader-moves (inW (InvAt.world I₁ y₁)) hy nh)

own-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
            → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
            → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
              OwnD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
            → Own eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                            ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                     p
own-trigger nothing  ρ s env cs p g ok ep eh fr od = TrigOwn.own nothing ρ s env cs p g ok ep eh fr od
own-trigger (just n) ρ s env cs p g ok ep eh fr od = TrigOwn.own (just n) ρ s env cs p g ok ep eh fr od

own-held-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
                 → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
                 → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
                   OwnHD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
                 → OwnH eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                                 ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                          p
own-held-trigger nothing  ρ s env cs p g ok ep eh fr od = TrigOwn.own-h nothing ρ s env cs p g ok ep eh fr od
own-held-trigger (just n) ρ s env cs p g ok ep eh fr od = TrigOwn.own-h (just n) ρ s env cs p g ok ep eh fr od
