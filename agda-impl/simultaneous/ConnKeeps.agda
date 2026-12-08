{-# OPTIONS --guardedness #-}

-- A CONNECT KEEPS WHAT ITS BODY KEEPS: a run it meets is its body's
-- (`ConnRun.back`).
module simultaneous.ConnKeeps where

open import Data.List using (_∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (just; nothing)

open import Tree using (Obs; connect)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv; ⟦_⟧; approx; Ev)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Early)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst; module ConnRun)
open import simultaneous.HeldConnEv using (shows-ev)
open import simultaneous.HeldBase using (EnvHeld; Keeps; Took; Leaves; lv-out; lv-end)
open import denotation.EmissionSet using (module Connecting)
open import denotation.Position using (sub)
open import denotation.Read using (Visible)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊕-injʳ)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Nullary as Nl


open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE)

-- A leaving row is visible.
leaves-vis : ∀ {A} {e : Ev (IE A)} → Leaves e → Visible e
leaves-vis (lv-out _) = tt
leaves-vis lv-end     = tt

-- Not under a reader's row at a subscription, not under it one `ix` below.
below : ∀ {h e₁ p} → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ p → Nl.¬ (h ⊕ [ sub e₁ ]) ⊑ (p ⊕ [ ix 0 ])
below {h} {p = p} np u with ⊑-snoc p u
... | inj₁ u′ = np u′
... | inj₂ eq with ⊕-injʳ h p eq
...   | ()

keeps-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
             (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Early p
           → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
              → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
              → Keeps eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])))
           → Keeps eh (enter (ev m (connect A′ B′) env) p)
keeps-conn nothing eh A′ B′ env g p ok ep k Js aH hy lv nx a1 i1 h1 rs₁ rs₂ mt =
  k L ok′ (early-inst [ ix 0 ] ep) Js aH hy lv nx a1 i1 h1 rs₁ rs₂ (ConnRun.back S F Is IF p ok sh mt)
  where
    S = ⟦ A′ ⟧ env
    F : _ → _
    F h = ⟦ B′ ⟧ (h ∷ env)
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev nothing A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
keeps-conn (just m′) eh A′ B′ env g p ok ep k Js aH hy lv nx a1 i1 h1 rs₁ rs₂ mt =
  k L ok′ (early-inst [ ix 0 ] ep) Js aH hy lv nx a1 i1 h1 rs₁ rs₂ (ConnRun.back S F Is IF p ok sh mt)
  where
    S = approx m′ A′ env
    F : _ → _
    F h = approx m′ B′ (h ∷ env)
    Is = inv-approx m′ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx m′ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev (just m′) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)

-- A CONNECT TOOK WHAT ITS BODY TOOK: its leaving rows are its body's, its
-- body is subscribed one `ix` below it, and a body row before a visible
-- one is the connect's.
took-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
            (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
          → ∀ p → Ok (Hots env) p → Early p
          → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
             → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
             → Took eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]))
          → Took eh (enter (ev m (connect A′ B′) env) p) p
took-conn nothing eh A′ B′ env g p ok ep k Js {h} aH {e₁} hz np lv (Connecting.body xy , rr) nx κ =
  k L ok′ (early-inst [ ix 0 ] ep) Js aH hz (below np) lv xy nx
    λ (w , xw , wy , rest) → κ (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xy , rr) (leaves-vis lv) xw wy , wy , rest)
  where
    S = ⟦ A′ ⟧ env
    F : _ → _
    F h = ⟦ B′ ⟧ (h ∷ env)
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev nothing A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
took-conn (just m′) eh A′ B′ env g p ok ep k Js {h} aH {e₁} hz np lv (Connecting.body xy , rr) nx κ =
  k L ok′ (early-inst [ ix 0 ] ep) Js aH hz (below np) lv xy nx
    λ (w , xw , wy , rest) → κ (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xy , rr) (leaves-vis lv) xw wy , wy , rest)
  where
    S = approx m′ A′ env
    F : _ → _
    F h = approx m′ B′ (h ∷ env)
    Is = inv-approx m′ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx m′ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev (just m′) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
