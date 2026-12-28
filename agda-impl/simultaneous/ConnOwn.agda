{-# OPTIONS --safe --guardedness #-}

-- A CONNECT OWNS WHAT ITS BODY OWNS, read by any world: its leaving rows
-- are its body's, a body row before a visible one is the connect's
-- (`ConnRun.lift`), and a run it meets is its body's (`ConnRun.back`);
-- and so for a held binder's row (`own-conn-h`).
module simultaneous.ConnOwn where

open import simultaneous.CutEnv using (inv-under; GoodHot; good-proper; ok-body; fin-ev; few)
open import denotation.Laws.Cut using (cutev)
open import Data.List using (_∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)

open import Tree using (Obs; connect)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv)
open import simultaneous.CutEnv using (GoodEnv; inv-ev; upto; ev)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; Ok; Lawful; InvD; _∪ʰ_; ok-step)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Early)
open import simultaneous.HeldConnect using (early-inst; module ConnRun)
open import simultaneous.HeldBase using (EnvHeld)
open import simultaneous.HeldFirst using (Own; OwnH)
open import denotation.EmissionSet using (module Connecting)
open import Data.Product using (proj₂; _,_)
import Relation.Nullary as Nl


open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE)

own-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
           (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
         → ∀ p → Ok (Hots env) p → Early p → ∀ r
         → (GoodHot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
            → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
            → Own eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) r)
         → Own eh (enter (ev m (connect A′ B′) env) p) r
own-conn (upto K m′) eh A′ B′ env g p ok ep r k Js E w lt hy ry lv (Connecting.body xy , rr) nx κ =
  k (good-proper (upto K m′) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)) (ok-body (upto K m′) A′ env g p ok) (early-inst [ ix 0 ] ep) Js E w lt hy ry lv xy nx
    λ (yb , xb , yby , ybh , kp) → κ ( yb , ConnRun.lift S F Is IF p ok sh xb , yby , ybh
                                     , λ rs₁ rs₂ mt → kp rs₁ rs₂ (ConnRun.back S F Is IF p ok sh mt))
  where
    S = cutev K m′ A′ env
    F : _ → _
    F h = cutev K m′ B′ (h ∷ env)
    Is = inv-ev (upto K m′) A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-under (upto K m′) B′ env g L′
    sh = few (fin-ev (upto K m′) A′ env (proj₂ g) (p ⊕ [ ix 1 ]))

own-conn-h : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
           (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
         → ∀ p → Ok (Hots env) p → Early p → ∀ r
         → (GoodHot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
            → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
            → OwnH eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) r)
         → OwnH eh (enter (ev m (connect A′ B′) env) p) r
own-conn-h (upto K m′) eh A′ B′ env g p ok ep r k Js E hr w lt hy ry lv (Connecting.body xy , rr) nx κ =
  k (good-proper (upto K m′) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)) (ok-body (upto K m′) A′ env g p ok) (early-inst [ ix 0 ] ep) Js E hr w lt hy ry lv xy nx
    λ (yb , xb , yby , ybh , kp) → κ ( yb , ConnRun.lift S F Is IF p ok sh xb , yby , ybh
                                     , λ rs₁ rs₂ mt → kp rs₁ rs₂ (ConnRun.back S F Is IF p ok sh mt))
  where
    S = cutev K m′ A′ env
    F : _ → _
    F h = cutev K m′ B′ (h ∷ env)
    Is = inv-ev (upto K m′) A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-under (upto K m′) B′ env g L′
    sh = few (fin-ev (upto K m′) A′ env (proj₂ g) (p ⊕ [ ix 1 ]))
