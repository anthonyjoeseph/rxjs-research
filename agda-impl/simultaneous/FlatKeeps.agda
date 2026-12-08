{-# OPTIONS --guardedness #-}

-- A FLATMAP KEEPS A HELD BINDER'S INSTANT: its rows are its scan's, read
-- past the four connects that share its outer (`keeps-conn`), and a
-- leaving row of a dead instant outside the subscription's own instant is
-- one the scan shuts (`CombDrop.shut`).
module simultaneous.FlatKeeps where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Properties using (++-assoc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
import Relation.Nullary as Nl

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv; ⟦_⟧; approx; out; end)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step; _⊑_)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; cnt)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldComb using (ev; init; outRows)
open import simultaneous.HeldConnect using (early-inst; module ConnRun; rootOf-ext)
open import simultaneous.HeldConnEv using (module FlatHots; shows-ev)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; IH; Ann; Keeps; Leaves; lv-out; lv-end; root-inst)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.EndDrop using (module CombDrop; SRow; sr-out; sr-end)
open import simultaneous.CombRun using (comb-run)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE)

-- A CONNECT KEEPS WHAT ITS BODY KEEPS: a run it meets is its body's.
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

-- A row that leaves an instant, as the scan shuts it.
sr-of : ∀ {B} {e : _} → Leaves {B} e → SRow e
sr-of (lv-out s) = sr-out s
sr-of lv-end     = sr-end

module KeepsComb (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; cs′)
  open CombDrop m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (shut)

  postulate
    -- A DEAD INSTANT OF A HELD BINDER'S END STAYS DEAD IN THE SCAN'S
    -- SUBSCRIPTION'S OWN INSTANT: no row leaving it, under the binder's
    -- end, follows the count's fall past a begin under the binder's row
    -- of that instant. `CombDrop.shut` exempts the subscription's instant;
    -- here the binder's end, not the subscription, places the row.
    kept-own : ∀ {Y} (Js : Y ∈ Γ) {h} → Ann (EnvHeld.bound eh Js) h end → ∀ {e₁ y e} → (h ⊕ [ sub e₁ ]) ⊑ y → Leaves e
        → ∀ {h₁ a₁} → Ann (EnvHeld.bound eh Js) h₁ (out a₁) → instant h₁ ≡ instant h → ∀ {yb} → (h₁ ⊕ [ sub e₁ ]) ⊑ yb
        → ∀ {rx} → Met M rx → ∀ r₁ r₂ → outRows op init rx ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
        → (yb , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → (y , e) ∈ r₂ → rootOf y ≡ rootOf p → ⊥

  -- The subscriptions the scan sits under share the flatMap's instant.
  rc : rootOf c ≡ rootOf p
  rc = rootOf-ext p [ ix 0 ]

  r₀ : rootOf p₀ ≡ rootOf p
  r₀ = trans (rootOf-ext c [ ix 0 ]) rc

  r₀₀ : rootOf p₀₀ ≡ rootOf p
  r₀₀ = trans (rootOf-ext p₀ [ ix 0 ]) r₀

  -- An exempt instant of the scan's is the flatMap's own, or exempt.
  exempt : ∀ {y} → Nl.¬ ExI cs y → (rootOf y ≡ rootOf p → ⊥) → Nl.¬ ExI cs′ y
  exempt nx o (atI r)                                     = o (trans r (trans (rootOf-ext p₀₀ [ ix 0 ]) r₀₀))
  exempt nx o (pastI (atI r))                             = o (trans r r₀₀)
  exempt nx o (pastI (pastI (atI r)))                     = o (trans r r₀)
  exempt nx o (pastI (pastI (pastI (atI r))))             = o (trans r rc)
  exempt nx o (pastI (pastI (pastI (pastI (atI r)))))     = o r
  exempt nx o (pastI (pastI (pastI (pastI (pastI ex))))) = nx ex

  keeps : Keeps eh scanned
  keeps Js {h} aH {e₁} {y} {e} hy lv nx {h₁} a1 i1 {yb} h1 rs₁ rs₂ mt zc bi =
    comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) →
      shut mx rs₁ ((rs₂ ++ [ (y , e) ]) ++ ext) (eq′ ext eq) zc bi (vy ext) (sr-of lv) iq
        (exempt nx (kept-own Js aH hy lv a1 i1 h1 mx rs₁ _ (eq′ ext eq) zc bi (vy ext)))
    where
      under : ∀ q v → (q ⊕ [ sub e₁ ]) ⊑ v → rootOf v ≡ rootOf q
      under q v (zs , refl) = trans (rootOf-ext (q ⊕ [ sub e₁ ]) zs) (rootOf-ext q [ sub e₁ ])
      iq : rootOf y ≡ rootOf yb
      iq = trans (under h y hy) (sym (trans (under h₁ yb h1) (root-inst {h₁} {h} i1)))
      vy : ∀ ext → (y , e) ∈ (rs₂ ++ [ (y , e) ]) ++ ext
      vy ext = ∈-++⁺ˡ (∈-++⁺ʳ rs₂ (here refl))
      eq′ : ∀ {rx} ext → ((rs₁ ++ rs₂) ++ [ (y , e) ]) ++ ext ≡ outRows op init rx → outRows op init rx ≡ rs₁ ++ ((rs₂ ++ [ (y , e) ]) ++ ext)
      eq′ ext eq = trans (sym eq) (trans (cong (_++ ext) (++-assoc rs₁ rs₂ [ (y , e) ])) (++-assoc rs₁ (rs₂ ++ [ (y , e) ]) ext))
