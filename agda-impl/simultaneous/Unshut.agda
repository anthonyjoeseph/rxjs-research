{-# OPTIONS --safe --guardedness #-}

-- NOTHING AN ELABORATED PROGRAM RUNS WAITS FOR ITS INSTANT'S END: only the
-- batcher subscribes an `ending`, so where the batcher reads a program,
-- every row of it comes before the ends told in its instant, and in the
-- subscribe frame before the batcher's own second lane (`Early`).
module simultaneous.Unshut where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Tree using (Obs; Later; FlatOp; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; Path; Instant; Label; frame; cascade; ix; sub; last; shut; instant; fired; _▸_; _∙_; _⊕_; lexi; isLt; cmpLabel; cmpPath)
open import denotation.Simultaneity using (reflⁱ)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Den; DenEnv; enter; approx; ⟦_⟧; _≺_; module Op)
open import denotation.Laws.Limit using (at-stage)
open import denotation.Laws.Modulus using (upto; ≼-refl)
open import denotation.Read using (Visible)
open import simultaneous.Approximants using (module Toward)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Keeps using (Own; own-ix; own-last; own-sub; Keep; of-keep; empty-keep; spin-keep; cold-keep; map-keep; scan-keep; take-keep; defer-keep; connect-keep; flat-keep)
open import simultaneous.Readings using (core)
open import simultaneous.Relations using (elaborated)
open import simultaneous.SObs using (SObs; plain; ext; fixedˢ; module Elaborate)
open import simultaneous.RootDeep using (ok-core)

open Elaborate {C = Timeline} ending using (IE; elab; elabˡ; elaborate; srcLane; outLane; begins; beginsOf; blockˢ; both)

-- Before every end told in its instant; in the frame, under the batcher's
-- first lane.
Early : Pos → Set
Early (frame ∙ (ix zero ∷ _))           = ⊤
Early (frame ∙ _)                       = ⊥
Early (cascade _ _ _ ∙ (shut _ _ ∷ _)) = ⊥
Early (cascade _ _ _ ∙ _)               = ⊤

early-down : ∀ {q l} → Own l → Early q → Early (q ⊕ [ l ])
early-down {frame ∙ (ix zero ∷ _)}        _        _ = tt
early-down {cascade _ _ _ ∙ []}           own-ix   _ = tt
early-down {cascade _ _ _ ∙ []}           own-last _ = tt
early-down {cascade _ _ _ ∙ []}           own-sub  _ = tt
early-down {cascade _ _ _ ∙ (ix _ ∷ _)}   _        _ = tt
early-down {cascade _ _ _ ∙ (sub _ ∷ _)}  _        _ = tt
early-down {cascade _ _ _ ∙ (last ∷ _)}   _        _ = tt

early-timer : ∀ {t e l} → Own l → Early (fired t e ▸ l)
early-timer _ = tt

private
  in-inst : ∀ i p q → T (isLt (cmpPath p q)) → (i ∙ p) ≺ (i ∙ q)
  in-inst i p q lt rewrite reflⁱ i = lt

-- What lies below an early position comes before an end told in its
-- instant, and in the frame before the second lane.
early-shut : ∀ {q} l zs {n p ys} → Own l → Early q → (q ⊕ (l ∷ zs)) ≺ (instant q ∙ (shut n p ∷ ys))
early-shut {frame ∙ (ix zero ∷ _)}               l zs _ _        = tt
early-shut {i@(cascade _ _ _) ∙ []}              (ix _)  zs own-ix _   = in-inst i _ _ tt
early-shut {i@(cascade _ _ _) ∙ []}              last    zs own-last _ = in-inst i _ _ tt
early-shut {i@(cascade _ _ _) ∙ []}              (sub _) zs own-sub _  = in-inst i _ _ tt
early-shut {i@(cascade _ _ _) ∙ (ix _ ∷ _)}      l zs _ _        = in-inst i _ _ tt
early-shut {i@(cascade _ _ _) ∙ (sub _ ∷ _)}     l zs _ _        = in-inst i _ _ tt
early-shut {i@(cascade _ _ _) ∙ (last ∷ _)}      l zs _ _        = in-inst i _ _ tt

early-frame : ∀ {q} zs {n ys} → instant q ≡ frame → Early q → (q ⊕ zs) ≺ (frame ∙ (ix (suc n) ∷ ys))
early-frame {frame ∙ (ix zero ∷ _)} zs refl _ = tt

------------------------------------------------------------------------
-- By the elaboration

private
  K : ∀ {A} → Den A → Set
  K = Keep {Early} early-down

  KEnv : ∀ {Γ Δ} → DenEnv Δ → (∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) → Set₁
  KEnv {Γ} ρ r = ∀ {X} (j : X ∈ Γ) → K (lookup ρ (r (∈-map⁺ IE j)))

  D = early-down

-- Every approximant of an elaborated author's program keeps early.
elab-early : ∀ n {Γ Δ A} (o : SObs Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) → KEnv {Γ} ρ r → K (approx n (elab r (plain o)) ρ)
elab-early n (cold (fixedˢ m)) r ρ k =
  flat-keep D (mergeᶠ nothing) (λ _ → of-keep D _)
    (scan-keep D _ _ (flat-keep D (mergeᶠ nothing) (λ { true → flat-keep D (mergeᶠ (just 1)) (λ { true → map-keep D _ (cold-keep D early-timer m) ; false → of-keep D _ }) (of-keep D _)
                                                     ; false → of-keep D _ }) (of-keep D _)))
elab-early n empty             r ρ k = empty-keep D
elab-early n (of xs)           r ρ k = of-keep D _
elab-early n (map f s)         r ρ k = map-keep D _ (elab-early n s r ρ k)
elab-early n (scan f z s)      r ρ k = map-keep D _ (scan-keep D _ _ (elab-early n s r ρ k))
elab-early n (takeWhile i p s) r ρ k = take-keep D i _ (elab-early n s r ρ k)
elab-early n (flatMap op f s)  r ρ k =
  connect-keep D (empty-keep D) λ {h₁} k₁ →
    connect-keep D (flat-keep D (mergeᶠ (just 1)) (λ { true → flat-keep D (mergeᶠ nothing) (λ _ → of-keep D _) k₁
                                                     ; false → elab-early n s (λ i → there (r i)) (h₁ ∷ ρ) k }) (of-keep D _)) λ {h₂} k₂ →
      flat-keep D (mergeᶠ nothing) (λ { true → flat-keep D (mergeᶠ nothing) (λ _ → of-keep D _) k₂
                                      ; false → flat-keep D op (λ a → elab-early n (f a) (λ i → there (there (r i))) (h₂ ∷ h₁ ∷ ρ) k)
                                                             (flat-keep D (mergeᶠ nothing) (λ _ → of-keep D _) k₂) }) (of-keep D _)
elab-early n (connect s b)     r ρ k =
  connect-keep D (elab-early n s r ρ k) λ {h} kh → elab-early n b (ext r) (h ∷ ρ) λ { (here refl) → kh ; (there j) → k j }
elab-early n (connected i)     r ρ k = k i
elab-early zero    (defer l)   r ρ k = spin-keep D
elab-early (suc n) (defer l)   r ρ k = defer-keep D (elab-early n (Later.force l) r ρ k)

-- What an elaborated program shows, read at the batcher's core, is early.
opaque
  early-core : ∀ {A} (o : SObs [] A) {y e} → elaborated o y e → Visible e → Early y
  early-core o {y} x v = at-stage (T.down x v) λ m ag → elab-early m o (λ i → i) [] (λ ()) core tt (proj₁ (upto ag (≼-refl {y})) x)
    where module T = Toward (elaborate (plain o)) core ok-core
