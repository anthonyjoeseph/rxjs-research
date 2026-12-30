{-# OPTIONS --safe --guardedness #-}

-- NOTHING AN ELABORATED PROGRAM RUNS WAITS FOR ITS INSTANT'S END: only the
-- batcher subscribes an `ending`, so where the batcher reads a program,
-- every row of it comes before the ends told in its instant, and in the
-- subscribe frame before the batcher's own second lane (`Early`).
module simultaneous.Unshut where

open import Data.Bool using (true; false; T)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (proj₁)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; Later; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; frame; cascade; ix; sub; last; shut; instant; fired; _▸_; _∙_; _⊕_; isLt; cmpPath)
open import denotation.Simultaneity using (reflⁱ)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Den; DenEnv; approx; _≺_)
open import denotation.Laws.Limit using (at-stage)
open import denotation.Laws.Modulus using (upto; ≼-refl)
open import denotation.Read using (Visible)
open import simultaneous.Approximants using (module Toward)
open import simultaneous.Keeps using (Own; own-ix; own-last; own-sub; module Keep; Keep; of-keep; empty-keep; spin-keep; cold-keep; map-keep; scan-keep; take-keep; defer-keep; connect-keep; flat-keep)
open import simultaneous.Readings using (core)
open import simultaneous.Relations using (elaborated)
open import simultaneous.SObs using (SObs; plain; ext; fixedˢ; module Elaborate)
open import simultaneous.RootDeep using (ok-core)

open Elaborate {C = Timeline} ending using (IE; elab; elaborate)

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
early-shut {i@(cascade _ _ _) ∙ []}              l@(ix _)  zs {n} {p} {ys} own-ix _   = in-inst i (l ∷ zs) (shut n p ∷ ys) tt
early-shut {i@(cascade _ _ _) ∙ []}              last      zs {n} {p} {ys} own-last _ = in-inst i (last ∷ zs) (shut n p ∷ ys) tt
early-shut {i@(cascade _ _ _) ∙ []}              l@(sub _) zs {n} {p} {ys} own-sub _  = in-inst i (l ∷ zs) (shut n p ∷ ys) tt
early-shut {i@(cascade _ _ _) ∙ (l′@(ix _) ∷ xs)} l zs {n} {p} {ys} _ _ = in-inst i (l′ ∷ xs ++ l ∷ zs) (shut n p ∷ ys) tt
early-shut {i@(cascade _ _ _) ∙ (l′@(sub _) ∷ xs)} l zs {n} {p} {ys} _ _ = in-inst i (l′ ∷ xs ++ l ∷ zs) (shut n p ∷ ys) tt
early-shut {i@(cascade _ _ _) ∙ (last ∷ xs)} l zs {n} {p} {ys} _ _ = in-inst i (last ∷ xs ++ l ∷ zs) (shut n p ∷ ys) tt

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

-- A program's approximant keeps early, former by former.
private
  record KT {Γ A} (n : ℕ) (ρ : DenEnv Γ) (o : Obs Timeline Γ A) : Set where
    constructor kt
    field it : K (approx n o ρ)
  open KT

  module _ {n : ℕ} {Γ} {ρ : DenEnv Γ} where
    ofᵏ : ∀ {A} {xs : List A} → KT n ρ (of xs)
    ofᵏ = kt (of-keep D _)

    mapᵏ : ∀ {A B} {f : A → B} {o : Obs Timeline Γ A} → KT n ρ o → KT n ρ (map f o)
    mapᵏ k = kt (map-keep D _ (k .it))

    scanᵏ : ∀ {A B} {f : B → A → B} {z} {o : Obs Timeline Γ A} → KT n ρ o → KT n ρ (scan f z o)
    scanᵏ k = kt (scan-keep D _ _ (k .it))

    flatᵏ : ∀ {A B op} {f : A → Obs Timeline Γ B} {o : Obs Timeline Γ A} → (∀ a → KT n ρ (f a)) → KT n ρ o → KT n ρ (flatMap op f o)
    flatᵏ {op = op} {f} {o} kf k = kt (flat-keep D op {λ a → approx n (f a) ρ} {approx n o ρ} (λ a → kf a .it) (k .it))

    varᵏ : ∀ {A} {i : A ∈ Γ} → K (lookup ρ i) → KT n ρ (connected i)
    varᵏ k = kt k

    connᵏ : ∀ {A B} {s : Obs Timeline Γ A} {b : Obs Timeline (A ∷ Γ) B} → KT n ρ s → (∀ {h} → K h → KT n (h ∷ ρ) b) → KT n ρ (connect s b)
    connᵏ {s = s} {b} ks kb = kt (connect-keep D {s = approx n s ρ} {λ h → approx n b (h ∷ ρ)} (ks .it) (λ k → kb k .it))

-- Every approximant of an elaborated author's program keeps early.
elab-early : ∀ n {Γ Δ A} (o : SObs Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) → KEnv {Γ} ρ r → KT n ρ (elab r (plain o))
elab-early n (cold (fixedˢ m)) r ρ k =
  flatᵏ (λ _ → ofᵏ)
    (scanᵏ (flatᵏ (λ { true → flatᵏ (λ { true → mapᵏ (kt (cold-keep D (λ {t} {e} {l} → early-timer {t} {e} {l}) m)) ; false → ofᵏ }) ofᵏ
                     ; false → ofᵏ }) ofᵏ))
elab-early n empty             r ρ k = kt (empty-keep D)
elab-early n (of xs)           r ρ k = ofᵏ
elab-early n (map f s)         r ρ k = mapᵏ (elab-early n s r ρ k)
elab-early n (scan f z s)      r ρ k = mapᵏ (scanᵏ (elab-early n s r ρ k))
elab-early n (takeWhile i p s) r ρ k = kt (take-keep D i _ (elab-early n s r ρ k .it))
elab-early n (flatMap op f s)  r ρ k =
  connᵏ (kt (empty-keep D)) λ {h₁} k₁ →
    connᵏ (flatᵏ (λ { true → flatᵏ (λ _ → ofᵏ) (varᵏ k₁)
                    ; false → elab-early n s (λ i → there (r i)) (h₁ ∷ ρ) k }) ofᵏ) λ {h₂} k₂ →
      flatᵏ (λ { true → flatᵏ (λ _ → ofᵏ) (varᵏ k₂)
               ; false → flatᵏ (λ a → elab-early n (f a) (λ i → there (there (r i))) (h₂ ∷ h₁ ∷ ρ) k)
                               (flatᵏ (λ _ → ofᵏ) (varᵏ k₂)) }) ofᵏ
elab-early n (connect s b)     r ρ k =
  connᵏ (elab-early n s r ρ k) λ {h} kh → elab-early n b (ext r) (h ∷ ρ) λ { (here refl) → kh ; (there j) → k j }
elab-early n (connected i)     r ρ k = varᵏ (k i)
elab-early zero    (defer l)   r ρ k = kt (spin-keep D)
elab-early (suc n) (defer l)   r ρ k = kt (defer-keep D (elab-early n (Later.force l) r ρ k .it))

-- What an elaborated program shows, read at the batcher's core, is early.
opaque
  early-core : ∀ {A} (o : SObs [] A) {y e} → elaborated o y e → Visible e → Early y
  early-core o {y} x v = at-stage (T.down x v) λ m ag → elab-early m o (λ i → i) [] (λ ()) .KT.it .Keep.keeps core tt (proj₁ (upto ag (≼-refl {y})) x)
    where module T = Toward (elaborate (plain o)) core ok-core
