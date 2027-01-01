{-# OPTIONS --safe --guardedness #-}

-- A TABLE'S ROWS AND A MEANING'S: a program listed at a cut holds just the
-- rows its meaning has there (`tr-in`, `tr-out`), and its own rows before
-- truncation are rows too (`raw-in`).
module library.RawRows where

import Data.List as L
import denotation.EmissionSet as ES
import quickcheck.Tabled as Tb
open import Data.Empty using (⊥)
open import Data.List using (List; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Tree using (Obs; mergeᶠ; empty; of; flatMap)
open import denotation.Position using (ix; _⊕_)
open import denotation.Events using (Timeline; ofᴱ)
open import denotation.EmissionSet using (out; Den; DenEnv; enter; Proper; Rejoin; module Op)
open import denotation.Laws.Cut using (capprox; Step; capprox-is)
open import denotation.Laws.Reads using (Reads; row-is; capprox-reads)
open import quickcheck.Tabled.Exact using (EnvRel; rejoin-exact; proper-exact)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import library.Listing using (listC; listC-is; listC-ok; listC-exact; raw-exact; of-exact; in-raw; Raw; Own; UncutEnv)
open import library.TableKit using (TR)
open import library.TableDen using (DenOf; den; den-ex)

------------------------------------------------------------------------
-- Rows read off listings

-- An operator's row before truncation is a row, the program read as `d`.
raw-in : ∀ {Γ X} K n (o : Obs Timeline Γ X) → Own o → {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} {d : Den X} → capprox K n o ρD ≡ d → EnvRel ρL ρD → UncutEnv ρL
       → ∀ p {q e} → Raw d p q e → enter (capprox K n o ρD) p q e
raw-in K n o ow {ρD = ρD} eq ex u p {q} {e} x with listC-ok K n o u p
... | l , el , ul = row-is (sym (capprox-is K n o ρD))
  (in-raw (Step K n o ρD) p (raw-exact K n o ow ex p (trans (sym (listC-is K n o _ p)) el)) ul (subst (λ w → Raw w p q e) (trans (sym eq) (capprox-is K n o ρD)) x))

-- An `of`'s rows.
of-ent : ∀ {X : Set} (xs : List X) p {q e} → ES.InE (ofᴱ p 0 xs) q e → enter (Op.of xs) p q e
of-ent xs p = in-raw (Op.of xs) p (λ _ → of-exact p xs) refl

empty-out : ∀ {X : Set} p {k y} → enter (Op.empty {A = X}) p k (out y) → ⊥
empty-out p (() , _)

pairs-is : ∀ {Γ X Y} K n (f : X → Obs Timeline Γ Y) xs (ρ : DenEnv Γ)
         → capprox K n (flatMap (mergeᶠ (just 1)) f (of xs)) ρ ≡ Op.flatMap (mergeᶠ (just 1)) (λ a → capprox K n (f a) ρ) (Op.of xs)
pairs-is K n = Reads.pair-is (capprox-reads K n) (mergeᶠ (just 1))

-- A connect's hot, read before truncation.
hot-in : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) c N p {q e}
       → Rejoin p (Proper (enter (capprox (3 + N) n o (den D N)) (c ⊕ [ ix 1 ]))) q e
       → enter (ES.hot (Proper (enter (capprox (3 + N) n o (den D N)) (c ⊕ [ ix 1 ])))) p q e
hot-in n o u D c N p x with listC-ok (3 + N) n o (u N) (c ⊕ [ ix 1 ])
... | l , eq , ul = in-raw (ES.hot _) p (rejoin-exact (proper-exact (listC-exact (3 + N) n o (den-ex D N) (c ⊕ [ ix 1 ]) eq)) p) ul x

-- A listed row is a row.
tr-in : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
      → ∀ p {k e} → TR (listC K n o ρL p) k e → enter (capprox K n o ρD) p k e
tr-in K n o ex u p (l , eq , r) with listC-ok K n o u p
... | l′ , eq′ , ul with trans (sym eq) eq′
...   | refl = sound (listC-exact K n o ex p eq ul) r

-- A row is listed.
tr-out : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
       → ∀ p {k e} → enter (capprox K n o ρD) p k e → TR (listC K n o ρL p) k e
tr-out K n o ex u p x with listC-ok K n o u p
... | l , eq , ul = l , eq , complete (listC-exact K n o ex p eq ul) x
