{-# OPTIONS --safe --guardedness #-}

-- A DEEP CUT IS CLEAR OF WHAT HAS FEW ROWS BEFORE IT.  Each boundary of a
-- closed program's cut has `3 + N` rows of the cut before it
-- (`simultaneous.TreeHeld.tree-backed`), so a boundary at or before a
-- position with fewer such rows before it is none's (`few-clear`).
module simultaneous.RootDeep where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Properties using (pigeonhole)
import Data.Fin.Properties as Fin
open import Data.List using (List; []; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (index)
open import Data.List.Relation.Unary.Any.Properties using (lookup-index)
open import Data.Nat using (ℕ; _+_; _<_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (_≺_; _≼_)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (hold)
open import simultaneous.HorizonTree using (Cut; bd)
open import simultaneous.Relations using (core)
open import simultaneous.TableDen using (Admits; none; dbd)
open import simultaneous.TreeHeld using (Many; Backed; hold-≼; tree-backed)
open import simultaneous.TreeOff using (tree-off)
open import simultaneous.TreeBounded using (tree-bounded)

-- No list holds more positions than it is long.
crowd : ∀ {M : ℕ} {P : Pos → Set} (ks : List Pos) → length ks < M → Many M P → (∀ {y} → P y → y ∈ ks) → ⊥
crowd ks lt T all with pigeonhole lt (λ i → index (all (Many.holds T i)))
... | i , j , ij , eq = Fin.<⇒≢ ij (Many.apart T (trans (lookup-index (all (Many.holds T i)))
                          (trans (cong (lookup ks) eq) (sym (lookup-index (all (Many.holds T j)))))))

-- The root, with no hot in scope, is admissible; and no scope boundary is.
ok-root : Admits none root
ok-root = (tt , λ { (_ , ()) }) , tt

ok-core : Admits none core
ok-core = (tt , λ { (_ , ()) }) , tt

-- A closed program's boundary is backed.
backed : ∀ n {A : Set} (o : Obs Timeline [] A) p → Admits none p → ∀ {N b g} → bd n o (λ _ → []) (λ _ → tt) (dbd none) p N b g
       → Backed (Cut n o (λ _ → []) p N) (3 + N) p b (hold g b)
backed n o p ok bd with tree-backed n o (λ _ → []) (λ _ → tt) none p ok bd
... | inj₂ k = k

-- What it holds lies at or before it.
root-hold : ∀ n {A : Set} (o : Obs Timeline [] A) → ∀ {N b g} → bd n o (λ _ → []) (λ _ → tt) (dbd none) root N b g → hold g b ≼ b
root-hold n o {g = g} bd = hold-≼ (tree-bounded n o (λ _ → []) (λ _ → tt) none root ok-root) g bd

-- It leads no row.
root-off : ∀ n {A : Set} (o : Obs Timeline [] A) → ∀ {N b g y e} → bd n o (λ _ → []) (λ _ → tt) (dbd none) root N b g
         → Cut n o (λ _ → []) root N y e → ¬ b ⊑ y
root-off n o = tree-off n o (λ _ → []) (λ _ → tt) none root ok-root record { off-p = λ () ; off-h = λ () }

few-clear : ∀ n {A : Set} (o : Obs Timeline [] A) p → Admits none p → ∀ {N q} (ks : List Pos) → length ks < 3 + N
          → (∀ {y e} → Cut n o (λ _ → []) p N y e → y ≺ q → y ∈ ks)
          → ∀ {b g} → bd n o (λ _ → []) (λ _ → tt) (dbd none) p N b g → q ≺ b
few-clear n o p ok {q = q} ks lt all {b} bd with ≼-or-≻ b q
... | inj₂ qb = qb
... | inj₁ bq = ⊥-elim (crowd ks lt (Backed.deep (backed n o p ok bd)) λ { {y} (_ , x , yb , _) → all x (≺-≼-≺ {y} {b} {q} yb bq) })
