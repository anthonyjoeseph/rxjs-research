{-# OPTIONS --safe --guardedness #-}

-- A JOIN AND A SHARED READ, POSITION BY POSITION: what a pair met at a
-- guard says of the guard's parent (`guard-ord`), which reads a world holds
-- (`sub-in`), and whose hang a join's is (`j-view`).
module library.JoinReads where

import quickcheck.Tabled as Tb
open import library.TableFair using (EnvCut; Meet; LinkedOn; BdFair; Fair; Hung; Seated; seat-dn) renaming (seat-of to seated-at)
import Data.Maybe as M
open import Data.Sum using (_⊎_; inj₁; inj₂) renaming (map₁ to ⊎-map₁)
open import Data.Bool using (if_then_else_; false; true)
open import Data.List using ([]; _∷_; [_])
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Nullary using (¬_)
open import Function using (Equivalence; _⇔_)
open import denotation.Position using (Pos; ix; sub; _⊕_; shut)
open import denotation.EmissionSet using (pin; _≺_; Ev; out; end; EmissionSet)
open import denotation.Laws.Worlds using (⊕-injˡ; ⊕-injʳ; W⁼; shape; sh-root; sh-plain; sh-sub; sh-timer; sh-told; same-sub; plain-sub;
  step≢root; top)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import library.Horizon using (held; free)
open import library.HorizonJoin using (module JoinBd)
open import library.TableKit using (TR)
open import library.HorizonCorr using (ix0-first)
open import library.TablePos using (asRow; _⊕ˡ_)
open import Data.Maybe using (Maybe)
open JoinBd using (outerB; laneB; laneH)

-- A pair two guards meet cuts their parents alike: each parent
-- lies just before its guard, which the pair lies over on neither side.
guard-ord : ∀ {r r* z z*} → Meet asRow (r ⊕ [ ix 0 ]) (r* ⊕ [ ix 0 ]) z z* → (r ≺ z → r* ≺ z*) × (r* ≺ z* → r ≺ z)
guard-ord {r} {r*} {z} {z*} tw =
    (λ h → ≺-trans {r*} {r* ⊕ [ ix 0 ]} {z*} (≺-ext r* []) (Equivalence.to (proj₁ tw) (ix0-first {r} {z} h (proj₁ (proj₂ tw)))))
  , (λ h → ≺-trans {r} {r ⊕ [ ix 0 ]} {z} (≺-ext r []) (Equivalence.from (proj₁ tw) (ix0-first {r*} {z*} h (proj₂ (proj₂ tw)))))

-- A meeting, read as an order both ways.
meet⇔ : ∀ {u u* z z*} → u ≺ z ⇔ u* ≺ z* → (u ≺ z → u* ≺ z*) × (u* ≺ z* → u ≺ z)
meet⇔ o = Equivalence.to o , Equivalence.from o

-- A row listed as a pin is no end, where a position lists one event.
no-end : ∀ {B X : Set} {k r₁ : Pos} {t : Maybe (Tb.Listed B)} → (∀ {e e′} → TR t k e → TR t k e′ → e ≡ e′) → TR t k (pin r₁) → TR t k end → X
no-end {B} {X} {r₁ = r₁} fn x z = pin≢end (fn x z)
  where
    pin≢end : _≡_ {A = Ev B} (pin r₁) end → X
    pin≢end ()

-- A read under a source's image ends at the read where the image is no
-- value's.
src-read : ∀ b w {m c} → w ⊕ˡ (if b then sub c ∷ ix 0 ∷ [] else sub c ∷ []) ≡ m ⊕ [ sub c ] → m ≡ w
src-read true  w {m} {c} eq = ⊥-elim (no (⊕-injʳ (w ⊕ [ sub c ]) m eq))
  where
    no : ix 0 ≡ sub c → ⊥
    no ()
src-read false w {m} eq = sym (⊕-injˡ w m eq)

-- A read of `c` in a world has `c` in it.
sub-in : ∀ {H : Pos → Set} {a m c} → W⁼ H a (m ⊕ [ sub c ]) → a ≡ m ⊕ [ sub c ] ⊎ W⁼ H a c
sub-in {H} {a} {m} {c} v with shape v
... | sh-root eq         = inj₁ (sym eq)
... | sh-plain {x} _ pl eq = ⊥-elim (plain-sub pl (sym (⊕-injʳ m x eq)))
... | sh-sub {x} u eq    = inj₂ (subst (W⁼ H a) (sym (same-sub {m} {x} eq)) u)
... | sh-timer _ eq      = ⊥-elim (step≢root m _ eq)
... | sh-told {e} _ eq   = ⊥-elim (no (⊕-injʳ m (top e) eq))
  where
    no : ∀ {n x} → sub c ≡ shut n x → ⊥
    no ()

------------------------------------------------------------------------
-- A join's hangs, its outer's or a value's lane's

j-view : ∀ {A : Set} {o : EmissionSet A} {Runs Cut′ Bdo BdL b g} → JoinBd.JBd o Runs Cut′ Bdo BdL b g
       → Bdo b g ⊎ Σ Pos λ q → Σ A λ a → o q (out a) × Runs q × BdL q a b g
j-view (JoinBd.outerB x)      = inj₁ x
j-view (JoinBd.laneB x r y _) = inj₂ (_ , _ , x , r , y)
j-view (JoinBd.laneH x r y _) = inj₂ (_ , _ , x , r , y)

j-mk : ∀ {A : Set} {o : EmissionSet A} {Runs : Pos → Set} {Cut′ : Pos → Pos → Set} {Bdo BdL q a b g} → o q (out a) → Runs q → BdL q a b g → (∀ z → ¬ Cut′ q z)
     → JoinBd.JBd o Runs Cut′ Bdo BdL b g
j-mk {g = free}   x r y nc = JoinBd.laneB x r y (nc _)
j-mk {g = held _} x r y nc = JoinBd.laneH x r y (nc _)
