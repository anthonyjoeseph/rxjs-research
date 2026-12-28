{-# OPTIONS --safe --guardedness #-}

-- WHERE A CUT PROGRAM RUNS OVER ITS CUT.  Cut at `K` rows a leaf and `n`
-- unfoldings a `defer`, a program overruns (`Over`) where one of its
-- subscribed leaves has a row its listing stops short of, and where a
-- `defer` it no longer unfolds is subscribed.  Every other operator
-- overruns where a part it subscribes does, so before its first overrun
-- the cut is the program (`simultaneous.OverrunAgree`).
--
-- EVERY INSTANT IS FINITE (`FiniteInstants`) when each has a cut that
-- overruns only later.  A timer that never stops overruns a deep cut at a
-- late tick, so it qualifies; a synchronous loop overruns every cut in
-- the instant it starts in, so it does not.  A part is asked for its own
-- instants wherever it is subscribed, whatever a reader keeps of it: a
-- loop under a `takeWhile` that unsubscribes it is a loop.
module simultaneous.Overrun where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (Obs; FlatOp; Later; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; root; ix; tick; _⊕_)
open import denotation.Events using (Timeline; timelineAt; start)
open import denotation.EmissionSet using (EmissionSet; Ev; out; InE; Den; module Bounded)
import denotation.EmissionSet as ES
open import denotation.Laws.ColdInv using (depth)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.Listing using (listC)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (laneD)

-- A leaf's row past the first `K`.
Beyond : ∀ {A} → ℕ → Timeline A → Pos → Pos → Set
Beyond {A} K c p b = Σ (Ev A) λ e → Σ (InE (start p (timelineAt c p)) b e) λ x → K ≤ depth x

-- Where a flatMap subscribes the lane of a value at `q`.
Seat : ∀ {A B : Set} → FlatOp → (A → Den B) → EmissionSet A → Pos → A → Pos → Set
Seat (mergeᶠ nothing)  f o q a s = o q (out a) × s ≡ q ⊕ [ ix 1 ]
Seat (mergeᶠ (just k)) f o q a s = Σ ℕ λ i → Bounded.Sub k f o i q s a
Seat switchᶠ           f o q a s = o q (out a) × s ≡ q ⊕ [ ix 1 ]
Seat exhaustᶠ          f o q a s = o q (out a) × ES.Exhaust.Run f o q × s ≡ q ⊕ [ ix 1 ]

-- A flatMap's: its outer's, and each lane's, subscribed at its seat.
data FlatOver {A B : Set} (op : FlatOp) (f : A → Den B) (o : EmissionSet A) (Vo : Pos → Set) (Vl : A → Pos → Pos → Set) (b : Pos) : Set where
  outer : Vo b → FlatOver op f o Vo Vl b
  lane  : ∀ {q a s} → Seat op f o q a s → Vl a s b → FlatOver op f o Vo Vl b

-- A connect's: its source's, and its body's, reading the source's rows.
data ConnOver {A : Set} (src : Maybe (Tb.Listed A)) (Vs : Pos → Set) (Vb : Tb.Listed A → Pos → Set) (b : Pos) : Set where
  source : Vs b → ConnOver src Vs Vb b
  body   : ∀ {l} → src ≡ just l → Vb l b → ConnOver src Vs Vb b

Over : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → All Tb.Listed Γ → Pos → Pos → Set
Over K n       (cold c)          ρ p = Beyond K c p
Over K n       empty             ρ p = λ _ → ⊥
Over K n       (of xs)           ρ p = λ _ → ⊥
Over K n       (map f s)         ρ p = Over K n s ρ p
Over K n       (scan f z s)      ρ p = Over K n s ρ p
Over K n       (takeWhile i k s) ρ p = Over K n s ρ p
Over K n       (flatMap op f s)  ρ p = FlatOver op (laneD K n f ρ) (TR (listC K n s ρ p)) (Over K n s ρ p) λ a → Over K n (f a) ρ
Over K n       (connect s b)     ρ p =
  ConnOver (listC K n s ρ (p ⊕ [ ix 1 ])) (Over K n s ρ (p ⊕ [ ix 1 ])) λ l → Over K n b (hotOf l ∷ ρ) (p ⊕ [ ix 0 ])
Over K n       (connected i)     ρ p = λ _ → ⊥
Over K zero    (defer l)         ρ p = _≡ p
Over K (suc n) (defer l)         ρ p = Over K n (Later.force l) ρ (p ⊕ [ ix 1 ])

-- Past the instant `T`.
After : (Pos → Set) → ℕ → Set
After V T = ∀ {b} → V b → T < tick b

-- EVERY INSTANT OF A CLOSED PROGRAM IS FINITE: up to any instant some cut
-- never overruns, so the program does finitely much by then.
FiniteInstants : ∀ {A} → Obs Timeline [] A → Set
FiniteInstants o = ∀ T → Σ ℕ λ n → After (Over (3 + n) n o [] root) T
