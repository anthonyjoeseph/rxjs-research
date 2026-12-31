{-# OPTIONS --safe --guardedness #-}

-- A RUN READ BY ITS SUBSCRIBER: what has been met, each value stamped by
-- its instant, and when an instant is over.
--
-- THE STAMP IS THE INSTANT'S RANK.  An instant is a frame or a cascade,
-- read off a position (`library.Readings`), but the plain program
-- and its elaboration are different trees, so a position in one names no
-- position in the other, and the batcher's rows need not share positions
-- with the elaboration's.  What the three runs share is the sequence of
-- instants: the elaboration adds no async step, so instant for instant
-- they pass through the same ones in the same order.  A row's stamp is
-- the number of instants before its own: the subscribe frame, which
-- every run passes whether or not it has a row there, and those any row
-- of its run lies in, shown or not.  A reader meeting a row stamped 3
-- has, in any of the three runs, passed three instants.  Nothing in a program can read a
-- stamp.
module library.Stamps where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_; length)
import Data.List as L
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)
open import Function using (_⇔_)
open import Data.List.Properties using (map-++)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong) renaming (trans to ≡-trans)

open import denotation.Position using (Pos; Instant; frame)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Proper; Seen; _≺_)
open import denotation.Read using (Meets; After)
open import library.Readings using (instantOf)
open import library.Instants using (_≺ⁱ_)

open Grouping _≟_ using (batchSimultaneousᴰ)

------------------------------------------------------------------------
-- Stamps

-- The instants before `k`'s, other than its own: the subscribe frame,
-- and those some row before `k` lies in.
Before : ∀ {A} → EmissionSet A → Pos → Instant → Set
Before t k i = i ≢ instantOf k × (i ≡ frame ⊎ Σ Pos λ k′ → Σ _ λ e → t k′ e × k′ ≺ k × instantOf k′ ≡ i)

-- `k`'s instant is the n-th the run passes through: the instants before
-- it, listed in order, are n.
Rank : ∀ {A} → EmissionSet A → Pos → ℕ → Set
Rank t k n = Σ (List Instant) λ is → AllPairs _≺ⁱ_ is × length is ≡ n × (∀ {i} → i ∈ is ⇔ Before t k i)

-- The run with every value row stamped by its instant's rank.
ranked : ∀ {A} → EmissionSet A → EmissionSet (ℕ × A)
ranked t k (out (n , a)) = t k (out a) × Rank t k n
ranked t k skip          = t k skip
ranked t k end           = t k end
ranked t k (pin p)       = t k (pin p)

------------------------------------------------------------------------
-- Readings of the rows met

-- What a subscriber at the root is shown first.
Met : ∀ {A} → EmissionSet A → List (Pos × Ev A) → Set
Met = Meets

-- The values among them, each at its position.
outs : ∀ {A} → List (Pos × Ev A) → List (Pos × A)
outs []                 = []
outs ((q , out a) ∷ rs) = (q , a) ∷ outs rs
outs (_ ∷ rs)           = outs rs

values : ∀ {A} → List (Pos × Ev A) → List A
values rs = L.map proj₂ (outs rs)

outs-++ : ∀ {A : Set} (xs ys : List (Pos × Ev A)) → outs (xs ++ ys) ≡ outs xs ++ outs ys
outs-++ []                 ys = refl
outs-++ ((q , out a) ∷ xs) ys = cong ((q , a) ∷_) (outs-++ xs ys)
outs-++ ((q , skip) ∷ xs)  ys = outs-++ xs ys
outs-++ ((q , end) ∷ xs)   ys = outs-++ xs ys
outs-++ ((q , pin _) ∷ xs) ys = outs-++ xs ys

values-++ : ∀ {A : Set} (xs ys : List (Pos × Ev A)) → values (xs ++ ys) ≡ values xs ++ values ys
values-++ xs ys = ≡-trans (cong (L.map proj₂) (outs-++ xs ys)) (map-++ proj₂ (outs xs) (outs ys))

-- Each value the rows of a stamped run carry, at its position, with its
-- stamp: a plain row carries its one value, an InstEmit row what its emit
-- does, a mark nothing.
carried : ∀ {A B : Set} → (A → List B) → List (Pos × Ev (ℕ × A)) → List (Pos × ℕ × B)
carried f []                       = []
carried f ((q , out (n , a)) ∷ rs) = L.map (λ b → q , n , b) (f a) ++ carried f rs
carried f (_ ∷ rs)                 = carried f rs

-- The plain run's values, each with its stamp.
stampedᴰ : ∀ {A} → List (Pos × Ev (ℕ × A)) → List (ℕ × A)
stampedᴰ rs = L.map proj₂ (carried [_] rs)

------------------------------------------------------------------------
-- An instant over

-- Past `c`, finitely many rows, each reached once those before it are.
Spent : ∀ {A} → EmissionSet A → Maybe Pos → Set
Spent t c = Σ (List Pos) λ ks → ∀ {k e} → t k e → After c k → k ∈ ks × Proper t k e

-- Past the row at `q`, the run leaves `q`'s instant: a reached row of
-- another instant or the completion, or finitely many rows after.
Exits : ∀ {A} → EmissionSet A → Pos → Set
Exits {A} t q = (Σ Pos λ k → Σ (Ev A) λ e → Seen t k e × q ≺ k × (instantOf k ≢ instantOf q ⊎ e ≡ end))
              ⊎ Spent t (just q)

-- Past `q`, no value of `q`'s instant.
Left : ∀ {A B : Set} → (A → List B) → EmissionSet A → Pos → Set
Left f t q = ∀ {k a} → t k (out a) → q ≺ k → instantOf k ≡ instantOf q → f a ≡ []

-- The instant of the value at `q` is over: nothing of it is left to
-- show, and the run leaves it.
Over : ∀ {A B : Set} → (A → List B) → EmissionSet A → Maybe Pos → Set
Over f t nothing  = ⊤
Over f t (just q) = Left f t q × Exits t q

-- The position of the last value met.
lastValue : ∀ {A B : Set} → (A → List B) → List (Pos × Ev (ℕ × A)) → Maybe Pos
lastValue f rs = L.last (L.map proj₁ (carried f rs))

-- A grouping may keep its last group only once its instant is over, run
-- over or not: batching shows what plain rxjs shows, as it shows it.
Closes : ∀ {A B : Set} → (A → List B) → EmissionSet A → List (Pos × Ev (ℕ × A)) → Bool → Set
Closes f t rs false = ⊤
Closes f t rs true  = Over f t (lastValue f rs)

-- The instant of the value at `q` has no value left to show.
Settled : ∀ {A B : Set} → (A → List B) → EmissionSet A → Maybe Pos → Set
Settled f t nothing  = ⊤
Settled f t (just q) = Left f t q

-- What a shown grouping may keep: its last group once no value of its
-- instant is left, whether or not the run ever leaves the instant.
Settles : ∀ {A B : Set} → (A → List B) → EmissionSet A → List (Pos × Ev (ℕ × A)) → Bool → Set
Settles f t rs false = ⊤
Settles f t rs true  = Settled f t (lastValue f rs)

-- The rows met include the completion.
Ends : ∀ {A} → List (Pos × Ev A) → Set
Ends rs = Any (λ r → proj₂ r ≡ end) rs
