{-# OPTIONS --safe --guardedness #-}

-- THE HOT ROWS IN SCOPE, AS TWO RUNS SEE THEM: which lie before a pair on
-- each side (`EnvTo`, `EnvFrom`, the two halves of `EnvCut`), which a
-- subscription reaches (`HotAt`, `World`), and what a held hang of the one
-- run has on the other (`HangTo`, `HangFrom`).
module library.HotWorld where

import Data.List as L
import Data.List.Relation.Unary.All as All
import denotation.EmissionSet as ES
import quickcheck.Tabled as Tb
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; W⁼; here)
open import quickcheck.Tabled.Exact using (_∷_)
open import library.TableKit using (Rows)
open import library.Horizon using (Tag; free; held)
open import library.HorizonCorr using (Own)
open import library.TablePos using (Ahead; late; other; ψ)
open import library.TableDen using (Maps)
open import library.TableFair using (EnvCut; Hid; Prior)

-- A put ahead of a pair before its row lies past the pair's image,
-- not under it.
ahead-back : ∀ {u u* y y*} → Ahead u u* y y* → y ≺ u → y* ≺ u* × ¬ y* ⊑ u*
ahead-back {u} {u*} {y} {y*} (o , a , c , _) lt = other {u*} {y*} a (λ h → ≺-absurd {y} {u} lt (Equivalence.from o h)) , c

-- One direction of a cut alike (`EnvCut`): what lies before the one is imaged, or placed,
-- before the other (`EnvTo`); what is so before the other lies before the
-- one (`EnvFrom`), or, a placement, an exempt pair `X` holds.
EnvTo : ∀ {Γ} → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set
EnvTo {[]}    Ψ ρ N z z* = ⊤
EnvTo {_ ∷ Γ} Ψ ρ N z z* =
  ((∀ {k} → Own (Rows (All.head (ρ N))) (late (Ψ (here refl) N)) k → k ≺ z → ψ (Ψ (here refl) N) k ≺ z*)
   × (∀ {k l} → Hid (All.head (ρ N)) (Ψ (here refl) N) k l → k ≺ z → Prior l z*))
  × EnvTo {Γ} (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N z z*

EnvFrom : ∀ {Γ} → Set → Maps Γ → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set
EnvFrom {[]}    X Ψ ρ N z z* = ⊤
EnvFrom {_ ∷ Γ} X Ψ ρ N z z* =
  ((∀ {k} → Own (Rows (All.head (ρ N))) (late (Ψ (here refl) N)) k → ψ (Ψ (here refl) N) k ≺ z* → k ≺ z)
   × (∀ {k l} → Hid (All.head (ρ N)) (Ψ (here refl) N) k l → l ≺ z* → Prior k z ⊎ X))
  × EnvFrom {Γ} X (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N z z*

cut-to : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → EnvCut Ψ ρ N z z* → EnvTo Ψ ρ N z z*
cut-to {[]}    Ψ ρ N _ = tt
cut-to {_ ∷ Γ} Ψ ρ N ((bs , pb , _) , ec) = ((λ o → proj₁ (bs o)) , pb) , cut-to (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N ec

cut-from : ∀ {Γ X} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → EnvCut Ψ ρ N z z* → EnvFrom X Ψ ρ N z z*
cut-from {[]}    Ψ ρ N _ = tt
cut-from {_ ∷ Γ} Ψ ρ N ((bs , _ , pa) , ec) = ((λ o → proj₂ (bs o)) , (λ o lt → inj₁ (pa o lt))) , cut-from (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N ec

-- A put of one hot's, by its place in scope.
hid-hd : ∀ {Γ Y} {xs : All Tb.Listed (Y ∷ Γ)} {h k l} → Hid (lookup xs (here refl)) h k l → Hid (All.head xs) h k l
hid-hd {xs = _ ∷ _} p = p

hid-tl : ∀ {Γ X Y} {xs : All Tb.Listed (Y ∷ Γ)} {h} (j : X ∈ Γ) {k l} → Hid (lookup xs (there j)) h k l → Hid (lookup (All.tail xs) j) h k l
hid-tl {xs = _ ∷ _} j p = p

to-put : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → EnvTo Ψ ρ N z z* → ∀ {X} (i : X ∈ Γ) {k l} → Hid (lookup (ρ N) i) (Ψ i N) k l → k ≺ z → Prior l z*
to-put {_ ∷ Γ} Ψ ρ N ((_ , p) , ec) (here refl) {k} {l} hd = p {k} {l} (hid-hd {xs = ρ N} {Ψ (here refl) N} {k} {l} hd)
to-put {_ ∷ Γ} Ψ ρ N {z} {z*} (_ , ec) (there j) {k} {l} hd =
  to-put (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N {z} {z*} ec j {k} {l} (hid-tl {xs = ρ N} {Ψ (there j) N} j {k} {l} hd)

from-put : ∀ {Γ W} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → EnvFrom W Ψ ρ N z z* → ∀ {X} (i : X ∈ Γ) {k l} → Hid (lookup (ρ N) i) (Ψ i N) k l
         → l ≺ z* → Prior k z ⊎ W
from-put {_ ∷ Γ} Ψ ρ N ((_ , p) , ec) (here refl) {k} {l} hd = p {k} {l} (hid-hd {xs = ρ N} {Ψ (here refl) N} {k} {l} hd)
from-put {_ ∷ Γ} Ψ ρ N {z} {z*} (_ , ec) (there j) {k} {l} hd =
  from-put (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N {z} {z*} ec j {k} {l} (hid-tl {xs = ρ N} {Ψ (there j) N} j {k} {l} hd)

-- WHAT A SUBSCRIPTION REACHES, joining the hot rows listed in its scope.
HotAt : ∀ {Γ} → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Set
HotAt {[]}    ρ N h = ⊥
HotAt {_ ∷ Γ} ρ N h = Σ _ (Rows (All.head (ρ N)) h) ⊎ HotAt {Γ} (λ M → All.tail (ρ M)) N h

-- One of them, by the scope entry listing it.
hot-at : ∀ {Γ} (ρ : ℕ → All Tb.Listed Γ) {N h} {Z : Set} → (∀ {X : Set} (i : X ∈ Γ) {e} → Rows (lookup (ρ N) i) h e → Z) → HotAt ρ N h → Z
hot-at {_ ∷ Γ} ρ {N} {h} f (inj₁ (e , r)) = f (here refl) (subst (λ L → Rows L h e) (at-head (ρ N)) r)
  where
    at-head : ∀ {X} (xs : All Tb.Listed (X ∷ Γ)) → All.head xs ≡ lookup xs (here refl)
    at-head (_ ∷ _) = refl
hot-at {X₀ ∷ Γ} ρ {N} {h} f (inj₂ t) = hot-at {Γ} (λ M → All.tail (ρ M)) (λ i {e} r → f (there i) (subst (λ L → Rows L h e) (at-tail (ρ N) i) r)) t
  where
    at-tail : ∀ (xs : All Tb.Listed (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup (All.tail xs) i ≡ lookup xs (there i)
    at-tail (_ ∷ _) i = refl

at-hot : ∀ {Γ} (ρ : ℕ → All Tb.Listed Γ) {N h} {X : Set} (i : X ∈ Γ) {e} → Rows (lookup (ρ N) i) h e → HotAt ρ N h
at-hot {_ ∷ Γ} ρ {N} {h} (here refl) {e} r = inj₁ (e , subst (λ L → Rows L h e) (at-head (ρ N)) r)
  where
    at-head : ∀ {X} (xs : All Tb.Listed (X ∷ Γ)) → lookup xs (here refl) ≡ All.head xs
    at-head (_ ∷ _) = refl
at-hot {X₀ ∷ Γ} ρ {N} {h} (there i) {e} r = inj₂ (at-hot (λ M → All.tail (ρ M)) i (subst (λ L → Rows L h e) (at-tail (ρ N) i) r))
  where
    at-tail : ∀ (xs : All Tb.Listed (X₀ ∷ Γ)) {X} (i : X ∈ Γ) → lookup xs (there i) ≡ lookup (All.tail xs) i
    at-tail (_ ∷ _) i = refl

World : ∀ {Γ} → (ℕ → All Tb.Listed Γ) → ℕ → Pos → Pos → Set
World ρ N f = W⁼ (HotAt ρ N) f

-- A plain held hang has a held partner, the two waiting alike.
data HangTo (X : Pos → Pos → Set₁) : Tag → Tag → Set₁ where
  plain-free : ∀ {g*} → HangTo X free g*
  both-held  : ∀ {q q*} → X q q* → HangTo X (held q) (held q*)

-- An elaborated held hang has a held partner.
data HangFrom (X : Pos → Pos → Set₁) : Tag → Tag → Set₁ where
  elab-free : ∀ {g} → HangFrom X g free
  both-held : ∀ {q q*} → X q q* → HangFrom X (held q) (held q*)
