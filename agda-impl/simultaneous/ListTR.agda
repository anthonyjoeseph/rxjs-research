{-# OPTIONS --safe --guardedness #-}

-- A LISTING READ AS ITS OWN TABLE (`TR`).  Each former's listing is its
-- operator applied to its parts' listings, each read the same way, so a
-- composite's rows are the operator's rows over its parts' (`merge-tr`,
-- `bounded-tr`), down to the leaves (`of1`, `of2`).
module simultaneous.ListTR where

open import Data.List using (List; []; _∷_; [_]; length) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Function using (_⇔_; mk⇔; case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; end; Den; coldAt; enter; After; Reach; Truncate; module Merge; module Switch;
  module Exhaust; module Bounded)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; afterL; values; module BoundedL; module Order)
open import quickcheck.Tabled.Exact using (merge-exact; truncate-exact)
open import quickcheck.Tabled.Exact.Bounded using (bounded-exact; LevelsFine; bounded-levels)
open import quickcheck.Tabled.Exact.Switch using (switch-exact)
open import quickcheck.Tabled.Exact.Exhaust using (exhaust-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; Exactly; sound; complete; bind⁻; lanes-from; lanes-to; afterL-exact)
open import simultaneous.Listing using (listC; listC-is; of-is; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR)

------------------------------------------------------------------------
-- A listing is exact for its own table

tr-at : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {L k e} → m ≡ just L → TR m k e → (k , e) ∈ rows L
tr-at refl (_ , refl , x) = x

at-tr : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {L k e} → m ≡ just L → (k , e) ∈ rows L → TR m k e
at-tr {L = L} eq x = L , eq , x

-- Rows of a table, read off an equal one.
via : ∀ {X : Set} {m m′ : Maybe (Tb.Listed X)} {k e} → m ≡ m′ → TR m k e → TR m′ k e
via refl x = x

self-exact : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {L} → m ≡ just L → Exactly L (TR m)
self-exact eq _ = record { sound = at-tr eq ; complete = tr-at eq }

-- Every row of a listed table waits on finitely many: the listing's.
reach-tr : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {L k e} → m ≡ just L → Reach (TR m) k e
reach-tr {L = L} eq = mapL proj₁ (rows L) , λ x _ _ → ∈-map⁺ proj₁ (tr-at eq x)

-- A listed row is entered.
ent : ∀ {Γ} {X : Set} K n (o : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ s {k e}
  → TR (listC K n o ρ s) k e → Truncate (TR (listC K n o ρ s)) k e
ent K n o uρ s x with listC-ok K n o uρ s
... | L , eq , _ = x , reach-tr eq

------------------------------------------------------------------------
-- The leaves

opaque

data Of1 {X : Set} (p : Pos) (x : X) : Pos → Ev X → Set where
  o₀ : Of1 p x (p ⊕ [ ix 0 ]) (out x)
  oₑ : Of1 p x (p ⊕ [ last ]) end

opaque
  of1 : ∀ {Γ} {X : Set} K n (x : X) {ρ : All Tb.Listed Γ} p {k e}
    → TR (listC K n (of (x ∷ [])) ρ p) k e ⇔ Of1 p x k e
  of1 K n x p = mk⇔
    (λ r → case via (of-is K n (x ∷ []) p) r of λ { (_ , refl , here refl) → o₀ ; (_ , refl , there (here refl)) → oₑ ; (_ , refl , there (there ())) })
    (λ o → via (sym (of-is K n (x ∷ []) p)) (case o of λ { o₀ → _ , refl , here refl ; oₑ → _ , refl , there (here refl) }))

data Of2 {X : Set} (p : Pos) (x y : X) : Pos → Ev X → Set where
  o₀ : Of2 p x y (p ⊕ [ ix 0 ]) (out x)
  o₁ : Of2 p x y (p ⊕ [ ix 1 ]) (out y)
  oₑ : Of2 p x y (p ⊕ [ last ]) end

opaque
  of2 : ∀ {Γ} {X : Set} K n (x y : X) {ρ : All Tb.Listed Γ} p {k e}
    → TR (listC K n (of (x ∷ y ∷ [])) ρ p) k e ⇔ Of2 p x y k e
  of2 K n x y p = mk⇔
    (λ r → case via (of-is K n (x ∷ y ∷ []) p) r of
      λ { (_ , refl , here refl) → o₀ ; (_ , refl , there (here refl)) → o₁
        ; (_ , refl , there (there (here refl))) → oₑ ; (_ , refl , there (there (there ()))) })
    (λ o → via (sym (of-is K n (x ∷ y ∷ []) p))
      (case o of λ { o₀ → _ , refl , here refl ; o₁ → _ , refl , there (here refl) ; oₑ → _ , refl , there (there (here refl)) }))

------------------------------------------------------------------------
-- One input

opaque

opaque

------------------------------------------------------------------------
-- Joiners

-- Each lane read off its own listing, wherever it is subscribed.
laneD : ∀ {Γ} {X Y : Set} → ℕ → ℕ → (X → Obs Timeline Γ Y) → All Tb.Listed Γ → X → Den Y
laneD K n f ρ x = coldAt (λ s → TR (listC K n (f x) ρ s))

opaque
  merge-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
    → TR (listC K n (flatMap (mergeᶠ nothing) f s) ρ p) k e ⇔ Merge.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  merge-tr K n f s {ρ} uρ p with listC-ok K n (flatMap (mergeᶠ nothing) f s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (flatMap (mergeᶠ nothing) f s) ρ p)) eq)
  ... | o , eo , e₁ with bind⁻ {m = Tb.lanes (afterL (λ a → listC K n (f a) ρ)) (values (rows o))} e₁
  ... | ls , els , refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
    where
      ex : Exact L (Merge.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)))
      ex = merge-exact (laneD K n f ρ) o ls (self-exact eo)
        (lanes-from {ln = afterL (λ a → listC K n (f a) ρ)} {D = λ a → After (laneD K n f ρ a)}
          (afterL-exact {ln = λ a → listC K n (f a) ρ} {D = λ a → enter (laneD K n f ρ a)} (λ el → truncate-exact (self-exact el))) els)
        (lanes-to {ln = afterL (λ a → listC K n (f a) ρ)} els) u

opaque
  sw-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
    → TR (listC K n (flatMap switchᶠ f s) ρ p) k e ⇔ Switch.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  sw-tr K n f s {ρ} uρ p with listC-ok K n (flatMap switchᶠ f s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (flatMap switchᶠ f s) ρ p)) eq)
  ... | o , eo , e₁ with bind⁻ {m = Tb.lanes (afterL (λ a → listC K n (f a) ρ)) (values (rows o))} e₁
  ... | ls , els , refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
    where
      ex : Exact L (Switch.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)))
      ex = switch-exact (laneD K n f ρ) o ls (self-exact eo)
        (lanes-from {ln = afterL (λ a → listC K n (f a) ρ)} {D = λ a → After (laneD K n f ρ a)}
          (afterL-exact {ln = λ a → listC K n (f a) ρ} {D = λ a → enter (laneD K n f ρ a)} (λ el → truncate-exact (self-exact el))) els)
        (lanes-to {ln = afterL (λ a → listC K n (f a) ρ)} els) u

opaque
  ex-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
    → TR (listC K n (flatMap exhaustᶠ f s) ρ p) k e ⇔ Exhaust.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  ex-tr K n f s {ρ} uρ p with listC-ok K n (flatMap exhaustᶠ f s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (flatMap exhaustᶠ f s) ρ p)) eq)
  ... | o , eo , e₁ with bind⁻ {m = Tb.lanes (afterL (λ a → listC K n (f a) ρ)) (values (rows o))} e₁
  ... | ls , els , refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
    where
      ex : Exact L (Exhaust.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)))
      ex = exhaust-exact (laneD K n f ρ) o ls (self-exact eo)
        (lanes-from {ln = afterL (λ a → listC K n (f a) ρ)} {D = λ a → After (laneD K n f ρ a)}
          (afterL-exact {ln = λ a → listC K n (f a) ρ} {D = λ a → enter (laneD K n f ρ a)} (λ el → truncate-exact (self-exact el))) els)
        (lanes-to {ln = afterL (λ a → listC K n (f a) ρ)} els) u

opaque
  bounded-tr : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
    → TR (listC K n (flatMap (mergeᶠ (just j)) f s) ρ p) k e ⇔ Bounded.JoinT j (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  bounded-tr K n j f s {ρ} uρ p with listC-ok K n (flatMap (mergeᶠ (just j)) f s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (flatMap (mergeᶠ (just j)) f s) ρ p)) eq)
  ... | o , eo , e₁ = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
    where
      ex : Exact L (Bounded.JoinT j (laneD K n f ρ) (TR (listC K n s ρ p)))
      ex = bounded-exact j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ)) o (self-exact eo)
        (afterL-exact {ln = λ a → listC K n (f a) ρ} {D = λ a → enter (laneD K n f ρ a)} (λ el → truncate-exact (self-exact el))) e₁ u

-- The bounded merge's levels, as its listing grows them: each entry a
-- value with its lane at each start the schedule allows.
opaque
  bounded-entries : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p
    → Σ (Tb.Listed X) λ o → Σ (List (ℕ × Pos × X × List (Pos × Tb.Listed Y))) λ G → listC K n s ρ p ≡ just o
      × BoundedL.levels j (afterL (λ a → listC K n (f a) ρ)) o (length (values (rows o))) 0 [] (Order.nths (values (rows o)) 0) ≡ just G
      × LevelsFine j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ)) G
  bounded-entries K n j f s {ρ} uρ p with listC-ok K n (flatMap (mergeᶠ (just j)) f s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (flatMap (mergeᶠ (just j)) f s) ρ p)) eq)
  ... | o , eo , e₁ with bind⁻ {m = BoundedL.levels j (afterL (λ a → listC K n (f a) ρ)) o (length (values (rows o))) 0 [] (Order.nths (values (rows o)) 0)} e₁
  ... | G , eG , refl = o , G , eo , eG ,
    bounded-levels j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ)) o (self-exact eo)
      (afterL-exact {ln = λ a → listC K n (f a) ρ} {D = λ a → enter (laneD K n f ρ a)} (λ el → truncate-exact (self-exact el))) eG u
