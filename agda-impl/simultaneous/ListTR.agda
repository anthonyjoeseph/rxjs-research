{-# OPTIONS --safe --guardedness #-}

-- A LISTING READ AS ITS OWN TABLE (`TR`).  Each former's listing is its
-- operator applied to its parts' listings, each read the same way, so a
-- composite's rows are the operator's rows over its parts' (`map-tr`,
-- `scan-tr`, `merge-tr`, `bounded-tr`), down to the leaves (`cold-tr`,
-- `of1`, `of2`).
--
-- A finite exact table orders its values: each has an index (`nth-any`),
-- so a scan folds up to each (`acc-of`).
module simultaneous.ListTR where

open import Data.Bool using (true; false; T)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; <-≤-trans; ≤-pred)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (_⇔_; mk⇔; Equivalence; case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Tree using (Obs; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; cold; of; map; scan)
open import denotation.Position using (Pos; _<ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; From; fixed; start)
open import denotation.EmissionSet using (Ev; out; end; EmissionSet; Den; DenEnv; coldAt; enter; Truncate; MapT; _≺_; _≼_;
  module Merge; module Switch; module Exhaust; module Bounded; module Values; module Scan)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≼-trans; ≼-or-≻)
open import denotation.Laws.Cut using (capprox)
open import quickcheck.Tabled using (Table; afterL; values)
open import quickcheck.Tabled.Exact using (EnvRel; map-exact; truncate-exact)
open import quickcheck.Tabled.Exact.Scan using (scan-exact)
open import quickcheck.Tabled.Exact.Bounded using (LevelsFine; bounded-levels)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete; past-exact; values⁺; values⁻; cnt; cnt-lt)
open import adequacy.Cursor using (JoinF)
open import simultaneous.Listing using (walkN; listC; listC-is; cold-is; of-is; listC-exact; JList; join-exact; module BoundedC)
open import simultaneous.TableKit using (TR)

-- A table holds exactly its rows.
self-exact : ∀ {X : Set} {L : Table X} → Exact L (TR L)
self-exact = record { sound = λ x → x ; complete = λ x → x }

-- A listed row is entered: every one waits on finitely many.
ent : ∀ {X : Set} {L : Table X} {k e} → TR L k e → Truncate (TR L) k e
ent x = sound (truncate-exact self-exact) x

------------------------------------------------------------------------
-- The leaves

-- A row of one of two equal tables is the other's.
read-as : ∀ {X : Set} {L L′ : Table X} {k e} → L ≡ L′ → TR L k e ⇔ TR L′ k e
read-as refl = mk⇔ (λ x → x) (λ x → x)

tr-at : ∀ {X : Set} {L L′ : Table X} {k e} → L ≡ L′ → TR L k e → TR L′ k e
tr-at refl x = x

at-tr : ∀ {X : Set} {L L′ : Table X} {k e} → L ≡ L′ → TR L′ k e → TR L k e
at-tr refl x = x

opaque
  cold-tr : ∀ {Γ} {X : Set} K n (m : From X 0) {ρ : All Table Γ} p {k e}
    → TR (listC K n (cold (fixed m)) ρ p) k e ⇔ ((k , e) ∈ walkN K (start p m))
  cold-tr K n m p = read-as (cold-is K n (fixed m) p)

data Of1 {X : Set} (p : Pos) (x : X) : Pos → Ev X → Set where
  o₀ : Of1 p x (p ⊕ [ ix 0 ]) (out x)
  oₑ : Of1 p x (p ⊕ [ last ]) end

opaque
  of1 : ∀ {Γ} {X : Set} K n (x : X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (of (x ∷ [])) ρ p) k e ⇔ Of1 p x k e
  of1 K n x p = mk⇔
    (λ r → case Equivalence.to (read-as (of-is K n (x ∷ []) p)) r of λ { (here refl) → o₀ ; (there (here refl)) → oₑ ; (there (there ())) })
    (λ o → Equivalence.from (read-as (of-is K n (x ∷ []) p)) (case o of λ { o₀ → here refl ; oₑ → there (here refl) }))

data Of2 {X : Set} (p : Pos) (x y : X) : Pos → Ev X → Set where
  o₀ : Of2 p x y (p ⊕ [ ix 0 ]) (out x)
  o₁ : Of2 p x y (p ⊕ [ ix 1 ]) (out y)
  oₑ : Of2 p x y (p ⊕ [ last ]) end

opaque
  of2 : ∀ {Γ} {X : Set} K n (x y : X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (of (x ∷ y ∷ [])) ρ p) k e ⇔ Of2 p x y k e
  of2 K n x y p = mk⇔
    (λ r → case Equivalence.to (read-as (of-is K n (x ∷ y ∷ []) p)) r of
      λ { (here refl) → o₀ ; (there (here refl)) → o₁ ; (there (there (here refl))) → oₑ ; (there (there (there ()))) })
    (λ o → Equivalence.from (read-as (of-is K n (x ∷ y ∷ []) p))
      (case o of λ { o₀ → here refl ; o₁ → there (here refl) ; oₑ → there (there (here refl)) }))

------------------------------------------------------------------------
-- Rows and listings

-- A listed row is a row.
tr-in : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p {k e} → TR (listC K n o ρL p) k e → enter (capprox K n o ρD) p k e
tr-in K n o ex p = sound (listC-exact K n o ex p)

-- A row is listed.
tr-out : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
       → ∀ p {k e} → enter (capprox K n o ρD) p k e → TR (listC K n o ρL p) k e
tr-out K n o ex p = complete (listC-exact K n o ex p)

------------------------------------------------------------------------
-- One input

-- Rows of a listing by its former's rows (`listC-is`), exact for `t`.
by-step : ∀ {X : Set} {L L′ : Table X} {t : EmissionSet X} → L ≡ L′ → Exact L′ t → ∀ {k e} → TR L k e ⇔ t k e
by-step refl ex = mk⇔ (sound ex) (complete ex)

opaque
  map-tr : ∀ {Γ} {X Y : Set} K n (g : X → Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (map g s) ρ p) k e ⇔ MapT g (TR (listC K n s ρ p)) k e
  map-tr K n g s {ρ} p = by-step (listC-is K n (map g s) ρ p) (map-exact g self-exact)

opaque
  scan-tr : ∀ {Γ} {X Y : Set} K n (f : Y → X → Y) (z : Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (scan f z s) ρ p) k e ⇔ Scan.ScanT f z (TR (listC K n s ρ p)) k e
  scan-tr K n f z s {ρ} p = by-step (listC-is K n (scan f z s) ρ p) (scan-exact f z _ self-exact)

------------------------------------------------------------------------
-- Joiners

-- Each lane read off its own listing, wherever it is subscribed.
laneD : ∀ {Γ} {X Y : Set} → ℕ → ℕ → (X → Obs Timeline Γ Y) → All Table Γ → X → Den Y
laneD K n f ρ x = coldAt (λ s → TR (listC K n (f x) ρ s))

-- A joiner's listing by its lanes' own.
join-tr : ∀ {Γ} {X Y : Set} K n op (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) (ρ : All Table Γ) p
        → Exact (JList op (λ a → listC K n (f a) ρ) (listC K n s ρ p)) (JoinF op (laneD K n f ρ) (TR (listC K n s ρ p)))
join-tr K n op f s ρ p = join-exact op (laneD K n f ρ) (λ a → listC K n (f a) ρ) self-exact (λ _ _ → truncate-exact self-exact)

opaque
  merge-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (flatMap (mergeᶠ nothing) f s) ρ p) k e ⇔ Merge.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  merge-tr K n f s {ρ} p = by-step (listC-is K n (flatMap (mergeᶠ nothing) f s) ρ p) (join-tr K n (mergeᶠ nothing) f s ρ p)

opaque
  sw-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (flatMap switchᶠ f s) ρ p) k e ⇔ Switch.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  sw-tr K n f s {ρ} p = by-step (listC-is K n (flatMap switchᶠ f s) ρ p) (join-tr K n switchᶠ f s ρ p)

opaque
  ex-tr : ∀ {Γ} {X Y : Set} K n (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (flatMap exhaustᶠ f s) ρ p) k e ⇔ Exhaust.JoinT (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  ex-tr K n f s {ρ} p = by-step (listC-is K n (flatMap exhaustᶠ f s) ρ p) (join-tr K n exhaustᶠ f s ρ p)

opaque
  bounded-tr : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Table Γ} p {k e}
    → TR (listC K n (flatMap (mergeᶠ (just j)) f s) ρ p) k e ⇔ Bounded.JoinT j (laneD K n f ρ) (TR (listC K n s ρ p)) k e
  bounded-tr K n j f s {ρ} p = by-step (listC-is K n (flatMap (mergeᶠ (just j)) f s) ρ p) (join-tr K n (mergeᶠ (just j)) f s ρ p)

-- The bounded merge's levels, as its listing grows them: each entry a
-- value with its lane at each start the schedule allows.
bounded-entries : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) (ρ : All Table Γ) p
  → LevelsFine j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ))
      (BoundedC.grown j (λ a → listC K n (f a) ρ) (listC K n s ρ p))
bounded-entries K n j f s ρ p =
  bounded-levels j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ)) _ self-exact
    (λ a s′ → past-exact (truncate-exact self-exact) s′)

------------------------------------------------------------------------
-- A finite exact table's values, in order

private
  T-of : ∀ {x y} → x <ᵖ y ≡ true → x ≺ y
  T-of = Equivalence.from T-≡

  ≺-false : ∀ {x y} → x ≺ y → x <ᵖ y ≡ false → ⊥
  ≺-false lt e with () ← subst T e lt

module NthAny {X : Set} {t : EmissionSet X} {o : Table X} (ex : Exact o t) where
  open Values t using (Nth; first; next)

  -- The latest of `xs` before `q`, or none is.
  below : ∀ (xs : List (Pos × X)) q → (∀ {k b} → (k , b) ∈ xs → k ≺ q → ⊥)
        ⊎ (Σ Pos λ k → Σ X λ b → (k , b) ∈ xs × k ≺ q × (∀ {k′ b′} → (k′ , b′) ∈ xs → k′ ≺ q → k′ ≼ k))
  below [] q = inj₁ λ ()
  below ((k , b) ∷ xs) q with k <ᵖ q in e | below xs q
  ... | false | inj₁ n = inj₁ λ { (here refl) lt → ≺-false {k} {q} lt e ; (there m) lt → n m lt }
  ... | false | inj₂ (k₀ , b₀ , m , lt , mx) =
    inj₂ (k₀ , b₀ , there m , lt , λ { (here refl) lt′ → ⊥-elim (≺-false {k} {q} lt′ e) ; (there m′) lt′ → mx m′ lt′ })
  ... | true | inj₁ n =
    inj₂ (k , b , here refl , T-of {k} {q} e , λ { (here refl) _ → ≼-refl {k} ; (there m′) lt′ → ⊥-elim (n m′ lt′) })
  ... | true | inj₂ (k₀ , b₀ , m , lt , mx) with ≼-or-≻ k₀ k
  ...   | inj₁ le = inj₂ (k , b , here refl , T-of {k} {q} e , λ { (here refl) _ → ≼-refl {k} ; {k′} (there m′) lt′ → ≼-trans {k′} {k₀} {k} (mx m′ lt′) le })
  ...   | inj₂ gt = inj₂ (k₀ , b₀ , there m , lt , λ { (here refl) _ → ≺→≼ {k} {k₀} gt ; (there m′) lt′ → mx m′ lt′ })

  private
    nth-fuel : ∀ N {q a} → cnt q (values o) < N → t q (out a) → Σ ℕ λ i → Nth i q a
    nth-fuel zero () _
    nth-fuel (suc N) {q} c x with below (values o) q
    ... | inj₁ n = 0 , first x (λ y lt → n (values⁺ (complete ex y)) lt)
    ... | inj₂ (k , b , m , lt , mx) with nth-fuel N (<-≤-trans (cnt-lt m (Equivalence.to (T-≡ {k <ᵖ q}) lt)) (≤-pred c)) (sound ex (values⁻ m))
    ...   | i , N′ = suc i , next N′ x lt (λ y kk′ k′q → mx (values⁺ (complete ex y)) k′q kk′)

  -- Every value has an index.
  nth-any : ∀ {q a} → t q (out a) → Σ ℕ λ i → Nth i q a
  nth-any x = nth-fuel _ ≤-refl x

-- A scan folds up to every indexed value, that value last.
module AccOf {X Y : Set} (f : Y → X → Y) (z : Y) (t : EmissionSet X) where
  open Values t using (Nth; first; next)
  open Scan f z t using (Acc; acc₀; acc)

  acc-of : ∀ {i q a} → Nth i q a → Σ Y λ b → Acc q (f b a)
  acc-of (first x mn) = z , acc₀ x mn
  acc-of (next {a = a₀} N x lt nx) with acc-of N
  ... | b , A = f b a₀ , acc A x lt nx
