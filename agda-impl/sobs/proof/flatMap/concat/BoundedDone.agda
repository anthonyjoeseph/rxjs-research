{-# OPTIONS --safe --guardedness #-}

-- A BOUNDED JOIN'S END, DECIDED off its listing's levels: each value's
-- lane is listed at every start its schedule allows, so a lane begun
-- before a position has ended by it exactly when some listed start's
-- rows say so.
module sobs.proof.flatMap.concat.BoundedDone where

open import Relation.Nullary.Decidable.Core using (T?; map′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec; yes; no; _×-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import Tree using (Obs)
open import denotation.Position using (Pos; _<ᵖ_; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline)
open import Data.List.Relation.Unary.All using (All)
open import denotation.EmissionSet using (EmissionSet; Den; Ended; out; end; _≺_; _≼_; module Bounded; module Values)
open import denotation.Laws.Nth using (module Nths)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (afterL)
open import quickcheck.Tabled.Exact.Bounded using (LevelsFine)
open import library.Listing using (listC; UncutEnv)
open import library.ListTR using (laneD; bounded-entries)
open import library.TableKit using (TR)
open import sobs.proof.common.CorrPlace using (endedP?)
open import sobs.proof.flatMap.MergeCorr using (ended?)

-- A HAND-OFF DECIDED: some listed entry starts a lane at the second child.
queued? : ∀ {A B : Set} k (fD : A → Den B) (t : EmissionSet A) ln G → LevelsFine k fD t ln G → ∀ c → Dec (Bounded.Queued k fD t c)
queued? {A} {B} k fD t ln G fine c = map′ here→ →here (any? (λ e → any? (λ sl → proj₁ sl ≟ᵖ (c ⊕ [ ix 1 ])) (proj₂ (proj₂ (proj₂ e)))) G)
  where
    At : ℕ × Pos × A × List (Pos × Tb.Listed B) → Set
    At e = Any (λ sl → proj₁ sl ≡ c ⊕ [ ix 1 ]) (proj₂ (proj₂ (proj₂ e)))

    here→ : Any At G → Bounded.Queued k fD t c
    here→ h =
      let ((j , q , a , ss) , me , h′) = find h
          ((s , l) , ms , eq) = find h′
          (nth , starts , _) = proj₁ fine me
      in j , q , a , nth , subst (Bounded.Starts k fD t j q (Bounded.Sched k fD t j)) eq (proj₁ (starts ms))

    →here : Bounded.Queued k fD t c → Any At G
    →here (j , q , a , nth , sts) =
      let me = proj₂ (proj₂ fine nth)
      in lose me (lose (proj₂ (proj₂ (proj₂ (proj₁ fine me)) sts)) refl)

module BoundedDone {A B : Set} (k : ℕ) (fD : A → Den B) (t : EmissionSet A) (ln : A → Pos → Maybe (Tb.Listed B)) (G : List (ℕ × Pos × A × List (Pos × Tb.Listed B)))
                   (fine : LevelsFine k fD t ln G) (fu : ∀ {q a a′} → t q (out a) → t q (out a′) → a ≡ a′)
                   -- a lane's rows wherever it is subscribed, its end decided
                   (L : A → Pos → EmissionSet B) (L? : ∀ a s c → Dec (Σ Pos λ c₀ → (L a s c₀ end × s ≺ c₀) × c₀ ≼ c))
                   (over? : ∀ c → Dec (Ended t c)) where
  module BN = Bounded k fD t
  open Values t using (Nth)
  open Nths t using (nth-val; nth-inj)

  LaneAt : Pos → A → EmissionSet B
  LaneAt q a y e = Σ ℕ λ i → Σ Pos λ s → BN.Sub i q s a × L a s y e × s ≺ y

  Entry : Set
  Entry = ℕ × Pos × A × List (Pos × Tb.Listed B)

  -- An entry's lane ended, if its value is before the position.
  Fine : Pos → Entry → Set
  Fine c (_ , q , a , _) = q ≺ c → Ended (LaneAt q a) c

  entry? : ∀ c {e} → e ∈ G → Dec (Fine c e)
  entry? c {j , q , a , ss} m with T? (q <ᵖ c) | any? (λ sl → L? a (proj₁ sl) c) ss
  ... | no nq | _      = yes (λ lt → ⊥-elim (nq lt))
  ... | yes _ | yes h  = yes (λ _ → ended (find h))
    where
      F = proj₁ fine m
      ended : (Σ (Pos × Tb.Listed B) λ sl → sl ∈ ss × Σ Pos λ c₀ → (L a (proj₁ sl) c₀ end × proj₁ sl ≺ c₀) × c₀ ≼ c) → Ended (LaneAt q a) c
      ended ((s , _) , ms , c₀ , (y , lt) , le) = c₀ , (j , s , (proj₁ F , proj₁ (proj₁ (proj₂ F) ms)) , y , lt) , le
  ... | yes lt | no nh = no (λ h → miss (h lt))
    where
      F = proj₁ fine m
      miss : Ended (LaneAt q a) c → ⊥
      miss (c₀ , (i , s , (nth , sts) , y , l) , le) = at (nth-inj nth (proj₁ F)) sts
        where
          at : i ≡ j → BN.Starts i q (BN.Sched i) s → ⊥
          at refl st = nh (lose (proj₂ (proj₂ (proj₂ F) st)) (c₀ , (y , l) , le))

  every? : ∀ c → (es : List Entry) → (∀ {e} → e ∈ es → e ∈ G) → Dec (∀ {e} → e ∈ es → Fine c e)
  every? c [] _ = yes (λ ())
  every? c (e ∷ es) sub with entry? c (sub (here refl)) | every? c es (λ m → sub (there m))
  ... | no n  | _     = no (λ h → n (h (here refl)))
  ... | yes _ | no n  = no (λ h → n (λ m → h (there m)))
  ... | yes x | yes h = yes (λ { (here refl) → x ; (there m) → h m })

  lanes? : ∀ c → Dec (∀ {q a} → t q (out a) → BN.Indexed q → q ≺ c → ¬ ⊥ → Ended (LaneAt q a) c)
  lanes? c with every? c G (λ m → m)
  ... | yes h = yes (λ x ix lt _ → from x ix lt)
    where
      from : ∀ {q a} → t q (out a) → BN.Indexed q → q ≺ c → Ended (LaneAt q a) c
      from x (_ , _ , nth) lt with fu (nth-val nth) x
      ... | refl = h (proj₂ (proj₂ fine nth)) lt
  ... | no nh = no (λ h → nh (λ {e} m lt → let nth = proj₁ (proj₁ fine m) in h (nth-val nth) (_ , _ , nth) lt (λ ())))

  done? : ∀ c → Dec (Ended t c × (∀ {q a} → t q (out a) → BN.Indexed q → q ≺ c → ¬ ⊥ → Ended (LaneAt q a) c))
  done? c = over? c ×-dec lanes? c

-- A listed bounded merge's: its entries are its listing's own levels.
bounded-done? : ∀ {Γ} {X Y : Set} K n j (f : X → Obs Timeline Γ Y) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p
              → (∀ {q a a′} → TR (listC K n s ρ p) q (out a) → TR (listC K n s ρ p) q (out a′) → a ≡ a′)
              → ∀ c → Dec (Ended (TR (listC K n s ρ p)) c
                  × (∀ {q a} → TR (listC K n s ρ p) q (out a) → Bounded.Indexed j (laneD K n f ρ) (TR (listC K n s ρ p)) q → q ≺ c → ¬ ⊥
                     → Ended (λ y e → Σ ℕ λ i → Σ Pos λ s′ → Bounded.Sub j (laneD K n f ρ) (TR (listC K n s ρ p)) i q s′ a × TR (listC K n (f a) ρ s′) y e × s′ ≺ y) c))
bounded-done? K n j f s {ρ} uρ p fu =
  BoundedDone.done? j (laneD K n f ρ) (TR (listC K n s ρ p)) (afterL (λ a → listC K n (f a) ρ))
    (proj₁ (proj₂ E)) (proj₂ (proj₂ (proj₂ (proj₂ E)))) fu
    (λ a s′ → TR (listC K n (f a) ρ s′)) (λ a s′ → endedP? (listC K n (f a) ρ s′) (s′ ≺_) (λ k → T? (s′ <ᵖ k)))
    (ended? (listC K n s ρ p))
  where E = bounded-entries K n j f s uρ p
