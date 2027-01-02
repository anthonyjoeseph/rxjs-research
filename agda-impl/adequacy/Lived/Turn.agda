{-# OPTIONS --safe --guardedness #-}

-- ONE TURN OF THE LIVE RUN, read as the pure loop's.  Each leaf read as
-- what its script has left (`K`), the machine's own steps are the pure
-- one's (`settled-as`), and a cold's turn — its script stepped, what it
-- sends pushed and taken from its cell — is the pure loop's push of its
-- tape (`speaks`); so is an instant's end, told (`tells`).
open import operation.driver.Scripted using (Memory; module Scripted)

module adequacy.Lived.Turn (V : Memory) (R : Set) where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate) renaming (map to all-map)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Tree using (cold)
open import denotation.Events using (Timeline; Frame∞; From∞; emit; stall; close; seat; tape)
open import denotation.Position using (Time; Pos; tick; ix; last; _▸_)
open import operation.Key using (Key) renaming (at to atᴷ)
open import operation.Live using (Inbox; Leaf; made; told; sent; keeps; oldest)
open import operation.driver.Pure using (Tape; play; ending; over; due; rest; opening; tell; module Machine; module World)
open import operation.driver.Scripted using (Script; script)
import operation.Leaves as Leaves
import operation.Places as Places
import operation.Reread as Reread
import operation.Searches as Searches
open import adequacy.Pushed.Reach using (_≈_; rest)
import adequacy.Pushed.Stack as Pushed
import adequacy.Lived.Stack as Lived
open import adequacy.Lived.Sane V R using (Apart; ref; Place; places; everyK; Wrote; wrote)
open import adequacy.Lived.Word using (Next; ended; shut; said; held; moved)

open Memory V using (Mem; at; size; read; write; new; write-read; write-size; write-else)
open Scripted V R using (Made; view; Sim; sim; module Liveᴹ)
open Liveᴹ using (Conf; ⟨_,_,_,_⟩; Ctx; St; plug; dirs; closed; top; pend; coldS; absorbed; subscribing; rising; nx; cp; poke; calm; gone; leaf; Mode)
open Places Timeline (Leaf Made) using (before; after; around; hole; hole-of; at-leaf; poke-leaf; cold; node)
private
  module P  = Pushed.Stack R
  module L  = Lived V R
  module W  = World R
  module T  = Places Timeline Tape
  module Lᴸ = Scripted.Live.Loop V R

-- A run, its cells read.
K : Mem → Conf R → Machine.Conf R
K m k = Leaves.Read.conf Timeline (λ {A} → view m {A}) k

private
  module _ (m : Mem) where
    open Leaves.Steady Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) public
    open Searches.Alike Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) (λ _ → nothing) (λ _ → nothing) (λ _ → nothing) (λ _ → nothing) public
      using (next-is; step-is; Heard; Hears)

  heard : ∀ m k → Heard m k
  heard m k = tabulate λ _ → refl , λ ()

-- The pure loop's state at a turn.
pure : Machine.Conf R → W.Sim
pure k = W.sim k 0 [] 0

next-as : ∀ m k → W.Loop.next (K m k) ≡ Lᴸ.next k
next-as m k = next-is m k (heard m k)

------------------------------------------------------------------------
-- The machine's own turn

data Settled (b : Maybe Key) (k : Conf R) (m : Mem) : Set₁ where
  stops  : (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ ([] , sim k m h rs n)) → proj₁ (P.turned (P.settle b) (pure (K m k))) ≡ [] → Settled b k m
  goes   : ∀ {k′ r c} → (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ (L.settle b ∷ [] , sim k′ m h (rs ++ r) n))
         → P.turned (P.settle b) (pure (K m k)) ≡ (P.settle b ∷ [] , W.sim (K m k′) c r 0) → everyK k′ ≡ everyK k → Settled b k m
  starts : ∀ {Γ A} {c : Ctx R Γ A} {x p q ck} → k ≡ ⟨ c , pend (cold x) p , subscribing , q ⟩
         → (∀ h rs n → L.turned (L.settle b) (sim k m h rs n) ≡ L.settled b false (Liveᴹ.starting x p λ l → ⟨ c , coldS true l , absorbed , p ⟩) (sim k m h rs n))
         → P.turned (P.settle b) (pure (K m k)) ≡ (P.burst (just p) ∷ P.settle b ∷ [] , W.sim Machine.⟨ ctx m c , Machine.coldS true (opening (seat x p) (tape x p)) , Machine.absorbed , p ⟩ ck [] 0)
         → Settled b k m

private
  tears-same : ∀ t m → L.tearsᵐ t m ≡ m
  tears-same []                 m = refl
  tears-same ((_ , made r) ∷ t) m = trans (cong (L.tearsᵐ t) (Memory.write-back V r m)) (tears-same t m)
  tears-same ((_ , told _) ∷ t) m = tears-same t m

  calm-as : ∀ m k → Machine.calm (K m k) ≡ calm k
  calm-as m ⟨ c , s , absorbed , p ⟩    = refl
  calm-as m ⟨ c , s , subscribing , p ⟩ = refl
  calm-as m ⟨ c , s , rising e , p ⟩    = refl

settled-as : ∀ b k m → Settled b k m
settled-as b k m = by (calm k ∧ not (Lᴸ.below b (Lᴸ.next k))) refl (cong₂ (λ x y → x ∧ not (W.Loop.below b y)) (calm-as m k) (next-as m k))
                      (Lᴸ.step k) refl (W.Loop.step (K m k)) refl (step-is m k (heard m k)) (Searches.Within.step-keeps Timeline (Leaf Made) (λ _ → nothing) (λ _ → nothing) k)
  where
    open Leaves.Steady Timeline {Leaf Made} {Tape} (λ {A} → view m {A}) using (Like; moved; starting; turn; quiet)
    module S = Searches.Within Timeline (Leaf Made) (λ _ → nothing) (λ _ → nothing)
    finᴾ = Machine.calm (K m k) ∧ not (W.Loop.below b (W.Loop.next (K m k)))
    finᴸ = calm k ∧ not (Lᴸ.below b (Lᴸ.next k))
    by : ∀ fin → finᴸ ≡ fin → finᴾ ≡ calm k ∧ not (W.Loop.below b (Lᴸ.next k)) → ∀ st → Lᴸ.step k ≡ st → ∀ st′ → W.Loop.step (K m k) ≡ st′ → Like st′ st → S.Did k st → Settled b k m
    by true e e′ st es st′ es′ lk dd =
      stops (λ h rs n → cong (λ x → L.settled b x (Lᴸ.step k) (sim k m h rs n)) e) (cong (λ x → proj₁ (P.settled b x (W.Loop.step (K m k)) (pure (K m k)))) (trans e′ e))
    by false e e′ _ es _ es′ (moved {k′} {r} {t}) (S.node kp) =
      goes (λ h rs n → trans (cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong (λ z → _ , sim k′ z h (rs ++ r) n) (tears-same t m)))
           (cong₂ (λ x y → P.settled b x y (pure (K m k))) (trans e′ e) es′) kp
    by false e e′ _ es _ es′ (starting κ) (S.cold refl) =
      starts refl (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong₂ (λ x y → P.settled b x y (pure (K m k))) (trans e′ e) es′)
    by false e e′ _ es _ es′ turn  dd = stops (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong₂ (λ x y → proj₁ (P.settled b x y (pure (K m k)))) (trans e′ e) es′)
    by false e e′ _ es _ es′ quiet dd = stops (λ h rs n → cong₂ (λ x y → L.settled b x y (sim k m h rs n)) e es) (cong₂ (λ x y → proj₁ (P.settled b x y (pure (K m k)))) (trans e′ e) es′)
