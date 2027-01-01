{-# OPTIONS --safe --guardedness #-}

-- A WALK'S ROWS BY DEPTH: the row at each depth down to another's, linked
-- positions at one tick, and a walk listing nothing at its subscription
-- or before, and no pin.
module library.WalkRows where

open import Data.Empty using (⊥)
import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List using (List; []; _∷_; length; drop)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; zero; suc; _≤_; s≤s; z≤n)
open import Data.Product using (Σ; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import denotation.Position using (Pos; _∙_; frame; tick)
import denotation.Events as Es
open import denotation.Events using (Events; From; start)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; InE; at-out; at-skip; at-end; on-out; on-skip; _≺_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≺-irrefl)
import quickcheck.Tabled as Tb
open import library.Listing using (walkN; walkN-exact)
open import library.ColdWalk using (past-start; tick-at)
import library.ColdWalk as S
open import library.OkAt using (OkAt)
open import library.TableKit using (ev)
open import library.TablePos using (Linked; framed; cascaded)
open import library.TableFair using (LinkedOn)
open import quickcheck.Tabled.Exact.Base using (sound)
open import library.TableDen using (Maps)

------------------------------------------------------------------------
-- Positions, and the rows at a depth

-- What is left past a path's own length, and what was before it.
drop-len : ∀ {X : Set} (xs : List X) {ys} → drop (length xs) (xs L.++ ys) ≡ ys
drop-len []       = refl
drop-len (_ ∷ xs) = drop-len xs

-- The row at each depth down to another's.
at-depth : ∀ {A} {ev : Events A} {k e} (x : InE ev k e) {d} → d ≤ depth x → Σ Pos λ z → Σ (Ev A) λ f → Σ (InE ev z f) λ y → depth y ≡ d
at-depth at-out      z≤n     = _ , _ , at-out , refl
at-depth at-skip     z≤n     = _ , _ , at-skip , refl
at-depth at-end      z≤n     = _ , _ , at-end , refl
at-depth (on-out x)  z≤n     = _ , _ , at-out , refl
at-depth (on-skip x) z≤n     = _ , _ , at-skip , refl
at-depth (on-out x)  (s≤s h) = let (z , f , y , d) = at-depth x h in z , f , on-out y , cong suc d
at-depth (on-skip x) (s≤s h) = let (z , f , y , d) = at-depth x h in z , f , on-skip y , cong suc d

-- Linked positions stand at one tick.
link-tick : ∀ {y y*} → Linked y y* → tick y* ≡ tick y
link-tick {frame ∙ _} {frame ∙ _} (framed refl refl) = refl
link-tick {y} {y*} (cascaded i i* _ _ _ _ _)         = trans (tick-at y* i*) (sym (tick-at y i))

-- A walk lists nothing at its subscription or before, and no pin.
walk-past : ∀ {A} K s (m : From A 0) {k e} → (k , e) ∈ walkN K (start s m) → s ≺ k
walk-past K s m x = past-start s m (proj₁ (sound (walkN-exact K (start s m)) x))

walk-nopin : ∀ {A} K (ev : Events A) {k r} → (k , pin r) ∈ walkN K ev → ⊥
walk-nopin zero    _                 ()
walk-nopin (suc K) (Es.out _ _ r)    (here ())
walk-nopin (suc K) (Es.out _ _ r)    (there x) = walk-nopin K (Es.Events∞.force r) x
walk-nopin (suc K) (Es.skip _ r)     (here ())
walk-nopin (suc K) (Es.skip _ r)     (there x) = walk-nopin K (Es.Events∞.force r) x
walk-nopin (suc K) (Es.end _)        (here ())
walk-nopin (suc K) (Es.end _)        (there ())
walk-nopin (suc K) Es.hush           ()

≺-≢ : ∀ {x y} → x ≺ y → x ≡ y → ⊥
≺-≢ {x} lt refl = ≺-irrefl {x} lt

-- A linked pair's ticks, at every cut.
linked-ticks : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {Sp p p*} → LinkedOn Ψ ρ Sp p p* → ∀ N ⦃ _ : OkAt Sp N ⦄ → tick p* ≡ tick p
linked-ticks lk N = link-tick (proj₁ (lk N))
