{-# OPTIONS --safe --guardedness #-}

-- NO MARK OF A TERM'S LIES IN THE WORLD OF WHAT SUBSCRIBES UNDER ITS OWN
-- ROW (`row-out`): the term's own boundaries lie under none of its rows'
-- children, and its scope's lead nothing such a child reads.  Nor does a
-- pin's connect past a row lead anything there (`pin-out`).
module simultaneous.RowOut where

open import Data.Bool using (T; true)
open import Data.Empty using (⊥)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (ix; inside; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out; pin; _≺_)
open import denotation.Laws.Modulus using (≺-absurd; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-≼; ⊑-snoc; inside-⊑; plain-ix; Hots; W⁼; here; inW; leads; world-after; module InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonConn using (Mark; mark)
open import simultaneous.HorizonTree using (bdP)
open import simultaneous.HotTag using (HotW; burstH; keepH)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Placed using (module Placing)
open import simultaneous.TableDen using (DenOf; Admits; admits-row; dbd; den; drow; tab-at)
open import denotation.Laws.Ticks using (w-mono; w-mono⁼)
open import simultaneous.TableEnv using (World; hot-at)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Tab)
open import simultaneous.TreeBounded using (env-lead; tree-bounded; tree-placed)

row-out : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) {p} → Admits D p
        → ∀ {N z y e} → Mark (bdP n o ρ uρ (dbd D) p N) z → TR (Tab n o ρ p N) y e → ¬ World ρ N (y ⊕ [ ix 1 ]) z
row-out n o {ρ} uρ D {p} ad {N} {z} (b , g , bd , at) x w₀ =
  [ (λ own → Placing.Own.under own x plain-ix w zb) , (λ e → env-lead D (admits-row n o uρ D ad {N} x) e w zb) ]′ (tree-placed true n o ρ uρ D p ad bd)
  where
    w = w-mono⁼ (hot-at ρ (λ i r → drow D i r)) w₀
    zb : z ⊑ b
    zb = [ (λ eq → subst (z ⊑_) eq (⊑-refl z)) , (λ { refl → Cuts.Bounded.held-under (tree-bounded true n o ρ uρ D p ad) bd }) ]′ at

-- No row lies over a mark.
row-gap : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) {p} → Admits D p
        → ∀ {N z y e} → Mark (bdP n o ρ uρ (dbd D) p N) z → TR (Tab n o ρ p N) y e → ¬ y ⊑ z
row-gap n o {ρ} uρ D {p} ad (_ , _ , bd , inj₁ refl) x    = Cuts.Bounded.gap (tree-bounded true n o ρ uρ D p ad) bd x
row-gap n o {ρ} uρ D {p} ad (_ , _ , bd , inj₂ refl) x le = Cuts.Bounded.gap T₀ bd x (⊑-trans le (Cuts.Bounded.held-under T₀ bd))
  where T₀ = tree-bounded true n o ρ uρ D p ad

-- Nor over a mark of its hot's, held in the burst by the subscription.
hot-gap : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) {r} → Admits D r
        → ∀ {N z y e} → Mark (HotW r (bdP n o ρ uρ (dbd D) r) N) z → TR (Tab n o ρ r N) y e → ¬ y ⊑ z
hot-gap n o uρ D ad (_ , _ , burstH bd _ , inj₁ refl) x    = row-gap n o uρ D ad (mark bd) x
hot-gap n o uρ D {r} ad {N} {_} {y} (_ , _ , burstH _ _ , inj₂ refl) x le = ≺-irrefl {r} (≺-≼-≺ {r} {y} {r} (world-after (InvAt.world I x) (InvAt.real I x)) (⊑-≼ le))
  where I = tab-at n o uρ D ad N
hot-gap n o uρ D ad (_ , _ , keepH bd , at) x = row-gap n o uρ D ad (_ , _ , bd , at) x

pin-out : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) {p} → Admits D p
        → ∀ {N q a k r} → TR (Tab n o ρ p N) q (out a) → TR (Tab n o ρ p N) k (pin r) → q ≺ r → ∀ {y} → World ρ N (q ⊕ [ ix 1 ]) y → ¬ r ⊑ y
pin-out n o {ρ} uρ D {p} ad {N} {q} {a} {k} {r} xo xk lt {y} w₀ le = go (InvAt.pinned I xk)
  where
    I = tab-at n o uρ D ad N
    H = Hots (den D N)

    w : W⁼ H (q ⊕ [ ix 1 ]) y
    w = w-mono⁼ (hot-at ρ (λ i r′ → drow D i r′)) w₀

    out-of : T (inside r k) → ¬ W⁼ H (q ⊕ [ ix 1 ]) r
    out-of rk v = InvAt.under I xo xk plain-ix v (inside-⊑ r k rk)

    not-over : T (inside r k) → ¬ r ⊑ (q ⊕ [ ix 1 ])
    not-over rk h with ⊑-snoc {r} q h
    ... | inj₁ rq   = ⊑-≼ rq lt
    ... | inj₂ refl = out-of rk here

    go : W⁼ H p r × T (inside r k) → ⊥
    go (here , _)    = ≺-absurd {p} {q} (world-after (InvAt.world I xo) (InvAt.real I xo)) lt
    go (inW ww , rk) = leads {p = p} (λ hh v → proj₂ (proj₁ ad) (N , hh) (w-mono (λ h → N , h) v)) ww (out-of rk) (not-over rk) w le
