{-# OPTIONS --guardedness #-}

-- NO MARK OF A TERM'S LIES IN THE WORLD OF WHAT SUBSCRIBES UNDER ITS OWN
-- ROW (`row-out`): the term's own boundaries lie under none of its rows'
-- children, and its scope's lead nothing such a child reads.
module simultaneous.RowOut where

open import Data.Bool using (true)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Sum using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; plain-ix)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (module Cuts)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonTree using (bdP)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.Placed using (module Placing)
open import simultaneous.TableDen using (DenOf; Admits; admits-row; dbd; drow; w-mono⁼)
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
