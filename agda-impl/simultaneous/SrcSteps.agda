{-# OPTIONS --safe --guardedness #-}

-- A FLATMAP SHOWS EVERY SOURCE ROW'S INSTANT (`src-seen`): a value's
-- mark one label down, a skip where it is, the source's end as an end or
-- a pass.
module simultaneous.SrcSteps where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; just)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap)
open import denotation.Position using (Pos; Label; ix)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; out; skip; end; pin; module Joining)
open import quickcheck.Tabled using (Table)
open import simultaneous.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←)
open import simultaneous.Cut using (Cut)
open import simultaneous.OuterStep using (row?)
open import simultaneous.TableDen using (Admits; DenOf; tab-func)
open import simultaneous.TablePos using (_⊕ˡ_)
open import simultaneous.Budget using (Tab)

module _ {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρ : All Table Γ}
  (D : DenOf ρ) (p : Pos) where

  -- An unpinned row of the flatMap's at a position, or under it.
  Seen : FlatOp → Pos → Set
  Seen op k = Σ (List Label) λ zs → Σ (Ev B) λ e → Cut n (flatMap op f s) ρ p (k ⊕ˡ zs) e × Unpinned e

  private
    module By (op : FlatOp) (ad : Admits D p) {Lane : Pos → A → EmissionSet B} {Over Runs : Pos → Set} {Cu : Pos → Pos → Set} {Hand : Pos → Set}
              (← : ∀ {k e} → Joining.JoinT Lane (Cut n s ρ p) (λ _ _ → ⊥) Over Runs Cu Hand k e → Cut n (flatMap op f s) ρ p k e) where
      open Joining Lane (Cut n s ρ p) (λ _ _ → ⊥) Over Runs Cu Hand

      ends : ∀ {k} → Cut n s ρ p k end → Seen op k
      ends {k} y with row? (Tab n (flatMap op f s) ρ p) k
      ... | yes (out a , r) = [] , out a , r , tt
      ... | yes (skip , r)  = [] , skip , r , tt
      ... | yes (end , r)   = [] , end , r , tt
      ... | yes (pin q , r) = ⊥-elim (no-pin (← (opass y λ d → no-end (← (oend y d)))))
        where
          no-end : ¬ Cut n (flatMap op f s) ρ p k end
          no-end r′ with tab-func n (flatMap op f s) D ad r r′
          ... | ()

          no-pin : ¬ Cut n (flatMap op f s) ρ p k skip
          no-pin r′ with tab-func n (flatMap op f s) D ad r r′
          ... | ()
      ... | no nr = ⊥-elim (nr (skip , ← (opass y λ d → nr (end , ← (oend y d)))))

      seen : ∀ {k e} → Cut n s ρ p k e → Unpinned e → Seen op k
      seen {e = out _} y _ = ix 0 ∷ [] , skip , ← (val y) , tt
      seen {e = skip}  y _ = [] , skip , ← (step y) , tt
      seen {e = end}   y _ = ends y

  src-seen : ∀ op (ad : Admits D p) {k e} → Cut n s ρ p k e → Unpinned e → Seen op k
  src-seen (mergeᶠ nothing)  ad = By.seen (mergeᶠ nothing) ad (merge-tr← n f s {ρ} p)
  src-seen (mergeᶠ (just j)) ad = By.seen (mergeᶠ (just j)) ad (cc-tr← n f s {ρ} p j)
  src-seen switchᶠ           ad = By.seen switchᶠ ad (sw-tr← n f s {ρ} p)
  src-seen exhaustᶠ          ad = By.seen exhaustᶠ ad (ex-tr← n f s {ρ} p)
