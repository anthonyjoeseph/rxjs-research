{-# OPTIONS --guardedness #-}

-- A FLATMAP SHOWS EVERY SOURCE ROW'S INSTANT (`src-seen`): a value's
-- mark one label down, a skip where it is, the source's end as an end or
-- a pass.
module simultaneous.SrcSteps where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap)
open import denotation.Position using (Pos; Label; ix)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; out; skip; end; pin; module Joining)
import quickcheck.Tabled as Tb
open import simultaneous.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.OuterStep using (row?)
open import simultaneous.TableDen using (Admits; DenOf; tab-func)
open import simultaneous.TablePos using (_⊕ˡ_)

module _ {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ}
  (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (p : Pos) where

  -- An unpinned row of the flatMap's at a position, or under it.
  Seen : FlatOp → ℕ → Pos → Set
  Seen op N k = Σ (List Label) λ zs → Σ (Ev B) λ e → Cut n (flatMap op f s) ρ p N (k ⊕ˡ zs) e × Unpinned e

  private
    module By (op : FlatOp) (ad : Admits D p) (N : ℕ) {Lane : Pos → A → EmissionSet B} {Over Runs : Pos → Set} {Cu : Pos → Pos → Set} {Hand : Pos → Set}
              (← : ∀ {k e} → Joining.JoinT Lane (Cut n s ρ p N) (λ _ _ → ⊥) Over Runs Cu Hand k e → Cut n (flatMap op f s) ρ p N k e) where
      open Joining Lane (Cut n s ρ p N) (λ _ _ → ⊥) Over Runs Cu Hand

      ends : ∀ {k} → Cut n s ρ p N k end → Seen op N k
      ends {k} y with row? (listC (3 + N) n (flatMap op f s) (ρ N) p) k
      ... | yes (out a , r) = [] , out a , r , tt
      ... | yes (skip , r)  = [] , skip , r , tt
      ... | yes (end , r)   = [] , end , r , tt
      ... | yes (pin q , r) = ⊥-elim (no-pin (← (opass y λ d → no-end (← (oend y d)))))
        where
          no-end : ¬ Cut n (flatMap op f s) ρ p N k end
          no-end r′ with tab-func n (flatMap op f s) uρ D ad r r′
          ... | ()

          no-pin : ¬ Cut n (flatMap op f s) ρ p N k skip
          no-pin r′ with tab-func n (flatMap op f s) uρ D ad r r′
          ... | ()
      ... | no nr = ⊥-elim (nr (skip , ← (opass y λ d → nr (end , ← (oend y d)))))

      seen : ∀ {k e} → Cut n s ρ p N k e → Unpinned e → Seen op N k
      seen {e = out _} y _ = ix 0 ∷ [] , skip , ← (val y) , tt
      seen {e = skip}  y _ = [] , skip , ← (step y) , tt
      seen {e = end}   y _ = ends y

  src-seen : ∀ op (ad : Admits D p) N {k e} → Cut n s ρ p N k e → Unpinned e → Seen op N k
  src-seen (mergeᶠ nothing)  ad N = By.seen (mergeᶠ nothing) ad N (merge-tr← n f s uρ p)
  src-seen (mergeᶠ (just j)) ad N = By.seen (mergeᶠ (just j)) ad N (cc-tr← n f s uρ p j)
  src-seen switchᶠ           ad N = By.seen switchᶠ ad N (sw-tr← n f s uρ p)
  src-seen exhaustᶠ          ad N = By.seen exhaustᶠ ad N (ex-tr← n f s uρ p)
