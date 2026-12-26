{-# OPTIONS --safe --guardedness #-}

-- A JOINER OVER AN `each` OF A HOT SHOWS A ROW FOR EVERY ONE OF THE HOT'S
-- (`Step.hot-core`), in the hot row's instant: the hot's skip or value as
-- a marker, its end as the end or as a pass.  Whether the end is over is
-- never decided: a listed table either holds a row at a position or does
-- not, and it cannot lack one there.
module simultaneous.OuterStep where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_; module Joining)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.CombRows using (module EachOf)
open import simultaneous.CutParts using (merge-tr←; cc-tr←; sw-tr←; ex-tr←)
open import simultaneous.FedRows using (rj-fr)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (DenOf; Admits)
open import simultaneous.TableKit using (TR; Rows)
open import simultaneous.TablePos using (inst-ˡ)
open import simultaneous.TableRows using (unpin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (each)

among : ∀ {X : Set} (rs : List (Pos × Ev X)) k → Dec (Σ (Ev X) λ e → (k , e) ∈ rs)
among []             k = no λ { (_ , ()) }
among ((q , e) ∷ rs) k with k ≟ᵖ q | among rs k
... | yes refl | _            = yes (e , here refl)
... | no _     | yes (e′ , m) = yes (e′ , there m)
... | no nq    | no nr        = no λ { (_ , here refl) → nq refl ; (e′ , there m) → nr (e′ , m) }

-- A table holds a row at a position, or does not.
row? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) k → Dec (Σ (Ev X) λ e → TR m k e)
row? nothing  k = no λ { (_ , _ , () , _) }
row? (just L) k with among (rows L) k
... | yes (e , m) = yes (e , L , refl , m)
... | no nr       = no λ { (e , _ , refl , m) → nr (e , m) }

module Step {Γ} {X Y Z : Set} n (op : FlatOp) (F : Y → Obs Timeline Γ Z) (g : X → List Y) (i : X ∈ Γ) {ρ : ℕ → All Tb.Listed Γ}
  (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (c : Pos) (ad : Admits D c) (N : ℕ)
  (past : ∀ {k e} → Rows (lookup (ρ N) i) k e → c ≺ k) where

  private
    o : Obs Timeline Γ Z
    o = flatMap op F (each g (connected i))

    module Ea = EachOf n g (connected i) uρ D c ad N

    -- A row of the outer that is a skip is a row; its end gives one.
    module By {Lane : Pos → Y → EmissionSet Z} {Over Runs : Pos → Set} {Cu : Pos → Pos → Set} {Hand : Pos → Set}
              (← : ∀ {k e} → Joining.JoinT Lane (Cut n (each g (connected i)) ρ c N) (λ _ _ → ⊥) Over Runs Cu Hand k e → Cut n o ρ c N k e) where
      open Joining Lane (Cut n (each g (connected i)) ρ c N) (λ _ _ → ⊥) Over Runs Cu Hand

      skips : ∀ {k} → Ea.EaRow k skip → Σ (Ev Z) λ e → Cut n o ρ c N k e
      skips y = skip , ← (step (Ea.ea-fr y))

      ends : ∀ {k} → Ea.EaRow k end → Σ (Ev Z) λ e → Cut n o ρ c N k e
      ends {k} y with row? (listC (3 + N) n o (ρ N) c) k
      ... | yes r = r
      ... | no nr = ⊥-elim (nr (skip , ← (opass (Ea.ea-fr y) λ d → nr (end , ← (oend (Ea.ea-fr y) d)))))

    both : ∀ op′ → op′ ≡ op → ∀ {k} → (Ea.EaRow k skip → Σ (Ev Z) λ e → Cut n o ρ c N k e) × (Ea.EaRow k end → Σ (Ev Z) λ e → Cut n o ρ c N k e)
    both (mergeᶠ nothing)  refl = B.skips , B.ends
      where module B = By (merge-tr← n F (each g (connected i)) uρ c)
    both (mergeᶠ (just j)) refl = B.skips , B.ends
      where module B = By (cc-tr← n F (each g (connected i)) uρ c j)
    both switchᶠ           refl = B.skips , B.ends
      where module B = By (sw-tr← n F (each g (connected i)) uρ c)
    both exhaustᶠ          refl = B.skips , B.ends
      where module B = By (ex-tr← n F (each g (connected i)) uρ c)

  hot-core : ∀ {h e} → Rows (lookup (ρ N) i) h e → Σ Pos λ l → Σ (Ev Z) λ e₀ → Cut n o ρ c N l e₀ × instantOf l ≡ instantOf h
  hot-core {h} {e} y = go (unpin e) refl
    where
      rd : Ea.O (h ⊕ [ sub c ]) (unpin e)
      rd = Equivalence.from (cd-tr (3 + N) n i (uρ N) c) (rj-fr past e y)

      go : ∀ e′ → unpin e ≡ e′ → Σ Pos λ l → Σ (Ev Z) λ e₀ → Cut n o ρ c N l e₀ × instantOf l ≡ instantOf h
      go (out x) eq = let (e₀ , r) = proj₁ (both op refl) (Ea.e-in (subst (Ea.O _) eq rd)) in _ , e₀ , r , inst-ˡ h (sub c ∷ ix 0 ∷ [])
      go skip    eq = let (e₀ , r) = proj₁ (both op refl) (Ea.e-skip (subst (Ea.O _) eq rd)) in _ , e₀ , r , inst-ˡ h (sub c ∷ [])
      go end     eq = let (e₀ , r) = proj₂ (both op refl) (Ea.e-end (subst (Ea.O _) eq rd)) in _ , e₀ , r , inst-ˡ h (sub c ∷ [])
      go (pin r) eq = ⊥-elim (no-pin e eq)
        where
          no-pin : ∀ (e : Ev X) → ¬ unpin e ≡ pin r
          no-pin (out _) ()
          no-pin skip    ()
          no-pin (pin _) ()
          no-pin end     ()
