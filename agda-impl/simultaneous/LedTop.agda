{-# OPTIONS --safe --guardedness #-}

-- A CLOSED ELABORATED PROGRAM IS LED, the row in hand: whatever it shows
-- past the instant it is subscribed in, a `begin` of that instant is
-- shown at or before it.  Closed, the finitely many rows before one shown
-- are listed, so the leading row is found by looking.
module simultaneous.LedTop where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (Obs)
open import denotation.Position using (Pos; instant; _≟ⁱ_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; end; skip; pin; EmissionSet; enter; approx; ⟦_⟧; _≺_; _≼_)
open import denotation.Laws using (inv-approx)
open import denotation.Laws.Limit using (at-stage)
open import denotation.Laws.Modulus using (upto; ≼-refl; ≺→≼; ≼-split)
open import denotation.Laws.Worlds using (InvAt; Ok; Hots)
open import denotation.Read using (Visible)
open import simultaneous.Approximants using (module Toward)
open import simultaneous.InstEmit using (begin; value)
open import simultaneous.Instants using (_≺ⁱ_; irrⁱ)
open import simultaneous.Led using (LedAt; By; few-of)
open import simultaneous.LedCold using (IsBegin)
open import simultaneous.LedElab using (elab-led)
open import simultaneous.Listing using (Listed)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Settled using (module Run)
open import simultaneous.TableDen using (Admits; none)

open Elaborate {C = Timeline} ending using (IE; elaborate)

-- Among listed rows, the leading one, or none.
search : ∀ {A} (t : EmissionSet (IE A)) → (∀ {k e e′} → t k e → t k e′ → e ≡ e′) → ∀ y ks → (∀ {k} → k ∈ ks → k ≼ y × Σ _ (t k))
       → By IsBegin t y ⊎ (∀ {g v} → g ∈ ks → t g (out v) → IsBegin v → instant g ≡ instant y → ¬ g ≼ y)
search t func y []       s = inj₂ λ ()
search t func y (k ∷ ks) s with search t func y ks (λ m → s (there m)) | s (here refl) | instant k ≟ⁱ instant y
... | inj₁ b | _ | _ = inj₁ b
... | inj₂ n | le , out begin , x | yes i = inj₁ (k , begin , x , refl , i , le)
... | inj₂ n | le , e , x | no ne = inj₂ λ { (here refl) _ _ i _ → ne i ; (there m) → n m }
... | inj₂ n | le , out (value _) , x | yes _ = inj₂ λ { (here refl) x′ refl _ _ → case (func x x′) ; (there m) → n m }
  where case : ∀ {a} → out (value a) ≡ out begin → _
        case ()
... | inj₂ n | le , skip , x | yes _ = inj₂ λ { (here refl) x′ _ _ _ → case (func x x′) ; (there m) → n m }
  where case : ∀ {v} → skip ≡ out v → _
        case ()
... | inj₂ n | le , end , x | yes _ = inj₂ λ { (here refl) x′ _ _ _ → case (func x x′) ; (there m) → n m }
  where case : ∀ {v} → end ≡ out v → _
        case ()
... | inj₂ n | le , pin r , x | yes _ = inj₂ λ { (here refl) x′ _ _ _ → case (func x x′) ; (there m) → n m }
  where case : ∀ {v} → pin r ≡ out v → _
        case ()

module _ {A : Set} (s : Obs Timeline [] A) (p : Pos) (adm : Admits none p) where
  private
    ok : Ok (Hots []) p
    ok = proj₁ (proj₁ adm) , λ ()

  -- At each approximant.
  led-approx : ∀ m {y e} → enter (approx m (elaborate s) []) p y e → Visible e → instant p ≺ⁱ instant y → By IsBegin (enter (approx m (elaborate s) []) p) y
  led-approx m {y} {e} x v lt = found (search t (InvAt.func I) y (y ∷ ks) here-or)
    where
      t : EmissionSet (IE A)
      t = enter (approx m (elaborate s) []) p

      I : InvAt (Hots []) p t
      I = inv-approx m (elaborate s) [] (λ ()) p ok

      ls : Listed t y
      ls = Run.listing m (elaborate s) p adm (few-of (approx m (elaborate s) []) p x v)

      ks : List Pos
      ks = proj₁ ls

      here-or : ∀ {k} → k ∈ y ∷ ks → k ≼ y × Σ _ (t k)
      here-or (here refl)   = ≼-refl {y} , e , x
      here-or {k} (there i) = let (ky , r) = proj₂ (proj₂ ls) i in ≺→≼ {k} {y} ky , r

      among : ∀ {g a} → t g (out a) → g ≺ y ⊎ g ≡ y → g ∈ y ∷ ks
      among r (inj₂ refl) = here refl
      among r (inj₁ gy)   = there (proj₁ (proj₂ ls) r gy)

      found : By IsBegin t y ⊎ (∀ {g v} → g ∈ y ∷ ks → t g (out v) → IsBegin v → instant g ≡ instant y → ¬ g ≼ y) → By IsBegin t y
      found (inj₁ b) = b
      found (inj₂ n) = ⊥-elim (elab-led m s (λ i → i) [] (λ ()) {instant p} (λ ()) p ok irrⁱ x v lt λ (g , a , r , w , i , le) →
        n (among r (≼-split {g} {y} le)) r w i le)

  opaque
    led-top : ∀ {y e} → enter (⟦ elaborate s ⟧ []) p y e → Visible e → instant p ≺ⁱ instant y → By IsBegin (enter (⟦ elaborate s ⟧ []) p) y
    led-top {y} x v lt = at-stage (T.down x v) λ m ag →
      let (g , a , r , w , i , le) = led-approx m (proj₁ (upto ag (≼-refl {y})) x) v lt
      in g , a , proj₂ (upto ag le) r , w , i , le
      where module T = Toward (elaborate s) p adm
