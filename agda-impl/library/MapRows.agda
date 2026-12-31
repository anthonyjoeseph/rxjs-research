{-# OPTIONS --safe --guardedness #-}

-- A TABLE MAPPED ROW BY ROW (`Mapped`): a mapped table's rows are its
-- source's, each event mapped, positions and constructors kept
-- (`tr-map→`, `tr-map←`), and its cuts are bounded where its source's are
-- (`map-bounded`).
module library.MapRows where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows; bind; mapRow; mapRows)
open import library.Attribution using (Live)
open import library.Horizon using (Tag; module Cuts)
open import denotation.Laws.Modulus using (⟨_⟩; upto)
open import library.TableKit using (TR; ev)


------------------------------------------------------------------------
-- A table mapped row by row

Mapped : ∀ {A B : Set} → (A → B) → Maybe (Tb.Listed A) → Maybe (Tb.Listed B)
Mapped f m = bind m λ l → just (mapRows f l)

mapRow-ev : ∀ {A B : Set} (f : A → B) k (e : Ev A) → mapRow f (k , e) ≡ (k , ev f e)
mapRow-ev f k (out a) = refl
mapRow-ev f k skip    = refl
mapRow-ev f k end     = refl
mapRow-ev f k (pin r) = refl

tr-map→ : ∀ {A B : Set} (f : A → B) (m : Maybe (Tb.Listed A)) {k e} → TR (Mapped f m) k e → Σ (Ev A) λ e₀ → TR m k e₀ × e ≡ ev f e₀
tr-map→ f nothing (_ , () , _)
tr-map→ f (just L) (_ , refl , r) with ∈-map⁻ (mapRow f) r
... | (k₀ , e₀) , r₀ , eq =
  let eq′ = trans eq (mapRow-ev f k₀ e₀) in
  e₀ , subst (λ z → TR (just L) z e₀) (sym (cong proj₁ eq′)) (L , refl , r₀) , cong proj₂ eq′

tr-map← : ∀ {A B : Set} (f : A → B) (m : Maybe (Tb.Listed A)) {k e} → TR m k e → TR (Mapped f m) k (ev f e)
tr-map← f m {k} {e} (L , refl , r) = mapRows f L , refl , subst (_∈ rows (mapRows f L)) (mapRow-ev f k e) (∈-map⁺ (mapRow f) r)

-- A MAP KEEPS ITS CHILD'S HANGS: the mapped cuts hold the child's rows
-- in place, so they stop where the child's do.
map-bounded : ∀ {X Y : Set} (f : X → Y) (P : ℕ → Maybe (Tb.Listed X)) {Bd : ℕ → Pos → Tag → Set}
            → Cuts.Bounded (λ N → TR (P N)) Bd → Cuts.Bounded (λ N → TR (Mapped f (P N))) Bd
map-bounded {X} {Y} f P {Bd} B = record
  { gap     = λ {N} bd′ x → B.gap bd′ (proj₁ (proj₂ (tr-map→ f (P N) x)))
  ; held-in = λ {N} {b} {q} → B.held-in {N} {b} {q}
  ; held-under = λ {N} {b} {q} → B.held-under {N} {b} {q}
  ; fwd     = λ {N} {k} cl {N′} le →
      ⟨ (λ {y} yk → (λ x → mv N N′ (λ {e₀} → proj₁ (upto (B.fwd {N} {k} cl le) {y} {e₀} yk)) x)
                  , (λ x → mv N′ N (λ {e₀} → proj₂ (upto (B.fwd {N} {k} cl le) {y} {e₀} yk)) x)) ⟩
  ; fwd-pin = λ {N} {q} {k} cl hc {N′} le {y} yk →
      (λ x → pn N N′ (proj₁ (B.fwd-pin {N} {q} {k} cl hc le yk)) x) , (λ x → pn N′ N (proj₂ (B.fwd-pin {N} {q} {k} cl hc le yk)) x)
  }
  where
    module B = Cuts.Bounded B

    mv : ∀ M M′ {y e} → (∀ {e₀} → TR (P M) y e₀ → TR (P M′) y e₀) → TR (Mapped f (P M)) y e → TR (Mapped f (P M′)) y e
    mv M M′ h x with tr-map→ f (P M) x
    ... | e₀ , x₀ , refl = tr-map← f (P M′) (h x₀)

    pn : ∀ M M′ {y q} → (TR (P M) y (pin q) → TR (P M′) y (pin q)) → TR (Mapped f (P M)) y (pin q) → TR (Mapped f (P M′)) y (pin q)
    pn M M′ {y} {q} h x with tr-map→ f (P M) x
    ... | pin q′ , x₀ , refl = tr-map← f (P M′) (h x₀)

un→ : ∀ {A B : Set} (f : A → B) (e : Ev A) → Unpinned (ev f e) → Unpinned e
un→ f (out a) _ = tt
un→ f skip    _ = tt
un→ f end     _ = tt
un→ f (pin r) ()

un← : ∀ {A B : Set} (f : A → B) (e : Ev A) → Unpinned e → Unpinned (ev f e)
un← f (out a) _ = tt
un← f skip    _ = tt
un← f end     _ = tt
un← f (pin r) ()

-- A mapped row's constructor is its source row's.
ev-pin : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) {r} → ev f e₀ ≡ pin r → e₀ ≡ pin r
ev-pin f (out _) ()
ev-pin f skip    ()
ev-pin f end     ()
ev-pin f (pin r) refl = refl

ev-skip : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) → ev f e₀ ≡ skip → e₀ ≡ skip
ev-skip f (out _) ()
ev-skip f skip    refl = refl
ev-skip f end     ()
ev-skip f (pin r) ()

ev-out : ∀ {A B : Set} (f : A → B) (e₀ : Ev A) {b} → ev f e₀ ≡ out b → Σ A λ a → e₀ ≡ out a × b ≡ f a
ev-out f (out a) refl = a , refl , refl
ev-out f skip    ()
ev-out f end     ()
ev-out f (pin r) ()

module _ {A B : Set} (f : A → B) (m : Maybe (Tb.Listed A)) where
  tr-pin← : ∀ {k r} → TR (Mapped f m) k (pin r) → TR m k (pin r)
  tr-pin← x with tr-map→ f m x
  ... | e₀ , x₀ , eq = subst (TR m _) (ev-pin f e₀ (sym eq)) x₀

  tr-skip← : ∀ {k} → TR (Mapped f m) k skip → TR m k skip
  tr-skip← x with tr-map→ f m x
  ... | e₀ , x₀ , eq = subst (TR m _) (ev-skip f e₀ (sym eq)) x₀

  -- Live alike: an end maps to an end.
  live-map← : ∀ {k} → Live (TR (Mapped f m)) k → Live (TR m) k
  live-map← lv x = lv (tr-map← f m x)

------------------------------------------------------------------------
-- The record, mapped
