{-# OPTIONS --guardedness #-}

-- THE CLOSER'S ROWS (`ClosedRows`), listed at any cut over the shared
-- outer's hot: each in its subscription's instant or a row's of that hot,
-- its values marks, and its end one step under the hot's end, there
-- whenever the hot has one.
module simultaneous.CloserRows where

open import Data.Empty using (⊥)
open import Data.Fin using (toℕ) renaming (zero to fz; suc to fs)
open import Data.List using (List; []; _∷_; [_]; lookup)
open import Data.List.Relation.Unary.All using (All) renaming (lookup to lookupA)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (true; false)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
import quickcheck.Tabled as Tb
open import simultaneous.AnnRows using (cd-tr)
open import simultaneous.CombRows using (module EachOf)
open import simultaneous.FedRows using (Rd; rj-to; rj-fr)
open import simultaneous.HorizonTree using (Cut)
open import simultaneous.InstEmit using (instEmit; value; mark; outerDone)
open import simultaneous.LateCat using (module CatRows)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.OfRows using (of-rows; oi)
open import simultaneous.Readings using (instantOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableDen using (DenOf; Admits; admits-row)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TablePos using (_⊕ˡ_; inst-ˡ)
open import simultaneous.TableRows using (unpin)
open import simultaneous.WatchInst using (IsMark)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; each; closing; closer; marked)

module ClosedRows {A B Θ} n {ρ : ℕ → All Tb.Listed (IE A ∷ Θ)} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (C : Pos) (ad : Admits D C) (N : ℕ)
  (stat : ∀ {k e} → Rows (lookupA (ρ N) (here refl)) k e → ∀ zs → (C ⊕ˡ zs) ≺ k)
  (one : ∀ {c c′} → Rows (lookupA (ρ N) (here refl)) c end → Rows (lookupA (ρ N) (here refl)) c′ end → c ≡ c′) where

  Sh : EmissionSet (IE A)
  Sh = Rows (lookupA (ρ N) (here refl))

  Cl : EmissionSet (IE B)
  Cl = Cut n (closer {A = A} {B}) ρ C N

  private
    R : Pos
    R = C ⊕ [ ix 0 ] ⊕ [ ix 1 ]

    adR : Admits D R
    adR = admits-row n (of (true ∷ false ∷ [])) uρ D ad {N} {C ⊕ [ ix 0 ]} (Equivalence.from (of-rows (3 + N) n (true ∷ false ∷ []) C) (oi fz))

    module Ea = EachOf n (closing {A} {B}) (connected (here refl)) uρ D R adR N

    rd : ∀ {k e} → Ea.O k e → Rd Sh R k e
    rd x = rj-to (λ y → stat y (ix 0 ∷ ix 1 ∷ [])) (Equivalence.to (cd-tr (3 + N) n (here refl) (uρ N) R) x)

    -- A row under a hot's lies past every position under `C`.
    under : ∀ {h e} xs zs → Sh h e → (C ⊕ˡ zs) ≺ (h ⊕ˡ (sub R ∷ xs))
    under {h} []       zs y = ≺-trans {C ⊕ˡ zs} {h} {h ⊕ [ sub R ]} (stat y zs) (≺-ext h [])
    under {h} (x ∷ xs) zs y = go (h ⊕ [ sub R ]) (under [] zs y) (x ∷ xs)
      where
        go : ∀ z → (C ⊕ˡ zs) ≺ z → ∀ xs → (C ⊕ˡ zs) ≺ (z ⊕ˡ xs)
        go z lt []       = lt
        go z lt (x ∷ xs) = go (z ⊕ [ x ]) (≺-trans {C ⊕ˡ zs} {z} {z ⊕ [ x ]} lt (≺-ext z [])) xs

    -- A row of the closer's first lane, under a hot's.
    from-sh : ∀ {k e} → Ea.EaRow k e → Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh h e₀ × Σ _ λ xs → k ≡ h ⊕ˡ (sub R ∷ xs)
    from-sh (Ea.e-skip y) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , [] , refl
    from-sh (Ea.e-pin y) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , [] , refl
    from-sh (Ea.e-in y) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , ix 0 ∷ [] , refl
    from-sh (Ea.e-item y i) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , ix 1 ∷ ix (toℕ i) ∷ [] , refl
    from-sh (Ea.e-last y) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , ix 1 ∷ last ∷ [] , refl
    from-sh (Ea.e-end y) with rd y
    ... | (h , e₀ , y′ , refl , _) = h , e₀ , y′ , [] , refl

    ea-past : ∀ {k e} → Ea.EaRow k e → ∀ zs → (C ⊕ˡ zs) ≺ k
    ea-past y zs with from-sh y
    ... | (h , _ , y′ , xs , refl) = under xs zs y′

    end-sh : ∀ {k} → Ea.EaRow k end → Σ Pos λ h → Sh h end × k ≡ h ⊕ [ sub R ]
    end-sh (Ea.e-end y) with rd y
    ... | (h , end , y′ , refl , _)    = h , y′ , refl
    ... | (h , out _ , _ , _ , ())
    ... | (h , skip , _ , _ , ())
    ... | (h , pin _ , _ , _ , ())

    ea-one : ∀ {c c′} → Ea.EaRow c end → Ea.EaRow c′ end → c ≡ c′
    ea-one x y with end-sh x | end-sh y
    ... | (h , xh , refl) | (h′ , yh , refl) with one xh yh
    ...   | refl = refl

    ea-nopin : ∀ {k r} → Ea.EaRow k (pin r) → ⊥
    ea-nopin (Ea.e-pin y) with rd y
    ... | (_ , out _ , _ , _ , ())
    ... | (_ , skip , _ , _ , ())
    ... | (_ , pin _ , _ , _ , ())
    ... | (_ , end , _ , _ , ())

    module Cat = CatRows (3 + N) n (ρ N) (uρ N) (each closing (connected (here refl))) (marked outerDone) C
      (λ x → ea-past (Ea.ea-to x) (ix 0 ∷ ix 1 ∷ [])) (λ x → ea-past (Ea.ea-to x) (last ∷ []))
      (λ x y → ea-one (Ea.ea-to x) (Ea.ea-to y)) (λ x → ea-nopin (Ea.ea-to x))

  -- Each row's instant.
  cl-inst : ∀ {k e} → Cl k e → instantOf k ≡ instantOf C ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh h e₀ × instantOf h ≡ instantOf k
  cl-inst x = go (Cat.cat-to x)
    where
      by : ∀ {k e} ys → Ea.EaRow k e → instantOf (k ⊕ˡ ys) ≡ instantOf C ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh h e₀ × instantOf h ≡ instantOf (k ⊕ˡ ys)
      by {k} ys y with from-sh y
      ... | (h , e₀ , y′ , xs , refl) = inj₂ (h , e₀ , y′ , sym (trans (inst-ˡ k ys) (inst-ˡ h (sub R ∷ xs))))

      go : ∀ {k e} → Cat.CatRow k e → instantOf k ≡ instantOf C ⊎ Σ Pos λ h → Σ (Ev (IE A)) λ e₀ → Sh h e₀ × instantOf h ≡ instantOf k
      go Cat.k-v₀         = inj₁ (inst-ˡ C (ix 0 ∷ ix 0 ∷ []))
      go Cat.k-v₁         = inj₁ (inst-ˡ C (ix 1 ∷ ix 0 ∷ []))
      go Cat.k-cl         = inj₁ (inst-ˡ C (last ∷ []))
      go (Cat.k-lane y _) = by [] (Ea.ea-to y)
      go (Cat.k-hand y)   = by (ix 0 ∷ []) (Ea.ea-to y)
      go (Cat.k-out y)    = by (ix 1 ∷ ix 0 ∷ []) (Ea.ea-to y)
      go (Cat.k-end y)    = by (ix 1 ∷ last ∷ []) (Ea.ea-to y)

  -- Marks only.
  cl-mark : ∀ {k x} → Cl k (out x) → IsMark x
  cl-mark x = go (Cat.cat-to x)
    where
      item : ∀ {k z} → Ea.EaRow k (out z) → IsMark z
      item (Ea.e-item {x = instEmit (value _) _} y fz) = _ , _ , refl
      item (Ea.e-item {x = instEmit (value _) _} y (fs ()))
      item (Ea.e-item {x = instEmit (mark _) _}  y ())

      go : ∀ {k z} → Cat.CatRow k (out z) → IsMark z
      go (Cat.k-lane y _) = item (Ea.ea-to y)
      go (Cat.k-out _)    = _ , _ , refl

  -- Its end, one step under the hot's.
  endOf : Pos → Pos
  endOf h = h ⊕ˡ (sub R ∷ ix 1 ∷ last ∷ [])

  cl-end-to : ∀ {c} → Cl c end → Σ Pos λ h → Sh h end × c ≡ endOf h
  cl-end-to x = go (Cat.cat-to x)
    where
      go : ∀ {c} → Cat.CatRow c end → Σ Pos λ h → Sh h end × c ≡ endOf h
      go (Cat.k-lane _ ())
      go (Cat.k-end y) with end-sh (Ea.ea-to y)
      ... | (h , yh , refl) = h , yh , refl

  cl-end-fr : ∀ {h} → Sh h end → Cl (endOf h) end
  cl-end-fr y = Cat.cat-fr (Cat.k-end (Ea.ea-fr (Ea.e-end (Equivalence.from (cd-tr (3 + N) n (here refl) (uρ N) R)
    (rj-fr (λ y′ → stat y′ (ix 0 ∷ ix 1 ∷ [])) end y)))))
