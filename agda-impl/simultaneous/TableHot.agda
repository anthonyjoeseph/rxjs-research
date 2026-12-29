{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S HOT: the source listed under the connect's second label,
-- its two hots listed off it, and the map a body reads them by.
module simultaneous.TableHot where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (end; Unpinned; enter)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Worlds using (here)
open import quickcheck.Tabled using (Table; proper; ends)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (proper-exact)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (listC; listC-exact)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; HotMap; hotMap; π; Tab; Tab*; _⊕ˡ_; ψ)
open import simultaneous.TableDen using (Maps; HotD; hev; den; Admits; HotsAll; den-ex; den-cons)
open import simultaneous.TableEnv using (relMap; Out; HotR; EnvR; maps; lw; lw*; unended)
open import simultaneous.ListHot using (listHot; admits-body; listHot-u)
open import simultaneous.ElabUndone using (env-ext; EnvU)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableRows using (proper⊆)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)

-- The annotated hot rows: the elaborated source's own, rejoined under the
-- reader that the annotation's concat subscribes first.
reader* : Pos → Pos
reader* p* = p* ⊕ˡ (ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])

-- The labels from a source row's image to its annotated row: under the
-- annotation's reader, and for the source's end, past the annotation's
-- `of` to its own end.
endZs : Bool → List Label
endZs true  = ix 1 ∷ last ∷ []
endZs false = []

annZs : ∀ {X : Set} → Table X → Pos → Pos → List Label
annZs t p* k = sub (reader* p*) ∷ endZs (endAt t k)

-- No end at a row none ends at.
end-false : ∀ {X : Set} (t : Table X) {k} → (TR t k end → ⊥) → endAt t k ≡ false
end-false t {k} ne = go (endAt t k) refl
  where
    go : ∀ b → endAt t k ≡ b → b ≡ false
    go false _  = refl
    go true  eq = ⊥-elim (ne (endAt-E t eq))

-- THE CONNECT'S SCOPE: the source subscribed under the connect's second
-- label, its two hots listed off it, and the maps a body reads them by.
-- The elaborated source is annotated, one label deeper.
module ConnEnv {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where

  -- The two sources' tables, listed in full.
  σ : ℕ → Table A
  σ N = listC (3 + N) n s (ρ N) (p ⊕ [ ix 1 ])

  σ* : ℕ → Table (AIE A)
  σ* N = listC (3 + N) n (annotate (elab ρι s)) (ρ* N) (p* ⊕ [ ix 1 ])

  ρ′ : ℕ → All Table (A ∷ Γ)
  ρ′ N = proper (σ N) ∷ ρ N

  ρ*′ : ℕ → All Table (AIE A ∷ Δ)
  ρ*′ N = proper (σ* N) ∷ ρ* N

  Src : (ℕ → Set) → Set₁
  Src Sp = Out n s ρ ρι ρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- The two hots, each listed off its lawful source, opaque: a type
  -- naming them unfolded exhausts the heap.
  opaque
    hD : HotD (lw env) (λ N → proper (σ N))
    hD = listHot n s (lw env) p a

    hD* : HotD (lw* env) (λ N → proper (σ* N))
    hD* = listHot n (annotate (elab ρι s)) (lw* env) p* a*

  D′ = den-cons hD
  D*′ = den-cons hD*

  opaque
    unfolding hD hD*
    -- The hot's rows are its source's.
    hD-row : ∀ N {h e} → hev hD N h e → enter (capprox (3 + N) n s (den (lw env) N)) (p ⊕ [ ix 1 ]) h e
    hD-row N = proj₁

    hD*-row : ∀ N {h e} → hev hD* N h e → enter (capprox (3 + N) n (annotate (elab ρι s)) (den (lw* env) N)) (p* ⊕ [ ix 1 ]) h e
    hD*-row N = proj₁

    -- The body admissible where the connect is.
    body-ad : Admits D′ (p ⊕ [ ix 0 ])
    body-ad = admits-body n s (lw env) p a

    body-ad* : Admits D*′ (p* ⊕ [ ix 0 ])
    body-ad* = admits-body n (annotate (elab ρι s)) (lw* env) p* a*

    -- No elaborated hot in scope ends a lane.
    unended′ : ∀ N → EnvU (ext ρι) (den D*′ N)
    unended′ N = env-ext (listHot-u n s (lw* env) p* a* (unended env) N) (unended env N)

  -- The source's hot maps each row to its annotated row, the end to the
  -- annotation's end; each late placement to its annotated one, one on
  -- the elaborated end to the annotation's end too; its late rows are the
  -- source's.  Only a pin or a late row is placed so.
  srcMap : ∀ {Sp} → Src Sp → ℕ → HotMap
  srcMap {Sp} Rs N = hotMap (λ k → Rel.φ (Out.rel Rs) N k ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k)
                       (λ k l′ → Σ Pos λ l → π (relMap (Out.rel Rs) N) k l × (∀ {e} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → Unpinned e → Rel.Late (Out.rel Rs) N k)
                                            × l′ ≡ l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l)
                       (Rel.Late (Out.rel Rs) N) (OkAt Sp N)

  Ψ′ : ∀ {Sp} → Src Sp → Maps (A ∷ Γ)
  Ψ′ Rs (here refl) = srcMap Rs
  Ψ′ Rs (there j)   = maps env j

  -- A row other than the end: imaged under the annotation's reader.
  ψ-val : ∀ {Sp} (Rs : Src Sp) N {k e} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → ¬ e ≡ end
        → ψ (srcMap Rs N) k ≡ Rel.φ (Out.rel Rs) N k ⊕ [ sub (reader* p*) ]
  ψ-val Rs N {k} x ne =
    cong (λ c → Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (end-false (Tab n s ρ (p ⊕ [ ix 1 ]) N) (λ y → ne (Rel.func (Out.rel Rs) x y)))

  -- The end: imaged at the annotation's end.
  ψ-end : ∀ {Sp} (Rs : Src Sp) N {k} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k end
        → ψ (srcMap Rs N) k ≡ Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ ix 1 ∷ last ∷ [])
  ψ-end Rs N {k} x = cong (λ c → Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (endAt-I (Tab n s ρ (p ⊕ [ ix 1 ]) N) x)

  -- A source row is a row of the source's table.
  src-row : ∀ N {k e} → TR (proper (σ N)) k e → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e
  src-row N = proper⊆ (ends (σ N)) (σ N)

  -- A source hot row is a hot row of its cut, which no admissible
  -- subscription's world holds.
  opaque
   unfolding hD
   hot-row : ∀ N {h e} → TR (proper (σ N)) h e → HotsAll D′ h
   hot-row N {h} {e} m =
     N , inj₁ (e , Exact.sound (proper-exact (listC-exact (3 + N) n s (den-ex (lw env) N) (p ⊕ [ ix 1 ]))) m)

  -- The new hot, read by a body subscribed in this scope.
  HotS : ∀ {Sp} → Src Sp → Set₁
  HotS Rs = HotR (here refl) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
