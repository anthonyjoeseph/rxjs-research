{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S HOT: the source listed under the connect's second label,
-- its two hots listed off it, and the map a body reads them by.
module simultaneous.TableHot where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (end; Unpinned; enter)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Worlds using (Hots; here)
open import quickcheck.Tabled using (Table; proper; ends)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (proper-exact)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (listC-exact)
open import simultaneous.TableCorr using (Rel)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; HotMap; hotMap; π; Tab*; _⊕ˡ_; ψ)
open import simultaneous.TableDen using (Maps; HotD; hev; den; Admits; den-ex; den-cons)
open import simultaneous.TableEnv using (relMap; Out; HotR; EnvR; maps; lw; lw*; unended)
open import simultaneous.ListHot using (listHot; admits-body; listHot-u)
open import simultaneous.ElabUndone using (env-ext; EnvU)
open import simultaneous.TableFlat using (module TabRows)
open import simultaneous.TableRows using (proper⊆)
open import simultaneous.Budget using (Tab; defers; leaves)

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
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where

  -- The two sources' tables, listed in full.
  σ : Table A
  σ = Tab n s ρ (p ⊕ [ ix 1 ])

  σ* : Table (AIE A)
  σ* = Tab n (annotate (elab ρι s)) ρ* (p* ⊕ [ ix 1 ])

  ρ′ : All Table (A ∷ Γ)
  ρ′ = proper σ ∷ ρ

  ρ*′ : All Table (AIE A ∷ Δ)
  ρ*′ = proper σ* ∷ ρ*

  Src : Set₁
  Src = Out n s ρ ρι ρ* (maps env) (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- The two hots, each listed off its lawful source, opaque: a type
  -- naming them unfolded exhausts the heap.
  opaque
    hD : HotD (lw env) (proper σ)
    hD = listHot n s (lw env) p a

    hD* : HotD (lw* env) (proper σ*)
    hD* = listHot n (annotate (elab ρι s)) (lw* env) p* a*

  D′ = den-cons hD
  D*′ = den-cons hD*

  opaque
    unfolding hD hD*
    -- The hot's rows are its source's.
    hD-row : ∀ {h e} → hev hD h e → enter (capprox (3 + leaves n) (defers n) s (den (lw env))) (p ⊕ [ ix 1 ]) h e
    hD-row = proj₁

    hD*-row : ∀ {h e} → hev hD* h e → enter (capprox (3 + leaves n) (defers n) (annotate (elab ρι s)) (den (lw* env))) (p* ⊕ [ ix 1 ]) h e
    hD*-row = proj₁

    -- The body admissible where the connect is.
    body-ad : Admits D′ (p ⊕ [ ix 0 ])
    body-ad = admits-body n s (lw env) p a

    body-ad* : Admits D*′ (p* ⊕ [ ix 0 ])
    body-ad* = admits-body n (annotate (elab ρι s)) (lw* env) p* a*

    -- No elaborated hot in scope ends a lane.
    unended′ : EnvU (ext ρι) (den D*′)
    unended′ = env-ext (listHot-u n s (lw* env) p* a* (unended env)) (unended env)

  -- The source's hot maps each row to its annotated row, the end to the
  -- annotation's end; each late placement to its annotated one, one on
  -- the elaborated end to the annotation's end too; its late rows are the
  -- source's.  Only a pin or a late row is placed so.
  srcMap : Src → HotMap
  srcMap Rs = hotMap (λ k → Rel.φ (Out.rel Rs) k ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ])) p* k)
                       (λ k l′ → Σ Pos λ l → π (relMap (Out.rel Rs)) k l × (∀ {e} → TR (Tab n s ρ (p ⊕ [ ix 1 ])) k e → Unpinned e → Rel.Late (Out.rel Rs) k)
                                            × l′ ≡ l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) p* l)
                       (Rel.Late (Out.rel Rs))

  Ψ′ : Src → Maps (A ∷ Γ)
  Ψ′ Rs (here refl) = srcMap Rs
  Ψ′ Rs (there j)   = maps env j

  -- A row other than the end: imaged under the annotation's reader.
  ψ-val : ∀ (Rs : Src) {k e} → TR (Tab n s ρ (p ⊕ [ ix 1 ])) k e → ¬ e ≡ end
        → ψ (srcMap Rs) k ≡ Rel.φ (Out.rel Rs) k ⊕ [ sub (reader* p*) ]
  ψ-val Rs {k} x ne =
    cong (λ c → Rel.φ (Out.rel Rs) k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (end-false (Tab n s ρ (p ⊕ [ ix 1 ])) (λ y → ne (Rel.func (Out.rel Rs) x y)))

  -- The end: imaged at the annotation's end.
  ψ-end : ∀ (Rs : Src) {k} → TR (Tab n s ρ (p ⊕ [ ix 1 ])) k end
        → ψ (srcMap Rs) k ≡ Rel.φ (Out.rel Rs) k ⊕ˡ (sub (reader* p*) ∷ ix 1 ∷ last ∷ [])
  ψ-end Rs {k} x = cong (λ c → Rel.φ (Out.rel Rs) k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (endAt-I (Tab n s ρ (p ⊕ [ ix 1 ])) x)

  -- A source row is a row of the source's table.
  src-row : ∀ {k e} → TR (proper σ) k e → TR (Tab n s ρ (p ⊕ [ ix 1 ])) k e
  src-row = proper⊆ (ends σ) σ

  -- A source hot row is a hot row, which no admissible subscription's
  -- world holds.
  opaque
   unfolding hD
   hot-row : ∀ {h e} → TR (proper σ) h e → Hots (den D′) h
   hot-row {h} {e} m =
     inj₁ (e , Exact.sound (proper-exact (listC-exact (3 + leaves n) (defers n) s (den-ex (lw env)) (p ⊕ [ ix 1 ]))) m)

  -- The new hot, read by a body subscribed in this scope.
  HotS : Src → Set₁
  HotS Rs = HotR (here refl) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
