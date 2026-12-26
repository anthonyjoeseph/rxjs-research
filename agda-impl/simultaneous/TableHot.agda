{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S HOT: the source listed under the connect's second label,
-- its two hots listed off it, and the map a body reads them by.
module simultaneous.TableHot where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; end; Unpinned; _≺_; enter)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Worlds using (_⊑_; here)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; ends; rows)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (proper-exact)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (listC-ok; listC-exact; UncutEnv)
open import simultaneous.TableCorr using (Rel; OkAt)
open import simultaneous.TableKit using (Rows; TR)
open import simultaneous.Horizon using (Tag)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonCorr using (Own; OwnPut; Btw; PB)
open import simultaneous.TablePos using (asRow; asRoot; Ren; HotMap; hotMap; π; Tab; Tab*; _⊕ˡ_; ψ)
open import simultaneous.TableDen using (Maps; HotD; hbd; hev; den; Admits; HotsAll; den-ex; den-cons; dbd)
open import simultaneous.TableFair using (Abroad; EnvCut; Fair; Hung; Meet)
open import simultaneous.TableEnv using (relMap; Out; HotR; EnvR; maps; lw; lw*; unended)
open import simultaneous.TreeBounded using (listHot; admits-body; listHot-u)
open import simultaneous.HorizonTree using (bd; bdP; _∷ᵇ_)
open import simultaneous.HotTag using (hot-bd)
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

annZs : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Pos → List Label
annZs t p* k = sub (reader* p*) ∷ endZs (endAt t k)

-- No end at a row none ends at.
end-false : ∀ {X : Set} (t : Maybe (Tb.Listed X)) {k} → (TR t k end → ⊥) → endAt t k ≡ false
end-false t {k} ne = go (endAt t k) refl
  where
    go : ∀ b → endAt t k ≡ b → b ≡ false
    go false _  = refl
    go true  eq = ⊥-elim (ne (endAt-E t eq))

-- Seen as a creator from under each live row of a stream.
SeenBelow : ∀ {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (N : ℕ) (L : EmissionSet A) (φ : Pos → Pos) (Late : Pos → Set) (z z* : Pos) → Set₁
SeenBelow Ψ ρ N L φ Late z z* = ∀ {y} → Own L Late y → ∀ l ls l* ls* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ y ⊕ˡ (l* ∷ ls*)) asRoot z z*

-- A HANG OF A CONNECT'S SOURCE AND ITS IMAGE'S: the source's partners,
-- as its record pairs them, or the two sources' subscriptions, each
-- holding its burst; cutting the source's rows and its puts both ways,
-- each a mark of what the hot hangs at.  It is seen as a creator from
-- the connect, subscribed at `c`: the elaborated source is annotated one
-- label over its rows, and its subscription is no other part's from what
-- is only fair to those.
record SrcHang {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} (c c* : Pos) {p p*}
               (R : Rel Sp P Q H H* p p*) (B : ℕ → Pos → Tag → Set) (N : ℕ) (z z* : Pos) : Set₁ where
  field
    ok     : OkAt Sp N
    cuts   : EnvCut Ψ ρ N z z*
    below  : SeenBelow Ψ ρ N (TR (P N)) (Rel.φ R N) (Rel.Late R N) z z*
    ords   : ∀ {b u u*} → Fair Ψ ρ N c c* b u u* → Hung Ψ N b u u* → Meet b u u* z z*
    apart  : ∀ {w w*} → Fair Ψ ρ N p p* asRow w w* → Fair Ψ ρ N w w* asRow (c ⊕ [ ix 1 ]) (c* ⊕ [ ix 1 ]) → Abroad Ψ ρ N w w* → Fair Ψ ρ N w w* asRoot z z*
    btw    : Btw (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) z z*
    before : PB (OwnPut (TR (P N)) (Rel.Put R N)) z z*
    after  : ∀ {k e l e′} → TR (P N) k e → Rel.Put R N k l → TR (Q N) l e′ → l ≺ z* → k ≺ z
    marked : Mark (B N) z
    -- No elaborated row lies over the image.
    off*    : ∀ {l e} → TR (Q N) l e → ¬ l ⊑ z*

-- THE CONNECT'S SCOPE: the source subscribed under the connect's second
-- label, its two hots listed off it, and the maps a body reads them by.
-- The elaborated source is annotated, one label deeper.
module ConnEnv {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where

  -- The two sources' tables, listed in full.
  σ : ℕ → Tb.Listed A
  σ N = proj₁ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))

  σ* : ℕ → Tb.Listed (AIE A)
  σ* N = proj₁ (listC-ok (3 + N) n (annotate (elab ρι s)) (uρ* N) (p* ⊕ [ ix 1 ]))

  ρ′ : ℕ → All Tb.Listed (A ∷ Γ)
  ρ′ N = hotOf (σ N) ∷ ρ N

  ρ*′ : ℕ → All Tb.Listed (AIE A ∷ Δ)
  ρ*′ N = hotOf (σ* N) ∷ ρ* N

  uρ′ : ∀ N → UncutEnv (ρ′ N)
  uρ′ N = proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , uρ N

  uρ*′ : ∀ N → UncutEnv (ρ*′ N)
  uρ*′ N = proj₂ (proj₂ (listC-ok (3 + N) n (annotate (elab ρι s)) (uρ* N) (p* ⊕ [ ix 1 ]))) , uρ* N

  -- What the new hot hangs at: its source's boundaries, and the burst's
  -- held by its subscription.
  HB : ℕ → Pos → Tag → Set
  HB = hot-bd true (p ⊕ [ ix 1 ]) (bdP n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ]))

  Src : (ℕ → Set) → Set₁
  Src Sp = Out n s ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- The two hots, each listed off its lawful source, opaque: a type
  -- naming them unfolded exhausts the heap.
  opaque
    hD : HotD (lw env) (λ N → hotOf (σ N))
    hD = listHot true n s uρ (lw env) p a

    hD* : HotD (lw* env) (λ N → hotOf (σ* N))
    hD* = listHot false n (annotate (elab ρι s)) uρ* (lw* env) p* a*

  D′ = den-cons hD
  D*′ = den-cons hD*

  opaque
    unfolding hD hD*
    -- The hot hangs at its source's tree's boundaries.
    hD-bd : hbd hD ≡ HB
    hD-bd = refl

    hD*-bd : hbd hD* ≡ bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])
    hD*-bd = refl

    -- The hot's rows are its source's.
    hD-row : ∀ N {h e} → hev hD N h e → enter (capprox (3 + N) n s (den (lw env) N)) (p ⊕ [ ix 1 ]) h e
    hD-row N = proj₁

    hD*-row : ∀ N {h e} → hev hD* N h e → enter (capprox (3 + N) n (annotate (elab ρι s)) (den (lw* env) N)) (p* ⊕ [ ix 1 ]) h e
    hD*-row N = proj₁

    -- The scope's boundaries: the source's tree's, then the old.
    D′-bd : (λ {X} → dbd D′ {X}) ≡ (λ {X} → (HB ∷ᵇ dbd (lw env)) {X})
    D′-bd = refl

    D*′-bd : (λ {X} → dbd D*′ {X}) ≡ (λ {X} → (bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) ∷ᵇ dbd (lw* env)) {X})
    D*′-bd = refl

    -- The body admissible where the connect is.
    body-ad : Admits D′ (p ⊕ [ ix 0 ])
    body-ad = admits-body true n s uρ (lw env) p a

    body-ad* : Admits D*′ (p* ⊕ [ ix 0 ])
    body-ad* = admits-body false n (annotate (elab ρι s)) uρ* (lw* env) p* a*

    -- No elaborated hot in scope ends a lane.
    unended′ : ∀ N → EnvU (ext ρι) (den D*′ N)
    unended′ N = env-ext (listHot-u n s uρ* (lw* env) p* a* (unended env) N) (unended env N)

  -- The source's hot maps each row to its annotated row, the end to the
  -- annotation's end; each late placement to its annotated one, one on
  -- the elaborated end to the annotation's end too; its late rows are the
  -- source's.  Only a pin or a late row is placed so.
  srcMap : ∀ {Sp} → Src Sp → ℕ → HotMap
  srcMap {Sp} Rs N = hotMap (λ k → Rel.φ (Out.rel Rs) N k ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k)
                       (λ k l′ → Σ Pos λ l → π (relMap (Out.rel Rs) N) k l × (∀ {e} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → Unpinned e → Rel.Late (Out.rel Rs) N k)
                                            × l′ ≡ l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l)
                       (Rel.Late (Out.rel Rs) N) (OkAt Sp N) (SrcHang (maps env) ρ p p* (Out.rel Rs) HB N)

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
  src-row : ∀ N {k e} → Rows (hotOf (σ N)) k e → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e
  src-row N x = σ N , proj₁ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , proper⊆ (ends (rows (σ N))) (rows (σ N)) x

  -- A source hot row is a hot row of its cut, which no admissible
  -- subscription's world holds.
  opaque
   unfolding hD
   hot-row : ∀ N {h e} → Rows (hotOf (σ N)) h e → HotsAll D′ h
   hot-row N {h} {e} m =
     let ok = listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]) in
     N , inj₁ (e , Exact.sound (proper-exact (listC-exact (3 + N) n s (den-ex (lw env) N) (p ⊕ [ ix 1 ]) (proj₁ (proj₂ ok))) (proj₂ (proj₂ ok))) m)

  -- The new hot, read by a body subscribed in this scope.
  HotS : ∀ {Sp} → Src Sp → Set₁
  HotS Rs = HotR (here refl) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′
