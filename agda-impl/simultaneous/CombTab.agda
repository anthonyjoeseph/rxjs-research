{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN OVER THE LANES' FLATMAP: its record from the lanes'
-- flatMap's, each row re-emitted, overrunning where that flatMap does
-- (`LayerOver`).
module simultaneous.CombTab where

open import Data.Bool using (true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; out; skip; pin; end; _≺_; _≼_)
open import Data.Empty using (⊥; ⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; ⊑-≼; InvAt; ⊕-identityʳ)
open import denotation.Laws.Truth using (past-sub)
open import denotation.Laws.Modulus using (upto; ≼-refl; ≺-irrefl; ≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺; ≺-≼-≺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Overs)
open import simultaneous.TableKit using (TR; M; ends)
open import simultaneous.OwnRows using (Own; OwnPut; PB; PA)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.TablePos using (Ren; Run; wk; _⊕ˡ_; ⊑-⊕ˡ; ⊕-ˡ; asRoot)
open import simultaneous.PosDown using (bh-btw)
open import simultaneous.TableDen using (Aligned; Admits; tab-at; drow)
open import denotation.Laws.Ticks using (w-mono⁼)
open import simultaneous.TableFair using (fair-ord; LinkedOn; linked-on; Fair; seat-of; lv-of) renaming (watch to watch-at)
open import simultaneous.TableEnv using (Heard; RestAt; Out; EnvR; maps; lw; lw*; World; hot-at)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.CombImage using (module Path; PutC)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.LayerOver using (comb-over)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.SrcSeen using (SrcSeen)

module Combs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ)

  ----------------------------------------------------------------------
  -- THE COMBINED SCAN: each row of the lanes' flatMap read by the scan's
  -- lane branch and re-emitted by `each` as it is, the scan's other emits
  -- all marks; the flatMap's end at the `nothing` the scan's concat sends
  -- past the last of its three branches' ends.
  module CombTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
    R = core-rel op Os Ls al lk

    Rs : RestAt (maps env) ρ p p* R
    Rs = core-order op Os Ls al lk

    P′ Q′ : ℕ → _
    P′ = Pd op
    Q′ = λ N → listC (3 + N) n (inner op) (ρ*c N) c₂

    open CombCorr n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op public using (cA; rB; Rd; core-hot; module Last)

    -- The last of the branches' ends, as the merge over them ends.
    aEnd : ℕ → Pos
    aEnd N = Last.aEnd N

    -- The image: a value's, re-emitted by the scan's lane branch; any
    -- other row's the connect's mark of it; the end at the scan's.
    φ′ : ℕ → Pos → Pos
    φ′ N = Path.image (rB 1) (P′ N) (aEnd N) (Rel.φ R N)

    -- Where a row other than the end is taken: down the scan's lane
    -- branch, or one mark down.
    tail : ℕ → Pos → List Label
    tail N k = Path.tl (rB 1) (outAt (P′ N) k)

    Put′ : ℕ → Pos → Pos → Set
    Put′ N = PutC (TR (listC (3 + N) n (core op) (ρ*c N) c₁)) (Rel.Put R N)

    Late′ : ℕ → Pos → Set
    Late′ = Rel.Late R

    cb-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₂ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P′ N)) (TR (Q′ N))
    cb-corr N = Last.comb-corr N (core-hears op Os Ls al lk) (Rel.corr R N)

    cb-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₂ ≼ φ′ N k
    cb-after-φ {N} {k} x u nl = in-if (endAt (P′ N) k) (λ l → c₂ ≼ l)
      (λ _ → ≼-trans {c₂} {aEnd N} {aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])}
               (≼-trans {c₂} {cA ⊕ [ last ]} {aEnd N} (≼-ˡ c₂ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])) (max-ge (cA ⊕ [ last ]) (Last.lasts N)))
               (≼-ˡ (aEnd N) (ix 1 ∷ ix 0 ∷ last ∷ [])))
      (λ _ → ≼-trans {c₂} {c₁} {Rel.φ R N k ⊕ˡ tail N k} (≺→≼ {c₂} {c₁} (≺-ext c₂ []))
               (≼-trans {c₁} {Rel.φ R N k} {Rel.φ R N k ⊕ˡ tail N k} (Rel.after-φ R x u nl) (≼-ˡ (Rel.φ R N k) (tail N k))))

    -- WHERE THE SCAN OVERRUNS, the lanes' flatMap does.
    cb-over : ∀ N ⦃ _ : OkAt Sp N ⦄ → Overs (Run n (flatMap op f s) ρ p N) (Run n (inner op) ρ*c c₂ N)
    cb-over N v = Rel.over R N (comb-over (3 + N) n op Γ (wk (wk (wk (wk ρι)))) (core op) (ρ*c N) c₂ (s≤s (s≤s (s≤s z≤n))) v)

    -- Its end's image, an end of its elaboration's.
    img-end : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k end → TR (CoreQ op N) (Rel.φ R N k) end
    img-end {N} {k} x = at (Corr.row→ (Rel.corr R N) x tt)
      where
        at : (Corr.Imaged (Rel.corr R N) k end × ¬ Late′ N k) ⊎ (end ≡ skip × Late′ N k × Corr.PutAt (Rel.corr R N) k) → TR (CoreQ op N) (Rel.φ R N k) end
        at (inj₁ ((e′ , y , m) , _)) = subst (TR (CoreQ op N) (Rel.φ R N k)) (proj₁ m tt) y
        at (inj₂ (() , _))

    -- A non-end row's image lies under the lanes' flatMap's.
    φ′-re : ∀ {N k} → endAt (P′ N) k ≡ false → φ′ N k ≡ Rel.φ R N k ⊕ˡ tail N k
    φ′-re {N} {k} eq = cong (λ b → if b then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R N k ⊕ˡ tail N k) eq

    -- The end's is the scan's.
    φ′-end : ∀ {N k} → endAt (P′ N) k ≡ true → φ′ N k ≡ aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
    φ′-end {N} {k} eq = cong (λ b → if b then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R N k ⊕ˡ tail N k) eq

    rel′ : Rel Sp P′ Q′ (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂) p c₂
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cb-corr ; side = pd-side op ; side* = tab-side n (inner op) ρ*c uρ*c Dc c₂ ad₂
      ; over = cb-over ; after-φ = cb-after-φ }
