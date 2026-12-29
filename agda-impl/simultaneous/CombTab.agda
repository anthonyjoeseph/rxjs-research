{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN OVER THE LANES' FLATMAP: its record from the lanes'
-- flatMap's, each row re-emitted, overrunning where that flatMap does
-- (`LayerOver`).
module simultaneous.CombTab where

open import Data.Bool using (false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (_+_)
open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; skip; end; _≼_)
open import denotation.Laws.Modulus using (≼-trans; ≺→≼; ≺-ext)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; Overs)
open import simultaneous.TableKit using (TR; M)
open import simultaneous.TablePos using (Ren; wk; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Heard; RestAt; EnvR; maps; lw; lw*)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ)
open import simultaneous.TableSide using (tab-side)
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.CombImage using (module Path; PutC)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.LayerOver using (comb-over)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

module Combs {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*
  open Layers n f s ρ ρι ρ* env p p* ad ad*
  open LayerHots n f s ρ ρι ρ* env p p* ad ad* using (CoreQ)

  ----------------------------------------------------------------------
  -- THE COMBINED SCAN: each row of the lanes' flatMap read by the scan's
  -- lane branch and re-emitted by `each` as it is, the scan's other emits
  -- all marks; the flatMap's end at the `nothing` the scan's concat sends
  -- past the last of its three branches' ends.
  module CombTab (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    R : Rel (Pd op) (Tab n (core op) ρ*c c₁) (Run n (flatMap op f s) ρ p) (Run n (core op) ρ*c c₁) p c₁
    R = core-rel op Os Ls al lk

    Rs : RestAt (maps env) ρ p p* R
    Rs = core-order op Os Ls al lk

    P′ Q′ : _
    P′ = Pd op
    Q′ = Tab n (inner op) ρ*c c₂

    open CombCorr n f s ρ ρι ρ* env p p* ad ad* op public using (cA; rB; Rd; core-hot; module Last)

    -- The last of the branches' ends, as the merge over them ends.
    aEnd : Pos
    aEnd = Last.aEnd

    -- The image: a value's, re-emitted by the scan's lane branch; any
    -- other row's the connect's mark of it; the end at the scan's.
    φ′ : Pos → Pos
    φ′ = Path.image (rB 1) P′ aEnd (Rel.φ R)

    -- Where a row other than the end is taken: down the scan's lane
    -- branch, or one mark down.
    tail : Pos → List Label
    tail k = Path.tl (rB 1) (outAt P′ k)

    Put′ : Pos → Pos → Set
    Put′ = PutC (TR (Tab n (core op) ρ*c c₁)) (Rel.Put R)

    Late′ : Pos → Set
    Late′ = Rel.Late R

    cb-corr : Corr p c₂ φ′ Put′ Late′ (Heard ρι ρ*) (TR P′) (TR Q′)
    cb-corr = Last.comb-corr (core-hears op Os Ls al lk) (Rel.corr R)

    cb-after-φ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → c₂ ≼ φ′ k
    cb-after-φ {k} x u nl = in-if (endAt P′ k) (λ l → c₂ ≼ l)
      (λ _ → ≼-trans {c₂} {aEnd} {aEnd ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])}
               (≼-trans {c₂} {cA ⊕ [ last ]} {aEnd} (≼-ˡ c₂ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])) (max-ge (cA ⊕ [ last ]) Last.lasts))
               (≼-ˡ aEnd (ix 1 ∷ ix 0 ∷ last ∷ [])))
      (λ _ → ≼-trans {c₂} {c₁} {Rel.φ R k ⊕ˡ tail k} (≺→≼ {c₂} {c₁} (≺-ext c₂ []))
               (≼-trans {c₁} {Rel.φ R k} {Rel.φ R k ⊕ˡ tail k} (Rel.after-φ R x u nl) (≼-ˡ (Rel.φ R k) (tail k))))

    -- WHERE THE SCAN OVERRUNS, the lanes' flatMap does.
    cb-over : Overs (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂)
    cb-over v = Rel.over R (comb-over (3 + leaves n) (defers n) op Γ (wk (wk (wk (wk ρι)))) (core op) ρ*c c₂ v)

    -- Its end's image, an end of its elaboration's.
    img-end : ∀ {k} → TR P′ k end → TR (CoreQ op) (Rel.φ R k) end
    img-end {k} x = at (Corr.row→ (Rel.corr R) x tt)
      where
        at : (Corr.Imaged (Rel.corr R) k end × ¬ Late′ k) ⊎ (end ≡ skip × Late′ k × Corr.PutAt (Rel.corr R) k) → TR (CoreQ op) (Rel.φ R k) end
        at (inj₁ ((e′ , y , m) , _)) = subst (TR (CoreQ op) (Rel.φ R k)) (proj₁ m tt) y
        at (inj₂ (() , _))

    -- A non-end row's image lies under the lanes' flatMap's.
    φ′-re : ∀ {k} → endAt P′ k ≡ false → φ′ k ≡ Rel.φ R k ⊕ˡ tail k
    φ′-re {k} eq = cong (λ b → if b then aEnd ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R k ⊕ˡ tail k) eq

    rel′ : Rel P′ Q′ (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂) p c₂
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cb-corr ; side = pd-side op ; side* = tab-side n (inner op) ρ*c Dc c₂ ad₂
      ; over = cb-over ; after-φ = cb-after-φ }
