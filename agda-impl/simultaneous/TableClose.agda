{-# OPTIONS --safe --guardedness #-}

-- THE CLOSER'S LAYER: the combined run's record carried out through the
-- closer's connect, whose rows are the run's and marks in instants the
-- lanes' flatMap shows (`ShareRows.clo-seen`).
module simultaneous.TableClose where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Empty using (⊥-elim)
open import Data.Nat using (_+_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; _≼_)
open import denotation.Laws.Instants using (instant-⊕)
open import denotation.Laws.Modulus using (≼-trans)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Heard; heard-in; EnvR; maps; lw; lw*)
open import simultaneous.TableSide using (tab-side)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; ≼-ˡ)
open import simultaneous.LayerGrow using (corr-grow; conn-in; conn-out; PlacedRow; MarkEv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import Data.Sum using () renaming (map₁ to ⊎-map₁)
open import simultaneous.LayerGrow using (re-anchor)
open import simultaneous.PlaceNear using (near)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.Overrun using (source; body)
open import simultaneous.OverStill using (still)
open import simultaneous.LayerOver using (closer-still)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.TablePos using (inst-ˡ)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

module Closer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* renaming (body to cbody)
  open Layers n f s ρ ρι ρ* env p p* ad ad* using (cl-σ)
  open Combs n f s ρ ρι ρ* env p p* ad ad* using (module CombTab)

  ----------------------------------------------------------------------
  -- THE CLOSER: the combined run is the closer's connect's body, its rows
  -- shown as they are; the closer, that connect's source, shows only
  -- pins and skips.
  module CloseTab (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    R : Rel (Pd op) (Tab n (inner op) ρ*c c₂) (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂) p c₂
    R = CombTab.rel′ op Os Ls al lk

    open ShareRows n f s ρ ρι ρ* env p p* ad ad* op using (Seen; clo-seen; cz-row)

    P′ Q′ : _
    P′ = Pd op
    Q′ = Tab n (cbody op) ρ*h c₃

    φ′ : Pos → Pos
    φ′ = Rel.φ R

    Put′ : Pos → Pos → Set
    Put′ = Rel.Put R

    Late′ : Pos → Set
    Late′ = Rel.Late R

    L* : EmissionSet (IE B)
    L* = TR (Tab n (inner op) ρ*c c₂)

    -- THE CLOSER'S CORRESPONDENCE is the combined run's, grown by the
    -- closer's marks.
    cz-corr : Corr p c₃ φ′ Put′ Late′ (Heard ρι ρ*) (TR P′) (TR Q′)
    cz-corr = corr-grow ins (conn-in (3 + leaves n) (defers n) closer (inner op) ρ*h c₃ cl-σ) grow (Rel.corr R)
      where
        ins : instantOf c₃ ≡ instantOf c₂
        ins = sym (instant-⊕ c₃ [ ix 0 ])

        grow : ∀ {m e′} → TR Q′ m e′ → L* m e′ ⊎ (MarkEv e′ × (Live L* m → PlacedRow c₃ φ′ Late′ (TR P′) L* m ⊎ Heard ρι ρ* m))
        grow y with conn-out (3 + leaves n) (defers n) closer (inner op) ρ*h c₃ cl-σ y
        ... | inj₁ y′ = inj₁ y′
        ... | inj₂ (k , e₀ , x , refl , mk) = inj₂ (mk , λ lv → at lv (clo-seen x))
          where
            -- each of the closer's rows lies in the subscription's instant,
            -- or in one the lanes' flatMap shows near
            at : Live L* (k ⊕ [ ix 0 ]) → instantOf k ≡ instantOf c₃ ⊎ Seen k → PlacedRow c₃ φ′ Late′ (TR P′) L* (k ⊕ [ ix 0 ]) ⊎ Heard ρι ρ* (k ⊕ [ ix 0 ])
            at _  (inj₁ eq)           = inj₁ (inj₁ (trans (inst-ˡ k (ix 0 ∷ [])) eq))
            at lv (inj₂ (l , i , nr)) = ⊎-map₁ (re-anchor {s* = c₂} {s*′ = c₃} {φ = φ′} {Late = Late′} {L = TR P′} {L* = L*} ins {m = k ⊕ [ ix 0 ]}) (near (Rel.corr R) (heard-in ρι ρ*) {k ⊕ [ ix 0 ]} {l} lv (trans i (sym (inst-ˡ k (ix 0 ∷ [])))) nr)

    -- WHERE THE CLOSER'S CONNECT OVERRUNS, the run does: the closer never
    -- overruns, and the run reads the one listing of it.
    cz-over : Overs (Run n (flatMap op f s) ρ p) (Run n (cbody op) ρ*h c₃)
    cz-over (source v) = ⊥-elim (still (3 + leaves n) (defers n) closer ρ*h _ closer-still v)
    cz-over {b*} (body v) = Rel.over R (subst (λ t → Run n (inner op) (t ∷ ρ*h) c₂ b*) (sym cl-σ) v)

    -- The body's images lie past the closer's body, one label up.
    cz-after-φ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → c₃ ≼ φ′ k
    cz-after-φ {k} x u nl = ≼-trans {c₃} {c₂} {φ′ k} (≼-ˡ c₃ (ix 0 ∷ [])) (Rel.after-φ R x u nl)

    rel′ : Rel P′ Q′ (Run n (flatMap op f s) ρ p) (Run n (cbody op) ρ*h c₃) p c₃
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cz-corr ; side = Rel.side R ; side* = tab-side n (cbody op) ρ*h Dh c₃ ad₃
      ; over = cz-over ; after-φ = cz-after-φ }
