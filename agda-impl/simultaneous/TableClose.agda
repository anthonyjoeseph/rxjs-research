{-# OPTIONS --safe --guardedness #-}

-- THE CLOSER'S LAYER: the combined run's record carried out through the
-- closer's connect, whose rows are the run's and marks in instants the
-- lanes' flatMap shows (`ShareRows.clo-seen`).
module simultaneous.TableClose where

open import Data.Bool using (false)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Unpinned; pin; _≼_)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Modulus using (≼-trans)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; Run)
open import simultaneous.TableDen using (Aligned; Admits)
open import simultaneous.TableFair using (LinkedOn; linked-on; Fair; seat-of; lv-of) renaming (watch to watch-at)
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
open import simultaneous.Overrun using (Over; source; body)
open import simultaneous.OverStill using (still)
open import simultaneous.LayerOver using (closer-still)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.TablePos using (inst-ˡ)

module Closer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* renaming (body to cbody)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (cl-σ)
  open Combs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CombTab)

  ----------------------------------------------------------------------
  -- THE CLOSER: the combined run is the closer's connect's body, its rows
  -- shown as they are; the closer, that connect's source, shows only
  -- pins and skips.
  module CloseTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (inner op) (ρ*c N) c₂) (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂) p c₂
    R = CombTab.rel′ op Os Ls al lk

    open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (Seen; clo-seen; cz-row)

    P′ Q′ : ℕ → _
    P′ = Pd op
    Q′ = λ N → listC (3 + N) n (cbody op) (ρ*h N) c₃

    φ′ : ℕ → Pos → Pos
    φ′ = Rel.φ R

    Put′ : ℕ → Pos → Pos → Set
    Put′ = Rel.Put R

    Late′ : ℕ → Pos → Set
    Late′ = Rel.Late R

    L* : ℕ → EmissionSet (IE B)
    L* N = TR (listC (3 + N) n (inner op) (ρ*c N) c₂)

    -- THE CLOSER'S CORRESPONDENCE is the combined run's, grown by the
    -- closer's marks.
    cz-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₃ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P′ N)) (TR (Q′ N))
    cz-corr N = corr-grow ins (conn-in (3 + N) n closer (inner op) (ρ*h N) c₃ (proj₁ (proj₂ cl)) (proj₂ (proj₂ cl))) grow (Rel.corr R N)
      where
        cl = cl-σ N
        ins : instantOf c₃ ≡ instantOf c₂
        ins = sym (instant-⊕ c₃ [ ix 0 ])

        grow : ∀ {m e′} → TR (Q′ N) m e′ → L* N m e′ ⊎ (MarkEv e′ × (Live (L* N) m → PlacedRow c₃ (φ′ N) (Late′ N) (TR (P′ N)) (L* N) m ⊎ Heard ρι ρ* N m))
        grow y with conn-out (3 + N) n closer (inner op) (ρ*h N) c₃ (proj₁ (proj₂ cl)) (proj₂ (proj₂ cl)) y
        ... | inj₁ y′ = inj₁ y′
        ... | inj₂ (k , e₀ , x , refl , mk) = inj₂ (mk , λ lv → at lv (clo-seen x))
          where
            -- each of the closer's rows lies in the subscription's instant,
            -- or in one the lanes' flatMap shows near
            at : Live (L* N) (k ⊕ [ ix 0 ]) → instantOf k ≡ instantOf c₃ ⊎ Seen N k → PlacedRow c₃ (φ′ N) (Late′ N) (TR (P′ N)) (L* N) (k ⊕ [ ix 0 ]) ⊎ Heard ρι ρ* N (k ⊕ [ ix 0 ])
            at _  (inj₁ eq)           = inj₁ (inj₁ (trans (inst-ˡ k (ix 0 ∷ [])) eq))
            at lv (inj₂ (l , i , nr)) = ⊎-map₁ (re-anchor {s* = c₂} {s*′ = c₃} {φ = φ′ N} {Late = Late′ N} {L = TR (P′ N)} {L* = L* N} ins {m = k ⊕ [ ix 0 ]}) (near (Rel.corr R N) (heard-in ρι ρ*) {k ⊕ [ ix 0 ]} {l} lv (trans i (sym (inst-ˡ k (ix 0 ∷ [])))) nr)

    -- WHERE THE CLOSER'S CONNECT OVERRUNS, the run does: the closer never
    -- overruns, and the run reads the one listing of it.
    cz-over : ∀ N ⦃ _ : OkAt Sp N ⦄ → Overs (Run n (flatMap op f s) ρ p N) (Run n (cbody op) ρ*h c₃ N)
    cz-over N (source v) = ⊥-elim (still (3 + N) n closer (ρ*h N) _ (s≤s (s≤s (s≤s z≤n))) closer-still v)
    cz-over N {b*} (body eq v) with trans (sym eq) (proj₁ (proj₂ (cl-σ N)))
    ... | refl = Rel.over R N (subst (λ t → Over (3 + N) n (inner op) (t ∷ ρ*h N) c₂ b*) (sym (proj₂ (proj₂ (cl-σ N)))) v)

    -- The body's images lie past the closer's body, one label up.
    cz-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₃ ≼ φ′ N k
    cz-after-φ {N} {k} x u nl = ≼-trans {c₃} {c₂} {φ′ N k} (≼-ˡ c₃ (ix 0 ∷ [])) (Rel.after-φ R x u nl)

    rel′ : Rel Sp P′ Q′ (Run n (flatMap op f s) ρ p) (Run n (cbody op) ρ*h c₃) p c₃
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cz-corr ; side = Rel.side R ; side* = tab-side n (cbody op) ρ*h uρ*h Dh c₃ ad₃
      ; over = cz-over ; after-φ = cz-after-φ }
