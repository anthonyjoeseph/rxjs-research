{-# OPTIONS --guardedness #-}

-- THE CLOSER'S LAYER: the combined run's record carried out through the
-- closer's connect, whose rows are the run's and marks in instants the
-- lanes' flatMap shows (`ShareRows.clo-seen`).
module simultaneous.TableClose where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_)
open import Data.Unit using (tt; ⊤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of; connect)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; pin; end; _≺_; _≼_; module TakeWhile)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; InvAt)
open import denotation.Laws.Truth using (past-sub; instant-⊕)
open import simultaneous.HorizonConn using (Mark; mark)
open import denotation.Laws.Modulus using (≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Same; Rel; off*-mark; nl-ev; Corr; Across; Stable; across-of; module Across; Steady; steady-of)
open import simultaneous.TableKit using (TR; Got)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts; module ConnBd)
open import simultaneous.HorizonCorr using (module Inter; module Wrap; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; wk; got-ok; pin-ok; after-ok; pin-after-ok; Tab; Tab*; _⊕ˡ_; ⊑-⊕ˡ; asRoot; hang)
open import simultaneous.PosDown using (bh-btw)
open import simultaneous.TableDen using (Aligned; aligned-r*; Admits; DenOf; den-cons; dbd; tab-func; tab-flat; tab-at; dsettles; drow; w-mono⁼)
open import simultaneous.TableFair using (EnvCut; LinkedOn; linked-on; BdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import simultaneous.TableEnv using (Heard; heard-in; RestAt; Out; EnvR; maps; lw; lw*; hot-coh; env-wk; env-wk-eq; EnvEq; Full; Coh; SameBd; sameBd; cut-to; cut-from; World; hot-at; HangTo; HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.TreeBounded using (listHot; tree-bounded; flat-bounded; env-elim; env-in; env-lead)
open import simultaneous.HorizonTree using (bd; BdEnv; EnvB; module FlatW; bodyρ; bodyU; Cut)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ; any-≟)
open import simultaneous.LayerGrow using (corr-grow; conn-in; conn-out; borrow; Borrow; PlacedRow; MarkEv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.CombImage using (module Path; PutC)
open import simultaneous.TableJoin using (module Joiners)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableCoh using (module Two)
open import Data.Sum using () renaming (map₁ to ⊎-map₁)
open import simultaneous.LayerGrow using (re-anchor)
open import simultaneous.PlaceNear using (near)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.TableLayers using (module Layers; tbd; close-bd)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.TablePos using (inst-ˡ)

module Closer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (core-rel; cl-σ)
  open Combs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CombTab)

  ----------------------------------------------------------------------
  -- THE CLOSER: the combined run is the closer's connect's body, its rows
  -- shown as they are; the closer, that connect's source, shows only
  -- pins and skips.
  module CloseTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (inner op) (ρ*c N) c₂) p c₂
    R = CombTab.rel′ op Os Ls Lc al lk

    open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (Seen; clo-seen; cz-row)

    P′ Q′ : ℕ → _
    P′ = Pd op
    Q′ = λ N → listC (3 + N) n (body op) (ρ*h N) c₃

    φ′ : ℕ → Pos → Pos
    φ′ = Rel.φ R

    Put′ : ℕ → Pos → Pos → Set
    Put′ = Rel.Put R

    bk′ : ℕ → Pos → List Pos
    bk′ = Rel.bk R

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

    -- THE CLOSER'S HANGS: the closer wraps the combined run alone, its
    -- rows where they were; it keeps the boundaries a plain one partners.
    cz-bd* : ℕ → Pos → Tag → Set
    cz-bd* = tbd n (body op) {ρ*h} uρ*h Dh c₃

    cz-bounded* : Cuts.Bounded (λ N → TR (Q′ N)) cz-bd*
    cz-bounded* = tree-bounded false n (body op) ρ*h uρ*h Dh c₃ ad₃

    -- The combined run's hangs are the closer's body's, as its tree's are.
    opaque
      unfolding cl-tab uρ*c clD

      cz-keeps : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g g*} → Rel.Bd R N b g → Rel.Bd* R N b* g* → Btw (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) b b* → cz-bd* N b* g*
      cz-keeps N {b* = b*} {g* = g*} _ bd* _ =
        close-bd n {o = body op} refl {ρ*h} uρ*h Dh c₃ ad₃ {ρ*c} {uρ*c} {Dc} {c₂} refl {N} {b*} {g*} bd*

    postulate
      -- the closer hangs where the combined run does, or frees a hang
      cz-only     : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → cz-bd* N b g → Σ Tag λ g₀ → Rel.Bd* R N b g₀ × (g ≡ g₀ ⊎ g ≡ free)

    -- A pin placed on an elaborated pin is placed on the combined run's,
    -- no mark the closer adds.
    cz-pin-row : ∀ N {k r l r*} → TR (P′ N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin r*) → L* N l (pin r*)
    cz-pin-row N _ (_ , _ , refl , _ , y) z = cz-row y z

    -- Every hang of the combined run is the closer's, partnered as it is:
    -- what lies before the closer's lies before the combined run's.
    cz-clear : ∀ {N l} ⦃ _ : OkAt Sp N ⦄ → Cuts.Clear (λ N → TR (Q′ N)) cz-bd* N l → Cuts.Clear (λ N → TR (listC (3 + N) n (inner op) (ρ*c N) c₂)) (Rel.Bd* R) N l
    cz-clear {N} {l} cl {b} {g} bd* = cl {b} {g} (cz-keeps N {_} {b} {_} {g} (proj₁ (proj₂ (proj₂ fr))) bd* (proj₁ (proj₂ (proj₂ (proj₂ fr)))))
      where fr = Inter.BCorr.from (Rel.bcorr R N) bd*

    -- The held ones likewise, each held as it was.
    cz-held-clear : ∀ {N q l} ⦃ _ : OkAt Sp N ⦄ → Cuts.HeldClear (λ N → TR (Q′ N)) cz-bd* N q l → Cuts.HeldClear (λ N → TR (listC (3 + N) n (inner op) (ρ*c N) c₂)) (Rel.Bd* R) N q l
    cz-held-clear {N} {q} {l} hc {b} bd* = hc {b} (cz-keeps N {_} {b} {_} {held q} (proj₁ (proj₂ (proj₂ fr))) bd* (proj₁ (proj₂ (proj₂ (proj₂ fr)))))
      where fr = Inter.BCorr.from (Rel.bcorr R N) bd*

    cz-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (Rel.Bd R N) (cz-bd* N)
    cz-bcorr N = Wrap.corr (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (φ′ N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (OwnPut (TR (P′ N)) (Put′ N))
      (Rel.Bd R N) (Rel.Bd* R N) (cz-bd* N) (Rel.bcorr R N)
      (cz-keeps N) (cz-only N) (λ _ _ → (λ x → x) , (λ x → x)) (λ _ _ → (λ x → x) , (λ x → x)) (λ _ pb → pb) (λ _ pa → pa)

    cz-got* : ∀ N → Got (Q′ N)
    cz-got* N = got-ok (3 + N) n (body op) {ρ*h N} (uρ*h N) c₃

    cz-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
    cz-pin-in* {N} = pin-ok (3 + N) n (body op) {ρ*h N} c₃

    -- The body's images lie past the closer's body, one label up.
    cz-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₃ ≼ φ′ N k
    cz-after-φ {N} {k} x u nl = ≼-trans {c₃} {c₂} {φ′ N k} (≼-ˡ c₃ (ix 0 ∷ [])) (Rel.after-φ R x u nl)

    cz-after* : ∀ {N l e} → TR (Q′ N) l e → c₃ ≼ l
    cz-after* {N} = after-ok (3 + N) n (body op) {ρ*h N} c₃

    cz-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₃ ≼ r
    cz-pin-after* {N} = pin-after-ok (3 + N) n (body op) {ρ*h N} c₃

    rel′ : Rel Sp P′ Q′ p c₃
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cz-corr ; bk = bk′ ; in-bk = Rel.in-bk R ; pb-few = Rel.pb-few R
      ; func = Rel.func R ; func* = tab-func n (body op) uρ*h Dh ad₃ ; flat = Rel.flat R ; flat* = tab-flat n (body op) uρ*h Dh ad₃
      ; pin-in = Rel.pin-in R ; pin-in* = cz-pin-in* ; got = Rel.got R ; got* = cz-got*
      ; after = Rel.after R ; after* = cz-after* ; after-φ = cz-after-φ ; pin-after* = cz-pin-after*
      ; Bd = Rel.Bd R ; Bd* = cz-bd* ; bounded = Rel.bounded R ; bounded* = cz-bounded* ; bcorr = cz-bcorr
      ; across = record
        { back-clear = λ {N} {N′} {k} {e} le x un nl cl* → Across.back-clear (Rel.across R) {N} {N′} {k} {e} le x un nl (cz-clear {N} {φ′ N′ k} cl*)
        ; put-clear = λ {N} {N′} {k} {e} {l} le x pl cl* → Across.put-clear (Rel.across R) {N} {N′} {k} {e} {l} le x pl (cz-clear {N} {l} cl*) }
      ; steady = record
        { img = λ {N} {N′} {k} le x x′ un nl cl* → Steady.img (Rel.steady R) le x x′ un nl (cz-clear {N} {φ′ N′ k} cl*)
        ; put = λ {N} {N′} {k} {e} {e′} {l} le x x′ pl cl* → Steady.put (Rel.steady R) le x x′ pl (cz-clear {N} {l} cl*)
        ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} le x pl y cl cl* hc* → Steady.pin-pull (Rel.steady R) le x pl (cz-pin-row N′ x pl y) cl (cz-clear {N} {r*} cl*) (cz-held-clear {N} {r*} {l} hc*) } }

  opaque
    unfolding core-rel

    -- The layers pass the scan's boundaries through: the flatMap's tree's.
    flat-hangs : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
               → Cuts.Bounded (λ N → TR (P op N)) (Rel.Bd (CloseTab.rel′ op Os Ls Lc al lk))
    flat-hangs (mergeᶠ M.nothing)  Os Ls Lc al lk = tree-bounded true n (flatMap (mergeᶠ M.nothing) f s) ρ uρ (lw env) p ad
    flat-hangs (mergeᶠ (M.just k)) Os Ls Lc al lk = tree-bounded true n (flatMap (mergeᶠ (M.just k)) f s) ρ uρ (lw env) p ad
    flat-hangs switchᶠ           Os Ls Lc al lk = tree-bounded true n (flatMap switchᶠ f s) ρ uρ (lw env) p ad
    flat-hangs exhaustᶠ          Os Ls Lc al lk = tree-bounded true n (flatMap exhaustᶠ f s) ρ uρ (lw env) p ad
