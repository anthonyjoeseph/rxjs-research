{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S LAYER: the closer's record carried out through the share's
-- two connects to the flatMap's elaboration, the source's pins returned.
module simultaneous.TableShare where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (_≤_)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; tick; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; pin; end; _≺_; _≼_)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; InvAt)
open import denotation.Laws.Modulus using (≼-trans)
open import quickcheck.Tabled using (Table)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; nl-ev; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; wk; Tab*; Run*; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; Admits; tab-func; tab-at)
open import simultaneous.TableFair using (LinkedOn)
open import simultaneous.TableEnv using (Heard; heard-in; Out; EnvR; maps; lw; lw*)
open import simultaneous.TableSide using (tab-side)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; ≼-ˡ)
open import simultaneous.LayerGrow using (PlacedRow)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import Data.Empty using (⊥)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≺-irrefl; ≺-≼-≺; ≺-absurd)
open import denotation.Laws.Worlds using (⊑-≼; inside-⊑)
open import simultaneous.Attribution using (One; Shown)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.LayerGrow using (mark-hidden)
open import simultaneous.MergeCorr using (dec)
open import simultaneous.PinGrow using (module PinGrow)
open import simultaneous.PlaceNear using (near)
open import simultaneous.SharePin using (module SharePin)
open import simultaneous.ShareRows using (module ShareRows)
open import simultaneous.SrcSteps using (src-seen)
open import simultaneous.TableClose using (module Closer)
open import simultaneous.Overrun using (outer)
open import simultaneous.ShareOver using (module ShareOver)
open import simultaneous.TableEnv using (rel-pre)
open import simultaneous.TableFlat using (unpin-pin←)
open import simultaneous.TableKit using (M; ends)
open import simultaneous.TablePos using (inst-ˡ; ord-ext)
open import simultaneous.Budget using (Run; Tab)
open import Data.List.Relation.Unary.Any using (any?)

module Sharer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad*
  open Closer n f s ρ ρι ρ* env p p* ad ad* using (module CloseTab)

  ----------------------------------------------------------------------
  -- THE SHARE: the body is the share's two connects' body, its rows shown
  -- as they are; the trigger's are pins, the shared run's are shown one
  -- label down, so the source's pins return, the layers inside lacking
  -- them.
  module ShareTab (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    R : Rel (Pd op) (Tab n (body op) ρ*h c₃) (Run n (flatMap op f s) ρ p) (Run n (body op) ρ*h c₃) p c₃
    R = CloseTab.rel′ op Os Ls al lk

    open ShareRows n f s ρ ρι ρ* env p p* ad ad* op using (bod-q; q-view; bod-near; pin-back; end-pin; sr-row; src-pin)
    open SharePin.Of n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk using (src-past; src-before)

    P′ Q′ Q″ : _
    P′ = P op
    Q″ = Tab n (body op) ρ*h c₃
    Q′ = Tab* n ρι (flatMap op f s) ρ* p*

    φ′ : Pos → Pos
    φ′ = Rel.φ R

    -- The body's puts, and a source's pin put where the share's connect
    -- shows the source's row.
    SrcPut Put′ : Pos → Pos → Set
    SrcPut k l = (Σ Pos λ r → TR (Tab n s ρ p) k (pin r))
                 × Σ Pos λ l′ → Rel.Put (Out.rel Os) k l′ × l ≡ l′ ⊕ [ ix 0 ] × Σ (Ev (IE A)) λ e → TR (Tab* n (wk ρι) s ρ*s sp*) l′ e
    Put′ k l = (Rel.Put R k l × Σ (Ev B) λ e → TR (Pd op) k e) ⊎ SrcPut k l

    -- The body's late rows, the source's pins never late.
    Late′ : Pos → Set
    Late′ k = (Σ (Ev B) λ e → TR (Pd op) k e) × Rel.Late R k

    -- A row the body shows is late here as there.
    nl-pd : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → ¬ Rel.Late R k
    nl-pd x u nl lt = nl ((_ , pd-keep {op} x u) , lt)

    -- A row at a position of the body's is the body's.
    row-pd : ∀ {k e} → TR (P op) k e → (Σ (Ev B) λ e₀ → TR (Pd op) k e₀) → TR (Pd op) k e
    row-pd {k} x (e₀ , x₀) = subst (TR (Pd op) k) (tab-func n (flatMap op f s) (lw env) ad (pd-sub {op} x₀) x) x₀

    -- THE SHARE'S CORRESPONDENCE is the closer's, grown by the source's
    -- pins, each marked where the shared run shows it (`ShareRows.pin-back`).
    module Grow where
      module G = PinGrow {s*′ = p*} {P = TR (P op)} {K* = TR Q′} (Rel.corr R) (λ {k} {e} → pd-sub {op} {k} {e}) (λ {k} {e} → pd-keep {op} {k} {e})
                   (tab-func n (flatMap op f s) (lw env) ad) SrcPut
      RO = Out.rel Os

      Ps : Pos → Ev A → Set
      Ps = TR (Tab n s ρ p)

      pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
      pin-r refl = refl

      -- The body ends past the connect of every source pin.
      alive : ∀ {k r l q} → TR (P op) k (pin r) → Ps k (pin r) → Rel.Put RO k l → TR (Tab* n (wk ρι) s ρ*s sp*) l (pin q)
            → ∀ {c} → TR Q″ c end → q ≺ c
      alive {k} {r} {l} {q} x xs pu y {c} z with ≼-or-≻ c q
      ... | inj₂ lt = lt
      ... | inj₁ le = ⊥-elim (shut (≼-split {c} {q} le) (Corr.shown← (Rel.corr R) z tt))
        where
          I = tab-at n (flatMap op f s) (lw env) ad

          -- a plain end before a pin's connect ends the run before the pin
          ended : ∀ {kₑ} → TR (P op) kₑ end → ¬ kₑ ≺ r
          ended {kₑ} xe lt = [ at , (λ lt′ → past (InvAt.quiet I xe x lt′)) ]′ (≼-or-≻ k kₑ)
            where
              at : k ≼ kₑ → ⊥
              at le′ = ≺-irrefl {kₑ} (≺-≼-≺ {kₑ} {r} {kₑ} lt (≼-trans {r} {k} {kₑ} (⊑-≼ (inside-⊑ r k (proj₂ (InvAt.pinned I x)))) le′))

              past : (Σ Pos λ r₀ → _≡_ {A = Ev B} (pin r) (pin r₀) × r₀ ≺ kₑ) → ⊥
              past (_ , eq , rk) = ≺-absurd {kₑ} {r} lt (subst (_≺ kₑ) (sym (pin-r eq)) rk)

          shut : c ≺ q ⊎ c ≡ q → (Σ Pos λ kₑ → Σ (Ev B) λ e → c ≡ φ′ kₑ × TR (Pd op) kₑ e × Unpinned e × ¬ Rel.Late R kₑ × M e end) → ⊥
          shut (inj₂ refl) _ = end-pin y z
          shut (inj₁ lt) (kₑ , e , eq , xe , un , nl , m) =
            ended (pd-sub {op} (subst (TR (Pd op) kₑ) (ends un m) xe)) (src-past xe un nl xs pu y (subst (_≺ q) eq lt))

      -- A source pin's mark, and a flatMap's row in its instant.
      gained : ∀ {k r r′} → TR (P op) k (pin r) → Ps k (pin r′) → r′ ≡ r → G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k)
      gained {k} {r} x xs refl = at (Corr.pin→ (Rel.corr RO) xs)
        where
          home : Corr.Homed (Rel.corr RO) k → instantOf k ≡ instantOf p ⊎ G.Before k
          home (inj₁ eq) = inj₁ eq
          home (inj₂ (k₀ , e₀ , x₀ , un₀ , _ , _ , lt₀ , eq₀)) = inj₂ (by (src-seen n f s (lw env) p op ad x₀ un₀))
            where
              nk : ¬ k₀ ⊑ k
              nk = rel-pre RO x₀ xs (λ { refl → ≺-irrefl {k₀} lt₀ })

              by : _ → G.Before k
              by (zs , e , z , un) = k₀ ⊕ˡ zs , e , z , un , ord-ext zs [] nk lt₀ , trans (inst-ˡ k₀ zs) eq₀

          at : Corr.PinAt (Rel.corr RO) k r → G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k)
          at ((l , q , y , pu , _) , hm) =
            (l ⊕ [ ix 0 ] , q , pin-back y (alive x xs pu y) , ((r , xs) , l , pu , refl , _ , y)
              , λ x₀ lt → src-past (pd-keep {op} x₀ tt) tt (nl-ev (Rel.corr R) (pd-keep {op} x₀ tt) (λ ())) xs pu y lt)
            , home hm

      pin-by : ∀ {k r} → TR (P op) k (pin r) → TR (Pd op) k (pin r) ⊎ (G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k))
      pin-by {k} x = dec (any? (k ≟ᵖ_) srcPins)
        (λ m → inj₂ (gained x (proj₂ (src-pk→ m)) (pin-r (tab-func n (flatMap op f s) (lw env) ad (src-show op (proj₂ (src-pk→ m))) x))))
        (λ nm → inj₁ (unpin-pin← srcPins (P op) x nm))

      before : ∀ {k l k′ e′} → SrcPut k l → TR (P op) k′ e′ → Unpinned e′ → ¬ Rel.Late R k′ → k ≺ k′ → l ≼ φ′ k′
      before (( _ , xs) , _ , pu , refl , _) x′ un′ nl lt = src-before (pd-keep {op} x′ un′) un′ nl xs pu lt

      shown : ∀ {l e} → TR Q′ l e → Shown (One valuesOf) e → TR Q″ l e
      shown y sh = [ (λ z → z) , (λ z → ⊥-elim (mark-hidden (proj₁ z) sh)) ]′ (q-view y)

      ins : instantOf c₃ ≡ instantOf p*
      ins = inst-ˡ p* (ix 0 ∷ ix 0 ∷ [])

      placed : ∀ {m e} → TR Q′ m e → Live (TR Q′) m → PlacedRow c₃ φ′ (Rel.Late R) (TR (Pd op)) (TR Q″) m ⊎ Heard ρι ρ* m
      placed {m} y lv = at (q-view y)
        where
          lv″ : Live (TR Q″) m
          lv″ z = lv (bod-q z)

          at : _ → PlacedRow c₃ φ′ (Rel.Late R) (TR (Pd op)) (TR Q″) m ⊎ Heard ρι ρ* m
          at (inj₁ z)                         = Corr.place (Rel.corr R) z lv″
          at (inj₂ (_ , inj₁ eq))             = inj₁ (inj₁ (trans eq (sym ins)))
          at (inj₂ (_ , inj₂ (l , i , nr)))   = near (Rel.corr R) (heard-in ρι ρ*) {m} {l} lv″ i (bod-near {l} nr)

      corr : Corr p p* φ′ Put′ Late′ (Heard ρι ρ*) (TR P′) (TR Q′)
      corr = G.Go.grown bod-q (λ { ((r , xs) , _) → r , src-show op xs }) pin-by before shown ins placed

    sr-corr : Corr p p* φ′ Put′ Late′ (Heard ρι ρ*) (TR P′) (TR Q′)
    sr-corr = Grow.corr

    -- WHERE THE SHARE OVERRUNS, the source does, at its one subscription,
    -- or the body.
    opaque
      unfolding tt-tab sh-tab
      sr-over : Overs (Run n (flatMap op f s) ρ p) (Run* n ρι (flatMap op f s) ρ* p*)
      sr-over {b*} v = [ (λ w → from (Rel.over (Out.rel Os) w)) , (λ w → Rel.over R w) ]′
                      (ShareOver.share-over n (srcLane ρι s) refl (lw* env) p* ad* (body op) v)
        where
          from : (Σ Pos λ b → Run n s ρ p b × tick b ≤ tick b*) → Σ Pos λ b → Run n (flatMap op f s) ρ p b × tick b ≤ tick b*
          from (b , w , le) = b , outer w , le

    -- The closer's images lie past the share, two labels up.
    sr-after-φ : ∀ {k e} → TR P′ k e → Unpinned e → ¬ Late′ k → p* ≼ φ′ k
    sr-after-φ {k} x u nl = ≼-trans {p*} {c₃} {φ′ k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ [])) (Rel.after-φ R (pd-keep {op} x u) u (nl-pd x u nl))

    rel′ : Rel P′ Q′ (Run n (flatMap op f s) ρ p) (Run* n ρι (flatMap op f s) ρ* p*) p p*
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = sr-corr ; side = tab-side n (flatMap op f s) ρ (lw env) p ad
      ; side* = tab-side n (elab ρι (flatMap op f s)) ρ* (lw* env) p* ad* ; over = sr-over ; after-φ = sr-after-φ }
