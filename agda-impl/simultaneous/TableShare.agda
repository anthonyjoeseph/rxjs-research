{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S LAYER: the closer's record carried out through the share's
-- two connects to the flatMap's elaboration, the source's pins returned.
module simultaneous.TableShare where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; pin; end; _≺_; _≼_)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; InvAt)
open import denotation.Laws.Modulus using (≼-trans; ≼-refl; ≺-trans; ≺-ext; upto)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Corr; Overs)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ren; wk; Tab; Tab*; Run; Run*; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; DenOf; Admits; tab-func; tab-at)
open import simultaneous.TableFair using (LinkedOn; linked-on; Fair; seat-of; lv-of) renaming (watch to watch-at)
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
open import simultaneous.TableFlat using (unpin-pin; unpin-pin←)
open import simultaneous.TableKit using (M; ends)
open import simultaneous.TablePos using (inst-ˡ; ord-ext)
open import Data.List.Relation.Unary.Any using (any?)

module Sharer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Closer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CloseTab)

  ----------------------------------------------------------------------
  -- THE SHARE: the body is the share's two connects' body, its rows shown
  -- as they are; the trigger's are pins, the shared run's are shown one
  -- label down, so the source's pins return, the layers inside lacking
  -- them.
  module ShareTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (body op) (ρ*h N) c₃) (Run n (flatMap op f s) ρ p) (Run n (body op) ρ*h c₃) p c₃
    R = CloseTab.rel′ op Os Ls al lk

    open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (bod-q; q-view; bod-near; pin-back; end-pin; sr-row; src-pin)
    open SharePin.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls al lk using (src-past; src-before)

    P′ Q′ Q″ : ℕ → _
    P′ = P op
    Q″ = λ N → listC (3 + N) n (body op) (ρ*h N) c₃
    Q′ = Tab* n ρι (flatMap op f s) ρ* p*

    φ′ : ℕ → Pos → Pos
    φ′ = Rel.φ R

    -- The body's puts, and a source's pin put where the share's connect
    -- shows the source's row.
    SrcPut Put′ : ℕ → Pos → Pos → Set
    SrcPut N k l = (Σ Pos λ r → TR (Tab n s ρ p N) k (pin r))
                 × Σ Pos λ l′ → Rel.Put (Out.rel Os) N k l′ × l ≡ l′ ⊕ [ ix 0 ] × Σ (Ev (IE A)) λ e → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ e
    Put′ N k l = (Rel.Put R N k l × Σ (Ev B) λ e → TR (Pd op N) k e) ⊎ SrcPut N k l

    -- The body's late rows, the source's pins never late.
    Late′ : ℕ → Pos → Set
    Late′ N k = (Σ (Ev B) λ e → TR (Pd op N) k e) × Rel.Late R N k

    -- A row the body shows is late here as there.
    nl-pd : ∀ {N k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → ¬ Rel.Late R N k
    nl-pd {N} x u nl lt = nl ((_ , pd-keep {op} {N} x u) , lt)

    -- A row at a position of the body's is the body's.
    row-pd : ∀ {N k e} → TR (P op N) k e → (Σ (Ev B) λ e₀ → TR (Pd op N) k e₀) → TR (Pd op N) k e
    row-pd {N} {k} x (e₀ , x₀) = subst (TR (Pd op N) k) (tab-func n (flatMap op f s) uρ (lw env) ad {N} (pd-sub {op} {N} x₀) x) x₀

    -- THE SHARE'S CORRESPONDENCE is the closer's, grown by the source's
    -- pins, each marked where the shared run shows it (`ShareRows.pin-back`).
    module Grow (N : ℕ) ⦃ ok : OkAt Sp N ⦄ where
      module G = PinGrow {s*′ = p*} {P = TR (P op N)} {K* = TR (Q′ N)} (Rel.corr R N) (λ {k} {e} → pd-sub {op} {N} {k} {e}) (λ {k} {e} → pd-keep {op} {N} {k} {e})
                   (tab-func n (flatMap op f s) uρ (lw env) ad {N}) (SrcPut N)
      RO = Out.rel Os

      Ps : Pos → Ev A → Set
      Ps = TR (Tab n s ρ p N)

      pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
      pin-r refl = refl

      -- The body ends past the connect of every source pin.
      alive : ∀ {k r l q} → TR (P op N) k (pin r) → Ps k (pin r) → Rel.Put RO N k l → TR (Tab* n (wk ρι) s ρ*s sp* N) l (pin q)
            → ∀ {c} → TR (Q″ N) c end → q ≺ c
      alive {k} {r} {l} {q} x xs pu y {c} z with ≼-or-≻ c q
      ... | inj₂ lt = lt
      ... | inj₁ le = ⊥-elim (shut (≼-split {c} {q} le) (Corr.shown← (Rel.corr R N) z tt))
        where
          I = tab-at n (flatMap op f s) uρ (lw env) ad N

          -- a plain end before a pin's connect ends the run before the pin
          ended : ∀ {kₑ} → TR (P op N) kₑ end → ¬ kₑ ≺ r
          ended {kₑ} xe lt = [ at , (λ lt′ → past (InvAt.quiet I xe x lt′)) ]′ (≼-or-≻ k kₑ)
            where
              at : k ≼ kₑ → ⊥
              at le′ = ≺-irrefl {kₑ} (≺-≼-≺ {kₑ} {r} {kₑ} lt (≼-trans {r} {k} {kₑ} (⊑-≼ (inside-⊑ r k (proj₂ (InvAt.pinned I x)))) le′))

              past : (Σ Pos λ r₀ → _≡_ {A = Ev B} (pin r) (pin r₀) × r₀ ≺ kₑ) → ⊥
              past (_ , eq , rk) = ≺-absurd {kₑ} {r} lt (subst (_≺ kₑ) (sym (pin-r eq)) rk)

          shut : c ≺ q ⊎ c ≡ q → (Σ Pos λ kₑ → Σ (Ev B) λ e → c ≡ φ′ N kₑ × TR (Pd op N) kₑ e × Unpinned e × ¬ Rel.Late R N kₑ × M e end) → ⊥
          shut (inj₂ refl) _ = end-pin y z
          shut (inj₁ lt) (kₑ , e , eq , xe , un , nl , m) =
            ended (pd-sub {op} {N} (subst (TR (Pd op N) kₑ) (ends un m) xe)) (src-past N xe un nl xs pu y (subst (_≺ q) eq lt))

      -- A source pin's mark, and a flatMap's row in its instant.
      gained : ∀ {k r r′} → TR (P op N) k (pin r) → Ps k (pin r′) → r′ ≡ r → G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k)
      gained {k} {r} x xs refl = at (Corr.pin→ (Rel.corr RO N) xs)
        where
          home : Corr.Homed (Rel.corr RO N) k → instantOf k ≡ instantOf p ⊎ G.Before k
          home (inj₁ eq) = inj₁ eq
          home (inj₂ (k₀ , e₀ , x₀ , un₀ , _ , _ , lt₀ , eq₀)) = inj₂ (by (src-seen n f s uρ (lw env) p op ad N x₀ un₀))
            where
              nk : ¬ k₀ ⊑ k
              nk = rel-pre RO x₀ xs (λ { refl → ≺-irrefl {k₀} lt₀ })

              by : _ → G.Before k
              by (zs , e , z , un) = k₀ ⊕ˡ zs , e , z , un , ord-ext zs [] nk lt₀ , trans (inst-ˡ k₀ zs) eq₀

          at : Corr.PinAt (Rel.corr RO N) k r → G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k)
          at ((l , q , y , pu , _) , hm) =
            (l ⊕ [ ix 0 ] , q , pin-back y (alive x xs pu y) , ((r , xs) , l , pu , refl , _ , y)
              , λ x₀ lt → src-past N (pd-keep {op} {N} x₀ tt) tt (nl-ev (Rel.corr R N) (pd-keep {op} {N} x₀ tt) (λ ())) xs pu y lt)
            , home hm

      pin-by : ∀ {k r} → TR (P op N) k (pin r) → TR (Pd op N) k (pin r) ⊎ (G.PinPut k r × (instantOf k ≡ instantOf p ⊎ G.Before k))
      pin-by {k} x = dec (any? (k ≟ᵖ_) (srcPins N))
        (λ m → inj₂ (gained x (proj₂ (src-pk→ m)) (pin-r (tab-func n (flatMap op f s) uρ (lw env) ad {N} (src-show op (proj₂ (src-pk→ m))) x))))
        (λ nm → inj₁ (unpin-pin← (srcPins N) (P op N) x nm))

      before : ∀ {k l k′ e′} → SrcPut N k l → TR (P op N) k′ e′ → Unpinned e′ → ¬ Rel.Late R N k′ → k ≺ k′ → l ≼ φ′ N k′
      before (( _ , xs) , _ , pu , refl , _) x′ un′ nl lt = src-before N (pd-keep {op} {N} x′ un′) un′ nl xs pu lt

      shown : ∀ {l e} → TR (Q′ N) l e → Shown (One valuesOf) e → TR (Q″ N) l e
      shown y sh = [ (λ z → z) , (λ z → ⊥-elim (mark-hidden (proj₁ z) sh)) ]′ (q-view y)

      ins : instantOf c₃ ≡ instantOf p*
      ins = inst-ˡ p* (ix 0 ∷ ix 0 ∷ [])

      placed : ∀ {m e} → TR (Q′ N) m e → Live (TR (Q′ N)) m → PlacedRow c₃ (φ′ N) (Rel.Late R N) (TR (Pd op N)) (TR (Q″ N)) m ⊎ Heard ρι ρ* N m
      placed {m} y lv = at (q-view y)
        where
          lv″ : Live (TR (Q″ N)) m
          lv″ z = lv (bod-q z)

          at : _ → PlacedRow c₃ (φ′ N) (Rel.Late R N) (TR (Pd op N)) (TR (Q″ N)) m ⊎ Heard ρι ρ* N m
          at (inj₁ z)                         = Corr.place (Rel.corr R N) z lv″
          at (inj₂ (_ , inj₁ eq))             = inj₁ (inj₁ (trans eq (sym ins)))
          at (inj₂ (_ , inj₂ (l , i , nr)))   = near (Rel.corr R N) (heard-in ρι ρ*) {m} {l} lv″ i (bod-near {N} {l} nr)

      corr : Corr p p* (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P′ N)) (TR (Q′ N))
      corr = G.Go.grown bod-q (λ { ((r , xs) , _) → r , src-show op xs }) pin-by before shown ins placed

    sr-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P′ N)) (TR (Q′ N))
    sr-corr N = Grow.corr N

    -- WHERE THE SHARE OVERRUNS, the source does, at its one subscription,
    -- or the body.
    opaque
      unfolding tt-tab uρ*s sh-tab
      sr-over : ∀ N ⦃ _ : OkAt Sp N ⦄ → Overs (Run n (flatMap op f s) ρ p N) (Run* n ρι (flatMap op f s) ρ* p* N)
      sr-over N {b*} v = [ (λ w → from (Rel.over (Out.rel Os) N w)) , (λ w → Rel.over R N w) ]′
                      (ShareOver.share-over n (srcLane ρι s) refl uρ* (lw* env) p* ad* N (body op) v)
        where
          from : (Σ Pos λ b → Run n s ρ p N b × tick b ≤ tick b*) → Σ Pos λ b → Run n (flatMap op f s) ρ p N b × tick b ≤ tick b*
          from (b , w , le) = b , outer w , le

    -- The closer's images lie past the share, two labels up.
    sr-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k
    sr-after-φ {N} {k} x u nl = ≼-trans {p*} {c₃} {φ′ N k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ [])) (Rel.after-φ R (pd-keep {op} {N} x u) u (nl-pd x u nl))

    rel′ : Rel Sp P′ Q′ (Run n (flatMap op f s) ρ p) (Run* n ρι (flatMap op f s) ρ* p*) p p*
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = sr-corr ; side = tab-side n (flatMap op f s) ρ uρ (lw env) p ad
      ; side* = tab-side n (elab ρι (flatMap op f s)) ρ* uρ* (lw* env) p* ad* ; over = sr-over ; after-φ = sr-after-φ }
