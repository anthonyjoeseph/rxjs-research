{-# OPTIONS --safe --guardedness #-}

-- THE SHARE'S LAYER: the closer's record carried out through the share's
-- two connects to the flatMap's elaboration, the source's pins returned.
module simultaneous.TableShare where

open import Data.Bool using (T; false)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; pin; end; _≺_; _≼_)
open import Data.Empty using (⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; InvAt)
open import denotation.Laws.Modulus using (≼-trans; ≼-refl; ≺-trans; ≺-ext; upto)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; nl-ev; Corr; Stable; PinPull; Steady; rel-pull; rel-put-pull; across-of; steady-of)
open import simultaneous.TableKit using (TR; Got)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonCorr using (module Inter; module SubX; Own; OwnPut; _∪²_)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; wk; got-ok; pin-ok; after-ok; pin-after-ok; Tab; Tab*; _⊕ˡ_)
open import simultaneous.TableDen using (Aligned; Admits; dbd; tab-func; tab-flat; tab-at)
open import simultaneous.TableFair using (EnvCut; LinkedOn; linked-on; BdFair; bdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import simultaneous.TableEnv using (Heard; heard-in; Out; EnvR; maps; lw; lw*)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.HorizonTree using (bd; module FlatW)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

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
open import simultaneous.CloseRest using (module CloseRest)
open import simultaneous.ShareHangs using (module ShareHangs)
open import simultaneous.SrcSeen using (SrcShown)
open import simultaneous.TableLayers using (module Layers)
open import simultaneous.TableEnv using (rel-pre; SameBd)
open import simultaneous.TableFlat using (unpin-pin; unpin-pin←)
open import simultaneous.TableKit using (M; ends)
open import simultaneous.TablePos using (inst-ˡ; ord-ext)
open import Data.List.Relation.Unary.Any using (any?)

module Sharer {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Closer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CloseTab; flat-hangs)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (core-pin)

  ----------------------------------------------------------------------
  -- THE SHARE: the body is the share's two connects' body, its rows shown
  -- as they are; the trigger's are pins, the shared run's are shown one
  -- label down, so the source's pins return, the layers inside lacking
  -- them.
  module ShareTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (body op) (ρ*h N) c₃) p c₃
    R = CloseTab.rel′ op Os Ls Lc al lk

    sr-bounded : Cuts.Bounded (λ N → TR (P op N)) (Rel.Bd R)
    sr-bounded = flat-hangs op Os Ls Lc al lk

    open ShareRows n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (bod-q; q-view; bod-near; pin-back; end-pin; sr-row; src-pin)
    open ShareHangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (share-keeps; share-only; src-keeps)
    module CR = CloseRest.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
    open SharePin.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk using (src-past; src-before)

    P′ Q′ Q″ : ℕ → _
    P′ = P op
    Q″ = λ N → listC (3 + N) n (body op) (ρ*h N) c₃
    Q′ = Tab* n ρι (flatMap op f s) ρ* p*

    φ′ : ℕ → Pos → Pos
    φ′ = Rel.φ R

    -- The body's puts, and a source's pin put where the share's connect
    -- shows the source's row.
    SrcPut Put′ : ℕ → Pos → Pos → Set
    SrcPut N = SrcShown (TR (Tab n s ρ p N)) (TR (Tab* n (wk ρι) s ρ*s sp* N)) (Rel.Put (Out.rel Os) N)
    Put′ N k l = (Rel.Put R N k l × Σ (Ev B) λ e → TR (Pd op N) k e) ⊎ SrcPut N k l

    bk′ : ℕ → Pos → List Pos
    bk′ = Rel.bk R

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

    -- A put's preimages are the body's, or the source's one label up.
    sr-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put′ N k l → k ∈ ks
    sr-pb-few N l = proj₁ (Rel.pb-few R N l) ++ proj₁ (Rel.pb-few (Out.rel Os) N (up l)) , go
      where
        go : ∀ {k} → Put′ N k l → k ∈ proj₁ (Rel.pb-few R N l) ++ proj₁ (Rel.pb-few (Out.rel Os) N (up l))
        go (inj₁ (pt , _)) = ∈-++⁺ˡ (proj₂ (Rel.pb-few R N l) pt)
        go (inj₂ (_ , l′ , pt , e , _)) = ∈-++⁺ʳ (proj₁ (Rel.pb-few R N l))
          (proj₂ (Rel.pb-few (Out.rel Os) N (up l)) (subst (Rel.Put (Out.rel Os) N _) (sym (trans (cong up e) (up-⊕ l′ _))) pt))

    sr-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    sr-in-bk {N} x u nl = Rel.in-bk R (pd-keep {op} {N} x u) u (nl-pd x u nl)

    -- THE SHARE'S HANGS: the share returns the source's pins the layers
    -- inside lack, so its plain side is the flatMap itself, hanging as
    -- its tree does; its elaborated side wraps the body and the trigger.
    sr-bd* : ℕ → Pos → Tag → Set
    sr-bd* = bd n (elab ρι (flatMap op f s)) ρ* uρ* (dbd (lw* env)) p*

    sr-bounded* : Cuts.Bounded (λ N → TR (Q′ N)) sr-bd*
    sr-bounded* = tree-bounded false n (elab _ (flatMap op f s)) ρ* uρ* (lw* env) p* ad*

    -- Each partner pair cuts every hot in scope alike, and is seen as the
    -- flatMap's rows are: the closer's pairs, which order the source's
    -- pins too (`CloseRest`), the share hanging where the closer does.
    sr-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (Rel.Bd R N) (sr-bd* N)
                                       (λ z z* → EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (P′ N)) (φ′ N) (Late′ N) z z*)
    sr-bcorr-env N = SubX.restrict row put (λ b → b) (λ b → b) share-keeps share-only (Inter.weakenX _ _ _ _ _ fewer-rows (CR.carried N))
      where
        row : ∀ {k} → Own (TR (P′ N)) (Late′ N) k → Own (TR (Pd op N)) (Rel.Late R N) k
        row (e , x , un , nl) = e , pd-keep {op} {N} x un , un , nl-pd x un nl

        put : ∀ {k l} → OwnPut (TR (P′ N)) (Put′ N) k l → (OwnPut (TR (Pd op N)) (Rel.Put R N) ∪² SrcPut N) k l
        put ((e , x) , inj₁ (pu , w)) = inj₁ ((e , row-pd x w) , pu)
        put (_ , inj₂ sp)             = inj₂ sp

        fewer-rows : ∀ {z z*} → EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (φ′ N) (Rel.Late R N) z z*
                   → EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (P′ N)) (φ′ N) (Late′ N) z z*
        fewer-rows (ec , bf) = ec , bdFair (λ o → BdFair.below bf (row o)) (BdFair.ords bf) (BdFair.apart bf)

    -- THE SHARE'S HANGS ACROSS CUTS: a row of the body's settles as the
    -- closer's does, a source pin as the source's, each hanging only where
    -- the share does.
    sr-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (Rel.Bd R) sr-bd*
    sr-stable = record { pull = pull ; put-pull = put-pull ; pin-pull = pin-pull }
      where
        RO = Out.rel Os

        -- What lies before the share's hangs lies before the closer's and
        -- the source's.
        body-clear : ∀ {N l} → Cuts.Clear (λ M → TR (Q′ M)) sr-bd* N l → Cuts.Clear (λ M → TR (Q″ M)) (Rel.Bd* R) N l
        body-clear cl b = cl (share-keeps b)

        src-hang* : ∀ {N b g} → Rel.Bd* RO N b g → sr-bd* N b g
        src-hang* b = src-keeps (SameBd.to (Out.bd-pin* Os) b)

        src-hang : ∀ {N b g} → Rel.Bd RO N b g → Rel.Bd R N b g
        src-hang b = FlatW.ownB (SameBd.from (core-pin op Os Ls Lc al lk) (src-jbd op (SameBd.to (Out.bd-pin Os) b)))

        pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Unpinned e → ¬ Late′ N′ k
             → Cuts.Clear (λ M → TR (Q′ M)) sr-bd* N (φ′ N′ k) → TR (P′ N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
        pull {N} {N′} {k} le x un nl cl =
          let (x₀ , nl₀ , eq , _) = rel-pull R le (pd-keep {op} {N′} x un) un (nl-pd x un nl) (λ {b} {g} → body-clear {N} {φ′ N′ k} (λ {b} {g} → cl {b} {g}) {b} {g}) in
          pd-sub {op} {N} x₀ , (λ lt → nl₀ (proj₂ lt)) , eq

        put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Put′ N′ k l → Cuts.Clear (λ M → TR (Q′ M)) sr-bd* N l
                 → Σ (Ev B) (TR (P′ N) k) × Put′ N k l × (Late′ N′ k → Late′ N k)
        put-pull {N} {l = l} le x (inj₁ (pu , w)) cl =
          let (x₀ , pu₀ , _ , lt) = rel-put-pull R le (row-pd x w) pu (λ {b} {g} → body-clear {N} {l} (λ {b} {g} → cl {b} {g}) {b} {g}) in
          (_ , pd-sub {op} {N} x₀) , inj₁ (pu₀ , _ , x₀) , λ late → (_ , x₀) , lt (proj₂ late)
        put-pull {N} {N′} {k} le x (inj₂ ((r , xs) , l′ , pu , refl , e″ , y)) cl =
          (_ , src-show op xs₀) , inj₂ ((r , xs₀) , l′ , proj₁ (proj₂ pr) , refl , e″ , proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* RO) {N} {l′} (λ {b} {g} → cs {b} {g}) le) {l′} {e″} (≼-refl {l′})) y)
            , λ late → ⊥-elim (unpin-src late)
          where
            cs : Cuts.Clear (λ M → TR (Tab* n (wk ρι) s ρ*s sp* M)) (Rel.Bd* RO) N l′
            cs {b} bd = ≺-trans {l′} {l′ ⊕ [ ix 0 ]} {b} (≺-ext l′ []) (cl (src-hang* bd))

            pr = rel-put-pull RO le xs pu (λ {b} {g} → cs {b} {g})
            xs₀ = proj₁ pr

            -- the body shows no row at a source's pin
            unpin-src : ¬ Late′ N′ k
            unpin-src ((e₀ , x₀) , _) = unpin-pin (srcPins N′) (P′ N′) (subst (TR (Pd op N′) k) (tab-func n (flatMap op f s) uρ (lw env) ad {N′} (pd-sub {op} {N′} x₀) (src-show op xs)) x₀) (src-pk← xs)

        pin-pull : PinPull Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) Put′ (Rel.Bd R) sr-bd*
        pin-pull {N} {N′} {l = l} {r*} le x (inj₁ (pu@(_ , _ , refl , _ , yb) , w)) y c c* hc =
          let (x₀ , pu₀) = Steady.pin-pull (Rel.steady R) le (row-pd x w) pu (sr-row yb y) (λ {b} {g} → c {b} {g})
                             (λ {b} {g} → body-clear {N} {r*} (λ {b} {g} → c* {b} {g}) {b} {g}) (λ {b} bd → hc {b} (share-keeps bd)) in
          pd-sub {op} {N} x₀ , inj₁ (pu₀ , _ , x₀)
        pin-pull {N} {N′} {k} {r} {r* = r*} le x (inj₂ ((r′ , xs) , l′ , pu , refl , e″ , yw)) y c c* hc = placed (tab-func n (flatMap op f s) uρ (lw env) ad {N′} (src-show op xs) x)
          where
            ys : TR (Tab* n (wk ρι) s ρ*s sp* N′) l′ (pin r*)
            ys = src-pin yw y

            held-c : Cuts.HeldClear (λ M → TR (Tab* n (wk ρι) s ρ*s sp* M)) (Rel.Bd* RO) N r* l′
            held-c {b} bd = ≺-trans {l′} {l′ ⊕ [ ix 0 ]} {b} (≺-ext l′ []) (hc (src-hang* bd))

            clear-c : Cuts.Clear (λ M → TR (Tab* n (wk ρι) s ρ*s sp* M)) (Rel.Bd* RO) N r*
            clear-c bd = c* (src-hang* bd)

            placed : _≡_ {A = Ev B} (pin r′) (pin r) → TR (P′ N) k (pin r) × Put′ N k (l′ ⊕ [ ix 0 ])
            placed refl =
              let (xs₀ , pu₀) = Steady.pin-pull (Rel.steady RO) le xs pu ys (λ bd → c (src-hang bd)) (λ {b} {g} → clear-c {b} {g}) (λ {b} → held-c {b}) in
              src-show op xs₀ , inj₂ ((r′ , xs₀) , l′ , pu₀ , refl , pin r* , proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* RO) {N} {r*} {l′} (λ {b} {g} → clear-c {b} {g}) (λ {b} → held-c {b}) le {l′} (≼-refl {l′})) ys)

    sr-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (Rel.Bd R N) (sr-bd* N)
    sr-bcorr N = Inter.forget _ _ _ _ _ (sr-bcorr-env N)

    sr-got : ∀ N → Got (P′ N)
    sr-got N = got-ok (3 + N) n (flatMap op f s) {ρ N} (uρ N) p

    sr-pin-in : ∀ {N l r} → TR (P′ N) l (pin r) → T (inside r l)
    sr-pin-in {N} = pin-ok (3 + N) n (flatMap op f s) {ρ N} p

    sr-after : ∀ {N k e} → TR (P′ N) k e → p ≼ k
    sr-after {N} = after-ok (3 + N) n (flatMap op f s) {ρ N} p

    sr-got* : ∀ N → Got (Q′ N)
    sr-got* N = got-ok (3 + N) n (elab _ (flatMap op f s)) {ρ* N} (uρ* N) p*

    sr-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
    sr-pin-in* {N} = pin-ok (3 + N) n (elab _ (flatMap op f s)) {ρ* N} p*

    -- The closer's images lie past the share, two labels up.
    sr-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → p* ≼ φ′ N k
    sr-after-φ {N} {k} x u nl = ≼-trans {p*} {c₃} {φ′ N k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ [])) (Rel.after-φ R (pd-keep {op} {N} x u) u (nl-pd x u nl))

    sr-after* : ∀ {N l e} → TR (Q′ N) l e → p* ≼ l
    sr-after* {N} = after-ok (3 + N) n (elab _ (flatMap op f s)) {ρ* N} p*

    sr-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → p* ≼ r
    sr-pin-after* {N} = pin-after-ok (3 + N) n (elab _ (flatMap op f s)) {ρ* N} p*

    rel′ : Rel Sp P′ Q′ p p*
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = sr-corr ; bk = bk′ ; in-bk = sr-in-bk ; pb-few = sr-pb-few
      ; func = tab-func n (flatMap op f s) uρ (lw env) ad ; func* = tab-func n (elab _ (flatMap op f s)) uρ* (lw* env) ad*
      ; flat = tab-flat n (flatMap op f s) uρ (lw env) ad ; flat* = tab-flat n (elab _ (flatMap op f s)) uρ* (lw* env) ad*
      ; pin-in = sr-pin-in ; pin-in* = sr-pin-in* ; got = sr-got ; got* = sr-got*
      ; after = sr-after ; after* = sr-after* ; after-φ = sr-after-φ ; pin-after* = sr-pin-after*
      ; Bd = Rel.Bd R ; Bd* = sr-bd* ; bounded = sr-bounded ; bounded* = sr-bounded* ; bcorr = sr-bcorr ; across = across-of (λ N → sr-bcorr N) sr-stable ; steady = steady-of sr-stable }
