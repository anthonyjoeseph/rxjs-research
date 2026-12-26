{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN OVER THE LANES' FLATMAP: its record from the lanes'
-- flatMap's, each row re-emitted, its boundaries that flatMap's and the
-- hots' the scan watches.
module simultaneous.CombTab where

open import Data.Bool using (T; true; false; if_then_else_)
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; out; skip; pin; end; _≺_; _≼_)
open import Data.Empty using (⊥; ⊥-elim)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; ⊑-≼; InvAt; ⊕-identityʳ)
open import denotation.Laws.Truth using (past-sub)
open import simultaneous.HorizonConn using (Mark; mark)
open import denotation.Laws.Modulus using (upto; ≼-refl; ≺-irrefl; ≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺; ≺-≼-≺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; off*-mark; nl-ev; Corr; Stable; across-of; Steady; steady-of; PinPull; rel-pull;
  rel-put-pull)
open import simultaneous.TableKit using (TR; Got; M; ends)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts)
open import simultaneous.HorizonCorr using (module Inter; module Wrap; Own; OwnPut; PB; PA)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; got-ok; pin-ok; after-ok; pin-after-ok; _⊕ˡ_; ⊑-⊕ˡ; ⊕-ˡ; asRoot; hang)
open import simultaneous.PosDown using (bh-btw)
open import simultaneous.TableDen using (Aligned; Admits; dbd; tab-func; tab-flat; tab-at; dsettles; drow; w-mono⁼)
open import simultaneous.TableFair using (fair-ord; EnvCut; LinkedOn; linked-on; BdFair; Fair; wcut; seat-of; lv-of) renaming (watch to watch-at)
open import simultaneous.TableEnv using (Heard; RestAt; Out; EnvR; maps; lw; lw*; SameBd; cut-to; cut-from; World; hot-at; HangTo;
  HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.Hung using (hang-lead)
open import simultaneous.TreeBounded using (tree-bounded; flat-bounded; env-elim; env-in)
open import simultaneous.HorizonTree using (bd; EnvB; module FlatW)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ; any-≟)
open import simultaneous.CombCorr using (module CombCorr)
open import simultaneous.CombImage using (module Path; PutC)
open import simultaneous.TableLayers using (tbd; module Layers)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.CombHangs using (module CombHangs)
open import simultaneous.SrcSeen using (SrcSeen; EndSees; fewer)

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
  module CombTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) p c₁
    R = core-rel op Os Ls Lc al lk

    Rs : RestAt (maps env) ρ p p* R
    Rs = core-order op Os Ls Lc al lk

    P′ Q′ : ℕ → _
    P′ = Pd op
    Q′ = λ N → listC (3 + N) n (inner op) (ρ*c N) c₂

    open CombHangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (ιβ*; Stopped; Hang; running; after; view; keeps; watched; live; stop-end; stop-env; past-last; before-last; env-outer; hold-under)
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

    bk′ : ℕ → Pos → List Pos
    bk′ N l = Rel.bk R N (ups 3 l) ++ Rel.bk R N (up l) ++ endsOf (P′ N)

    Late′ : ℕ → Pos → Set
    Late′ = Rel.Late R

    cb-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₂ (φ′ N) (Put′ N) (Late′ N) (Heard ρι ρ* N) (TR (P′ N)) (TR (Q′ N))
    cb-corr N = Last.comb-corr N (core-hears op Os Ls Lc al lk) (Rel.corr R N)

    -- Three labels up undo the re-emit.
    ups-re : ∀ l {a b c} → ups 3 (l ⊕ˡ (a ∷ b ∷ c ∷ [])) ≡ l
    ups-re l = trans (cong (ups 2) (up-⊕ _ _)) (trans (cong (ups 1) (up-⊕ _ _)) (up-⊕ _ _))

    -- A put's preimages are the lanes' flatMap's one mark up.
    cb-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put′ N k l → k ∈ ks
    cb-pb-few N l = proj₁ (Rel.pb-few R N (up l)) , go
      where
        go : ∀ {k} → Put′ N k l → k ∈ proj₁ (Rel.pb-few R N (up l))
        go (l′ , pt , e , _) = proj₂ (Rel.pb-few R N (up l)) (subst (Rel.Put R N _) (sym (trans (cong up e) (up-⊕ l′ _))) pt)

    -- A value's preimage is listed at its re-emit, a mark's one label up,
    -- an end among the ends.
    cb-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    cb-in-bk {N} {k} x u nl = in-if (endAt (P′ N) k) (λ l → k ∈ bk′ N l)
      (λ eq → ∈-++⁺ʳ (Rel.bk R N _) (∈-++⁺ʳ (Rel.bk R N _) (any-≟ eq)))
      (λ _ → own (outAt (P′ N) k))
      where
        at : ∀ {y} → y ≡ Rel.φ R N k → k ∈ Rel.bk R N y
        at eq = subst (λ y → k ∈ Rel.bk R N y) (sym eq) (Rel.in-bk R x u nl)

        own : ∀ b → k ∈ bk′ N (Rel.φ R N k ⊕ˡ Path.tl (rB 1) b)
        own true  = ∈-++⁺ˡ (at (ups-re (Rel.φ R N k)))
        own false = ∈-++⁺ʳ (Rel.bk R N _) (∈-++⁺ˡ (at (up-⊕ (Rel.φ R N k) _)))

    cb-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₂ ≼ φ′ N k
    cb-after-φ {N} {k} x u nl = in-if (endAt (P′ N) k) (λ l → c₂ ≼ l)
      (λ _ → ≼-trans {c₂} {aEnd N} {aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])}
               (≼-trans {c₂} {cA ⊕ [ last ]} {aEnd N} (≼-ˡ c₂ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])) (max-ge (cA ⊕ [ last ]) (Last.lasts N)))
               (≼-ˡ (aEnd N) (ix 1 ∷ ix 0 ∷ last ∷ [])))
      (λ _ → ≼-trans {c₂} {c₁} {Rel.φ R N k ⊕ˡ tail N k} (≺→≼ {c₂} {c₁} (≺-ext c₂ []))
               (≼-trans {c₁} {Rel.φ R N k} {Rel.φ R N k ⊕ˡ tail N k} (Rel.after-φ R x u nl) (≼-ˡ (Rel.φ R N k) (tail N k))))

    -- THE COMBINED SCAN'S HANGS: the scan wraps the lanes' flatMap alone,
    -- re-emitting each of its rows; it keeps the boundaries a plain one
    -- partners, moving no row across one.
    cb-bd* : ℕ → Pos → Tag → Set
    cb-bd* = tbd n (inner op) {ρ*c} uρ*c Dc c₂

    cb-bounded* : Cuts.Bounded (λ N → TR (Q′ N)) cb-bd*
    cb-bounded* = tree-bounded false n (inner op) ρ*c uρ*c Dc c₂ ad₂

    -- THE PLAIN FLATMAP'S HANGS: the lanes' flatMap's, and every hot's in
    -- scope while the flatMap runs, as the scan watches each.
    cb-bd : ℕ → Pos → Tag → Set
    cb-bd = FlatW.FBd (λ N → TR (P op N)) (dbd (lw env)) (Rel.Bd R)

    cb-bounded : Cuts.Bounded (λ N → TR (P′ N)) cb-bd
    cb-bounded = flat-bounded true (lw env) ad (λ N → TR (P op N))
      (λ {N} y → InvAt.world (tab-at n (flatMap op f s) uρ (lw env) ad N) (pd-sub {op} {N} y)) (Rel.bounded R)

    -- The scan's own: the lanes' flatMap's, or a watched hot's.
    Mid : ℕ → Pos → Tag → Set
    Mid N b g = Rel.Bd* R N b g ⊎ (cb-bd* N b g × EnvB ιβ* N b g)

    module IC (N : ℕ) = Inter (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (cb-bd N) (Mid N)
    module IR (N : ℕ) = Inter (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)

    Ended : ℕ → Pos → Set
    Ended = FlatW.Ended (λ M → TR (P op M)) (dbd (lw env)) (Rel.Bd R)

    -- A pair seen as another part's from the flatMap's subscription, whose
    -- elaboration holds the lanes' flatMap's, and cutting every hot alike.
    record FairC (N : ℕ) (z z* : Pos) : Set₁ where
      no-eta-equality ; pattern
      constructor mkFairC
      field
        cut-c  : EnvCut (maps env) ρ N z z*
        fair-c : Fair (maps env) ρ N p p* asRoot z z*

    -- The lanes' flatMap hangs as its tree does.
    Js : SameBd (Rel.Bd* R) (jbd* op)
    Js = core-pin* op Os Ls Lc al lk

    -- Its end's image, an end of its elaboration's.
    img-end : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k end → TR (CoreQ op N) (Rel.φ R N k) end
    img-end {N} {k} x = at (Corr.row→ (Rel.corr R N) x tt)
      where
        at : (Corr.Imaged (Rel.corr R N) k end × ¬ Late′ N k) ⊎ (end ≡ skip × Late′ N k × Corr.PutAt (Rel.corr R N) k) → TR (CoreQ op N) (Rel.φ R N k) end
        at (inj₁ ((e′ , y , m) , _)) = subst (TR (CoreQ op N) (Rel.φ R N k)) (proj₁ m tt) y
        at (inj₂ (() , _))

    -- THE `nothing` FOLLOWS THE LANES' FLATMAP'S END, sent past the three
    -- branches' ends, the lane branch's past the end's image;
    cb-stop-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {z} → Stopped N z → Σ Pos λ k → TR (P′ N) k end × Rel.φ R N k ≺ z
    cb-stop-past N {z} st = let (l , y , lt) = stop-end st in at lt (Corr.shown← (Rel.corr R N) y tt)
      where
        at : ∀ {l} → l ≺ z → (Σ Pos λ k → Σ (Ev B) λ e → l ≡ Rel.φ R N k × TR (P′ N) k e × Unpinned e × ¬ Late′ N k × M e end) → Σ Pos λ k → TR (P′ N) k end × Rel.φ R N k ≺ z
        at lt (k , e , refl , x , u , _ , m) = k , subst (TR (P′ N) k) (ends u m) x , lt

    -- and precedes every watched hang past that image.
    cb-stop-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k b* g*} → TR (P′ N) k end → EnvB ιβ* N b* g* → Rel.φ R N k ≺ hold g* b* → Stopped N (hold g* b*)
    cb-stop-before N {g* = g*} x e lt = stop-env {g = g*} (img-end x) e lt

    -- NO OUTER END THE LANES' FLATMAP'S END READS lies over a boundary past
    -- it: the source's own, a creator for whatever its row leads
    -- (`SrcSeen.bcorr-end`).
    outer-off : ∀ N ⦃ _ : OkAt Sp N ⦄ {k z es} → TR (P′ N) k end → Mark (Rel.Bd* R N) z → Rel.φ R N k ≺ z → Rel.φ R N k ≡ es ⊕ [ sub c₁ ] → ¬ es ⊑ z
    outer-off N {k} {z} {es} x (b , g , bd , mz) lt eq (zs , zeq) = let (x₀ , eo) = SrcSeen.src-end SS N x eq in
      over zs zeq (λ h t → subst (λ m → ¬ (m ⊕ˡ (h ∷ t)) ⊑ z) (sym eo) (seen x₀ mz (Inter.BCorrX.from (fewer (SrcSeen.bcorr-end SS N)) bd) h t))
      where
        SS = core-src op Os Ls Lc al lk
        RO = Out.rel Os

        Sees : Pos → Pos → Set₁
        Sees y y* = (EnvCut (maps env) ρ N y y* × BdFair (maps env) ρ N p p* (TR (P′ N)) (Rel.φ R N) (Late′ N) y y*) × EndSees (maps env) ρ N (TR (listC (3 + N) n s (ρ N) p)) (Rel.φ RO N) y y*

        sees : ∀ {y y*} → TR (listC (3 + N) n s (ρ N) p) k end → Sees y y* → ∀ h t → ¬ (Rel.φ RO N k ⊕ˡ (h ∷ t)) ⊑ y*
        sees x₀ (_ , E) h t = proj₂ (proj₂ (proj₂ (fair-ord (E x₀ (ix 0) [] h t))))

        seen : TR (listC (3 + N) n s (ρ N) p) k end → z ≡ b ⊎ g ≡ held z
             → (Σ Pos λ y → Σ Tag λ g₀ → Rel.Bd R N y g₀ × IR.Between N y b × IR.Placed N y b × Sees y b × IR.TagFromX N Sees g₀ g)
             → ∀ h t → ¬ (Rel.φ RO N k ⊕ˡ (h ∷ t)) ⊑ z
        seen x₀ (inj₁ refl) (_ , _ , _ , _ , _ , E , _)                   = sees x₀ E
        seen x₀ (inj₂ refl) (_ , _ , _ , _ , _ , _ , Inter.both-held _ _ E) = sees x₀ E

        over : ∀ zs → z ≡ es ⊕ zs → (∀ h t → ¬ (es ⊕ˡ (h ∷ t)) ⊑ z) → ⊥
        over []       zq no = ≺-irrefl {es} (≺-trans {es} {es ⊕ [ sub c₁ ]} {es} (≺-ext es []) (subst₂ _≺_ eq (trans zq (⊕-identityʳ es)) lt))
        over (h ∷ t)  zq no = no h t ([] , trans zq (trans (⊕-ˡ es (h ∷ t)) (sym (⊕-identityʳ (es ⊕ˡ (h ∷ t))))))

    -- THE SCAN'S END AND THE LANES' FLATMAP'S lie on one side of every
    -- boundary of the scan's, and of what it waits on.
    cb-end-moved : ∀ N ⦃ _ : OkAt Sp N ⦄ {k z} → TR (P′ N) k end → ¬ Rel.φ R N k ⊑ z → Mark (Mid N) z
                 → (Rel.φ R N k ≺ z → (aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])) ≺ z) × ((aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])) ≺ z → Rel.φ R N k ≺ z)
    cb-end-moved N {k} {z} x off mk =
        (λ lt → past-last (img-end x) lt off (outers mk lt) (ix 1 ∷ ix 0 ∷ last ∷ []))
      , (λ lt → ≼-≺-≺ {Rel.φ R N k} {aEnd N} {z} (before-last (img-end x)) (≼-≺-≺ {aEnd N} {aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])} {z} (≼-ˡ (aEnd N) (ix 1 ∷ ix 0 ∷ last ∷ [])) lt))
      where
        outers : Mark (Mid N) z → Rel.φ R N k ≺ z → ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → Rel.φ R N k ≡ es ⊕ [ sub c₁ ] → ¬ es ⊑ z
        outers (b , g , inj₁ y , mz)              lt ms eq = outer-off N x (b , g , y , mz) lt eq
        outers (b , g , inj₂ (_ , e) , inj₁ refl) _  ms _  = env-outer ms e
        outers (b , g , inj₂ (_ , e) , inj₂ refl) _  ms _  = λ le → env-outer ms e (⊑-trans le (hold-under g e))

    fairC : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ {X : Set} (i : X ∈ Γ) → hang (maps env i N) z z* → FairC N z z*
    fairC {N} i h = mkFairC (wcut (seat-of lk N) i h) (watch-at (seat-of lk N) i h)

    -- ANOTHER PART'S PAIR CUTS THE LANES' FLATMAP ALIKE, its rows and its
    -- placements (`RestAt.twin`, `RestAt.put-to`, `RestAt.put-from`).
    fair-btw : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairC N z z* → IC.Between N z z*
    fair-btw {N} (mkFairC _ F) (e , x , un , nl) = bh-btw (RestAt.twin Rs N F x un nl)

    -- No subscription reaches a hot's hang (`hang-lead`).
    hang-pa : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ {X : Set} (i : X ∈ Γ) → hang (maps env i N) z z* → IC.PutAfter N z z*
    hang-pa {N} {z} {z*} i h ((_ , x) , pt) lt = [ proj₁ , ⊥-elim ]′ (RestAt.put-from Rs N far (cut-from (maps env) ρ N (wcut (seat-of lk N) i h)) (watch-at (seat-of lk N) i h) x pt lt)
      where
        far : ¬ World ρ N p z
        far w = hang-lead env ad N i h (w-mono⁼ (hot-at ρ (λ j r → drow (lw env) j r)) w) (⊑-refl z)

    fair-pb : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairC N z z* → IC.PutBefore N z z*
    fair-pb {N} (mkFairC ec F) ((_ , x) , pt) lt = proj₁ (RestAt.put-to Rs N (cut-to (maps env) ρ N ec) F x pt lt)

    hang-pw : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ {X : Set} (i : X ∈ Γ) → hang (maps env i N) z z* → IC.Placed N z z*
    hang-pw i h = fair-pb (fairC i h) , hang-pa i h

    hang-to : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ {X : Set} (i : X ∈ Γ) → HangTo (hang (maps env i N)) g g* → HangTo (FairC N) g g*
    hang-to i plain-free     = plain-free
    hang-to i (both-held fa) = both-held (fairC i fa)

    hang-from : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ {X : Set} (i : X ∈ Γ) → HangFrom (hang (maps env i N)) g g* → HangFrom (FairC N) g g*
    hang-from i elab-free      = elab-free
    hang-from i (both-held fa) = both-held (fairC i fa)

    tag-hang : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ → HangTo (FairC N) g g* → IC.TagTo N g g*
    tag-hang plain-free     = IC.plain-free
    tag-hang (both-held fc) = IC.both-held (fair-btw fc)

    tag-hang← : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ → HangFrom (FairC N) g g* → IC.TagFrom N g g*
    tag-hang← elab-free      = IC.elab-free
    tag-hang← (both-held fc) = IC.both-held (fair-btw fc)

    -- A watched hang holds before itself, a plain one too.
    env-held* : ∀ {N b q} → EnvB ιβ* N b (held q) → q ≺ b
    env-held* = env-elim ιβ* (λ i bi → Cuts.Settles.held-in (dsettles (lw* env) (ρι (∈-map⁺ AIE i))) bi)

    env-held : ∀ {N b q} → EnvB (dbd (lw env)) N b (held q) → q ≺ b
    env-held = env-elim (dbd (lw env)) (λ i bi → Cuts.Settles.held-in (dsettles (lw env) i) bi)

    -- The lanes' flatMap's end, its own row.
    end-own : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k end → Own (TR (P′ N)) (Late′ N) k
    end-own {N} x = end , x , tt , nl-ev (Rel.corr R N) x (λ ())

    -- THE SCAN WATCHES A HOT'S IMAGE WHILE THE FLATMAP RUNS: a stop before
    -- the image's hold is the lanes' flatMap's end before it, so the plain
    -- end before the partner's hold.
    cb-in : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g b* g*} → EnvB ιβ* N b* g* → FairC N b b* → HangTo (FairC N) g g* → ¬ Ended N (hold g b) → cb-bd* N b* g*
    cb-in N {b} {g} {b*} {g*} e fc tg ne = watched {g = g*} e (λ st → ne (ended tg (cb-stop-past N st)))
      where
        ended : HangTo (FairC N) g g* → (Σ Pos λ k → TR (P′ N) k end × Rel.φ R N k ≺ hold g* b*) → Ended N (hold g b)
        ended plain-free (k , x , lt) = k , pd-sub {op} {N} x , proj₂ (fair-btw fc (end-own x)) (img-b g* e lt)
          where
            img-b : ∀ g′ → EnvB ιβ* N b* g′ → Rel.φ R N k ≺ hold g′ b* → Rel.φ R N k ≺ b*
            img-b free     _  l = l
            img-b (held q) e′ l = ≺-trans {Rel.φ R N k} {q} {b*} l (env-held* e′)
        ended (both-held fq) (k , x , lt) = k , pd-sub {op} {N} x , proj₂ (fair-btw fq (end-own x)) lt

    -- A hang the scan watches is partnered before the plain flatMap ends:
    -- an end before the partner's hold has its image before the hang's,
    -- so the scan stopped before it.
    cb-unended : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g b* g*} → EnvB (dbd (lw env)) N b g → cb-bd* N b* g* → EnvB ιβ* N b* g* → FairC N b b* → HangFrom (FairC N) g g* → ¬ Ended N (hold g b)
    cb-unended N {b} {g} {b*} {g*} pe y e fc tg (k , x , lt) = live y e (cb-stop-before N {b* = b*} {g* = g*} x′ e (img tg))
      where
        x′ : TR (P′ N) k end
        x′ = pd-keep {op} {N} x tt

        plain-b : ∀ g′ → EnvB (dbd (lw env)) N b g′ → k ≺ hold g′ b → k ≺ b
        plain-b free     _   l = l
        plain-b (held q) pe′ l = ≺-trans {k} {q} {b} l (env-held pe′)

        img : HangFrom (FairC N) g g* → Rel.φ R N k ≺ hold g* b*
        img elab-free      = proj₁ (fair-btw fc (end-own x′)) (plain-b g pe lt)
        img (both-held fq) = proj₁ (fair-btw fq (end-own x′)) lt

    -- A WATCHED HOT'S HANG, before the flatMap ends, is partnered by its
    -- image's (`hangs→`), the scan's.
    cb-watch→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → EnvB (dbd (lw env)) N b g → ¬ Ended N (hold g b)
              → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.Placed N b b* × IC.TagTo N g g*
    cb-watch→ N {b} {g} e ne = env-elim (dbd (lw env)) go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → dbd (lw env) i N b g
           → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.Placed N b b* × IC.TagTo N g g*
        go i x = pick (hangs→ env i N (lv-of lk N) x)
          where
            pick : (Σ Pos λ b* → Σ Tag λ g* → ιβ* i N b* g* × hang (maps env i N) b b* × HangTo (hang (maps env i N)) g g*)
                 → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.Placed N b b* × IC.TagTo N g g*
            pick (b* , g* , y , fa , tg) =
              b* , g* , (cb-in N (env-in ιβ* i y) (fairC i fa) (hang-to i tg) ne , env-in ιβ* i y) , fair-btw (fairC i fa) , hang-pw i fa , tag-hang (hang-to i tg)

    -- A hang the scan watches is partnered by its plain hot's (`hangs←`),
    -- before the plain flatMap ends.
    cb-watch← : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → cb-bd* N b* g* → EnvB ιβ* N b* g*
              → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.Placed N b b* × IC.TagFrom N g g*
    cb-watch← N {b*} {g*} y e = env-elim ιβ* go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b* g*
           → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.Placed N b b* × IC.TagFrom N g g*
        go i y′ = pick (hangs← env i N (lv-of lk N) y′)
          where
            pick : (Σ Pos λ b → Σ Tag λ g → dbd (lw env) i N b g × hang (maps env i N) b b* × HangFrom (hang (maps env i N)) g g*)
                 → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.Placed N b b* × IC.TagFrom N g g*
            pick (b , g , x , fa , tg) =
              b , g , FlatW.watchB (env-in (dbd (lw env)) i x) (cb-unended N (env-in (dbd (lw env)) i x) y e (fairC i fa) (hang-from i tg)) , fair-btw (fairC i fa) , hang-pw i fa , tag-hang← (hang-from i tg)

    -- No row of the lanes' flatMap's lies over a watched hang: its plain
    -- partner, another part's, is ordered against the row as the image is
    -- (`RestAt.twin`).
    cb-watch-under : ∀ {N k b g} ⦃ _ : OkAt Sp N ⦄ → Own (TR (P′ N)) (Late′ N) k → EnvB ιβ* N b g → ¬ Rel.φ R N k ⊑ b
    cb-watch-under {N} {k} {b} {g} (_ , x , u , nl) e = env-elim ιβ* go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b g → ¬ Rel.φ R N k ⊑ b
        go i y = proj₂ (proj₂ (proj₂ (RestAt.twin Rs N (FairC.fair-c (fairC i (proj₁ (proj₂ (proj₂ (proj₂ (hangs← env i N (lv-of lk N) y))))))) x u nl)))

    -- A non-end row's image lies under the lanes' flatMap's.
    φ′-re : ∀ {N k} → endAt (P′ N) k ≡ false → φ′ N k ≡ Rel.φ R N k ⊕ˡ tail N k
    φ′-re {N} {k} eq = cong (λ b → if b then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R N k ⊕ˡ tail N k) eq

    -- The end's is the scan's.
    φ′-end : ∀ {N k} → endAt (P′ N) k ≡ true → φ′ N k ≡ aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
    φ′-end {N} {k} eq = cong (λ b → if b then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R N k ⊕ˡ tail N k) eq

    -- A row's image moves across no boundary of the scan's, nor what one
    -- waits on: a re-emit stays under the image, which lies over none.
    moved-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k z} → Own (TR (P′ N)) (Late′ N) k → Mark (Mid N) z
             → (Rel.φ R N k ≺ z → φ′ N k ≺ z) × (φ′ N k ≺ z → Rel.φ R N k ≺ z)
    moved-at N {k} {z} o mk = go (endAt (P′ N) k) refl
      where
        offOf : Mark (Mid N) z → ¬ Rel.φ R N k ⊑ z
        offOf (b , g , inj₁ bd* , eq)          = off*-mark R o (b , g , bd* , eq)
        offOf (b , g , inj₂ (_ , e) , inj₁ refl) = cb-watch-under o e
        offOf (b , g , inj₂ (w , e) , inj₂ refl) = λ h → cb-watch-under o e (⊑-trans h (Cuts.Bounded.held-under cb-bounded* w))

        off : ¬ Rel.φ R N k ⊑ z
        off = offOf mk

        go : ∀ c → endAt (P′ N) k ≡ c → (Rel.φ R N k ≺ z → φ′ N k ≺ z) × (φ′ N k ≺ z → Rel.φ R N k ≺ z)
        ended : endAt (P′ N) k ≡ true → TR (P′ N) k end
        ended = endAt-E (P′ N)

        go true  en = subst (λ v → (Rel.φ R N k ≺ z → v ≺ z) × (v ≺ z → Rel.φ R N k ≺ z)) (sym (φ′-end en)) (cb-end-moved N (ended en) off mk)
        go false ne = subst (λ v → (Rel.φ R N k ≺ z → v ≺ z) × (v ≺ z → Rel.φ R N k ≺ z)) (sym (φ′-re ne))
          ( (λ lt → past-sub {Rel.φ R N k} {Rel.φ R N k} {z} {Rel.φ R N k ⊕ˡ tail N k} (⊑-refl (Rel.φ R N k)) lt off (⊑-⊕ˡ (Rel.φ R N k) (tail N k)))
          , (λ lt → ≼-≺-≺ {Rel.φ R N k} {Rel.φ R N k ⊕ˡ tail N k} {z} (≼-ˡ (Rel.φ R N k) (tail N k)) lt))

    cb-moved : ∀ N ⦃ _ : OkAt Sp N ⦄ {k b g} → Own (TR (P′ N)) (Late′ N) k → Mid N b g → (Rel.φ R N k ≺ b → φ′ N k ≺ b) × (φ′ N k ≺ b → Rel.φ R N k ≺ b)
    cb-moved N o m = moved-at N o (mark m)

    cb-moved-q : ∀ N ⦃ _ : OkAt Sp N ⦄ {k b q} → Own (TR (P′ N)) (Late′ N) k → Mid N b (held q) → (Rel.φ R N k ≺ q → φ′ N k ≺ q) × (φ′ N k ≺ q → Rel.φ R N k ≺ q)
    cb-moved-q N o m = moved-at N o (_ , _ , m , inj₂ refl)

    -- The lanes' flatMap's pairs are the scan's own.
    tag-to : ∀ {N g g*} → IR.TagTo N g g* → IC.TagTo N g g*
    tag-to IR.plain-free        = IC.plain-free
    tag-to (IR.both-held btw)   = IC.both-held btw

    tag-from : ∀ {N g g*} → IR.TagFrom N g g* → IC.TagFrom N g g*
    tag-from IR.elab-free       = IC.elab-free
    tag-from (IR.both-held btw) = IC.both-held btw

    cb-mid : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (cb-bd N) (Mid N)
    cb-mid N = record { to = to ; from = from }
      where
        to : ∀ {b g} → cb-bd N b g → Σ Pos λ b* → Σ Tag λ g* → Mid N b* g* × IC.Between N b b* × IC.Placed N b b* × IC.TagTo N g g*
        to (FlatW.ownB x) = let (b* , g* , y , btw , pa , tg) = Inter.BCorr.to (Rel.bcorr R N) x in b* , g* , inj₁ y , btw , pa , tag-to tg
        to (FlatW.watchB e ne) = let (b* , g* , y , btw , pa , tg) = cb-watch→ N e ne in b* , g* , inj₂ y , btw , pa , tg

        from : ∀ {b* g*} → Mid N b* g* → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.Placed N b b* × IC.TagFrom N g g*
        from (inj₁ y) = let (b , g , x , btw , pb , tg) = Inter.BCorr.from (Rel.bcorr R N) y in b , g , FlatW.ownB x , btw , pb , tag-from tg
        from (inj₂ (y , e)) = cb-watch← N y e

    -- A placement before a boundary lies past the lanes' flatMap's,
    -- which it marks: that lies before the boundary too.
    -- A placement before a boundary of the scan's lies over none, so its
    -- mark lies before it too: a watched hang's plain partner,
    -- another part's, is ordered against the placement (`hang-pa`), so
    -- lies past it, its image not under it (`RestAt.put-to`).
    cb-putw : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g* z z*} → Mid N b* g* → z* ⊑ b* → PB (OwnPut (TR (P′ N)) (Rel.Put R N)) z z* → PB (OwnPut (TR (P′ N)) (Put′ N)) z z*
    cb-putw N {b*} {g*} {z} {z*} m zb pb {k} {l} ((e , x) , l′ , pt , eq , _ , y) kb = past eq
      where
        lz : l′ ≺ z*
        lz = pb ((e , x) , pt) kb

        lt : l′ ≺ b*
        lt = ≺-≼-≺ {l′} {z*} {b*} lz (⊑-≼ zb)

        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b* g* → ¬ l′ ⊑ b*
        go i y = far (hangs← env i N (lv-of lk N) y)
          where
            far : (Σ Pos λ b₀ → Σ Tag λ g₀ → dbd (lw env) i N b₀ g₀ × hang (maps env i N) b₀ b* × HangFrom (hang (maps env i N)) g₀ g*)
                → ¬ l′ ⊑ b*
            far (_ , _ , _ , fa , _) =
              let mkFairC ec F = fairC i fa in
              proj₂ (RestAt.put-to Rs N (cut-to (maps env) ρ N ec) F x pt (hang-pa i fa ((_ , x) , pt) lt))

        off : Mid N b* g* → ¬ l′ ⊑ b*
        off (inj₁ bd*)     = Cuts.Bounded.gap (Rel.bounded* R) bd* y
        off (inj₂ (_ , w)) = env-elim ιβ* go w

        past : l ≡ l′ ⊕ [ ix 0 ] → l ≺ z*
        past refl = past-sub {l′} {l′} {z*} {l′ ⊕ [ ix 0 ]} (⊑-refl l′) lz (λ le → off m (⊑-trans le zb)) ([ ix 0 ] , refl)

    -- What a boundary of the scan's waits on, it lies under.
    mid-under : ∀ N {b* q*} → Mid N b* (held q*) → q* ⊑ b*
    mid-under N (inj₁ y)       = Cuts.Bounded.held-under (Rel.bounded* R) y
    mid-under N (inj₂ (w , _)) = Cuts.Bounded.held-under cb-bounded* w

    cb-putw← : ∀ N {b b*} → PA (OwnPut (TR (P′ N)) (Rel.Put R N)) b b* → PA (OwnPut (TR (P′ N)) (Put′ N)) b b*
    cb-putw← N {b* = b*} pa (x , l′ , pt , refl , _) lz =
      pa (x , pt) (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {b*} (≺-ext l′ []) lz)

    -- Every boundary of the lanes' flatMap's is the scan's (`keeps`), and
    -- the scan's are those and the hots' it watches (`view`).
    cb-keeps : ∀ N {b* g*} → Mid N b* g* → cb-bd* N b* g*
    cb-keeps N (inj₁ y)       = keeps (SameBd.to Js y)
    cb-keeps N (inj₂ (y , _)) = y

    cb-only : ∀ N {b g} → cb-bd* N b g → Mid N b g
    cb-only N {b} {g} y = mid (view y)
      where
        mid : Hang N b g → Mid N b g
        mid (running (inj₁ x) _) = inj₁ (SameBd.from Js x)
        mid (running (inj₂ e) _) = inj₂ (y , e)
        mid (after x _)          = inj₁ (SameBd.from Js x)

    -- WHAT LIES BEFORE THE SCAN'S BOUNDARIES lies before the lanes'
    -- flatMap's, being among them.
    own-clear : ∀ {N l m} → l ≼ m → Cuts.Clear (λ M → TR (Q′ M)) cb-bd* N m → Cuts.Clear (λ M → TR (CoreQ op M)) (Rel.Bd* R) N l
    own-clear {N} {l} {m} le cl {b} y = ≼-≺-≺ {l} {m} {b} le (cl (cb-keeps N (inj₁ y)))

    -- A row's image is at or past the lanes' flatMap's.
    φ-φ′ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Rel.φ R N k ≼ φ′ N k
    φ-φ′ {N} {k} x = go (endAt (P′ N) k) refl
      where
        go : ∀ c → endAt (P′ N) k ≡ c → Rel.φ R N k ≼ φ′ N k
        go false ne = subst (Rel.φ R N k ≼_) (sym (φ′-re ne)) (≼-ˡ (Rel.φ R N k) (tail N k))
        go true  en = subst (Rel.φ R N k ≼_) (sym (φ′-end en))
          (≼-trans {Rel.φ R N k} {aEnd N} {aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])} (before-last (img-end (endAt-E (P′ N) en))) (≼-ˡ (aEnd N) (ix 1 ∷ ix 0 ∷ last ∷ [])))

    -- A row that is no value is read as none.
    outAt-f : ∀ {M k e} → TR (P′ M) k e → (∀ {a} → ¬ e ≡ out a) → outAt (P′ M) k ≡ false
    outAt-f {M} {k} {e} y no = at (outAt (P′ M) k) refl
      where
        at : ∀ c → outAt (P′ M) k ≡ c → c ≡ false
        at false _ = refl
        at true  o = let (_ , y′) = outAt-E (P′ M) o in ⊥-elim (no (Rel.func R {M} y y′))

    -- A ROW SHARED BY TWO CUTS, imaged alike by the lanes' flatMap and
    -- before the shallower's boundaries, is imaged alike by the scan: its
    -- end is a row of both cuts, and a run ends once.
    img-same : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N) k e → TR (P′ N′) k e → Rel.φ R N k ≡ Rel.φ R N′ k
             → Cuts.Clear (λ M → TR (Q′ M)) cb-bd* N (φ′ N′ k) → φ′ N k ≡ φ′ N′ k
    img-same {N} {N′} {k} {e} le x₀ x eq cl = go e x₀ x (endAt (P′ N) k) refl (endAt (P′ N′) k) refl
      where
        image : ∀ {M} ⦃ _ : OkAt Sp M ⦄ → TR (P′ M) k end → TR (Q′ M) (φ′ M k) end
        image {M} y = at (Corr.row→ (cb-corr M) y tt)
          where
            at : (Corr.Imaged (cb-corr M) k end × ¬ Late′ M k) ⊎ (end ≡ skip × Late′ M k × Corr.PutAt (cb-corr M) k) → TR (Q′ M) (φ′ M k) end
            at (inj₁ ((_ , z , m) , _)) = subst (TR (Q′ M) (φ′ M k)) (proj₁ m tt) z
            at (inj₂ (() , _))

        ended : TR (P′ N) k end → TR (P′ N′) k end → φ′ N k ≡ φ′ N′ k
        ended y y′ = end-uniq (tab-at n (inner op) uρ*c Dc ad₂ N) (image y)
          (proj₂ (upto (Cuts.Bounded.fwd cb-bounded* {N} {φ′ N′ k} (λ {b} {g} → cl {b} {g}) le) {φ′ N′ k} {end} (≼-refl {φ′ N′ k})) (image y′))

        outs : ∀ e → TR (P′ N) k e → TR (P′ N′) k e → outAt (P′ N) k ≡ outAt (P′ N′) k
        outs (out _) y y′ = trans (outAt-t y) (sym (outAt-t y′))
        outs skip    y y′ = trans (outAt-f y λ ()) (sym (outAt-f y′ λ ()))
        outs end     y y′ = trans (outAt-f y λ ()) (sym (outAt-f y′ λ ()))
        outs (pin _) y y′ = trans (outAt-f y λ ()) (sym (outAt-f y′ λ ()))

        go : ∀ e → TR (P′ N) k e → TR (P′ N′) k e → ∀ c → endAt (P′ N) k ≡ c → ∀ c′ → endAt (P′ N′) k ≡ c′ → φ′ N k ≡ φ′ N′ k
        go e y y′ true  en _     _   = ended (endAt-E (P′ N) en) (subst (TR (P′ N′) k) (Rel.func R y (endAt-E (P′ N) en)) y′)
        go e y y′ false _  true  en′ = ended (subst (TR (P′ N) k) (Rel.func R y′ (endAt-E (P′ N′) en′)) y) (endAt-E (P′ N′) en′)
        go e y y′ false ne false ne′ = trans (φ′-re ne) (trans (cong₂ (λ l b → l ⊕ˡ Path.tl (rB 1) b) eq (outs e y y′)) (sym (φ′-re ne′)))

    cb-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ cb-bd cb-bd*
    cb-stable = record { pull = pull ; put-pull = put-pull ; pin-pull = pin-pull }
      where
        pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Unpinned e → ¬ Late′ N′ k
             → Cuts.Clear (λ M → TR (Q′ M)) cb-bd* N (φ′ N′ k) → TR (P′ N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
        pull {N} {N′} {k} le x un nl cl = let (x₀ , nl₀ , eq , _) = rel-pull R le x un nl (λ {b} {g} → own-clear {N} {Rel.φ R N′ k} {φ′ N′ k} (φ-φ′ {N′} {k} x) (λ {b} {g} → cl {b} {g}) {b} {g}) in x₀ , nl₀ , img-same le x₀ x eq (λ {b} {g} → cl {b} {g})

        put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Put′ N′ k l → Cuts.Clear (λ M → TR (Q′ M)) cb-bd* N l
                 → Σ (Ev B) (TR (P′ N) k) × Put′ N k l × (Late′ N′ k → Late′ N k)
        put-pull {N} {N′} {k} le x (l′ , pt , refl , e″ , y) cl = placed (λ {b} {g} → own-clear {N} {l′} {l′ ⊕ [ ix 0 ]} (≼-ˡ l′ (ix 0 ∷ [])) (λ {b} {g} → cl {b} {g}) {b} {g})
          where
            placed : Cuts.Clear (λ M → TR (CoreQ op M)) (Rel.Bd* R) N l′ → Σ (Ev B) (TR (P′ N) k) × Put′ N k (l′ ⊕ [ ix 0 ]) × (Late′ N′ k → Late′ N k)
            placed c = let (x₀ , pt₀ , _ , lt) = rel-put-pull R le x pt (λ {b} {g} → c {b} {g}) in
              (_ , x₀) , (l′ , pt₀ , refl , e″ , proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* R) {N} {l′} (λ {b} {g} → c {b} {g}) le) {l′} {e″} (≼-refl {l′})) y) , lt

        pin-pull : PinPull Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) Put′ cb-bd cb-bd*
        pin-pull {N} {N′} {k} {r} {_} {r*} le x (l′ , pt , refl , _ , y) z c c* hc = placed (Last.pin-at N′ y z)
          where
            held-c : Cuts.HeldClear (λ M → TR (CoreQ op M)) (Rel.Bd* R) N r* l′
            held-c {b} bd = ≺-trans {l′} {l′ ⊕ [ ix 0 ]} {b} (≺-ext l′ []) (hc (cb-keeps N (inj₁ bd)))

            clear-r : Cuts.Clear (λ M → TR (CoreQ op M)) (Rel.Bd* R) N r*
            clear-r {b} {g} = own-clear {N} {r*} {r*} (≼-refl {r*}) (λ {b} {g} → c* {b} {g}) {b} {g}

            placed : TR (CoreQ op N′) l′ (pin r*) → TR (P′ N) k (pin r) × Put′ N k (l′ ⊕ [ ix 0 ])
            placed y′ = let (x₀ , pt₀) = Steady.pin-pull (Rel.steady R) le x pt y′ (λ bd → c (FlatW.ownB bd)) (λ {b} {g} → clear-r {b} {g}) (λ {b} → held-c {b}) in
              x₀ , l′ , pt₀ , refl , pin r* , proj₂ (Cuts.Bounded.fwd-pin (Rel.bounded* R) {N} {r*} {l′} (λ {b} {g} → clear-r {b} {g}) (λ {b} → held-c {b}) le {l′} (≼-refl {l′})) y′

    cb-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (cb-bd N) (cb-bd* N)
    cb-bcorr N = Wrap.corr (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (φ′ N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (OwnPut (TR (P′ N)) (Put′ N))
      (cb-bd N) (Mid N) (cb-bd* N) (cb-mid N)
      (λ _ m _ → cb-keeps N m) (λ {b} {g} y → g , cb-only N y , inj₁ refl) (λ {k} {b} {g} → cb-moved N {k} {b} {g}) (λ {k} {b} {q} → cb-moved-q N {k} {b} {q}) (λ {b} {b*} m (pb , pa) → cb-putw N m (⊑-refl b*) pb , cb-putw← N pa)

    cb-got* : ∀ N → Got (Q′ N)
    cb-got* N = got-ok (3 + N) n (inner op) {ρ*c N} (uρ*c N) c₂

    cb-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
    cb-pin-in* {N} = pin-ok (3 + N) n (inner op) {ρ*c N} c₂

    cb-after* : ∀ {N l e} → TR (Q′ N) l e → c₂ ≼ l
    cb-after* {N} = after-ok (3 + N) n (inner op) {ρ*c N} c₂

    cb-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₂ ≼ r
    cb-pin-after* {N} = pin-after-ok (3 + N) n (inner op) {ρ*c N} c₂

    rel′ : Rel Sp P′ Q′ p c₂
    rel′ = record
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = cb-corr ; bk = bk′ ; in-bk = cb-in-bk ; pb-few = cb-pb-few
      ; func = Rel.func R ; func* = tab-func n (inner op) uρ*c Dc ad₂ ; flat = Rel.flat R ; flat* = tab-flat n (inner op) uρ*c Dc ad₂
      ; pin-in = Rel.pin-in R ; pin-in* = cb-pin-in* ; got = Rel.got R ; got* = cb-got*
      ; after = Rel.after R ; after* = cb-after* ; after-φ = cb-after-φ ; pin-after* = cb-pin-after*
      ; Bd = cb-bd ; Bd* = cb-bd* ; bounded = cb-bounded ; bounded* = cb-bounded* ; bcorr = cb-bcorr ; across = across-of cb-bcorr cb-stable ; steady = steady-of cb-stable }

