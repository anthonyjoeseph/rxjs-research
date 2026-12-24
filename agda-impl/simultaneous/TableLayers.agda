{-# OPTIONS --guardedness #-}

-- THE FLATMAP'S OUTER LAYERS: the lanes' flatMap's record carried out
-- through the combined scan, the closer and the share to the flatMap's
-- elaboration; the flatMap's parts, its source's and lanes' records.
module simultaneous.TableLayers where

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
open import Function using (Equivalence)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap; of; connect)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; _<ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; Unpinned; pin; skip; end; _≺_; _≼_; module TakeWhile)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-refl; InvAt)
open import denotation.Laws.Truth using (past-sub; instant-⊕)
open import simultaneous.HorizonConn using (Mark; mark)
open import denotation.Laws.Modulus using (≼-trans; ≺→≼; ≺-ext; ≺-trans; ≼-≺-≺)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; rows; ends)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Same; Rel; off*-mark; nl-ev; Corr; Across; Stable; across-of; module Across; Steady; steady-of)
open import simultaneous.TableKit using (TR; Got)
open import simultaneous.Horizon using (Tag; free; held; hold; module Cuts; module ConnBd)
open import simultaneous.HorizonCorr using (module Inter; module Wrap; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; wk; got-ok; pin-ok; after-ok; pin-after-ok; Tab; Tab*; _⊕ˡ_; ⊑-⊕ˡ; linked-r*; ns-[]; twin-sym)
open import simultaneous.TableDen using (Aligned; aligned-r*; Admits; DenOf; den-cons; dbd; tab-func; tab-flat; tab-at; dsettles)
open import simultaneous.TableFair using (LinkedOn; linked-on; BdFair; Fair)
open import simultaneous.TableEnv using (RestAt; Out; EnvR; maps; lw; lw*; hot-coh; env-wk; env-wk-eq; EnvEq; Full; Coh; SameBd; sameBd; EnvCut; FairAll; HangTo; HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.TreeBounded using (listHot; tree-bounded; flat-bounded; env-elim; env-in)
open import simultaneous.HorizonTree using (bd; BdEnv; EnvB; module FlatW; bodyρ; bodyU; Cut)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; each; laneˢ; closer; combined; trackers; fed; watch; going; Input)

open import simultaneous.TableFlat using (module Flat; in-if; max-ge; ≼-ˡ; any-≟)
open import simultaneous.LayerGrow using (corr-grow; conn-in; conn-out; borrow; Borrow; PlacedRow; MarkEv)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (Live)
open import simultaneous.TableJoin using (module Joiners)
open import simultaneous.TableCoh using (module Two)

-- A tree's hangs under a scope whose environment is a `DenOf`.  A table
-- states its hangs through this, so the environment is a variable
-- substituted at a use: spelled, `dbd` of a definition is η-expanded, and
-- two hangs that differ only so are compared by unfolding the whole tree.
tbd : ∀ {Γ X} n (o : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) → ℕ → Pos → Tag → Set
tbd n o {ρ} uρ D q = bd n o ρ uρ (dbd D) q

-- A connect's body's hangs are the connect's, the body met at any scope
-- equal to the one the connect lists it under.  The trees are read off the
-- connect, never spelled, so they are the connect's own terms.
close-bd : ∀ {Γ X Y} n {s : Obs Timeline Γ X} {b : Obs Timeline (X ∷ Γ) Y} {o : Obs Timeline Γ Y} → o ≡ connect s b
         → {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) (a : Admits D q)
         → {ρc : ℕ → All Tb.Listed (X ∷ Γ)} {uρc : ∀ N → UncutEnv (ρc N)} {Dc : DenOf ρc} {qc : Pos}
         → _≡_ {A = Σ (ℕ → All Tb.Listed (X ∷ Γ)) λ ρ → (∀ N → UncutEnv (ρ N)) × BdEnv (X ∷ Γ) × Pos}
             (ρc , uρc , dbd Dc , qc) (bodyρ n s uρ q , bodyU n s uρ q , dbd (den-cons (listHot false n s uρ D q a)) , q ⊕ [ ix 0 ])
         → ∀ {N b′ g} → tbd n b uρc Dc qc N b′ g → tbd n o uρ D q N b′ g
close-bd n refl uρ D q a refl x = ConnBd.bodyB x

module Layers {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (flat-core; flat-order; flat-core-pin)

  ----------------------------------------------------------------------
  -- The scan's three branches, under its concat's first lane: the
  -- outer, the lanes and the closer, each read at `rB`.
  cA : Pos
  cA = c₂ ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])

  rB : ℕ → Pos
  rB i = cA ⊕ˡ (ix i ∷ ix 1 ∷ [])

  -- The scan's lane branch re-emitting a row of the lanes' flatMap.
  reEmit : Pos → Pos
  reEmit l = l ⊕ˡ (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ [])

  -- The hots in scope's elaborated hangs, through the renaming.
  ιβ* : BdEnv Γ
  ιβ* i = dbd (lw* env) (ρι (∈-map⁺ AIE i))

  -- THE LANES' FLATMAP'S RECORD, sealed: the layers read it through its
  -- facts alone, so no conversion ever unfolds the joiners' bodies.
  opaque
    core-rel : ∀ op → Core op
    core-rel = flat-core

  -- THE LANES' FLATMAP'S ORDER FACTS, anchored at the flatMap's
  -- subscription, and its boundaries, the joiner's tree's.
  opaque
    unfolding core-rel

    core-order : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → RestAt (maps env) ρ p p* (core-rel op Os Ls Lc al lk)
    core-order op = flat-order op

    core-pin : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → SameBd (Rel.Bd (core-rel op Os Ls Lc al lk)) (jbd op)
    core-pin op = flat-core-pin op

    core-rel-≡ : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) → core-rel op Os Ls Lc al lk ≡ flat-core op Os Ls Lc al lk
    core-rel-≡ op Os Ls Lc al lk = refl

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

    readEnd : Pos → List Pos → List Pos
    readEnd r = L.map (λ e → if r <ᵖ e then e ⊕ [ sub r ] else r ⊕ [ last ])

    core-hot : ℕ → Tb.Listed (IE B)
    core-hot N = hotOf (proj₁ (listC-ok (3 + N) n (core op) {ρ*c N} (uρ*c N) c₁))

    -- The last of the branches' ends, as the merge over them ends.
    aEnds : ℕ → List Pos
    aEnds N = readEnd (rB 0) (ends (rows (sh-tab N))) ++ readEnd (rB 1) (ends (rows (core-hot N)))
              ++ readEnd (rB 2) (ends (rows (cl-tab N)))

    aEnd : ℕ → Pos
    aEnd N = L.foldr (λ x y → if x <ᵖ y then y else x) (cA ⊕ [ last ]) (aEnds N)

    φ′ : ℕ → Pos → Pos
    φ′ N k = if endAt (P′ N) k then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else reEmit (Rel.φ R N k)

    Put′ : ℕ → Pos → Pos → Set
    Put′ N k l = Σ Pos λ l′ → Rel.Put R N k l′ × (l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ])

    bk′ : ℕ → Pos → List Pos
    bk′ N l = Rel.bk R N (ups 3 l) ++ endsOf (P′ N)

    Late′ : ℕ → Pos → Set
    Late′ = Rel.Late R

    postulate
      cb-corr        : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₂ (φ′ N) (Put′ N) (Late′ N) (TR (P′ N)) (TR (Q′ N))

    -- Three labels up undo the re-emit.
    ups-re : ∀ l → ups 3 (reEmit l) ≡ l
    ups-re l = trans (cong (ups 2) (up-⊕ _ _)) (trans (cong (ups 1) (up-⊕ _ _)) (up-⊕ _ _))

    -- A put's preimages are the lanes' flatMap's at the image re-emitted,
    -- or shown by the combined connect.
    cb-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put′ N k l → k ∈ ks
    cb-pb-few N l = proj₁ (Rel.pb-few R N (ups 3 l)) ++ proj₁ (Rel.pb-few R N (up l)) , go
      where
        go : ∀ {k} → Put′ N k l → k ∈ proj₁ (Rel.pb-few R N (ups 3 l)) ++ proj₁ (Rel.pb-few R N (up l))
        go (l′ , pt , inj₁ e) = ∈-++⁺ˡ (proj₂ (Rel.pb-few R N (ups 3 l)) (subst (Rel.Put R N _) (trans (sym (ups-re l′)) (cong (ups 3) (sym e))) pt))
        go (l′ , pt , inj₂ e) = ∈-++⁺ʳ (proj₁ (Rel.pb-few R N (ups 3 l))) (proj₂ (Rel.pb-few R N (up l)) (subst (Rel.Put R N _) (sym (trans (cong up e) (up-⊕ l′ _))) pt))

    -- A value's preimage is listed at its re-emit, an end among the ends.
    cb-in-bk : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → k ∈ bk′ N (φ′ N k)
    cb-in-bk {N} {k} x u nl = in-if (endAt (P′ N) k) (λ l → k ∈ bk′ N l)
      (λ eq → ∈-++⁺ʳ (Rel.bk R N _) (any-≟ eq))
      (λ _ → ∈-++⁺ˡ (subst (λ y → k ∈ Rel.bk R N y) (sym (ups-re (Rel.φ R N k))) (Rel.in-bk R x u nl)))

    -- A put is the lanes' flatMap's, re-emitted.
    cb-after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → c₂ ≼ φ′ N k
    cb-after-φ {N} {k} x u nl = in-if (endAt (P′ N) k) (λ l → c₂ ≼ l)
      (λ _ → ≼-trans {c₂} {aEnd N} {aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])}
               (≼-trans {c₂} {cA ⊕ [ last ]} {aEnd N} (≼-ˡ c₂ (ix 0 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ [])) (max-ge (cA ⊕ [ last ]) (aEnds N)))
               (≼-ˡ (aEnd N) (ix 1 ∷ ix 0 ∷ last ∷ [])))
      (λ _ → ≼-trans {c₂} {c₁} {reEmit (Rel.φ R N k)} (≺→≼ {c₂} {c₁} (≺-ext c₂ []))
               (≼-trans {c₁} {Rel.φ R N k} {reEmit (Rel.φ R N k)} (Rel.after-φ R x u nl) (≼-ˡ (Rel.φ R N k) (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ []))))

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
    -- elaboration holds the lanes' flatMap's.
    FairC : ℕ → Pos → Pos → Set₁
    FairC N = Fair (maps env) ρ N p p* true

    -- THE SCAN'S TAKE: the watch and the flatMap's own branches, merged,
    -- the take stopping on the `nothing` sent past the branches' ends.
    fedO : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (M.Maybe (Input B))
    fedO = flatMap (mergeᶠ M.nothing) (fed {⊤ ∷ Δ} {A} {B} (watch Γ (wk (wk (wk (wk ρι)))))) (of (true ∷ false ∷ []))

    fedC : ℕ → EmissionSet (M.Maybe (Input B))
    fedC = Cut {IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ} {M.Maybe (Input B)} n fedO (bodyρ n (core op) {ρ*c} uρ*c c₂) (c₂ ⊕ [ ix 0 ])

    -- A `nothing` lies before `z`: the scan has stopped there.
    Stopped : ℕ → Pos → Set
    Stopped N = TakeWhile.Failed false going (fedC N)

    postulate
      cb-keeps    : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g g*} → cb-bd N b g → Rel.Bd* R N b* g* → Btw (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) b b* → cb-bd* N b* g*
      cb-only     : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → cb-bd* N b g → (Σ Tag λ g₀ → Rel.Bd* R N b g₀ × (g ≡ g₀ ⊎ g ≡ free)) ⊎ EnvB ιβ* N b g
      -- the scan's end and the lanes' flatMap's lie on one side of every
      -- boundary of the scan's, and of what it waits on
      cb-end-moved : ∀ N ⦃ _ : OkAt Sp N ⦄ {k z} → Own (TR (P′ N)) (Late′ N) k → endAt (P′ N) k ≡ true → Mark (Mid N) z
                   → (Rel.φ R N k ≺ z → φ′ N k ≺ z) × (φ′ N k ≺ z → Rel.φ R N k ≺ z)
      -- no boundary of the lanes' flatMap's lies under a placement of its
      cb-place-off* : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l b g} → TR (P′ N) k e → Rel.Put R N k l → Rel.Bd* R N b g → ¬ l ⊑ b
      -- THE SCAN WATCHES A HOT IN SCOPE UNTIL IT STOPS: a watched hang is
      -- the scan's exactly while no `nothing` precedes where it holds.
      cb-watch-kept : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → EnvB ιβ* N b* g* → ¬ Stopped N (hold g* b*) → cb-bd* N b* g*
      cb-watch-live : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → cb-bd* N b* g* → EnvB ιβ* N b* g* → ¬ Stopped N (hold g* b*)
      -- THE `nothing` FOLLOWS THE LANES' FLATMAP'S END: sent past the
      -- three branches' ends, the lane branch's past the end's image.
      cb-stop-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {z} → Stopped N z → Σ Pos λ k → TR (P′ N) k end × Rel.φ R N k ≺ z
      -- and precedes every watched hang past that image: the end and the
      -- `nothing` lie under one position of the flatMap's world, which no
      -- hang in scope lies under
      cb-stop-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k b* g*} → TR (P′ N) k end → EnvB ιβ* N b* g* → Rel.φ R N k ≺ hold g* b* → Stopped N (hold g* b*)
      cb-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ cb-bd cb-bd*

    fairC : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairAll (maps env) ρ (lw env) (lw* env) N z z* → FairC N z z*
    fairC {N} fa = fa ad ad* (λ i → al i N) (proj₁ (lk N))

    -- ANOTHER PART'S PAIR CUTS THE LANES' FLATMAP ALIKE, its rows and its
    -- placements (`RestAt.twin`, `RestAt.put-ahead`).
    fair-btw : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairC N z z* → IC.Between N z z*
    fair-btw {N} fc (e , x , un , nl) = Equivalence.to i , Equivalence.from i
      where i = proj₁ (twin-sym (RestAt.twin Rs N fc x un nl))

    fair-pa : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairC N z z* → IC.PutAfter N z z*
    fair-pa {N} fc ((e , x) , pt) = Equivalence.from (proj₁ (RestAt.put-ahead Rs N fc x pt))

    fair-pb : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → FairC N z z* → IC.PutBefore N z z*
    fair-pb {N} fc ((e , x) , pt) = Equivalence.to (proj₁ (RestAt.put-ahead Rs N fc x pt))

    hang-to : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ → HangTo (FairAll (maps env) ρ (lw env) (lw* env) N) g g* → HangTo (FairC N) g g*
    hang-to plain-free     = plain-free
    hang-to (both-held fa) = both-held (fairC fa)

    hang-from : ∀ {N g g*} ⦃ _ : OkAt Sp N ⦄ → HangFrom (FairAll (maps env) ρ (lw env) (lw* env) N) g g* → HangFrom (FairC N) g g*
    hang-from elab-free      = elab-free
    hang-from (both-held fa) = both-held (fairC fa)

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
    cb-in N {b} {g} {b*} {g*} e fc tg ne = cb-watch-kept N e (λ st → ne (ended tg (cb-stop-past N st)))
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
    cb-unended N {b} {g} {b*} {g*} pe y e fc tg (k , x , lt) = cb-watch-live N y e (cb-stop-before N x′ e (img tg))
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
              → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.PutAfter N b b* × IC.TagTo N g g*
    cb-watch→ N {b} {g} e ne = env-elim (dbd (lw env)) go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → dbd (lw env) i N b g
           → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.PutAfter N b b* × IC.TagTo N g g*
        go i x = pick (hangs→ env i N x)
          where
            pick : (Σ Pos λ b* → Σ Tag λ g* → ιβ* i N b* g* × FairAll (maps env) ρ (lw env) (lw* env) N b b* × HangTo (FairAll (maps env) ρ (lw env) (lw* env) N) g g*)
                 → Σ Pos λ b* → Σ Tag λ g* → (cb-bd* N b* g* × EnvB ιβ* N b* g*) × IC.Between N b b* × IC.PutAfter N b b* × IC.TagTo N g g*
            pick (b* , g* , y , fa , tg) =
              b* , g* , (cb-in N (env-in ιβ* i y) (fairC fa) (hang-to tg) ne , env-in ιβ* i y) , fair-btw (fairC fa) , fair-pa (fairC fa) , tag-hang (hang-to tg)

    -- A hang the scan watches is partnered by its plain hot's (`hangs←`),
    -- before the plain flatMap ends.
    cb-watch← : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g*} → cb-bd* N b* g* → EnvB ιβ* N b* g*
              → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.PutBefore N b b* × IC.TagFrom N g g*
    cb-watch← N {b*} {g*} y e = env-elim ιβ* go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b* g*
           → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.PutBefore N b b* × IC.TagFrom N g g*
        go i y′ = pick (hangs← env i N y′)
          where
            pick : (Σ Pos λ b → Σ Tag λ g → dbd (lw env) i N b g × FairAll (maps env) ρ (lw env) (lw* env) N b b* × HangFrom (FairAll (maps env) ρ (lw env) (lw* env) N) g g*)
                 → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.PutBefore N b b* × IC.TagFrom N g g*
            pick (b , g , x , fa , tg) =
              b , g , FlatW.watchB (env-in (dbd (lw env)) i x) (cb-unended N (env-in (dbd (lw env)) i x) y e (fairC fa) (hang-from tg)) , fair-btw (fairC fa) , fair-pb (fairC fa) , tag-hang← (hang-from tg)

    -- A skip's image re-emits the lanes' flatMap's: over a boundary only
    -- where that is.
    off-re : ∀ {N k b} → TR (P′ N) k skip → ¬ Rel.φ R N k ⊑ b → ¬ φ′ N k ⊑ b
    off-re {N} {k} {b} x nφ = go (endAt (P′ N) k) refl
      where
        go : ∀ c → endAt (P′ N) k ≡ c → ¬ (if c then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else reEmit (Rel.φ R N k)) ⊑ b
        go true  eq _ = skip≢end (Rel.func R x (endAt-E (P′ N) eq))
        go false _  h = nφ (⊑-trans (⊑-⊕ˡ (Rel.φ R N k) (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ [])) h)

    -- No row of the lanes' flatMap's lies over a watched hang: its plain
    -- partner, another part's, is ordered against the row as the image is
    -- (`RestAt.twin`).
    cb-watch-under : ∀ {N k b g} ⦃ _ : OkAt Sp N ⦄ → Own (TR (P′ N)) (Late′ N) k → EnvB ιβ* N b g → ¬ Rel.φ R N k ⊑ b
    cb-watch-under {N} {k} {b} {g} (_ , x , u , nl) e = env-elim ιβ* go e
      where
        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b g → ¬ Rel.φ R N k ⊑ b
        go i y = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (RestAt.twin Rs N (fairC (proj₁ (proj₂ (proj₂ (proj₂ (hangs← env i N y)))))) x u nl)))))

    -- Nor a skip's image.
    cb-watch-off : ∀ {N k l b g} ⦃ _ : OkAt Sp N ⦄ → TR (P′ N) k skip → ¬ Late′ N k → Put′ N k l → EnvB ιβ* N b g → ¬ φ′ N k ⊑ b
    cb-watch-off x nl _ e = off-re x (cb-watch-under (skip , x , tt , nl) e)

    -- A non-end row's image is the lanes' flatMap's, re-emitted.
    φ′-re : ∀ {N k} → endAt (P′ N) k ≡ false → φ′ N k ≡ reEmit (Rel.φ R N k)
    φ′-re {N} {k} eq = cong (λ b → if b then aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else reEmit (Rel.φ R N k)) eq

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
        go true  en = cb-end-moved N o en mk
        go false ne = subst (λ v → (Rel.φ R N k ≺ z → v ≺ z) × (v ≺ z → Rel.φ R N k ≺ z)) (sym (φ′-re ne))
          ( (λ lt → past-sub {Rel.φ R N k} {Rel.φ R N k} {z} {reEmit (Rel.φ R N k)} (⊑-refl (Rel.φ R N k)) lt off (⊑-⊕ˡ (Rel.φ R N k) (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ [])))
          , (λ lt → ≼-≺-≺ {Rel.φ R N k} {reEmit (Rel.φ R N k)} {z} (≼-ˡ (Rel.φ R N k) (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ [])) lt))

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
        to : ∀ {b g} → cb-bd N b g → Σ Pos λ b* → Σ Tag λ g* → Mid N b* g* × IC.Between N b b* × IC.PutAfter N b b* × IC.TagTo N g g*
        to (FlatW.ownB x) = let (b* , g* , y , btw , pa , tg) = Inter.BCorr.to (Rel.bcorr R N) x in b* , g* , inj₁ y , btw , pa , tag-to tg
        to (FlatW.watchB e ne) = let (b* , g* , y , btw , pa , tg) = cb-watch→ N e ne in b* , g* , inj₂ y , btw , pa , tg

        from : ∀ {b* g*} → Mid N b* g* → Σ Pos λ b → Σ Tag λ g → cb-bd N b g × IC.Between N b b* × IC.PutBefore N b b* × IC.TagFrom N g g*
        from (inj₁ y) = let (b , g , x , btw , pb , tg) = Inter.BCorr.from (Rel.bcorr R N) y in b , g , FlatW.ownB x , btw , pb , tag-from tg
        from (inj₂ (y , e)) = cb-watch← N y e

    -- A placement before a boundary lies past the lanes' flatMap's,
    -- which it re-emits or marks: that lies before the boundary too.
    -- A placement before a boundary of the scan's lies over none, so its
    -- re-emit and mark lie before it too: a watched hang's plain partner,
    -- another part's, is ordered against the placement (`RestAt.put-ahead`).
    cb-putw : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g*} → Mid N b* g* → PB (OwnPut (TR (P′ N)) (Rel.Put R N)) b b* → PB (OwnPut (TR (P′ N)) (Put′ N)) b b*
    cb-putw N {b} {b*} {g*} m pb {k} {l} ((e , x) , l′ , pt , eqs) kb = past eqs
      where
        lt : l′ ≺ b*
        lt = pb ((e , x) , pt) kb

        go : ∀ {X : Set} (i : X ∈ Γ) → ιβ* i N b* g* → ¬ l′ ⊑ b*
        go i y = proj₁ (proj₂ (RestAt.put-ahead Rs N (fairC (proj₁ (proj₂ (proj₂ (proj₂ (hangs← env i N y)))))) x pt))

        off : Mid N b* g* → ¬ l′ ⊑ b*
        off (inj₁ bd*)    = cb-place-off* N x pt bd*
        off (inj₂ (_ , w)) = env-elim ιβ* go w

        past : l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ] → l ≺ b*
        past (inj₁ refl) = past-sub {l′} {l′} {b*} {reEmit l′} (⊑-refl l′) lt (off m) (⊑-⊕ˡ l′ (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ []))
        past (inj₂ refl) = past-sub {l′} {l′} {b*} {l′ ⊕ [ ix 0 ]} (⊑-refl l′) lt (off m) ([ ix 0 ] , refl)

    cb-putw← : ∀ N {b b* g*} → Mid N b* g* → PA (OwnPut (TR (P′ N)) (Rel.Put R N)) b b* → PA (OwnPut (TR (P′ N)) (Put′ N)) b b*
    cb-putw← N {b* = b*} _ pa (x , l′ , pt , inj₁ refl) lz =
      pa (x , pt) (≼-≺-≺ {l′} {reEmit l′} {b*} (≼-ˡ l′ (sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ [])) lz)
    cb-putw← N {b* = b*} _ pa (x , l′ , pt , inj₂ refl) lz =
      pa (x , pt) (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {b*} (≺-ext l′ []) lz)

    cb-keeps′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g g*} → cb-bd N b g → Mid N b* g* → Btw (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) b b* → cb-bd* N b* g*
    cb-keeps′ N x (inj₁ y)       btw = cb-keeps N x y btw
    cb-keeps′ N x (inj₂ (y , _)) btw = y

    cb-only′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → cb-bd* N b g → Σ Tag λ g₀ → Mid N b g₀ × (g ≡ g₀ ⊎ g ≡ free)
    cb-only′ N y = only-mid y (cb-only N y)
      where
        only-mid : ∀ {b g} → cb-bd* N b g → (Σ Tag λ g₀ → Rel.Bd* R N b g₀ × (g ≡ g₀ ⊎ g ≡ free)) ⊎ EnvB ιβ* N b g
                 → Σ Tag λ g₀ → Mid N b g₀ × (g ≡ g₀ ⊎ g ≡ free)
        only-mid _ (inj₁ (g₀ , z , eq)) = g₀ , inj₁ z , eq
        only-mid {g = g} y′ (inj₂ e) = g , inj₂ (y′ , e) , inj₁ refl

    cb-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (cb-bd N) (cb-bd* N)
    cb-bcorr N = Wrap.corr (Own (TR (P′ N)) (Late′ N)) (Rel.φ R N) (φ′ N) (OwnPut (TR (P′ N)) (Rel.Put R N)) (OwnPut (TR (P′ N)) (Put′ N))
      (cb-bd N) (Mid N) (cb-bd* N) (cb-mid N)
      (cb-keeps′ N) (cb-only′ N) (λ {k} {b} {g} → cb-moved N {k} {b} {g}) (λ {k} {b} {q} → cb-moved-q N {k} {b} {q}) (cb-putw N) (cb-putw← N)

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
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = cb-corr ; bk = bk′ ; in-bk = cb-in-bk ; pb-few = cb-pb-few
      ; func = Rel.func R ; func* = tab-func n (inner op) uρ*c Dc ad₂ ; flat = Rel.flat R ; flat* = tab-flat n (inner op) uρ*c Dc ad₂
      ; pin-in = Rel.pin-in R ; pin-in* = cb-pin-in* ; got = Rel.got R ; got* = cb-got*
      ; after = Rel.after R ; after* = cb-after* ; after-φ = cb-after-φ ; pin-after* = cb-pin-after*
      ; Bd = cb-bd ; Bd* = cb-bd* ; bounded = cb-bounded ; bounded* = cb-bounded* ; bcorr = cb-bcorr ; across = across-of cb-bcorr cb-stable ; steady = steady-of cb-stable }

  -- The closer, listed: the combined run reads it as its hot.
  opaque
    unfolding cl-tab
    cl-σ : ∀ N → Σ (Tb.Listed (IE B)) λ σ → listC (3 + N) n (closer {B = B}) (ρ*h N) (c₃ ⊕ [ ix 1 ]) ≡ M.just σ × cl-tab N ≡ hotOf σ
    cl-σ N = proj₁ (listC-ok (3 + N) n (closer {B = B}) {ρ*h N} (uρ*h N) (c₃ ⊕ [ ix 1 ]))
           , proj₁ (proj₂ (listC-ok (3 + N) n (closer {B = B}) {ρ*h N} (uρ*h N) (c₃ ⊕ [ ix 1 ]))) , refl

  ----------------------------------------------------------------------
  -- THE CLOSER: the combined run is the closer's connect's body, its rows
  -- shown as they are; the closer, that connect's source, shows only
  -- pins and skips.
  module CloseTab {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    R : Rel Sp (Pd op) (λ N → listC (3 + N) n (inner op) (ρ*c N) c₂) p c₂
    R = CombTab.rel′ op Os Ls Lc al lk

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

    postulate
      -- a mark the closer adds lies past the combined run's reading of
      -- the same outer row, the scan subscribed before the closer
      cz-borrow : ∀ N {k} {e₀ : Ev (IE B)} → TR (listC (3 + N) n (closer {B = B}) (ρ*h N) (c₃ ⊕ [ ix 1 ])) k e₀
                → Live (L* N) (k ⊕ [ ix 0 ]) → Borrow (L* N) c₃ (k ⊕ [ ix 0 ])

    -- THE CLOSER'S CORRESPONDENCE is the combined run's, grown by the
    -- closer's marks.
    cz-corr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p c₃ (φ′ N) (Put′ N) (Late′ N) (TR (P′ N)) (TR (Q′ N))
    cz-corr N = corr-grow ins (conn-in (3 + N) n closer (inner op) (ρ*h N) c₃ (proj₁ (proj₂ cl)) (proj₂ (proj₂ cl))) grow (Rel.corr R N)
      where
        cl = cl-σ N
        ins : instantOf c₃ ≡ instantOf c₂
        ins = sym (instant-⊕ c₃ [ ix 0 ])

        grow : ∀ {m e′} → TR (Q′ N) m e′ → L* N m e′ ⊎ (MarkEv e′ × (Live (L* N) m → PlacedRow c₃ (φ′ N) (Late′ N) (TR (P′ N)) (L* N) m))
        grow y with conn-out (3 + N) n closer (inner op) (ρ*h N) c₃ (proj₁ (proj₂ cl)) (proj₂ (proj₂ cl)) y
        ... | inj₁ y′ = inj₁ y′
        ... | inj₂ (k , e₀ , x , refl , mk) = inj₂ (mk , λ lv → borrow {s* = c₂} {s*′ = c₃} (Rel.corr R N) ins lv (cz-borrow N x lv))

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
      cz-only     : ∀ N ⦃ _ : OkAt Sp N ⦄ {b g} → cz-bd* N b g → Σ Tag λ g₀ → Rel.Bd* R N b g₀ × (g ≡ g₀ ⊎ g ≡ free)

      -- a pin placed on an elaborated pin is placed on the combined run's,
      -- no mark the closer adds
      cz-pin-row  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l r*} → TR (P′ N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin r*) → L* N l (pin r*)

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
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = cz-corr ; bk = bk′ ; in-bk = Rel.in-bk R ; pb-few = Rel.pb-few R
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

    P′ Q′ : ℕ → _
    P′ = P op
    Q′ = Tab* n ρι (flatMap op f s) ρ* p*

    φ′ : ℕ → Pos → Pos
    φ′ = Rel.φ R

    -- The body's puts, and a source's pin put where the share's connect
    -- shows the source's row.
    Put′ : ℕ → Pos → Pos → Set
    Put′ N k l = Rel.Put R N k l
               ⊎ (Σ Pos λ r → TR (Tab n s ρ p N) k (pin r)) × (Σ Pos λ l′ → Rel.Put (Out.rel Os) N k l′ × l ≡ l′ ⊕ [ ix 0 ])

    bk′ : ℕ → Pos → List Pos
    bk′ = Rel.bk R

    -- The body's late rows, the source's pins never late.
    Late′ : ℕ → Pos → Set
    Late′ N k = (Σ (Ev B) λ e → TR (Pd op N) k e) × Rel.Late R N k

    -- A row the body shows is late here as there.
    nl-pd : ∀ {N k e} → TR (P′ N) k e → Unpinned e → ¬ Late′ N k → ¬ Rel.Late R N k
    nl-pd {N} x u nl lt = nl ((_ , pd-keep {op} {N} x u) , lt)

    postulate
      sr-corr        : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr p p* (φ′ N) (Put′ N) (Late′ N) (TR (P′ N)) (TR (Q′ N))

    -- A put's preimages are the body's, or the source's one label up.
    sr-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Put′ N k l → k ∈ ks
    sr-pb-few N l = proj₁ (Rel.pb-few R N l) ++ proj₁ (Rel.pb-few (Out.rel Os) N (up l)) , go
      where
        go : ∀ {k} → Put′ N k l → k ∈ proj₁ (Rel.pb-few R N l) ++ proj₁ (Rel.pb-few (Out.rel Os) N (up l))
        go (inj₁ pt) = ∈-++⁺ˡ (proj₂ (Rel.pb-few R N l) pt)
        go (inj₂ (_ , l′ , pt , e)) = ∈-++⁺ʳ (proj₁ (Rel.pb-few R N l))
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
    -- flatMap's rows are.
    postulate
      sr-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (P′ N)) (Late′ N)) (φ′ N) (OwnPut (TR (P′ N)) (Put′ N)) (Rel.Bd R N) (sr-bd* N)
                                         (λ z z* → EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (P′ N)) (φ′ N) (Late′ N) z z*)
      sr-stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (Rel.Bd R) sr-bd*
      -- every row not late imaged at a row of the elaborated flatMap
      sr-img      : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → Own (TR (P′ N)) (Late′ N) k → Σ (Ev (IE B)) (TR (Q′ N) (φ′ N k))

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
      { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = sr-corr ; bk = bk′ ; in-bk = sr-in-bk ; pb-few = sr-pb-few
      ; func = tab-func n (flatMap op f s) uρ (lw env) ad ; func* = tab-func n (elab _ (flatMap op f s)) uρ* (lw* env) ad*
      ; flat = tab-flat n (flatMap op f s) uρ (lw env) ad ; flat* = tab-flat n (elab _ (flatMap op f s)) uρ* (lw* env) ad*
      ; pin-in = sr-pin-in ; pin-in* = sr-pin-in* ; got = sr-got ; got* = sr-got*
      ; after = sr-after ; after* = sr-after* ; after-φ = sr-after-φ ; pin-after* = sr-pin-after*
      ; Bd = Rel.Bd R ; Bd* = sr-bd* ; bounded = sr-bounded ; bounded* = sr-bounded* ; bcorr = sr-bcorr ; across = across-of (λ N → sr-bcorr N) sr-stable ; steady = steady-of sr-stable }

-- THE FLATMAP'S PARTS: its source's record, under the trigger's hot, and
-- each lane's, under the hots the lane's elaboration subscribes.
module FlatRel {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
  module F = Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module G = Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  path : List Label
  path = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

  Os : F.Src Sp
  Os = Fs ρ uρ (wk ρι) F.ρ*s F.uρ*s (env-wk env F.ttD) p F.sp* ad F.adS
         (aligned-r* {Ψ = maps env} {ρ = ρ} al path) (linked-on {Ψ = maps env} {y = p} {y* = p*} [] path ns-[] (λ l → linked-r* l path) lk)

  Ls : F.Lanes
  Ls a t₁ t₂ t₃ t₄ u h₄ h₃ h₂ h₁ = Ff a ρ uρ F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk (env-wk (env-wk (env-wk env h₄) h₃) h₂) h₁)

  Lc : F.LanesCoh Ls
  Lc a t₁ t₂ t₃ t₄ u h₄ h₃ h₂ h₁ h₁′ =
    Ffc a ρ uρ F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk E₄ h₁) (env-wk E₄ h₁′) (env-wk-eq {E = E₄} {E′ = E₄} h₁ h₁′ (hot-coh E₄))
    where E₄ = env-wk (env-wk (env-wk env h₄) h₃) h₂

  -- The lanes' flatMap's record.
  Rc : Rel Sp (F.Pd op) (λ N → listC (3 + N) n (F.core op) (F.ρ*c N) F.c₁) p F.c₁
  Rc = G.core-rel op Os Ls Lc al lk

-- Watching alike, over boundaries alike.
fbd-same : ∀ {Γ A} {c : ℕ → EmissionSet A} {β : BdEnv Γ} {J J′ : ℕ → Pos → Tag → Set} → SameBd J J′ → SameBd (FlatW.FBd c β J) (FlatW.FBd c β J′)
fbd-same S = sameBd (λ { (FlatW.ownB x) → FlatW.ownB (SameBd.to S x) ; (FlatW.watchB e ne) → FlatW.watchB e ne })
                    (λ { (FlatW.ownB x) → FlatW.ownB (SameBd.from S x) ; (FlatW.watchB e ne) → FlatW.watchB e ne })

-- The source's map is alike under two environments whose hots map alike,
-- by the source's coherence.
src-coh : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
          (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a)) → Coh n s Fs
        → ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ* (E E′ : EnvR ρ ρι ρ*) → EnvEq E E′
        → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
            {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
        → Same (Out.rel (FlatRel.Os n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (FlatRel.Os n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
src-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ =
  cs ρ uρ (wk ρι) X.F.ρ*s X.F.uρ*s (env-wk E X.F.ttD) (env-wk E′ X′.F.ttD) (env-wk-eq {E = E} {E′ = E′} X.F.ttD X′.F.ttD ee) p X.F.sp* a a′
     X.F.adS X′.F.adS
     (aligned-r* {Ψ = maps E} {ρ = ρ} al X.path) (aligned-r* {Ψ = maps E′} {ρ = ρ} al′ X.path) (linked-on {Ψ = maps E} {y = p} {y* = p*} [] X.path ns-[] (λ l → linked-r* l X.path) lk) (linked-on {Ψ = maps E′} {y = p} {y* = p*} [] X.path ns-[] (λ l → linked-r* l X.path) lk′)
  where
    module X  = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
    module X′ = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′

-- THE LANES' MAP IS THE SUBSCRIPTIONS': two environments whose hots map
-- alike give the lanes' flatMap one map and late rows, the source's map alike by the
-- source's coherence and each lane's by the lane's.
core-coh : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
           (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a)) → Coh n s Fs
         → ∀ (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ* (E E′ : EnvR ρ ρι ρ*) → EnvEq E E′
         → ∀ p p* (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*)
             {Sp Sp′} (al : Aligned (maps E) ρ Sp p p*) (al′ : Aligned (maps E′) ρ Sp′ p p*) (lk : LinkedOn (maps E) ρ Sp p p*) (lk′ : LinkedOn (maps E′) ρ Sp′ p p*) N y
         → Same (FlatRel.Rc n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E p p* a a* al lk) (FlatRel.Rc n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) N y
core-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
  subst₂ (λ R R′ → Same R R′ N y) (sym (X.G.core-rel-≡ op X.Os X.Ls X.Lc al lk)) (sym (X′.G.core-rel-≡ op X′.Os X′.Ls X′.Lc al′ lk′))
    (Two.joiners-coh n f s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ X.Os X′.Os X.Ls X′.Ls X.Lc X′.Lc os≡ ls≡ op al al′ lk lk′ N y)
  where
    module X  = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
    module X′ = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
    os≡ : ∀ N y → Same (Out.rel X.Os) (Out.rel X′.Os) N y
    os≡ = src-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′
    ls≡ : Two.LanesX n f s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ X.Ls X′.Ls
    ls≡ b t₁ t₂ t₃ t₄ u h₄ h₄′ h₃ h₃′ h₂ h₂′ h₁ h₁′ =
      Ffc b ρ uρ X.F.ρι⁴ (λ N → t₁ N ∷ t₂ N ∷ t₃ N ∷ t₄ N ∷ ρ* N) u (env-wk E₂ h₁) (env-wk E₂′ h₁′)
          (env-wk-eq {E = E₂} {E′ = E₂′} h₁ h₁′ (env-wk-eq {E = E₃} {E′ = E₃′} h₂ h₂′ (env-wk-eq {E = E₄} {E′ = E₄′} h₃ h₃′ (env-wk-eq {E = E} {E′ = E′} h₄ h₄′ ee))))
      where
        E₄  = env-wk E h₄
        E₄′ = env-wk E′ h₄′
        E₃  = env-wk E₄ h₃
        E₃′ = env-wk E₄′ h₃′
        E₂  = env-wk E₃ h₂
        E₂′ = env-wk E₃′ h₂′
