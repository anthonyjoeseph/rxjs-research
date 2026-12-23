{-# OPTIONS --guardedness #-}

-- A JOINER'S ORDER FACTS (`RestBy.rest`): each row of the lanes' flatMap
-- is a source row or a lane row at its own position, imaged along its
-- stream's map under the stream's image, so each fact is the source's or
-- the lane's carried down to the row's image.
--
-- ANCHORED AT THE FLATMAP'S SUBSCRIPTION: the lanes' flatMap subscribes
-- under a sibling of the shared hot it reads, so its rows' images lie
-- under neither its subscription nor apart from the elaboration; a pair
-- another part's from the flatMap's subscription is ordered against
-- everything under it alike, so against the source's subscription and,
-- through the source's row, against each lane's.
module simultaneous.JoinRest where

open import Data.Bool using (T; true; false)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)
open import Function using (_⇔_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; Label; ix; sub; last; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; _≼_; Ev; out; skip; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc; ⊑-snoc⁺; ⊑-≼)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Truth.Connect.Cuts using (sib-row)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl; ≺-≼-≺; ≼-split; ticks)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
import quickcheck.Tabled as Tb
open import Data.List.Relation.Unary.All using (All)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.TableEnv using (LinkedOn; lv-of; AlignedAt; alignedAt-r*; Ren; Maps; EnvR; maps; lw; lw*; Admits; Aligned;
  Linked; Alike; Placed; relMap; shownᵇ; Fair; Order; Ahead; Twin; Parts; EnvCut; BdFair;
  RestAt; SameBd; same-bd; Out; _⊕ˡ_; rel-twin; rel-pre; ord-back; apart-ext; Lvl; lvl-sub;
  pl-sub; alike; cut; cut-put; ⊑-⊕ˡ; fair-to; fair-dn; LaneAt; LaneFair; LaneFree; ord-down;
  ahead-up; twin-ext; linked-l*; linked-r*; lt-up; PutPast; ord-ext; flat-ap; img-row;
  ahead-back; before-lane; lane-of-ext; row-free; admits-row)
open import simultaneous.LaneEndSched using (readerR; laneX)
open import simultaneous.JoinHang using (module JoinHang; sib-apart; cons-of)
open import simultaneous.JoinHangBy using (module JoinHangBy)
open import simultaneous.MergeParts using (⊕ˡ-++)
open import simultaneous.LaneCorr using (module LaneCorr)
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeEach using (module MergeEach)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec; skip-out)

-- A shown row's levels hold of it unshown.
lvl-wk : ∀ {b b′ q q* y y*} → (T b′ → T b) → Lvl b q q* y y* → Lvl b′ q q* y y*
lvl-wk w (to , fr , ie , nq , nq*) = to , (λ t → fr (w t)) , ie , nq , nq*

-- A ROW PAST THE CUT STAYS CUT ALIKE ONE LABEL DOWN, its instant
-- unchanged.
lvl-dn : ∀ {b q q* y y*} → Lvl b q q* y y* → q ≺ y → ∀ l → Lvl b q q* (y ⊕ [ l ]) y*
lvl-dn {b} {q} {q*} {y} {y*} (to , fr , ie , nq , nq*) qy l =
  (λ _ → to qy)
  , (λ t h → ≺-trans {q} {y} {y ⊕ [ l ]} (fr t h) (≺-ext y []))
  , subst (λ z → (z ≡ instantOf q) ⇔ (instantOf y* ≡ instantOf q*)) (sym (inst-⊕ y [ l ])) ie
  , nsub , nq*
  where
    nsub : ¬ (q ⊑ (y ⊕ [ l ]))
    nsub u with ⊑-snoc y u
    ... | inj₁ v  = nq v
    ... | inj₂ eq = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} qy (⊑-≼ (subst (y ⊑_) (sym eq) (⊑-snoc⁺ y))))

lvl-dn* : ∀ {b q q* y y*} → Lvl b q q* y y* → q ≺ y → ∀ ys → Lvl b q q* (y ⊕ˡ ys) y*
lvl-dn* c qy []                   = c
lvl-dn* {q = q} {y = y} c qy (l ∷ ls) = lvl-dn* (lvl-dn c qy l) (≺-trans {q} {y} {y ⊕ [ l ]} qy (≺-ext y [])) ls

lvl-sub* : ∀ {b q q* y y*} → Lvl b q q* y y* → q* ≺ y* → ∀ ys* → Lvl b q q* y (y* ⊕ˡ ys*)
lvl-sub* c h []                         = c
lvl-sub* {q* = q*} {y* = y*} c h (l ∷ ls) =
  lvl-sub* (lvl-sub c (λ u → ≺-irrefl {q*} (≺-≼-≺ {q*} {y*} {q*} h (⊑-≼ u))) l) (≺-trans {q*} {y*} {y* ⊕ [ l ]} h (≺-ext y* [])) ls

-- A placement past the cut stays placed alike down its own path.
pl-sub* : ∀ {q q* y l} → Placed q q* y l → q* ≺ l → ∀ ys → Placed q q* y (l ⊕ˡ ys)
pl-sub* c h []                       = c
pl-sub* {q* = q*} {l = l} c h (x ∷ xs) =
  pl-sub* (pl-sub c (λ u → ≺-irrefl {q*} (≺-≼-≺ {q*} {l} {q*} h (⊑-≼ u))) x) (≺-trans {q*} {l} {l ⊕ [ x ]} h (≺-ext l [])) xs

-- At or before a position and not over it: apart from it, below both.
pa-ext : ∀ {x y} xs ys → x ≼ y → ¬ x ⊑ y → ¬ (x ⊕ˡ xs) ⊑ (y ⊕ˡ ys)
pa-ext {x} {y} xs ys h na with ≼-split {x} {y} h
... | inj₁ lt   = apart-ext xs ys na (lt-up lt)
... | inj₂ refl = ⊥-elim (na (⊑-refl x))

-- Both sides down.
down : ∀ {b q q* y y*} → Lvl b q q* y y* → q ≺ y → q* ≺ y* → ∀ ys ys* → Lvl b q q* (y ⊕ˡ ys) (y* ⊕ˡ ys*)
down c h h* ys ys* = lvl-sub* (lvl-dn* c h ys) h* ys*

module JoinRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; Pd; core; ρ*c; sp*; c₁; endAt; endAt-E; jbd; pd-after)


  -- A joiner's core carried with its order facts, built where the two
  -- name one Rel: a consumer then compares only the joiner's operator.
  record Joined (op : FlatOp) (Sp : ℕ → Set) : Set₁ where
    field
      rel  : Rel Sp (Pd op) (λ N → listC (3 + N) n (core op) (ρ*c N) c₁) p c₁
      rest : RestAt (maps env) ρ p p* rel
      bd-same : SameBd (Rel.Bd rel) (jbd op)

  module RestBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (H : JoinHang.Base.Hangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J) where
    open JoinHang.Base n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (op; rc-ok; φ′; Put′; Late′; Q′; oM; LM; RC; RL; LaneRec; st*; LFair; LS; below; lZs; lφ-ˡ; lput-x; lPut;
      srcZs; srcAt; srcAt-ˡ; SrcPut; src-put; outer-put; Part; pmark; psrc; plane; phand; part; j→; unp₀; lane-nl; lane-φ; lane-put→; mark-twin;
      src-late←; mg-φ-src; mg-φ-mark; OX; mkOX; LX; mkLX; module MJ)
    module PB = MergeOrd.OrdBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J
    open PB using (lx-eq)
    module MJs = MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
    module RO = Rel (Out.rel Os)
    module RS = RestAt (Out.rest Os)
    R : Rel Sp (Pd op) Q′ p c₁
    R = JoinHangBy.HangBy.rel n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J H

    Ψ : Maps Γ
    Ψ = maps env

    -- A lane's record, its stream's order facts.
    module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

    φL : ∀ {N} → LaneRec N → Pos → Pos
    φL {N} L = Rel.φ (Out.rel (LaneRec.lane L)) N

    nlv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ RO.Late N q
    nlv N xo = nl-ev (RO.corr N) xo (λ ())

    -- A lane row's image is the lane's, read one path down.
    lane-img : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
             → φ′ N k ≡ φL (RC N xo) k ⊕ˡ lZs (RC N xo) k
    lane-img N {k = k} xo y ly = trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)

    ----------------------------------------------------------------------
    -- FAIRNESS CARRIED TO THE PARTS.  A pair fair to the flatMap is fair
    -- to its source, subscribed under the share, and through the
    -- source's value to each lane.

    fair-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p sp* b u u*
    fair-src N = fair-dn {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (λ ())

    -- THE LANES A LANE'S SUBSCRIPTION LIES UNDER, and those its rows'
    -- descendants lie under: each under its image, its reader seen from
    -- a pair fair to the joiner, or to the lane, as another part's.
    postulate
      jr-lane-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ {u u*} → Fair Ψ ρ N p p* true u u*
                   → LaneFair Ψ ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) u u*
      jr-row-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e l ls h t} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y
                  → T (shownᵇ e) → ¬ Late′ N y → ∀ {u u*} → LFair N q true u u* → LaneFair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φL (RC N xo) y ⊕ˡ (h ∷ t)) u u*
      -- A lane's pair under no lane of a reader in another value's lane.
      jr-lane-free : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a q′ a′ z z*} → oM N q (out a) → LX N q a z z* → oM N q′ (out a′) → ¬ q′ ≡ q
                   → LaneFree ρ N (q′ ⊕ [ ix 1 ]) z

    -- A lane's subscription and its rows' descendants lie under each
    -- lane their row is cut alike in, no hot row in their world.
    jr-lane-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → LaneAt Ψ ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q))
    jr-lane-at N {q} xo = subst (LaneAt Ψ ρ N (q ⊕ [ ix 1 ])) (lx-eq N xo)
      (lane-of-ext {Ψ = Ψ} {ρ = ρ} {N = N} (RS.cuts N xo tt) (λ i r → row-free n s uρ (lw env) ad N xo i r) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)))

    jr-row-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e l ls h t} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y
              → T (shownᵇ e) → ¬ Late′ N y → LaneAt Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φL (RC N xo) y ⊕ˡ (h ∷ t))
    jr-row-at N {q} {a} {l = l} {ls} {h} {t} xo y _ sh _ =
      lane-of-ext {Ψ = Ψ} {ρ = ρ} {N = N} (RL′.cuts (RC N xo) N ⦃ rc-ok N xo ⦄ y sh)
        (λ i r → row-free n (f a) uρ (lw env) (admits-row n s uρ (lw env) ad xo) N y i r) (l ∷ ls) (h ∷ t)

    fair-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → LFair N q b u u*
    fair-lane N {q} xo = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*}
      (λ {b} {u} {u*} F → subst (λ w → Order b u u* (q ⊕ [ ix 1 ]) w) (lx-eq N xo) (ord-down {b} {u} {u*} {q} {RO.φ N q} (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) (RS.twin N (fair-src N F) xo tt (nlv N xo))))
      (λ {u} {u*} _ → jr-lane-at N xo) (λ {u} {u*} F → jr-lane-fair N xo F)

    ----------------------------------------------------------------------
    -- ORDER AGAINST A FAIR PAIR (`twin`, `put-ahead`): each row is its
    -- part's, ordered as the part orders it.

    tw-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* k} → Fair Ψ ρ N p p* b u u* → PB.Base N k → Order b u u* k (φ′ N k)
    tw-base N {b} {u} {u*} F (PB.base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
      subst₂ (Order b u u*) (sym at) (sym img) (ord-down {b} {u} {u*} {b₀} {RO.φ N b₀} zs zs* (RS.twin N (fair-src N F) x₀ u₀ nl₀))

    tw-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* q a k e} → Fair Ψ ρ N p p* b u u* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
            → Unpinned e → ¬ RL (RC N xo) k → Order b u u* k (φ′ N k)
    tw-lane N {b} {u} {u*} {k = k} F xo y ly un nl =
      subst (Order b u u* k) (sym (lane-img N xo y ly))
        (ord-down {b} {u} {u*} {k} {φL (RC N xo) k} [] (lZs (RC N xo) k) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (fair-lane N xo F) y un nl))

    tw-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u* k e} → Fair Ψ ρ N p p* b u u* → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Order b u u* k (φ′ N k)
    tw-part N F x un nl (pmark xo)         = tw-base N F (PB.obase N x un nl (inj₂ (_ , _ , xo , refl)))
    tw-part N F x un nl (psrc x₀ ne _)     = tw-base N F (PB.obase N x un nl (inj₁ (_ , x₀ , ne)))
    tw-part N F x un nl (plane xo y ly ee _) = tw-lane N F xo y ly (unp₀ ee un) (lane-nl xo y ly nl)
    tw-part N F x un nl (phand _ _ _ _ _ ())

    j-twin : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Order b u u* k (φ′ N k)
    j-twin N F x un nl = tw-part N F x un nl (part (j→ x))

    -- No marker is put.
    mark-put : ∀ N {q a l} → oM N q (out a) → Put′ N (q ⊕ [ ix 0 ]) l → ⊥
    mark-put N xo pl = RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl)))

    -- A lane's put, the lane's own one label down.
    LPut : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
    LPut N xo k l = Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]

    lput : ∀ N {q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → LPut N xo k l
    lput N {k = k} xo y ly pl = lput-x {N} {RC N xo} {k} (lane-put→ xo y ly pl)

    ah-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k l} → Fair Ψ ρ N p p* true u u* → SrcPut N k l → Ahead k l u u*
    ah-src N {u} {u*} {k} F (l′ , x₀ , pu , eq , _) =
      subst (λ z → Ahead k z u u*) (sym (trans eq (srcAt-ˡ N l′))) (ahead-up (srcZs N l′) (RS.put-ahead N (fair-src N F) x₀ pu))

    ah-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* q a k e l} → Fair Ψ ρ N p p* true u u* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → LPut N xo k l
            → Ahead k l u u*
    ah-lane N F xo y (l′ , pu , x , refl) = ahead-up (x ∷ []) (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ (fair-lane N xo F) y pu)

    ah-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k e l} → Fair Ψ ρ N p p* true u u* → Part N k e → Put′ N k l → Ahead k l u u*
    ah-part N F (pmark xo) pl         = ⊥-elim (mark-put N xo pl)
    ah-part N F (psrc x₀ ne _) pl     = ah-src N F (src-put N x₀ pl)
    ah-part N F (plane xo y ly ee _) pl = ah-lane N F xo y (lput N xo y ly pl)
    ah-part N F (phand _ _ _ _ _ ()) pl

    j-put-ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k e l} → TR (Pd op N) k e → Put′ N k l → Ahead k l u u*
    j-put-ahead N F x pl = ah-part N F (part (j→ x)) pl

    ----------------------------------------------------------------------
    -- ROWS FAIR TO A PAIR (`fair-apart`, `fair-below`, `fair-mark`).
    -- Each part's rows are fair to a pair its record holds them fair to.

    -- The flatMap's rows and puts fair to a pair, from each part's.
    module Asm (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {w w* : Pos} {Keep : Pos → Set}
      (SB  : ∀ {k} → PB.Base N k → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
      (SPt : ∀ {k l} → SrcPut N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))
      (LR  : ∀ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k → Keep k
           → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
      (LPt : ∀ {q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → Keep k
           → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)) where

      row : ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Keep k → ∀ zs zs*
          → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
      row x un nl (pmark xo)         = SB (PB.obase N x un nl (inj₂ (_ , _ , xo , refl)))
      row x un nl (psrc x₀ ne _)     = SB (PB.obase N x un nl (inj₁ (_ , x₀ , ne)))
      row x un nl (plane xo y ly ee _) = LR xo y ly (unp₀ ee un) nl
      row x un nl (phand _ _ _ _ _ ())

      put : ∀ {k e l} → Part N k e → Put′ N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
      put (pmark xo) pl         = ⊥-elim (mark-put N xo pl)
      put (psrc x₀ ne _) pl     = SPt (src-put N x₀ pl)
      put (plane xo y ly ee _) pl = LPt xo y ly pl
      put (phand _ _ _ _ _ ()) pl

      parts : Parts Ψ ρ R N w w* Keep
      parts = (λ zs zs* x un nl kk → row x un nl (part (j→ x)) kk zs zs*) , (λ zs zs* x pl kk → put (part (j→ x)) pl kk zs zs*)

    bse : ∀ {N k} ⦃ _ : OkAt Sp N ⦄ → PB.Base N k → Pos
    bse (PB.base b₀ _ _ _ _ _ _ _ _ _) = b₀

    -- The hooks read off the source's parts and a lane's.
    sb-of : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w* K} → Parts Ψ ρ (Out.rel Os) N w w* K → ∀ {k} (B : PB.Base N k) → K (bse B) → ∀ zs zs*
          → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
    sb-of N {w} {w*} SP (PB.base b₀ e₀ x₀ u₀ nl₀ ys ys* at img kd) kb zs zs* =
      subst₂ (Fair Ψ ρ N w w* true) (trans (⊕ˡ-++ b₀ ys zs) (cong (_⊕ˡ zs) (sym at))) (trans (⊕ˡ-++ _ ys* zs*) (cong (_⊕ˡ zs*) (sym img)))
        (proj₁ SP (ys ++ zs) (ys* ++ zs*) x₀ u₀ nl₀ kb)

    spt-of : ∀ N {w w* K} → Parts Ψ ρ (Out.rel Os) N w w* K → ∀ {k l} → SrcPut N k l → K k → ∀ zs zs*
           → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
    spt-of N {w} {w*} SP {k} (l′ , x₁ , pu , eq , _) kk zs zs* =
      subst (λ z → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (trans eq (srcAt-ˡ N l′)))
        (subst (Fair Ψ ρ N w w* false (k ⊕ˡ zs)) (⊕ˡ-++ l′ (srcZs N l′) zs*) (proj₂ SP zs (srcZs N l′ ++ zs*) x₁ pu kk))

    lr-of : ∀ N {w w* q a K} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N w w* K
          → ∀ {k e} → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k → K k → ∀ zs zs*
          → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
    lr-of N {w} {w*} xo LP {k} y ly un nl kk zs zs* =
      subst (λ z → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (z ⊕ˡ zs*)) (sym (lane-img N xo y ly))
        (subst (Fair Ψ ρ N w w* true (k ⊕ˡ zs)) (⊕ˡ-++ _ (lZs (RC N xo) k) zs*)
          (proj₁ LP zs (lZs (RC N xo) k ++ zs*) y un (lane-nl xo y ly nl) kk))

    lpt-of : ∀ N {w w* q a K} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N w w* K
           → ∀ {k e l} → LM a (q ⊕ [ ix 1 ]) N k e → LPut N xo k l → K k → ∀ zs zs*
           → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
    lpt-of N xo LP y (l′ , pu , x , refl) kk zs zs* = proj₂ LP zs (x ∷ zs*) y pu kk

    end-out : ∀ {X : Set} {a : X} → _≡_ {A = Ev X} end (out a) → ⊥
    end-out ()

    -- Fair to the flatMap: fair to each part.
    j-fair-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair Ψ ρ N p p* true w w* → Parts Ψ ρ R N w w* (λ _ → ⊤)
    j-fair-apart N F = Asm.parts N (λ B _ → sb-of N SP B tt) (λ sp _ → spt-of N SP sp tt)
      (λ xo y ly un nl _ → lr-of N xo (LP xo) y ly un nl tt) (λ xo y ly pl _ → lpt-of N xo (LP xo) y (lput N xo y ly pl) tt)
      where
        SP = RS.fair-apart N (fair-src N F)
        LP : ∀ {q a} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N _ _ (λ _ → ⊤)
        LP xo = RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (fair-lane N xo F)

    -- Under the source's end: the source's other rows, and every lane,
    -- whose value is another row.
    fb-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* c} → oM N c end → ¬ Late′ N c
           → Parts Ψ ρ R N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
    fb-src N {l} {ls} {l*} {ls*} {c} x₀ nl = go (cons-of (srcZs N (RO.φ N c)) l* ls*)
      where
        nl₀ : ¬ RO.Late N c
        nl₀ lt = nl (src-late← x₀ lt)
        img : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
        img = trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))
        not-c : ∀ {q a} → oM N q (out a) → ¬ q ≡ c
        not-c xo refl = end-out (RO.func x₀ xo)
        go : (Σ Label λ h → Σ (List Label) λ t → srcZs N (RO.φ N c) ++ (l* ∷ ls*) ≡ h ∷ t)
           → Parts Ψ ρ R N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ c)
        go (h , t , eq) = subst (λ z → Parts Ψ ρ R N (c ⊕ˡ (l ∷ ls)) z (λ k → ¬ k ≡ c)) w*-eq
          (Asm.parts N (λ B kk → sb-of N SP B (kb B kk)) (λ sp kk → spt-of N SP sp kk)
             (λ xo y ly un nl′ _ → lr-of N xo (LP xo) y ly un nl′ tt) (λ xo y ly pl _ → lpt-of N xo (LP xo) y (lput N xo y ly pl) tt))
          where
            SP = RS.fair-below N {l = l} {ls = ls} {l* = h} {ls* = t} x₀ tt nl₀
            w*-eq : RO.φ N c ⊕ˡ (h ∷ t) ≡ φ′ N c ⊕ˡ (l* ∷ ls*)
            w*-eq = trans (cong (RO.φ N c ⊕ˡ_) (sym eq)) (trans (⊕ˡ-++ _ (srcZs N (RO.φ N c)) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym img)))
            LP : ∀ {q a} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) (λ _ → ⊤)
            LP xo = RL′.fair-apart (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₁ (below N xo) (l ∷ ls) (h ∷ t) x₀ tt nl₀ (λ e → not-c xo (sym e)))
            kb : ∀ {k} (B : PB.Base N k) → ¬ k ≡ c → ¬ bse B ≡ c
            kb (PB.base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₁ (refl , _))) ne = λ e → ne (trans at e)
            kb (PB.base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₂ (_ , _ , _ , refl))) _ = not-c x₁

    lk-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → PB.Base N k → Linked k (φ′ N k)
    lk-base N (PB.base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
      subst₂ Linked (sym at) (sym img) (linked-r* (linked-l* (RS.linked N x₀ u₀ nl₀) zs) zs*)

    sh-un : ∀ {e : Ev B} → T (shownᵇ e) → Unpinned e
    sh-un {out _} _ = tt
    sh-un {end} _   = tt
    sh-un {skip} ()
    sh-un {pin _} ()

    out-inj : ∀ {X : Set} {a a′ : X} → _≡_ {A = Ev X} (out a) (out a′) → a ≡ a′
    out-inj refl = refl

    -- A lane's shown row: its own lane's other rows by the lane's, the
    -- source's and another lane's fair to the lane, so, through the
    -- lane's twin, to the pair under its row; the value's marker by the
    -- source's mark, twin to the row.
    fb-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* q a y e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e)
            → ¬ Late′ N y → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fb-lane N {l} {ls} {l*} {ls*} {q} {a} {y} {e} xo z lz sh nl = go (cons-of (lZs (RC N xo) y) l* ls*)
      where
        nlL : ¬ RL (RC N xo) y
        nlL = lane-nl xo z lz nl
        w : Pos
        w = y ⊕ˡ (l ∷ ls)
        go : (Σ Label λ h → Σ (List Label) λ t → lZs (RC N xo) y ++ (l* ∷ ls*) ≡ h ∷ t)
           → Parts Ψ ρ R N w (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
        go (h , t , eq) = subst (λ v → Parts Ψ ρ R N w v (λ k → ¬ k ≡ y)) w*-eq
          (Asm.parts N {w} {W*} {λ k → ¬ k ≡ y} sbh (λ sp _ → spt-of N SPl sp (nq sp)) lrh lpth)
          where
            W* : Pos
            W* = φL (RC N xo) y ⊕ˡ (h ∷ t)
            w*-eq : W* ≡ φ′ N y ⊕ˡ (l* ∷ ls*)
            w*-eq = trans (cong (φL (RC N xo) y ⊕ˡ_) (sym eq))
                      (trans (⊕ˡ-++ _ (lZs (RC N xo) y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (lane-img N xo z lz))))

            c : ∀ {b u u*} → LFair N q b u u* → Order b u u* w W*
            c {b} {u} {u*} F = ord-down {b} {u} {u*} {y} {φL (RC N xo) y} (l ∷ ls) (h ∷ t) (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F z (sh-un sh) nlL)

            fc : ∀ {b u u*} → LFair N q b u u* → Fair Ψ ρ N w W* b u u*
            fc = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {q = w} {q* = W*} (λ {b} {u} {u*} F → c {b} {u} {u*} F)
                   (λ _ → jr-row-at N {l = l} {ls} {h} {t} xo z lz sh nl) (λ F → jr-row-fair N {l = l} {ls} {h} {t} xo z lz sh nl F)

            BL = below N xo
            SPl : Parts Ψ ρ (Out.rel Os) N w W* (λ k → ¬ k ≡ q)
            SPl = (λ zs zs* x un nl′ kk → fc (proj₁ BL zs zs* x un nl′ kk)) , (λ zs zs* x pl kk → fc (proj₂ BL zs zs* x pl kk))

            LPo : ∀ {q′ a′} (xo′ : oM N q′ (out a′)) → ¬ q′ ≡ q → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo′))) N w W* (λ _ → ⊤)
            LPo xo′ ne = (λ zs zs* x un nl′ kk → fc (proj₁ LA zs zs* x un nl′ kk)) , (λ zs zs* x pl kk → fc (proj₂ LA zs zs* x pl kk))
              where
                LA = RL′.fair-apart (RC N xo′) N ⦃ rc-ok N xo′ ⦄ (subst (λ v → Fair Ψ ρ N _ _ true (q ⊕ [ ix 1 ]) v) (lx-eq N xo) (proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nlv N xo) (λ e′ → ne (sym e′))))

            LPy : Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N w W* (λ k → ¬ k ≡ y)
            LPy = RL′.fair-below (RC N xo) N ⦃ rc-ok N xo ⦄ {l = l} {ls = ls} {l* = h} {ls* = t} z sh nlL

            nq : ∀ {k l′} → SrcPut N k l′ → ¬ k ≡ q
            nq (_ , x₁ , _) refl = skip-out (RO.func x₁ xo)

            aa : ∀ {q₁ a₁} → oM N q₁ (out a₁) → q₁ ≡ q → a₁ ≡ a
            aa x refl = out-inj (RO.func x xo)

            sameL : ∀ {q₁ a₁ k e₁} → q₁ ≡ q → a₁ ≡ a → LM a₁ (q₁ ⊕ [ ix 1 ]) N k e₁ → (q₁ ⊕ [ ix 1 ]) ≺ k
                  → Σ (LM a (q ⊕ [ ix 1 ]) N k e₁) λ _ → (q ⊕ [ ix 1 ]) ≺ k
            sameL refl refl y′ ly′ = y′ , ly′

            mk : ∀ {k} (B : PB.Base N k) → bse B ≡ q → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
            mk (PB.base _ _ x₀ _ _ _ _ _ _ (inj₁ (_ , _ , ne))) refl zs zs* = ⊥-elim (ne (RO.func x₀ xo))
            mk B@(PB.base _ _ _ _ _ _ ys* refl img (inj₂ (refl , refl , _))) refl zs zs* =
              RS.fair-mark N xo tt (nlv N xo) (⊑-⊕ˡ q (ix 0 ∷ zs))
                (subst (λ v → RO.φ N q ⊑ (v ⊕ˡ zs*)) (sym img) (⊑-trans (⊑-⊕ˡ (RO.φ N q) ys*) (⊑-⊕ˡ (RO.φ N q ⊕ˡ ys*) zs*)))
                (linked-r* (linked-l* (lk-base N B) zs) zs*)
                (subst (Twin ((q ⊕ [ ix 0 ]) ⊕ˡ zs) (φ′ N (q ⊕ [ ix 0 ]) ⊕ˡ zs*) w) (sym w*-eq)
                  (twin-ext zs zs* (l ∷ ls) (l* ∷ ls*) (mark-twin N xo z lz (sh-un sh) nlL)))

            sbh : ∀ {k} → PB.Base N k → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
            sbh B _ = dec (bse B ≟ᵖ q) (mk B) (λ ne → sb-of N SPl B ne)

            lrh : ∀ {q′ a′ k e′} (xo′ : oM N q′ (out a′)) → LM a′ (q′ ⊕ [ ix 1 ]) N k e′ → (q′ ⊕ [ ix 1 ]) ≺ k → Unpinned e′ → ¬ Late′ N k
                → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
            lrh {q′} {a′} {k} {e′} xo′ y′ ly′ un′ nl′ kk =
              dec (q′ ≟ᵖ q) (λ e₁ → sm (sameL e₁ (aa xo′ e₁) y′ ly′)) (λ ne → lr-of N xo′ (LPo xo′ ne) y′ ly′ un′ nl′ tt)
              where
                sm : Σ (LM a (q ⊕ [ ix 1 ]) N k e′) (λ _ → (q ⊕ [ ix 1 ]) ≺ k) → ∀ zs zs* → Fair Ψ ρ N w W* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
                sm (y″ , ly″) = lr-of N xo LPy y″ ly″ un′ nl′ kk

            lpth : ∀ {q′ a′ k e′ l′} (xo′ : oM N q′ (out a′)) → LM a′ (q′ ⊕ [ ix 1 ]) N k e′ → (q′ ⊕ [ ix 1 ]) ≺ k → Put′ N k l′
                 → ¬ k ≡ y → ∀ zs zs* → Fair Ψ ρ N w W* false (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
            lpth {q′} {a′} {k} {e′} {l′} xo′ y′ ly′ pl kk =
              dec (q′ ≟ᵖ q) (λ e₁ → sm (sameL e₁ (aa xo′ e₁) y′ ly′)) (λ ne → lpt-of N xo′ (LPo xo′ ne) y′ (lput N xo′ y′ ly′ pl) tt)
              where
                sm : Σ (LM a (q ⊕ [ ix 1 ]) N k e′) (λ _ → (q ⊕ [ ix 1 ]) ≺ k) → ∀ zs zs* → Fair Ψ ρ N w W* false (k ⊕ˡ zs) (l′ ⊕ˡ zs*)
                sm (y″ , ly″) = lpt-of N xo LPy y″ (lput N xo y″ ly″ pl) kk

    fb : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* y e} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y
       → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    fb N (Joining.val _) ()
    fb N (Joining.step _) ()
    fb N (Joining.opin _) ()
    fb N {l = l} {ls} {l*} {ls*} (Joining.oend x₀ _) _ nl = fb-src N {l = l} {ls} {l*} {ls*} x₀ nl
    fb N (Joining.opass _ _) ()
    fb N {l = l} {ls} {l*} {ls*} (Joining.lane xo _ (y , ly) _ _) sh nl = fb-lane N {l = l} {ls} {l*} {ls*} xo y ly sh nl
    fb N {l = l} {ls} {l*} {ls*} (Joining.lend xo _ (y , ly) _ _ _) sh nl = fb-lane N {l = l} {ls} {l*} {ls*} xo y ly sh nl
    fb N (Joining.lpass _ _ _ _ _ _) ()
    fb N (Joining.hand _ _ _ _ ())
    fb N (Joining.left _ _ _ _ _) ()
    fb N (Joining.run () _)
    fb N (Joining.rend () _ _)
    fb N (Joining.rpass () _ _)
    fb N (Joining.rhand () _)

    j-fair-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y
                 → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    j-fair-below N {l = l} {ls} {l*} {ls*} x = fb N {l = l} {ls} {l*} {ls*} (j→ x)

    fm-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a y e u u* w w*} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y
            → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
    fm-lane N {y = y} xo z lz sh nl yu yu* lk tw =
      RL′.fair-mark (RC N xo) N ⦃ rc-ok N xo ⦄ z sh (lane-nl xo z lz nl) yu
        (⊑-trans (subst (φL (RC N xo) y ⊑_) (sym (lane-img N xo z lz)) (⊑-⊕ˡ (φL (RC N xo) y) (lZs (RC N xo) y))) yu*) lk tw

    -- A shown row's mark: its part's.
    fm : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w*
       → Fair Ψ ρ N w w* true u u*
    fm N (Joining.val _) ()
    fm N (Joining.step _) ()
    fm N (Joining.opin _) ()
    fm N {y = c} (Joining.oend x₀ _) _ nl yu yu* lk tw =
      RS.fair-mark N x₀ tt (λ lt → nl (src-late← x₀ lt)) yu
        (⊑-trans (subst (RO.φ N c ⊑_) (sym img) (⊑-⊕ˡ (RO.φ N c) (srcZs N (RO.φ N c)))) yu*) lk tw
      where
        img : φ′ N c ≡ RO.φ N c ⊕ˡ srcZs N (RO.φ N c)
        img = trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))
    fm N (Joining.opass _ _) ()
    fm N (Joining.lane xo _ (y , ly) _ _) sh nl yu yu* lk tw = fm-lane N xo y ly sh nl yu yu* lk tw
    fm N (Joining.lend xo _ (y , ly) _ _ _) sh nl yu yu* lk tw = fm-lane N xo y ly sh nl yu yu* lk tw
    fm N (Joining.lpass _ _ _ _ _ _) ()
    fm N (Joining.hand _ _ _ _ ())
    fm N (Joining.left _ _ _ _ _) ()
    fm N (Joining.run () _)
    fm N (Joining.rend () _ _)
    fm N (Joining.rpass () _ _)
    fm N (Joining.rhand () _)

    j-fair-mark : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u*
                → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
    j-fair-mark N x = fm N (j→ x)

    ----------------------------------------------------------------------
    -- A PAIR BEFORE THE FLATMAP CUTS ITS ROWS ALIKE (`seen`): before the
    -- source's subscription it cuts the source's rows alike, so each
    -- outer row; and each value, so, before the value's lane, the lane's
    -- rows.
    module Seen (N : ℕ) ⦃ _ : OkAt Sp N ⦄ {q q*} (al′ : AlignedAt Ψ ρ N q q*) (ct : Lvl true q q* p p*) (qp : q ≺ p) where
      spZs : List Label
      spZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

      qp* : q* ≺ p*
      qp* = proj₁ ct qp

      qs* : q* ≺ sp*
      qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (⊑-≼ (⊑-⊕ˡ p* spZs))

      cs : Lvl true q q* p sp*
      cs = lvl-sub* ct qp* spZs

      seen-src : ∀ {k e₀} → oM N k e₀ → Unpinned e₀ → ¬ RO.Late N k → ∀ zs zs* → Lvl (shownᵇ e₀) q q* (k ⊕ˡ zs) (RO.φ N k ⊕ˡ zs*)
      seen-src {k} x u nl zs zs* =
        down (cut (RS.seen N al′ cs qp) x u nl) (≺-≼-≺ {q} {p} {k} qp (RO.after x)) (≺-≼-≺ {q*} {sp*} {RO.φ N k} qs* (RO.after-φ x u nl)) zs zs*

      srow : ∀ {k e₀} → oM N k e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → ¬ Late′ N k → Lvl (shownᵇ e₀) q q* k (φ′ N k)
      srow {k} {e₀} x ne u nl =
        subst (Lvl (shownᵇ e₀) q q* k) (sym (trans (mg-φ-src N x ne u) (srcAt-ˡ N (RO.φ N k))))
          (seen-src x u (λ l → nl (src-late← x l)) [] (srcZs N (RO.φ N k)))

      -- A value's lane subscribed past the pair.
      ql : ∀ {qv a} → oM N qv (out a) → q ≺ (qv ⊕ [ ix 1 ])
      ql {qv} xo = ≺-trans {q} {qv} {qv ⊕ [ ix 1 ]} (≺-≼-≺ {q} {p} {qv} qp (RO.after xo)) (≺-ext qv [])

      qX : ∀ {qv a} → oM N qv (out a) → q* ≺ laneX (st* N qv)
      qX {qv} xo = subst (q* ≺_) (lx-eq N xo) (≺-≼-≺ {q*} {RO.φ N qv} (≺-≼-≺ {q*} {sp*} {RO.φ N qv} qs* (RO.after-φ xo tt (nlv N xo))) (⊑-≼ (⊑-⊕ˡ (RO.φ N qv) (sub c₁ ∷ LS (st* N qv)))))

      lrow : ∀ {qv a k e} (xo : oM N qv (out a)) → LM a (qv ⊕ [ ix 1 ]) N k e → (qv ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k
           → Lvl (shownᵇ e) q q* k (φ′ N k)
      lrow {qv} {k = k} {e} xo y ly un nl =
        subst (Lvl (shownᵇ e) q q* k) (sym (lane-img N xo y ly))
          (down (cut (RL′.seen (RC N xo) N ⦃ rc-ok N xo ⦄ al′ (subst (Lvl true q q* (qv ⊕ [ ix 1 ])) (lx-eq N xo) (seen-src xo tt (nlv N xo) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N qv)))) (ql xo)) y un (lane-nl xo y ly nl)) (≺-trans {q} {qv ⊕ [ ix 1 ]} {k} (ql xo) ly)
                (≺-≼-≺ {q*} {laneX (st* N qv)} {φL (RC N xo) k} (qX xo)
                  (Rel.after-φ (Out.rel (LaneRec.lane (RC N xo))) ⦃ rc-ok N xo ⦄ y un (lane-nl xo y ly nl)))
                [] (lZs (RC N xo) k))

      row : ∀ {k e} → MJ.Jc N k e → Unpinned e → ¬ Late′ N k → Lvl (shownᵇ e) q q* k (φ′ N k)
      row (Joining.val {q = qv} xo) _ _ =
        subst (Lvl false q q* (qv ⊕ [ ix 0 ])) (sym (mg-φ-mark N xo))
          (lvl-wk (λ ()) (seen-src xo tt (nlv N xo) (ix 0 ∷ []) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ [])))
      row (Joining.step x) un nl          = srow x (λ ()) un nl
      row (Joining.opin x) () _
      row (Joining.oend x _) _ nl         = srow x (λ ()) tt nl
      row (Joining.opass x _) _ nl        = lvl-wk (λ ()) (srow x (λ ()) tt nl)
      row (Joining.lane xo _ (y , ly) _ _) un nl     = lrow xo y ly un nl
      row (Joining.lend xo _ (y , ly) _ _ _) _ nl    = lrow xo y ly tt nl
      row (Joining.lpass xo _ (y , ly) _ _ _) _ nl   = lvl-wk (λ ()) (lrow xo y ly tt nl)
      row (Joining.hand _ _ _ _ ()) _ _
      row (Joining.left _ _ _ _ _) () _
      row (Joining.run () _) _ _
      row (Joining.rend () _ _) _ _
      row (Joining.rpass () _ _) _ _
      row (Joining.rhand () _) _ _

      sput : ∀ {k l} → SrcPut N k l → Placed q q* k l
      sput {k} (l′ , x₁ , pu , eq , r) =
        subst (Placed q q* k) (sym (trans eq (srcAt-ˡ N l′)))
          (pl-sub* (cut-put (RS.seen N al′ cs qp) x₁ (pu , r)) (≺-≼-≺ {q*} {sp*} {l′} qs* (RO.after* (proj₂ r))) (srcZs N l′))

      lput′ : ∀ {qv a k e l} (xo : oM N qv (out a)) → LM a (qv ⊕ [ ix 1 ]) N k e → (qv ⊕ [ ix 1 ]) ≺ k → Put′ N k l → Placed q q* k l
      lput′ {qv} {a} {k} {e} {l} xo y ly pl = go (PB.lput-xr {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
        where
          Rc = RC N xo
          go : (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ × Σ _ (TR (LaneRec.tab* Rc) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ])
             → Placed q q* k l
          go (l′ , pu , r , x , refl) =
            pl-sub* (cut-put (RL′.seen Rc N ⦃ rc-ok N xo ⦄ al′ (subst (Lvl true q q* (qv ⊕ [ ix 1 ])) (lx-eq N xo) (seen-src xo tt (nlv N xo) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N qv)))) (ql xo)) y (pu , r))
              (≺-≼-≺ {q*} {laneX (st* N qv)} {l′} (qX xo) (Rel.after* (Out.rel (LaneRec.lane Rc)) (proj₂ r))) (x ∷ [])

      put : ∀ {k e l} → Part N k e → Put′ N k l → Placed q q* k l
      put (pmark xo) pl         = ⊥-elim (mark-put N xo pl)
      put (psrc x₀ _ _) pl      = sput (src-put N x₀ pl)
      put (plane xo y ly _ _) pl  = lput′ xo y ly pl
      put (phand _ _ _ _ _ ()) pl

    j-seen : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt Ψ ρ N q q* → Lvl true q q* p p* → q ≺ p → Alike (relMap R N) (TR (Pd op N)) q q*
    j-seen N al′ ct qp = alike (λ x un nl → Seen.row N al′ ct qp (j→ x) un nl) (λ x pl → Seen.put N al′ ct qp (part (j→ x)) (proj₁ pl))
      (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (pd-after {op} {N} x) eq))

    ----------------------------------------------------------------------
    -- EACH ROW AS ITS PART'S: linked to its image, a shown one cutting
    -- every hot alike, two apart as their images.

    module MJn = MergeCorr.Joiners.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

    lk-part : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Linked k (φ′ N k)
    lk-part N x un nl (pmark xo)         = lk-base N (PB.obase N x un nl (inj₂ (_ , _ , xo , refl)))
    lk-part N x un nl (psrc x₀ ne _)     = lk-base N (PB.obase N x un nl (inj₁ (_ , x₀ , ne)))
    lk-part N {k} x un nl (plane xo y ly ee _) =
      subst (Linked k) (sym (lane-img N xo y ly)) (linked-r* (RL′.linked (RC N xo) N ⦃ rc-ok N xo ⦄ y (unp₀ ee un) (lane-nl xo y ly nl)) (lZs (RC N xo) k))
    lk-part N x un nl (phand _ _ _ _ _ ())

    j-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Linked k (φ′ N k)
    j-linked N x un nl = lk-part N x un nl (part (j→ x))

    cuts-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → MJ.Jc N k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
    cuts-at N (Joining.val _) ()
    cuts-at N (Joining.step _) ()
    cuts-at N (Joining.opin _) ()
    cuts-at N {c} (Joining.oend x₀ _) _ =
      subst (AlignedAt Ψ ρ N c) (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c))))
        (alignedAt-r* {Ψ = Ψ} {ρ = ρ} (RS.cuts N x₀ tt) (srcZs N (RO.φ N c)))
    cuts-at N (Joining.opass _ _) ()
    cuts-at N {k} (Joining.lane xo _ (y , ly) _ _) sh =
      subst (AlignedAt Ψ ρ N k) (sym (lane-img N xo y ly)) (alignedAt-r* {Ψ = Ψ} {ρ = ρ} (RL′.cuts (RC N xo) N ⦃ rc-ok N xo ⦄ y sh) (lZs (RC N xo) k))
    cuts-at N {k} (Joining.lend xo _ (y , ly) _ _ _) _ =
      subst (AlignedAt Ψ ρ N k) (sym (lane-img N xo y ly)) (alignedAt-r* {Ψ = Ψ} {ρ = ρ} (RL′.cuts (RC N xo) N ⦃ rc-ok N xo ⦄ y tt) (lZs (RC N xo) k))
    cuts-at N (Joining.lpass _ _ _ _ _ _) ()
    cuts-at N (Joining.hand _ _ _ _ ())
    cuts-at N (Joining.left _ _ _ _ _) ()
    cuts-at N (Joining.run () _)
    cuts-at N (Joining.rend () _ _)
    cuts-at N (Joining.rpass () _ _)
    cuts-at N (Joining.rhand () _)

    j-cuts : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → T (shownᵇ e) → AlignedAt Ψ ρ N k (φ′ N k)
    j-cuts N x = cuts-at N (j→ x)

    -- Two rows' images ordered as the rows: two outer rows as their
    -- source rows, two of one lane as the lane's, and two of different
    -- parts as their parts are (`twin-x`).
    tw-bb : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′} → PB.Base N k → PB.Base N k′ → ¬ k ≡ k′ → Twin k (φ′ N k) k′ (φ′ N k′)
    tw-bb N (PB.base b e₀ x u nl zs zs* at img kd) (PB.base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) ne =
      dec (b ≟ᵖ b′)
        (λ { refl → ⊥-elim (ne (trans at (trans (cong (b ⊕ˡ_) (PB.base-one N x x′ kd kd′)) (sym at′)))) })
        (λ nb → subst₂ (λ z z′ → Twin _ z _ z′) (sym img) (sym img′)
                  (subst₂ (λ z z′ → Twin z (RO.φ N b ⊕ˡ zs*) z′ (RO.φ N b′ ⊕ˡ zs*′)) (sym at) (sym at′)
                    (twin-ext zs zs* zs′ zs*′ (rel-twin (Out.rest Os) N x x′ u u′ nl nl′ nb))))

    jtw : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
        → MJn.Pair N k k′ e e′ → Twin k (φ′ N k) k′ (φ′ N k′)
    jtw N {k} {k′} x x′ un un′ nl nl′ ne (MJn.same xo y ly ee y′ ly′ ee′) =
      subst₂ (λ z z′ → Twin k z k′ z′) (sym (lane-img N xo y ly)) (sym (lane-img N xo y′ ly′))
        (twin-ext [] (lZs (RC N xo) k) [] (lZs (RC N xo) k′)
          (rel-twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ y y′ (unp₀ ee un) (unp₀ ee′ un′) (lane-nl xo y ly nl) (lane-nl xo y′ ly′ nl′) ne))
    jtw N x x′ un un′ nl nl′ ne (MJn.outer o o′) = tw-bb N (PB.obase N x un nl o) (PB.obase N x′ un′ nl′ o′) ne
    jtw N x x′ un un′ nl nl′ ne (MJn.apart ap)   = PB.twin-x N x x′ un un′ nl nl′ ap
    jtw N x x′ un un′ nl nl′ ne (MJn.handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
    jtw N x x′ un un′ nl nl′ ne (MJn.handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

    j-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
            → ¬ φ′ N k ⊑ φ′ N k′
    j-apart N x x′ un un′ nl nl′ ne =
      proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (jtw N x x′ un un′ nl nl′ ne (MJn.pair (part (j→ x)) (part (j→ x′))))))))

    ----------------------------------------------------------------------
    -- A PUT BEFORE A LATER ROW (`put-apart`): apart from the row's image
    -- or on it, as the put's part places it against the row's part.  A
    -- lane's put on its end's image is read where `laneˢ` shows the end,
    -- under the end's reader, never one label down (`lPut`).

    module LCo = LaneCorr.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
    module EA = MergeEach.Each n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)

    -- A source put against a later outer row, split on the source's own.
    spa-sp : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
           → PB.Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → ¬ l′ ⊑ RO.φ N b′ ⊎ l′ ≡ RO.φ N b′
           → ¬ srcAt N l′ ⊑ (RO.φ N b′ ⊕ˡ zs*′) ⊎ srcAt N l′ ≡ RO.φ N b′ ⊕ˡ zs*′
    spa-sp N {l′ = l′} {b′} {zs*′ = zs*′} x₀ pu x′ u′ nl′ kd′ kb (inj₁ na) =
      inj₁ (subst (λ z → ¬ z ⊑ (RO.φ N b′ ⊕ˡ zs*′)) (sym (srcAt-ˡ N l′))
             (pa-ext (srcZs N l′) zs*′ (Corr.put-before (RO.corr N) x₀ pu x′ u′ nl′ kb) na))
    spa-sp N x₀ pu x′ u′ nl′ (inj₁ (_ , refl , _)) kb (inj₂ refl) = inj₂ (srcAt-ˡ N _)
    spa-sp N {b′ = b′} x₀ pu x′ u′ nl′ (inj₂ (_ , refl , a , refl)) kb (inj₂ refl) =
      inj₁ (subst (λ z → ¬ z ⊑ (RO.φ N b′ ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ ix 0 ∷ []))) (sym (EA.src-val N (proj₂ (PB.val-img N x′))))
             (apart-ext [] (ix 0 ∷ ix 0 ∷ []) (sib-apart w) (lt-up (ticks w 0))))
      where w = RO.φ N b′ ⊕ [ sub c₁ ]

    spa-go : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l′ b′ e₀′ zs′ zs*′} → oM N k skip → RO.Put N k l′ → oM N b′ e₀′ → Unpinned e₀′ → ¬ RO.Late N b′
           → PB.Kind N b′ e₀′ zs′ zs*′ → k ≺ b′ → ¬ srcAt N l′ ⊑ (RO.φ N b′ ⊕ˡ zs*′) ⊎ srcAt N l′ ≡ RO.φ N b′ ⊕ˡ zs*′
    spa-go N x₀ pu x′ u′ nl′ kd′ kb = spa-sp N x₀ pu x′ u′ nl′ kd′ kb (RS.put-apart N x₀ pu x′ u′ nl′ kb)

    spa-base : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l k′} → SrcPut N k l → PB.Base N k′ → k ≺ k′ → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
    spa-base N {k} (l′ , x₀ , pu , refl , _) (PB.base b′ e₀′ x′ u′ nl′ zs′ zs*′ at′ img′ kd′) lt =
      subst (λ w → ¬ srcAt N l′ ⊑ w ⊎ srcAt N l′ ≡ w) (sym img′) (spa-go N x₀ pu x′ u′ nl′ kd′ kb)
      where
        nb = PB.not-base N x₀ x′ kd′ at′ lt
        kb : k ≺ b′
        kb = ord-back [] zs′ (rel-pre (Out.rel Os) x₀ x′ nb) (rel-pre (Out.rel Os) x′ x₀ (λ e → nb (sym e))) (subst (k ≺_) at′ lt)

    -- A source put against a later lane row: the lane's subscription
    -- under the source's value, fair to the put.
    spa-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l q a k′ e′} → SrcPut N k l → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k′ e′ → (q ⊕ [ ix 1 ]) ≺ k′ → Unpinned e′
             → ¬ RL (RC N xo) k′ → ¬ l ⊑ φ′ N k′
    spa-lane N {k} {q = q} {a} {k′} (l′ , x₀ , pu , refl , _) xo y ly un nl =
      subst₂ (λ z w → ¬ z ⊑ w) (sym (srcAt-ˡ N l′)) (sym (lane-img N xo y ly))
        (apart-ext [] (lZs (RC N xo) k′) (proj₁ (proj₂ ah)) (proj₁ (proj₂ (proj₂ ah))))
      where
        nq : ¬ k ≡ q
        nq e = skip-out (RO.func x₀ (subst (λ z → oM N z (out a)) (sym e) xo))
        ah : Ahead k (l′ ⊕ˡ srcZs N l′) k′ (φL (RC N xo) k′)
        ah = RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₂ (below N xo) [] (srcZs N l′) x₀ pu nq) y un nl

    -- A lane's put against a row fair to the lane.
    lpa-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
             → LFair N q true k′ (φ′ N k′) → ¬ l ⊑ φ′ N k′
    lpa-fair N {k = k} {l = l} {k′ = k′} xo y ly pl F = go (lput N xo y ly pl)
      where
        go : LPut N xo k l → ¬ l ⊑ φ′ N k′
        go (l′ , pu , x , refl) = proj₁ (proj₂ (ahead-up (x ∷ []) (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ {k′} {φ′ N k′} F {k} {_} {l′} y pu)))

    lpa-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
              → PB.Base N k′ → k ≺ k′ → ¬ l ⊑ φ′ N k′
    lpa-outer N {q} {k = k} {l = l} {k′ = k′} xo y ly pl B lt = go (PB.outer-fair N xo B)
      where
        go : LFair N q true k′ (φ′ N k′) ⊎ PB.RootMark N xo k′ → ¬ l ⊑ φ′ N k′
        go (inj₁ F)    = lpa-fair N xo y ly pl F
        go (inj₂ (b , _ , xb , bu , refl)) =
          ⊥-elim (≺-irrefl {k} (≺-trans {k} {b ⊕ [ ix 0 ]} {k} lt (≺-trans {b ⊕ [ ix 0 ]} {q ⊕ [ ix 1 ]} {k} (PB.SO.mark-sub N xo xb bu) ly)))

    -- A lane's put against a later row of the lane: the lane's own,
    -- read one label down.
    lane-bf : ∀ N ⦃ _ : OkAt Sp N ⦄ (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l′ k′ e′} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
            → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
            → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′ → l′ ≼ φL Rc k′
    lane-bf N Rc x (inj₁ refl) pu x′ un′ nl′ lt       = Corr.put-before (Rel.corr (Out.rel (LaneRec.lane Rc)) N) x pu x′ un′ nl′ lt
    lane-bf N Rc x (inj₂ (_ , refl)) pu x′ un′ nl′ lt = Corr.pin-before (Rel.corr (Out.rel (LaneRec.lane Rc)) N) x pu x′ un′ nl′ lt

    -- The reader's label under a row the lane does not end at.
    lpa-end : ∀ N ⦃ _ : OkAt Sp N ⦄ (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k′ e*} → TR (LaneRec.tab* Rc) (φL Rc k′) e* → ¬ e* ≡ end → ∀ b → endAt (LaneRec.tab Rc) k′ ≡ b
            → φL Rc k′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ≡ φL Rc k′ ⊕ˡ lZs Rc k′
    lpa-end N Rc {k′} yr ne true h  =
      ⊥-elim (ne (Rel.func* (Out.rel (LaneRec.lane Rc)) yr (corr-end (Rel.corr (Out.rel (LaneRec.lane Rc)) N) (endAt-E (LaneRec.tab Rc) h))))
    lpa-end N Rc {k′} yr ne false h = trans (sym (LCo.out-F Rc h)) (lφ-ˡ Rc k′)

    -- Split on the lane's own put against the row, and on where the put
    -- lies under its lane's.
    lpa-sp : ∀ N ⦃ _ : OkAt Sp N ⦄ (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l l′ k′ e′ e*} → TR (LaneRec.tab Rc) k e → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r)
           → Rel.Put (Out.rel (LaneRec.lane Rc)) N k l′ → TR (LaneRec.tab* Rc) l′ e* → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] → ¬ e* ≡ end)
           → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′ → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′
           → ¬ l′ ⊑ Rel.φ (Out.rel (LaneRec.lane Rc)) N k′ ⊎ l′ ≡ Rel.φ (Out.rel (LaneRec.lane Rc)) N k′
           → (l ≡ l′ ⊕ [ sub (readerR (LaneRec.stE Rc)) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])
           → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
    lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₁ refl) =
      inj₁ (pa-ext (sub (readerR (LaneRec.stE Rc)) ∷ []) (lZs Rc k′) (lane-bf N Rc x es pu x′ un′ nl′ lt) na)
    lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₁ na) (inj₂ refl) =
      inj₁ (pa-ext (ix 0 ∷ []) (lZs Rc k′) (lane-bf N Rc x es pu x′ un′ nl′ lt) na)
    lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₁ refl) =
      inj₂ (lpa-end N Rc yr (nd refl) (endAt (LaneRec.tab Rc) k′) refl)
    lpa-sp N Rc {k′ = k′} x es pu yr nd x′ un′ nl′ lt (inj₂ refl) (inj₂ refl) =
      inj₁ (subst (λ zs → ¬ (φL Rc k′ ⊕ [ ix 0 ]) ⊑ (φL Rc k′ ⊕ˡ zs)) (sym (proj₂ (LCo.lzs-sub Rc k′)))
             (apart-ext [] (proj₁ (LCo.lzs-sub Rc k′)) (sib-row (φL Rc k′) (λ ())) (sib-row (φL Rc k′) (λ ()))))

    lpa-in : ∀ N ⦃ _ : OkAt Sp N ⦄ (Rc : LaneRec N) ⦃ _ : OkAt (LaneRec.Sl Rc) N ⦄ {k e l k′ e′} → TR (LaneRec.tab Rc) k e → lPut Rc k l → TR (LaneRec.tab Rc) k′ e′ → Unpinned e′
           → ¬ Rel.Late (Out.rel (LaneRec.lane Rc)) N k′ → k ≺ k′ → ¬ l ⊑ (φL Rc k′ ⊕ˡ lZs Rc k′) ⊎ l ≡ φL Rc k′ ⊕ˡ lZs Rc k′
    lpa-in N Rc x ((l′ , pu , _ , ex , e* , yr , nd , _) , _ , sp) x′ un′ nl′ lt =
      lpa-sp N Rc x (sp x) pu yr nd x′ un′ nl′ lt (RL′.put-apart Rc N x pu x′ un′ nl′ lt) ex

    pa-pair : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
            → MJn.Pair N k k′ e e′ → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
    pa-pair N {l = l} {k′} x pl x′ un′ nl′ lt (MJn.same xo y ly _ y′ ly′ ee′) =
      subst (λ z → ¬ l ⊑ z ⊎ l ≡ z) (sym (lane-img N xo y′ ly′))
        (lpa-in N (RC N xo) ⦃ rc-ok N xo ⦄ y (lane-put→ xo y ly pl) y′ (unp₀ ee′ un′) (lane-nl xo y′ ly′ nl′) lt)
    pa-pair N x pl x′ un′ nl′ lt (MJn.outer o o′) = spa-base N (outer-put N o pl) (PB.obase N x′ un′ nl′ o′) lt
    pa-pair N x pl x′ un′ nl′ lt (MJn.apart (inj₁ (o , _ , _ , xo′ , _ , y′ , ly′ , ee′ , _))) =
      inj₁ (spa-lane N (outer-put N o pl) xo′ y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′))
    pa-pair N x pl x′ un′ nl′ lt (MJn.apart (inj₂ (inj₁ ((_ , _ , xo , _ , y , ly , _ , _) , o′)))) =
      inj₁ (lpa-outer N xo y ly pl (PB.obase N x′ un′ nl′ o′) lt)
    pa-pair N x pl x′ un′ nl′ lt (MJn.apart (inj₂ (inj₂ (_ , _ , (_ , xo , _ , y , ly , _ , _) , (_ , xo′ , _ , y′ , ly′ , ee′ , _) , ne)))) =
      inj₁ (lpa-fair N xo y ly pl (PB.lane-fair N xo xo′ (λ e → ne (sym e)) y′ ly′ (unp₀ ee′ un′) (lane-nl xo′ y′ ly′ nl′)))
    pa-pair N x pl x′ un′ nl′ lt (MJn.handed (inj₁ (_ , _ , _ , _ , _ , _ , () , _)))
    pa-pair N x pl x′ un′ nl′ lt (MJn.handed (inj₂ (_ , _ , _ , _ , _ , _ , () , _)))

    j-put-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
    j-put-apart N x pl x′ un′ nl′ lt = pa-pair N x pl x′ un′ nl′ lt (MJn.pair (part (j→ x)) (part (j→ x′)))

    ----------------------------------------------------------------------
    -- A PIN'S PUT AGAINST A FAIR PAIR (`pin-fair`): every pin is a lane's,
    -- put where its lane puts it, on an elaborated pin the share's connect
    -- shows as the elaborated join's (`lPut`); the lane's own then.

    pin-inj : ∀ {X : Set} {x y : Pos} → _≡_ {A = Ev X} (pin x) (pin y) → x ≡ y
    pin-inj refl = refl

    pf-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* q a k r l p′} → Fair Ψ ρ N p p* true u u* → (xo : oM N q (out a)) → MJn.Runs N q
            → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → MJn.Kept N q k r → Put′ N k l → TR (Q′ N) l (pin p′)
            → u* ≺ p′ → u ≺ r
    pf-lane N {u} {u*} {q} {a} {k} {r} {l} {p′} F xo rn y ly kp pl yq h = go (lane-put→ xo y ly pl)
      where
        go : lPut (RC N xo) k l → u ≺ r
        go lp =
          RL′.pin-fair (RC N xo) N ⦃ rc-ok N xo ⦄ (fair-lane N xo F) {k} {r} {l′} {p₀} y pu yr′ (subst (u* ≺_) p≡ h)
          where
            Lp = proj₁ lp
            l′ = proj₁ Lp
            pu = proj₁ (proj₂ Lp)
            E = proj₂ (proj₂ (proj₂ (proj₂ Lp)))
            yr = proj₁ (proj₂ E)
            pn = proj₂ (proj₂ (proj₂ E))
            p₀ = proj₁ (pn y)
            yr′ : TR (LaneRec.tab* (RC N xo)) l′ (pin p₀)
            yr′ = subst (TR (LaneRec.tab* (RC N xo)) l′) (proj₁ (proj₂ (pn y))) yr
            at : l ≡ l′ ⊕ [ ix 0 ]
            at = proj₂ (proj₂ (pn y))
            row : TR (Q′ N) l (pin p₀)
            row = subst (λ z → TR (Q′ N) z (pin p₀)) (sym at)
                    (MJn.pin-row* N xo rn y ly kp (subst (lPut (RC N xo) k) at lp) (LCo.lane-pin-row (RC N xo) yr′)
                      (λ F′ lt → RL′.pin-fair (RC N xo) N ⦃ rc-ok N xo ⦄ F′ {k} {r} {l′} {p₀} y pu yr′ lt))
            p≡ : p′ ≡ p₀
            p≡ = pin-inj (Rel.func* R yq row)

    pf-jc : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u* k r l p′} → Fair Ψ ρ N p p* true u u* → TR (Pd op N) k (pin r) → MJ.Jc N k (pin r) → Put′ N k l
          → TR (Q′ N) l (pin p′) → u* ≺ p′ → u ≺ r
    pf-jc N F x (Joining.opin x₀) pl yq h                  = ⊥-elim (MJn.no-opin x x₀)
    pf-jc N F x (Joining.lane xo rn (y , ly) nc _) pl yq h = pf-lane N F xo rn y ly (inj₁ nc) pl yq h
    pf-jc N F x (Joining.left xo rn (y , ly) nr i) pl yq h = pf-lane N F xo rn y ly (inj₂ (i , nr)) pl yq h
    pf-jc N F x (Joining.run () _) pl yq h

    j-pin-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k r l p′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′)
               → u* ≺ p′ → u ≺ r
    j-pin-fair N F x = pf-jc N F x (j→ x)

    ----------------------------------------------------------------------
    -- THE JOINER'S PAIRS SEEN AS ANOTHER PART'S (`RestAt.bcorr-env`): its
    -- parts' pairs, each fair to every lane.  An outer pair is fair to a
    -- lane by the source's value (`OFair`), a lane's to another by the
    -- other's value fair to it; under a lane's shown row, what is fair to
    -- the lane is fair (`lane-sub`), and under the source's end, the
    -- source's pair or the lane's fair to the end's subscription.

    JXj : ℕ → Pos → Pos → Set₁
    JXj N z z* = EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Pd op N)) (φ′ N) (Late′ N) z z*

    lane-sub : ∀ N ⦃ _ : OkAt Sp N ⦄ {l ls l* ls* q a y e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y
             → ∀ {b u u*} → LFair N q b u u* → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) b u u*
    lane-sub N {l} {ls} {l*} {ls*} {q} {a} {y} xo z lz sh nl {b} {u} {u*} F = go (cons-of (lZs (RC N xo) y) l* ls*)
      where
        go : (Σ Label λ h → Σ (List Label) λ t → lZs (RC N xo) y ++ (l* ∷ ls*) ≡ h ∷ t)
           → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) b u u*
        go (h , t , eq) = subst (λ v → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) v b u u*)
          (trans (cong (φL (RC N xo) y ⊕ˡ_) (sym eq))
            (trans (⊕ˡ-++ _ (lZs (RC N xo) y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (lane-img N xo z lz)))))
          (fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {q = y ⊕ˡ (l ∷ ls)} {q* = φL (RC N xo) y ⊕ˡ (h ∷ t)}
            (λ {b′} {u′} {u*′} F′ → ord-down {b′} {u′} {u*′} {y} {φL (RC N xo) y} (l ∷ ls) (h ∷ t)
              (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ F′ z (sh-un sh) (lane-nl xo z lz nl)))
            (λ _ → jr-row-at N {l = l} {ls} {h} {t} xo z lz sh nl) (λ F′ → jr-row-fair N {l = l} {ls} {h} {t} xo z lz sh nl F′) F)

    -- Under the source's end, a pair fair to the end's subscription read
    -- from the source.
    end-sub : ∀ N {l ls l* ls* c z z*} → oM N c end → ¬ Late′ N c
            → (∀ {h t} → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*)
            → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) true z z*
    end-sub N {l} {ls} {l*} {ls*} {c} {z} {z*} x₀ nl F = go (cons-of (srcZs N (RO.φ N c)) l* ls*)
      where
        go : (Σ Label λ h → Σ (List Label) λ t → srcZs N (RO.φ N c) ++ (l* ∷ ls*) ≡ h ∷ t)
           → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (φ′ N c ⊕ˡ (l* ∷ ls*)) true z z*
        go (h , t , eq) = subst (λ v → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) v true z z*)
          (trans (cong (RO.φ N c ⊕ˡ_) (sym eq))
            (trans (⊕ˡ-++ _ (srcZs N (RO.φ N c)) (l* ∷ ls*))
              (cong (_⊕ˡ (l* ∷ ls*)) (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c)))))))
          (F {h} {t})

    -- A pair fair to every lane is fair under each shown row: the source's
    -- end's by `end`, a lane's by the lane.
    shown-fair : ∀ N {z z*} → (∀ {c l ls h t} → oM N c end → ¬ Late′ N c → ¬ z ⊑ c → LaneFree ρ N (c ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*)
               → (∀ {q a y e l ls l* ls*} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                  → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*)
               → ∀ {y e l ls l* ls*} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
               → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
    shown-fair N en ln (Joining.val _) ()
    shown-fair N en ln (Joining.step _) ()
    shown-fair N en ln (Joining.opin _) ()
    shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.oend x₀ _) _ nl nz lf = end-sub N {l = l} {ls} {l*} {ls*} x₀ nl (λ {h} {t} → en {l = l} {ls = ls} {h = h} {t = t} x₀ nl nz lf)
    shown-fair N en ln (Joining.opass _ _) ()
    shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.lane xo _ (y , ly) _ _) sh nl nz lf = ln {l = l} {ls} {l*} {ls*} xo y ly sh nl nz lf
    shown-fair N en ln {l = l} {ls} {l*} {ls*} (Joining.lend xo _ (y , ly) _ _ _) sh nl nz lf = ln {l = l} {ls} {l*} {ls*} xo y ly sh nl nz lf
    shown-fair N en ln (Joining.lpass _ _ _ _ _ _) ()
    shown-fair N en ln (Joining.hand _ _ _ _ ())
    shown-fair N en ln (Joining.left _ _ _ _ _) ()
    shown-fair N en ln (Joining.run () _)
    shown-fair N en ln (Joining.rend () _ _)
    shown-fair N en ln (Joining.rpass () _ _)
    shown-fair N en ln (Joining.rhand () _)

    jx-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → OX N z z* → JXj N z z*
    jx-outer N {z} {z*} (mkOX of ec (f₁ , f₂ , f₃)) =
        ec
      , (λ {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf → shown-fair N {z} {z*}
                       (λ {c} {l₀} {ls₀} {h} {t} x₀ nl′ nz′ lf′ → f₁ {c} {end} {l₀} {ls₀} {h} {t} x₀ tt (λ lt → nl′ (src-late← x₀ lt)) nz′ lf′)
                       (λ {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} xo y₀ ly sh′ nl′ nz′ lf′ → dec (⊑? z (q′ ⊕ [ ix 1 ]))
                          (λ u → proj₂ (proj₂ (proj₂ (of xo) u)) {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} y₀ ly sh′ nl′ nz′ lf′)
                          (λ nu → lane-sub N {l₀} {ls₀} {l₀*} {ls₀*} xo y₀ ly sh′ nl′ (proj₁ (of xo) nu)))
                       {y} {e} {l} {ls} {l*} {ls*} (j→ x) sh nl nz lf)
      , (λ F → f₂ (fair-src N F))
      , (λ F lf → f₃ (fair-src N F) lf)

    jx-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → LX N q a z z* → JXj N z z*
    jx-lane N {q} {a} {z} {z*} xo (mkLX lo ec own f₃) =
        ec
      , (λ {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf → shown-fair N {z} {z*}
                       (λ {c} {l₀} {ls₀} {h} {t} x₀ nl′ _ lf′ → en {c} {l₀} {ls₀} {h} {t} x₀ nl′ lf′)
                       (λ {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*} → ln {q′} {a′} {y′} {e′} {l₀} {ls₀} {l₀*} {ls₀*})
                       {y} {e} {l} {ls} {l*} {ls*} (j→ x) sh nl nz lf)
      , (λ F → proj₁ lo (fair-lane N xo F))
      , (λ F lf → f₃ (fair-lane N xo F) lf)
      where
        en : ∀ {c l ls h t} → oM N c end → ¬ Late′ N c → LaneFree ρ N (c ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) true z z*
        en {c} {l} {ls} {h} {t} x₀ nl lf =
          f₃ (proj₁ (below N xo) (l ∷ ls) (h ∷ t) x₀ tt (λ lt → nl (src-late← x₀ lt)) (λ e → end-out (RO.func x₀ (subst (λ w → oM N w (out a)) (sym e) xo)))) lf
        same : ∀ {q′ a′} → oM N q′ (out a′) → q′ ≡ q → a′ ≡ a
        same x refl = out-inj (RO.func x xo)
        ln : ∀ {q′ a′ y e l ls l* ls*} → oM N q′ (out a′) → LM a′ (q′ ⊕ [ ix 1 ]) N y e → (q′ ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
           → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
        ln {q′} {a′} {y} {e} {l} {ls} {l*} {ls*} xo′ y′ ly sh nl nz lf = dec (q′ ≟ᵖ q) (λ eq → mine eq (same xo′ eq) y′ ly)
          (λ ne → lane-sub N {l = l} {ls} {l*} {ls*} xo′ y′ ly sh nl
                    (subst (λ v → Fair Ψ ρ N (q′ ⊕ [ ix 1 ]) v true z z*) (lx-eq N xo′)
                      (f₃ (proj₁ (below N xo) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q′)) xo′ tt (nlv N xo′) ne) (jr-lane-free N xo (mkLX lo ec (λ {y₁} {e₁} {l₁} {ls₁} {l₁*} {ls₁*} → own {y₁} {e₁} {l₁} {ls₁} {l₁*} {ls₁*}) f₃) xo′ ne))))
          where
            mine : q′ ≡ q → a′ ≡ a → LM a′ (q′ ⊕ [ ix 1 ]) N y e → (q′ ⊕ [ ix 1 ]) ≺ y
                 → Fair Ψ ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
            mine refl refl y″ ly″ = own {l = l} {ls} {l*} {ls*} y″ ly″ sh nl nz lf

    -- Named with its arguments given and no type stated: under a stated
    -- one the result is compared first, every argument still unknown.
    pairs-by = JoinHangBy.HangBy.mg-bcorrX n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J H

    j-bcorr-env : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (Rel.Bd R N) (Rel.Bd* R N) (JXj N)
    j-bcorr-env N = pairs-by N (JXj N) (λ {z} {z*} → jx-outer N {z} {z*}) (λ {q} {a} {z} {z*} xo → jx-lane N {q} {a} {z} {z*} xo)

    ----------------------------------------------------------------------
    -- A PUT PAST EVERY EARLIER SHOWN ROW'S IMAGE (`put-past`): a shown row
    -- is a source's end or a lane's shown row.  An outer put is the
    -- source's: past an end's image as the source puts it past its row's,
    -- and past a lane row's as the lane orders the put fair to it.  A
    -- lane's put is the lane's own: past its own rows' as the lane puts
    -- it, and past a source end's or another lane's row's as the lane
    -- puts ahead of a row fair to it.

    -- A lane's row of a value seen as another of the same value's.
    lane-at : ∀ N {q q′ a a′ k e₀} (xo : oM N q (out a)) → oM N q′ (out a′) → q′ ≡ q → LM a′ (q′ ⊕ [ ix 1 ]) N k e₀ → (q′ ⊕ [ ix 1 ]) ≺ k
            → Σ (LM a (q ⊕ [ ix 1 ]) N k e₀) λ _ → (q ⊕ [ ix 1 ]) ≺ k
    lane-at N {q} {k = k} {e₀} xo xo′ refl y′ ly′ =
      subst (λ v → Σ (LM v (q ⊕ [ ix 1 ]) N k e₀) λ _ → (q ⊕ [ ix 1 ]) ≺ k) (out-inj (RO.func xo′ xo)) (y′ , ly′)

    -- A source end's image, and a source put past it.
    pp-end-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {c k′ l} → oM N c end → SrcPut N k′ l → c ≺ k′ → φ′ N c ≺ l
    pp-end-src N {c} x₀ (l′ , xs , pu , refl , e* , y*) lt =
      subst₂ _≺_ (sym (trans (mg-φ-src N x₀ (λ ()) tt) (srcAt-ˡ N (RO.φ N c)))) (sym (srcAt-ˡ N l′))
        (ord-ext (srcZs N (RO.φ N c)) (srcZs N l′) (flat-ap (Out.rel Os) (proj₂ (img-row (Out.rel Os) N x₀ tt)) y* pl) pl)
      where
        pl : RO.φ N c ≺ l′
        pl = RS.put-past N x₀ tt (nl-ev (RO.corr N) x₀ (λ ())) xs (pu , e* , y*) lt

    -- A lane's put past a row fair to the lane before it.
    pp-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ l k₁} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l
            → LFair N q true k₁ (φ′ N k₁) → k₁ ≺ k → φ′ N k₁ ≺ l
    pp-fair N {k = k} {l = l} {k₁ = k₁} xo y ly pl F lt = go (lput N xo y ly pl)
      where
        go : LPut N xo k l → φ′ N k₁ ≺ l
        go (l′ , pu , x , refl) =
          ≺-≼-≺ {φ′ N k₁} {l′} {l′ ⊕ [ x ]} (proj₁ (ahead-back (RL′.put-ahead (RC N xo) N ⦃ rc-ok N xo ⦄ {k₁} {φ′ N k₁} F {k} {_} {l′} y pu) lt))
            (⊑-≼ {l′} {l′ ⊕ [ x ]} ([ x ] , refl))

    -- A lane's put past a source end before it: the end fair to the lane,
    -- no marker of a value.
    pp-end-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {c q a k e₀ l} → TR (Pd op N) c end → oM N c end → ¬ Late′ N c → (xo : oM N q (out a))
                → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → c ≺ k → φ′ N c ≺ l
    pp-end-lane N {c} {q} {l = l} x x₀ nl xo y ly pl lt = go (PB.outer-fair N xo (PB.obase N x tt nl (inj₁ (_ , x₀ , λ ()))))
      where
        go : LFair N q true c (φ′ N c) ⊎ PB.RootMark N xo c → φ′ N c ≺ l
        go (inj₁ F) = pp-fair N xo y ly pl F lt
        go (inj₂ (_ , _ , xb , _ , eq)) = ⊥-elim (RO.flat xb (subst (λ z → oM N z end) eq x₀))

    pp-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {c k′ e′ l} → TR (Pd op N) c end → oM N c end → ¬ Late′ N c → Part N k′ e′ → Put′ N k′ l → c ≺ k′ → φ′ N c ≺ l
    pp-end N x x₀ nl (pmark xo) pl lt              = ⊥-elim (mark-put N xo pl)
    pp-end N x x₀ nl (psrc xs _ _) pl lt           = pp-end-src N x₀ (src-put N xs pl) lt
    pp-end N x x₀ nl (plane xo y ly _ _) pl lt     = pp-end-lane N x x₀ nl xo y ly pl lt
    pp-end N x x₀ nl (phand _ _ _ _ _ ()) pl lt

    -- A source put past a lane's row before it, fair to the lane.
    pp-lane-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ k′ l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e₀
                → ¬ RL (RC N xo) k → SrcPut N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane-src N {q} {a} {k} {k′ = k′} xo y ly un nlL (l′ , xs , pu , refl , _) lt =
      subst₂ _≺_ (sym (lane-img N xo y ly)) (sym (srcAt-ˡ N l′)) (ord-ext (lZs (RC N xo) k) [] (proj₂ ab) (proj₁ ab))
      where
        nq : ¬ k′ ≡ q
        nq e = skip-out (RO.func xs (subst (λ z → oM N z (out a)) (sym e) xo))
        ab : (φL (RC N xo) k ≺ (l′ ⊕ˡ srcZs N l′)) × ¬ φL (RC N xo) k ⊑ (l′ ⊕ˡ srcZs N l′)
        ab = ahead-back (RL′.twin (RC N xo) N ⦃ rc-ok N xo ⦄ (proj₂ (below N xo) [] (srcZs N l′) xs pu nq) y un nlL) lt

    -- A lane's put past its own row before it, as the lane puts it.
    pp-lane-own : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ k′ e₀′ l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                → T (shownᵇ e₀) → ¬ RL (RC N xo) k → LM a (q ⊕ [ ix 1 ]) N k′ e₀′ → (q ⊕ [ ix 1 ]) ≺ k′ → Put′ N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane-own N {k = k} {k′ = k′} {l = l} xo y ly sh nlL y′ ly′ pl lt = go (lane-put→ xo y′ ly′ pl)
      where
        go : lPut (RC N xo) k′ l → φ′ N k ≺ l
        go ((l′ , pu , _ , ex , e* , yr , _ , _) , _ , _) = subst (_≺ l) (sym (lane-img N xo y ly)) (by ex)
          where
            pl′ : φL (RC N xo) k ≺ l′
            pl′ = RL′.put-past (RC N xo) N ⦃ rc-ok N xo ⦄ y sh nlL y′ (pu , e* , yr) lt
            na : ¬ φL (RC N xo) k ⊑ l′
            na = flat-ap (Out.rel (LaneRec.lane (RC N xo))) (proj₂ (img-row (Out.rel (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ y sh)) yr pl′
            at : ∀ {x} → l ≡ l′ ⊕ [ x ] → (φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺ l
            at {x} eq = subst ((φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺_) (sym eq) (ord-ext (lZs (RC N xo) k) (x ∷ []) na pl′)
            by : ∀ {x x′} → l ≡ l′ ⊕ [ x ] ⊎ l ≡ l′ ⊕ [ x′ ] → (φL (RC N xo) k ⊕ˡ lZs (RC N xo) k) ≺ l
            by (inj₁ eq) = at eq
            by (inj₂ eq) = at eq

    pp-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e₀ k′ e′ l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e₀ → (q ⊕ [ ix 1 ]) ≺ k
            → T (shownᵇ e₀) → ¬ RL (RC N xo) k → Part N k′ e′ → Put′ N k′ l → k ≺ k′ → φ′ N k ≺ l
    pp-lane N xo y ly sh nlL (pmark xo′) pl lt    = ⊥-elim (mark-put N xo′ pl)
    pp-lane N xo y ly sh nlL (psrc xs _ _) pl lt  = pp-lane-src N xo y ly (sh-un sh) nlL (src-put N xs pl) lt
    pp-lane N {q} xo y ly sh nlL (plane {q = q′} xo′ y′ ly′ _ _) pl lt =
      dec (q′ ≟ᵖ q)
        (λ e₁ → pp-lane-own N xo y ly sh nlL (proj₁ (lane-at N xo xo′ e₁ y′ ly′)) (proj₂ (lane-at N xo xo′ e₁ y′ ly′)) pl lt)
        (λ ne → pp-fair N xo′ y′ ly′ pl (PB.lane-fair N xo′ xo (λ e → ne (sym e)) y ly (sh-un sh) nlL) lt)
    pp-lane N xo y ly sh nlL (phand _ _ _ _ _ ()) pl lt

    pp-at : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l} → TR (Pd op N) k e → MJ.Jc N k e → T (shownᵇ e) → ¬ Late′ N k → Part N k′ e′ → Put′ N k′ l
          → k ≺ k′ → φ′ N k ≺ l
    pp-at N x (Joining.val _) ()
    pp-at N x (Joining.step _) ()
    pp-at N x (Joining.opin _) ()
    pp-at N x (Joining.oend x₀ _) _ nl pt pl lt                 = pp-end N x x₀ nl pt pl lt
    pp-at N x (Joining.opass _ _) ()
    pp-at N x (Joining.lane xo _ (y , ly) _ _) sh nl pt pl lt    = pp-lane N xo y ly sh (lane-nl xo y ly nl) pt pl lt
    pp-at N x (Joining.lend xo _ (y , ly) _ _ _) _ nl pt pl lt  = pp-lane N xo y ly tt (lane-nl xo y ly nl) pt pl lt
    pp-at N x (Joining.lpass _ _ _ _ _ _) ()
    pp-at N x (Joining.hand _ _ _ _ ())
    pp-at N x (Joining.left _ _ _ _ _) ()
    pp-at N x (Joining.run () _)
    pp-at N x (Joining.rend () _ _)
    pp-at N x (Joining.rpass () _ _)
    pp-at N x (Joining.rhand () _)

    j-put-past : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R N
    j-put-past N x sh nl x′ (pl , _) lt = pp-at N x (j→ x) sh nl (part (j→ x′)) pl lt

    rest : RestAt Ψ ρ p p* R
    rest = record
      { linked = j-linked ; cuts = j-cuts ; seen = j-seen
      ; bcorr-env = j-bcorr-env ; apart = j-apart ; put-apart = j-put-apart ; put-past = j-put-past ; twin = j-twin ; put-ahead = j-put-ahead
      ; pin-fair = j-pin-fair ; fair-below = j-fair-below ; fair-apart = j-fair-apart ; fair-mark = j-fair-mark }

    joined : Joined op Sp
    joined = record { rel = R ; rest = rest ; bd-same = same-bd }
