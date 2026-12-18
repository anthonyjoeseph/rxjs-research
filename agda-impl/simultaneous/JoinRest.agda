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
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; Label; ix; sub; _⊕_; _≟ᵖ_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; Ev; out; end; module Joining)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans)
import quickcheck.Tabled as Tb
open import Data.List.Relation.Unary.All using (All)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.TableEnv using (Ren; EnvR; maps; lw; lw*; Admits; Aligned; Linked; Alike; Cut; Off; relMap; shownᵇ;
  Fair; Order; Ahead; Twin; Parts; EnvCut; BdFair; RestAt; Out; _⊕ˡ_; ⊑-⊕ˡ; fair-to; fair-ord; ord-down; ahead-up; twin-ext; linked-l*; linked-r*)
open import simultaneous.LaneEndSched using (laneXt)
open import simultaneous.JoinHang using (module JoinHang; sib-twin)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeCorr using (dec)

-- A path's descendants, the path extended.
⊕ˡ-++ : ∀ x (as bs : List Label) → x ⊕ˡ (as ++ bs) ≡ (x ⊕ˡ as) ⊕ˡ bs
⊕ˡ-++ x []       bs = refl
⊕ˡ-++ x (a ∷ as) bs = ⊕ˡ-++ (x ⊕ [ a ]) as bs

-- A path continued below a label is a path of one label more.
cons-of : ∀ (as : List Label) b bs → Σ Label λ h → Σ (List Label) λ t → as ++ (b ∷ bs) ≡ h ∷ t
cons-of []       b bs = b , bs , refl
cons-of (a ∷ as) b bs = a , as ++ (b ∷ bs) , refl

module JoinRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; Pd; sp*; c₁)
  module JH = JoinHang n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open JH using (module Base; module HangBy; module MCo)


  module RestBy (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*)
                (J : MCo.Joiners.Joiner Os Ls Lc al lk) (H : Base.Hangs Os Ls Lc al lk J) where
    open Base Os Ls Lc al lk J using (op; φ′; Put′; Late′; Q′; oM; LM; RC; RL; LaneRec; st*; LFair; LS; below; lZs; lφ-ˡ; lput-x;
      srcZs; srcAt-ˡ; SrcPut; src-put; outer-put; Part; pmark; psrc; plane; part; j→; unp₀; lane-nl; lane-φ; lane-put→;
      src-late←; mg-φ-src; module MJ)
    module PB = MCo.OrdBy Os Ls Lc al lk J
    module MJs = MCo.Joiners Os Ls Lc al lk
    module RO = Rel (Out.rel Os)
    module RS = RestAt (Out.rest Os)
    R = HangBy.rel Os Ls Lc al lk J H
    Ψ = maps env

    -- A lane's record, its stream's order facts.
    module RL′ {N} (L : LaneRec N) = RestAt (Out.rest (LaneRec.lane L))

    φL : ∀ {N} → LaneRec N → Pos → Pos
    φL {N} L = Rel.φ (Out.rel (LaneRec.lane L)) N

    nlv : ∀ N {q a} → oM N q (out a) → ¬ RO.Late N q
    nlv N xo = nl-ev (RO.corr N) xo (λ ())

    -- A lane row's image is the lane's, read one path down.
    lane-img : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
             → φ′ N k ≡ φL (RC N xo) k ⊕ˡ lZs (RC N xo) k
    lane-img N {k = k} xo y ly = trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)

    ----------------------------------------------------------------------
    -- FAIRNESS CARRIED TO THE PARTS.  A pair fair to the flatMap is fair
    -- to its source, subscribed under the share, and through the
    -- source's value to each lane.

    fair-src : ∀ N {b u u*} → Fair Ψ ρ N p p* b u u* → Fair Ψ ρ N p sp* b u u*
    fair-src N = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*} {q = p} {q* = sp*}
      (λ {b} {u} {u*} F → ord-down {b} {u} {u*} {p} {p*} [] (ix 1 ∷ _ ∷ _ ∷ ix 1 ∷ []) (fair-ord F))

    fair-lane : ∀ N {q a} → oM N q (out a) → ∀ {b u u*} → Fair Ψ ρ N p p* b u u* → LFair N q b u u*
    fair-lane N {q} xo = fair-to {Ψ = Ψ} {ρ = ρ} {N = N} {p = p} {p* = p*}
      (λ {b} {u} {u*} F → ord-down {b} {u} {u*} {q} {RO.φ N q} (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) (RS.twin N (fair-src N F) xo tt (nlv N xo)))

    ----------------------------------------------------------------------
    -- ORDER AGAINST A FAIR PAIR (`twin`, `put-ahead`): each row is its
    -- part's, ordered as the part orders it.

    tw-base : ∀ N {b u u* k} → Fair Ψ ρ N p p* b u u* → PB.Base N k → Order b u u* k (φ′ N k)
    tw-base N {b} {u} {u*} F (PB.base b₀ e₀ x₀ u₀ nl₀ zs zs* at img _) =
      subst₂ (Order b u u*) (sym at) (sym img) (ord-down {b} {u} {u*} {b₀} {RO.φ N b₀} zs zs* (RS.twin N (fair-src N F) x₀ u₀ nl₀))

    tw-lane : ∀ N {b u u* q a k e} → Fair Ψ ρ N p p* b u u* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k
            → Unpinned e → ¬ RL (RC N xo) k → Order b u u* k (φ′ N k)
    tw-lane N {b} {u} {u*} {k = k} F xo y ly un nl =
      subst (Order b u u* k) (sym (lane-img N xo y ly))
        (ord-down {b} {u} {u*} {k} {φL (RC N xo) k} [] (lZs (RC N xo) k) (RL′.twin (RC N xo) N (fair-lane N xo F) y un nl))

    tw-part : ∀ N {b u u* k e} → Fair Ψ ρ N p p* b u u* → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Order b u u* k (φ′ N k)
    tw-part N F x un nl (pmark xo)         = tw-base N F (PB.obase N x un nl (inj₂ (_ , _ , xo , refl)))
    tw-part N F x un nl (psrc x₀ ne _)     = tw-base N F (PB.obase N x un nl (inj₁ (_ , x₀ , ne)))
    tw-part N F x un nl (plane xo y ly ee) = tw-lane N F xo y ly (unp₀ ee un) (lane-nl xo y ly nl)

    j-twin : ∀ N {b u u*} → Fair Ψ ρ N p p* b u u* → ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Order b u u* k (φ′ N k)
    j-twin N F x un nl = tw-part N F x un nl (part (j→ x))

    -- No marker is put.
    mark-put : ∀ N {q a l} → oM N q (out a) → Put′ N (q ⊕ [ ix 0 ]) l → ⊥
    mark-put N xo pl = RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl)))

    -- A lane's put, the lane's own one label down.
    LPut : ∀ N {q a} → oM N q (out a) → Pos → Pos → Set
    LPut N xo k l = Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]

    lput : ∀ N {q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → LPut N xo k l
    lput N {k = k} xo y ly pl = lput-x {N} {RC N xo} {k} (lane-put→ xo y ly pl)

    ah-src : ∀ N {u u* k l} → Fair Ψ ρ N p p* true u u* → SrcPut N k l → Ahead k l u u*
    ah-src N {u} {u*} {k} F (l′ , x₀ , pu , eq , _) =
      subst (λ z → Ahead k z u u*) (sym (trans eq (srcAt-ˡ N l′))) (ahead-up (srcZs N l′) (RS.put-ahead N (fair-src N F) x₀ pu))

    ah-lane : ∀ N {u u* q a k e l} → Fair Ψ ρ N p p* true u u* → (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → LPut N xo k l
            → Ahead k l u u*
    ah-lane N F xo y (l′ , pu , x , refl) = ahead-up (x ∷ []) (RL′.put-ahead (RC N xo) N (fair-lane N xo F) y pu)

    ah-part : ∀ N {u u* k e l} → Fair Ψ ρ N p p* true u u* → Part N k e → Put′ N k l → Ahead k l u u*
    ah-part N F (pmark xo) pl         = ⊥-elim (mark-put N xo pl)
    ah-part N F (psrc x₀ ne _) pl     = ah-src N F (src-put N x₀ pl)
    ah-part N F (plane xo y ly ee) pl = ah-lane N F xo y (lput N xo y ly pl)

    j-put-ahead : ∀ N {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k e l} → TR (Pd op N) k e → Put′ N k l → Ahead k l u u*
    j-put-ahead N F x pl = ah-part N F (part (j→ x)) pl

    ----------------------------------------------------------------------
    -- ROWS FAIR TO A PAIR (`fair-apart`, `fair-below`, `fair-mark`).
    -- Each part's rows are fair to a pair its record holds them fair to.

    -- The flatMap's rows and puts fair to a pair, from each part's.
    module Asm (N : ℕ) {w w* : Pos} {Keep : Pos → Set}
      (SB  : ∀ {k} → PB.Base N k → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
      (SPt : ∀ {k l} → SrcPut N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*))
      (LR  : ∀ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k → Keep k
           → ∀ zs zs* → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*))
      (LPt : ∀ {q a k e l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → LPut N xo k l → Keep k
           → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)) where

      row : ∀ {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Part N k e → Keep k → ∀ zs zs*
          → Fair Ψ ρ N w w* true (k ⊕ˡ zs) (φ′ N k ⊕ˡ zs*)
      row x un nl (pmark xo)         = SB (PB.obase N x un nl (inj₂ (_ , _ , xo , refl)))
      row x un nl (psrc x₀ ne _)     = SB (PB.obase N x un nl (inj₁ (_ , x₀ , ne)))
      row x un nl (plane xo y ly ee) = LR xo y ly (unp₀ ee un) nl

      put : ∀ {k e l} → Part N k e → Put′ N k l → Keep k → ∀ zs zs* → Fair Ψ ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
      put (pmark xo) pl         = ⊥-elim (mark-put N xo pl)
      put (psrc x₀ ne _) pl     = SPt (src-put N x₀ pl)
      put (plane xo y ly ee) pl = LPt xo y ly (lput N xo y ly pl)

      parts : Parts Ψ ρ R N w w* Keep
      parts = (λ zs zs* x un nl kk → row x un nl (part (j→ x)) kk zs zs*) , (λ zs zs* x pl kk → put (part (j→ x)) pl kk zs zs*)

    bse : ∀ {N k} → PB.Base N k → Pos
    bse (PB.base b₀ _ _ _ _ _ _ _ _ _) = b₀

    -- The hooks read off the source's parts and a lane's.
    sb-of : ∀ N {w w* K} → Parts Ψ ρ (Out.rel Os) N w w* K → ∀ {k} (B : PB.Base N k) → K (bse B) → ∀ zs zs*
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
    j-fair-apart : ∀ N {w w*} → Fair Ψ ρ N p p* true w w* → Parts Ψ ρ R N w w* (λ _ → ⊤)
    j-fair-apart N F = Asm.parts N (λ B _ → sb-of N SP B tt) (λ sp _ → spt-of N SP sp tt)
      (λ xo y ly un nl _ → lr-of N xo (LP xo) y ly un nl tt) (λ xo y ly lp _ → lpt-of N xo (LP xo) y lp tt)
      where
        SP = RS.fair-apart N (fair-src N F)
        LP : ∀ {q a} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N _ _ (λ _ → ⊤)
        LP xo = RL′.fair-apart (RC N xo) N (fair-lane N xo F)

    -- Under the source's end: the source's other rows, and every lane,
    -- whose value is another row.
    fb-src : ∀ N {l ls l* ls* c} → oM N c end → ¬ Late′ N c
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
             (λ xo y ly un nl′ _ → lr-of N xo (LP xo) y ly un nl′ tt) (λ xo y ly lp _ → lpt-of N xo (LP xo) y lp tt))
          where
            SP = RS.fair-below N {l = l} {ls = ls} {l* = h} {ls* = t} x₀ tt nl₀
            w*-eq : RO.φ N c ⊕ˡ (h ∷ t) ≡ φ′ N c ⊕ˡ (l* ∷ ls*)
            w*-eq = trans (cong (RO.φ N c ⊕ˡ_) (sym eq)) (trans (⊕ˡ-++ _ (srcZs N (RO.φ N c)) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym img)))
            LP : ∀ {q a} (xo : oM N q (out a)) → Parts Ψ ρ (Out.rel (LaneRec.lane (RC N xo))) N (c ⊕ˡ (l ∷ ls)) (RO.φ N c ⊕ˡ (h ∷ t)) (λ _ → ⊤)
            LP xo = RL′.fair-apart (RC N xo) N (proj₁ (below N xo) (l ∷ ls) (h ∷ t) x₀ tt nl₀ (λ e → not-c xo (sym e)))
            kb : ∀ {k} (B : PB.Base N k) → ¬ k ≡ c → ¬ bse B ≡ c
            kb (PB.base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₁ (refl , _))) ne = λ e → ne (trans at e)
            kb (PB.base b₀ e₀ x₁ u₁ nl₁ ys ys* at img′ (inj₂ (_ , _ , _ , refl))) _ = not-c x₁

    -- A lane's shown row: its rows and puts under the row fair below it.
    postulate
      fb-lane : ∀ N {l ls l* ls* q a y e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e)
              → ¬ Late′ N y → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)

    fb : ∀ N {l ls l* ls* y e} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y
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

    j-fair-below : ∀ N {y e l ls l* ls*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y
                 → Parts Ψ ρ R N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    j-fair-below N {l = l} {ls} {l*} {ls*} x = fb N {l = l} {ls} {l*} {ls*} (j→ x)

    fm-lane : ∀ N {q a y e u u* w w*} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y
            → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
    fm-lane N {y = y} xo z lz sh nl yu yu* lk tw =
      RL′.fair-mark (RC N xo) N z sh (lane-nl xo z lz nl) yu
        (⊑-trans (subst (φL (RC N xo) y ⊑_) (sym (lane-img N xo z lz)) (⊑-⊕ˡ (φL (RC N xo) y) (lZs (RC N xo) y))) yu*) lk tw

    -- A shown row's mark: its part's.
    fm : ∀ N {y e u u* w w*} → MJ.Jc N y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u* → Linked u u* → Twin u u* w w*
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

    j-fair-mark : ∀ N {y e u u* w w*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Late′ N y → y ⊑ u → φ′ N y ⊑ u*
                → Linked u u* → Twin u u* w w* → Fair Ψ ρ N w w* true u u*
    j-fair-mark N x = fm N (j→ x)

    postulate
      j-linked    : ∀ N {k e} → TR (Pd op N) k e → Unpinned e → ¬ Late′ N k → Linked k (φ′ N k)
      j-cuts      : ∀ N {k e} → TR (Pd op N) k e → T (shownᵇ e) → Aligned Ψ ρ k (φ′ N k)
      j-self      : ∀ N {k e} → TR (Pd op N) k e → T (shownᵇ e) → ∀ N′ → Alike (relMap R N′) (Off k (TR (Pd op N′))) k (φ′ N k)
      j-self-at   : ∀ {N N′ k e e′} → TR (Pd op N) k e → T (shownᵇ e) → TR (Pd op N′) k e′ → T (shownᵇ e′) → φ′ N k ≡ φ′ N′ k
      j-self-flat : ∀ {N N′ k e l ys e′} → TR (Pd op N) k e → T (shownᵇ e) → TR (Pd op N′) (k ⊕ (l ∷ ys)) e′ → ⊥
      j-seen      : ∀ {q q*} → Aligned Ψ ρ q q* → Cut true q q* p p* → q ≺ p → ∀ N → Alike (relMap R N) (TR (Pd op N)) q q*
      j-bcorr-env : ∀ N → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (Rel.Bd R N) (Rel.Bd* R N)
                                     (λ z z* → EnvCut Ψ ρ N z z* × BdFair Ψ ρ N p p* (TR (Pd op N)) (φ′ N) (Late′ N) z z*)
      j-apart     : ∀ N {k k′ e e′} → TR (Pd op N) k e → TR (Pd op N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Late′ N k → ¬ Late′ N k′ → ¬ k ≡ k′
                  → ¬ φ′ N k ⊑ φ′ N k′
      j-put-apart : ∀ N {k e l k′ e′} → TR (Pd op N) k e → Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′ → ¬ Late′ N k′ → k ≺ k′
                  → ¬ l ⊑ φ′ N k′ ⊎ l ≡ φ′ N k′
      j-pin-fair  : ∀ N {u u*} → Fair Ψ ρ N p p* true u u* → ∀ {k r l p′} → TR (Pd op N) k (pin r) → Put′ N k l → TR (Q′ N) l (pin p′)
                  → u* ≺ p′ → u ≺ r

    rest : RestAt Ψ ρ p p* R
    rest = record
      { linked = j-linked ; cuts = j-cuts ; self = j-self ; self-at = j-self-at ; self-flat = j-self-flat ; seen = j-seen
      ; bcorr-env = j-bcorr-env ; apart = j-apart ; put-apart = j-put-apart ; twin = j-twin ; put-ahead = j-put-ahead
      ; pin-fair = j-pin-fair ; fair-below = j-fair-below ; fair-apart = j-fair-apart ; fair-mark = j-fair-mark }
