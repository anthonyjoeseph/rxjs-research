{-# OPTIONS --guardedness #-}

-- A JOINER'S HANGS: each part's pair and how its rows settle across
-- cuts, over any joiner whose lanes run and are cut off as its `Joiner`
-- says; `JoinHangBy` joins them.  What the joiner owes beyond its correspondence
-- is `Base.Hangs`: its boundaries the join's, its cut agreeing across a
-- pair, and its end and lanes settling as its parts do.
--
-- A JOIN ROW IS A MERGE ROW AT ITS PLACE (`Relax.relax`): every lane's
-- rows, cut or not, are the merge's, so no join row lies over any lane's
-- boundary, as no merge row does.
module simultaneous.JoinHang where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.Maybe using (nothing)
import Data.Maybe as M
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; EmissionSet; module Joining)
open import simultaneous.LaneEndSched using (laneX; laneXt)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊑-snoc; ⊑-refl)
open import denotation.Laws.BoundedInv using (first-child)
open import simultaneous.TakeCut using (inst-⊕)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-≺-≺; ≼-or-≻; ≺-irrefl; ≼-split; ≺-absurd; ≼-trans; ≺-≼-≺)
open import denotation.Laws.Count using (⊑?)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; past-child)
open import simultaneous.HorizonTree using (Cut; bd; bdP)
open import simultaneous.HorizonJoin using (module MergeJ; module JoinJ; module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.HorizonJoinPair using (module JoinPair)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; retarget)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.CutParts using (merge-tr←)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev; off*-mark; rel-pull; rel-put-pull; Same)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA)
open import simultaneous.PosDown using (past-ext; ext⇔)
open import simultaneous.TablePos using (asRow; Ren; Tab; Tab*; wk; _⊕ˡ_; Order; twin-sym; ord-ext; ⊑-⊕ˡ; Twin)
open import simultaneous.TableDen using (Aligned; Admits; tab-func; dbd)
open import simultaneous.TableFair using (leading; LinkedOn; lv-of; BdFair; Free)
open import simultaneous.TableEnv using (EnvR; maps; lw; lw*; SameBd; Out; RestAt; EnvCut)
open import Function using (Equivalence; _⇔_; mk⇔)
open import simultaneous.MergeCorr using (dec; skip-out)

open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)
import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.MergeParts using (module MergeParts)
open import simultaneous.LaneOver using (module LaneOver)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.LaneBd using (module LaneBd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- A path continued below a label is a path of one label more.
cons-of : ∀ (as : List Label) b bs → Σ Label λ h → Σ (List Label) λ t → as ++ (b ∷ bs) ≡ h ∷ t
cons-of []       b bs = b , bs , refl
cons-of (a ∷ as) b bs = a , as ++ (b ∷ bs) , refl

-- An order one way, read the other way round: neither pair's second
-- over the other's, nor the first's over the second's.
ord-back : ∀ {k z u v} → (k ≺ u ⇔ z ≺ v) → ¬ v ⊑ z → ¬ u ⊑ k → (u ≺ k ⇔ v ≺ z)
ord-back {k} {z} {u} {v} o nv nu = mk⇔ fw bw
  where
    fw : u ≺ k → v ≺ z
    fw h with ≼-or-≻ v z
    ... | inj₂ zv = ⊥-elim (≺-irrefl {u} (≺-trans {u} {k} {u} h (Equivalence.from o zv)))
    ... | inj₁ vz with ≼-split {v} {z} vz
    ...   | inj₁ lt = lt
    ...   | inj₂ eq = ⊥-elim (nv (subst (v ⊑_) eq (⊑-refl v)))
    bw : v ≺ z → u ≺ k
    bw h with ≼-or-≻ u k
    ... | inj₂ ku = ⊥-elim (≺-irrefl {v} (≺-trans {v} {z} {v} h (Equivalence.to o ku)))
    ... | inj₁ uk with ≼-split {u} {k} uk
    ...   | inj₁ lt = lt
    ...   | inj₂ eq = ⊥-elim (nu (subst (u ⊑_) eq (⊑-refl u)))

-- Past a position and not over its guard, past the guard.
kid : ∀ x {c} → x ≺ c → ¬ c ⊑ (x ⊕ [ ix 0 ]) → (x ⊕ [ ix 0 ]) ≺ c
kid x {c} lt nu with ≼-or-≻ c (x ⊕ [ ix 0 ])
... | inj₂ gt = gt
... | inj₁ le with ≼-split {c} {x ⊕ [ ix 0 ]} le
...   | inj₁ lt′  = ⊥-elim (first-child x lt lt′)
...   | inj₂ refl = ⊥-elim (nu (⊑-refl (x ⊕ [ ix 0 ])))

-- Two orderings chained.
chain : ∀ {k z w w′ z*} → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z) → (w ≺ z* → w′ ≺ z*) × (w′ ≺ z* → w ≺ z*)
      → (k ≺ z → w′ ≺ z*) × (w′ ≺ z* → k ≺ z)
chain (f , g) (f′ , g′) = (λ lt → f′ (f lt)) , (λ lt → g (g′ lt))

-- A pair ordered against another keeps the other's image off its own.
ord-off : ∀ {u u* z z*} → Twin u u* z z* → ¬ u* ⊑ z*
ord-off (_ , _ , _ , _ , a , _) = a

module Relax {A B : Set} (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B) (Runs : ℕ → Pos → Set) (Off : ℕ → Pos → Pos → Set) where
  module RJ = JoinJ o L Runs Off
  module MJ₀ = MergeJ o L

  oend₀ : ∀ {N c} → o N c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  oend₀ x (yesᵈ d) = end , Joining.oend x d
  oend₀ x (noᵈ nd) = skip , Joining.opass x nd

  lend₀ : ∀ {N q a c} → o N q (out a) → RJ.Lane N q a c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  lend₀ x y (yesᵈ d) = end , Joining.lend x tt y (λ ()) (λ ()) d
  lend₀ x y (noᵈ nd) = skip , Joining.lpass x tt y (λ ()) (λ ()) nd

  relax : ∀ {N y e} → (∀ c → Dec (MJ₀.J.Done N c)) → RJ.Jc N y e → Σ (Ev B) (MJ₀.Jc N y)
  relax d (Joining.val x)                  = skip , Joining.val x
  relax d (Joining.step x)                 = skip , Joining.step x
  relax d (Joining.opin x)                 = _ , Joining.opin x
  relax d (Joining.oend {c} x _)           = oend₀ x (d c)
  relax d (Joining.opass {c} x _)          = oend₀ x (d c)
  relax d (Joining.lane x _ y _ w)         = _ , Joining.lane x tt y (λ ()) w
  relax d (Joining.lend {c = c} x _ y _ _ _)  = lend₀ x y (d c)
  relax d (Joining.lpass {c = c} x _ y _ _ _) = lend₀ x y (d c)
  relax d (Joining.hand _ _ _ _ ())
  relax d (Joining.left x _ y _ ins)       = _ , Joining.left x tt y (λ ()) ins
  relax d (Joining.run () _)
  relax d (Joining.rend () _ _)
  relax d (Joining.rpass () _ _)
  relax d (Joining.rhand () _)

module JoinHang {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open ShareBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (share-bd→; share-bd←)

  ----------------------------------------------------------------------
  -- A JOINER'S PARTS' PAIRS, and what the joiner owes besides.
  module Base {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) where
      open Parts Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk) public
      module LB = LaneBd.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
      module MJs = MergeCorr.Joiners n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk
      module LO = LaneOver.Over n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J
      module MJn = MergeCorr.Joiners.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

      open MJs using (oM; oM*; LM; LM*; RC; RL; mergeJ; rc-ok; rc-ok<; mg-lane-same; each-func) renaming (mg-val← to mc-val←) public
      open MJn using (Q′; φ′; Late′; Put′; bk′; pb-few′; mg-φ-src; mg-φ-mark; src-late←; src-late→; img-mark; j*→; lane-nl; lane-put→;
        j→; j←; mark-late; lane-φ; lane-late→; no-opin; src-put←; lane-row; lane-put←; Part; pmark; psrc; plane; phand; part; unp₀;
        held-apart; module MJ; module MJ*; op; Runs; Off; Runs*; Off*; runs→; runs←; off-up; tr←; tr*←) public
      open MergeOrd.OrdBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (lx-eq; mg-after-φ; mg-in-bk; mg-put-split; LFair; LS; below; lane-fair; lane-good; src-nlane; twin-lane; mark-twin; lput-x;
        srcAt-ˡ; srcZs; SrcPut; src-put; outer-put; lφ-ˡ; lZs; lput-xr; module Fields) public
      open MergeParts.SeatOrdOf n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk MJs.mergeSeat J using (src-fresh; lane-fresh) public
      open LO using (val*-⊑-lane) public

      -- THE JOINER'S HANGS: its outer's boundaries, and each running
      -- lane's before its cut; each partnered with its image's.  The
      -- joiner is the join of its parts on both sides (`Joiner.tr→`), so
      -- its pair is `JoinPair`'s over the parts' pairs at the tree's
      -- boundaries, restricted to the rows the listing shows.
      BdoM BdoM* : ℕ → Pos → Tag → Set
      BdoM  N = bdP n s ρ uρ (dbd (lw env)) p N
      BdoM* N = bd n eachS ρ*c uρ*c (dbd Dc) c₁ N

      BdL* : A → Pos → ℕ → Pos → Tag → Set
      BdL* a w = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) w

      BdLM BdLM* : ℕ → Pos → A → Pos → Tag → Set
      BdLM  N q a = bdP n (f a) ρ uρ (dbd (lw env)) (q ⊕ [ ix 1 ]) N
      BdLM* N q a = BdL* a (q ⊕ [ ix 1 ]) N

      -- THE OUTER'S MAP: a value at its elaborated value, `each`'s row
      -- under the shared hot's; any other row where the merge puts it.
      φo : ℕ → Pos → Pos
      φo N k = if isVal N k then val* N k else φ′ N k

      -- The source's elaborated boundaries, at the share's subscription.
      BdS* : ℕ → Pos → Tag → Set
      BdS* N = bd n (elab (wk ρι) s) ρ*s uρ*s (dbd Ds) sp* N

      -- `each` hangs as its shared hot does.
      opaque
        unfolding shD
        mg-each-bd→ : ∀ N {b g} → BdoM* N b g → BdS* N b g
        mg-each-bd→ N (outerB x)      = share-bd→ N x
        mg-each-bd→ N (laneB _ _ () _)
        mg-each-bd→ N (laneH _ _ () _)

        mg-each-bd← : ∀ N {b g} → BdS* N b g → BdoM* N b g
        mg-each-bd← N y = outerB (share-bd← N y)

      module JP (N : ℕ) = JoinPair (JoinJ.Lane oM LM Runs Off N) (oM N) (Ended (oM N)) (Runs N) (Off N)
        (JoinJ.Lane oM* LM* Runs* Off* N) (oM* N) (Ended (oM* N)) (Runs* N) (Off* N) (λ _ → ⊥) (λ _ → ⊥)
        (BdoM N) (BdLM N) (BdoM* N) (BdLM* N) (λ _ → ⊥) (λ _ _ → ⊥)
        (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put′ N) (Put′ N) (λ _ _ → Put′ N)

      -- What more each part's pairs carry: an outer pair the source's, a
      -- lane's pair its lane's (`RestAt.bcorr-env`).  Records, so that a
      -- consumer's copy compares with this one by name and never by
      -- contents.
      record OX (N : ℕ) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkOX
        field
          o-cut  : EnvCut (maps env) ρ N z z*
          o-bd   : LO.OBd N z z*

      --
      -- The lane's is declared over an abstract lane record, then applied: a
      -- record's field types unfold every transparent name in them, and a
      -- value's lane record (`valRec`) unfolds into its whole lane.
      module PairsBy (RC′ : ∀ N {q a} → oM N q (out a) → LaneRec N) where
        record LX (N : ℕ) (q : Pos) (a : A) (z z* : Pos) : Set₁ where
          no-eta-equality ; pattern
          constructor mkLX
          field
            l-val  : oM N q (out a)
            l-cut  : EnvCut (maps env) ρ N z z*
            l-bd   : BdFair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (LM a (q ⊕ [ ix 1 ]) N) (Rel.φ (Out.rel (LaneRec.lane (RC′ N l-val))) N) (RL (RC′ N l-val)) z z*

      open PairsBy RC public

      -- A PAIR ORDERING WHAT IS FAIR TO A VALUE'S LANE CUTS THE VALUE AS
      -- ITS IMAGE: the value's guard, under its row and before the lane,
      -- is fair to the lane (`LaneOver.lane-sib`); the value lies just before
      -- its guard, which the pair lies over on neither side.
      mg-lane-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → (∀ {u u*} → LFair N q asRow u u* → Free (maps env) ρ N asRow u z → Twin u u* z z*)
                  → (q ≺ z → val* N q ≺ z*) × (val* N q ≺ z* → q ≺ z)
      mg-lane-val N {q} {a} {z} {z*} xo ord = fw , bw
        where
          v = val* N q
          tw : Twin (q ⊕ [ ix 0 ]) (v ⊕ [ ix 0 ]) z z*
          tw = ord (LO.lane-sib N xo 0 (λ ())) (inj₂ (leading (LO.kid-fresh 0 xo)))
          fw : q ≺ z → v ≺ z*
          fw h = ≺-trans {v} {v ⊕ [ ix 0 ]} {z*} (≺-ext v []) (Equivalence.to (proj₁ tw) (kid q h (proj₁ (proj₂ (proj₂ (proj₂ tw))))))
          bw : v ≺ z* → q ≺ z
          bw h = ≺-trans {q} {q ⊕ [ ix 0 ]} {z} (≺-ext q []) (Equivalence.from (proj₁ tw) (kid v h (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ tw)))))))

      -- A put outer row is the source's, its placement under the source's:
      -- past it, so the source's lies before what it does.
      mg-o-pa : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
              → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
              → PA (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutAfter N z z*
      mg-o-pa N _ _ _ _ (inj₂ ())
      mg-o-pa N {z} {z*} _ _ _ pa {k} {l} (inj₁ ((_ , x) , pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq , _) =
            pa ((skip , x₀) , pu) (≼-≺-≺ {l′} {l} {z*} (subst (l′ ≼_) (sym (trans eq (srcAt-ˡ N l′))) (⊑-≼ (⊑-⊕ˡ l′ (srcZs N l′)))) lt)

      -- A value's image is its value's row in the elaborated outer.
      φo-val : ∀ N {q a} → oM N q (out a) → φo N q ≡ val* N q
      φo-val N {q} x = cong (λ c → if c then val* N q else φ′ N q) (MergeHeld.mg-is-val n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N x)

      -- Every value of the elaborated outer is a value's image.
      mg-val← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q* a*} → oM* N q* (out a*) → Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q
      mg-val← N y = let (q , a , x , eq) = mc-val← N y in q , a , x , trans eq (sym (φo-val N x))

      -- A value's marker under its image.
      mg-φ-val : ∀ N {q a} → oM N q (out a) → φ′ N (q ⊕ [ ix 0 ]) ≡ φo N q ⊕ [ ix 0 ]
      mg-φ-val N x = trans (mg-φ-mark N x) (cong (_⊕ [ ix 0 ]) (sym (φo-val N x)))

      mg-nl-out : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → ¬ Late′ N q
      mg-nl-out N x l = nl-ev (Rel.corr (Out.rel Os) N) x (λ ()) (src-late→ x l)

      mg-val→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ A λ a* → oM* N (φo N q) (out a*)
      mg-val→ N {a = a} x = a , subst (λ z → oM* N z (out a)) (sym (φo-val N x)) (each-row x)

      -- The merge reads its outer's other rows where the outer's map does.
      mg-φ-outer : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → φ′ N k ≡ φo N k
      mg-φ-outer N {k} x nv = cong (λ c → if c then val* N k else φ′ N k) (sym (MergeHeld.mg-not-val n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N x nv))

      -- An image of the source's values lies over no mark of its
      -- elaborated boundaries.
      module TBs = Cuts.Bounded (tree-bounded false n s* ρ*s uρ*s Ds sp* adS)

      src-off* : ∀ N {z* y e} → Mark (BdS* N) z* → Cut n s* ρ*s sp* N y e → ¬ y ⊑ z*
      src-off* N (_ , _ , bd , inj₁ refl) y = TBs.gap bd y
      src-off* N (_ , _ , bd , inj₂ refl) y yr = TBs.gap bd y (⊑-trans yr (TBs.held-under bd))

      -- Nor does a skip of the source's.
      mg-skip-off* : ∀ N ⦃ _ : OkAt Sp N ⦄ {z* k} → Mark (BdS* N) z* → oM N k skip → ¬ Rel.Late (Out.rel Os) N k → ¬ Rel.φ (Out.rel Os) N k ⊑ z*
      mg-skip-off* N (b , g , bd , eq) x nlo = off*-mark (Out.rel Os) (skip , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) bd , eq)

      val-img : ∀ N ⦃ _ : OkAt Sp N ⦄ {k a} → oM N k (out a) → Σ (Ev (IE A)) (Cut n s* ρ*s sp* N (Rel.φ (Out.rel Os) N k))
      val-img N x = [ (λ { ((e′ , y , _) , _) → e′ , y }) , (λ { (() , _) }) ]′ (Corr.row→ (Rel.corr (Out.rel Os) N) x tt)

      -- Where `each` shows a source row is a descendant of the row: past
      -- a boundary the row lies over not exactly when the row is.
      src-ext : ∀ N {o b} → ¬ o ⊑ b → (o ≺ b → srcAt N o ≺ b) × (srcAt N o ≺ b → o ≺ b)
      src-ext N {o} {b} no = go (outAt (Tab n s* ρ*s sp* N) o)
        where
          go : ∀ c → (o ≺ b → (if c then (o ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else o ⊕ [ sub c₁ ]) ≺ b)
                   × ((if c then (o ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else o ⊕ [ sub c₁ ]) ≺ b → o ≺ b)
          go true  = past-ext {o} {b} (sub c₁) (ix 0 ∷ []) no
          go false = past-ext {o} {b} (sub c₁) [] no

      -- And forward: the source's placement is a row of the elaborated
      -- source, so over none of its marks, and `each` shows it past them
      -- where it lies past them.
      mg-o-pb : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
              → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
              → PB (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutBefore N z z*
      mg-o-pb N _ _ _ _ (inj₂ ())
      mg-o-pb N {z} {z*} _ mz* _ pb {k} {l} (inj₁ ((_ , x) , pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq , (_ , r)) =
            subst (_≺ z*) (sym eq) (proj₁ (src-ext N {l′} {z*} (src-off* N mz* r)) (pb ((skip , x₀) , pu) lt))

      -- THE SOURCE'S END, read through the shared hot, which ends where the
      -- source does: below the image of an end, which lies over no mark.
      mg-o-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* k} → Mark (BdoM N) z → Mark (BdS* N) z*
               → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
               → oM N k end → ¬ Late′ N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      mg-o-end N {z} {z*} {k} mz (b , g , bd , eq) btw x nl =
        retarget {k} {z} {z*} {srcφ N k} {φ′ N k} (mg-φ-src N x (λ ()) tt)
          (chain {k} {z} {RO.φ N k} {srcφ N k} {z*} (btw (end , x , tt , nlo))
            (src-ext N {RO.φ N k} {z*} (off*-mark (Out.rel Os) (end , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) bd , eq))))
        where
          module RO = Rel (Out.rel Os)
          nlo = λ l → nl (src-late← x l)

      -- THE MERGE'S OUTER ROWS cut a pair of the source's boundaries alike
      -- where the source's rows do: a value at its elaborated value, a
      -- skip through the shared hot, each a descendant of the source's
      -- image, which lies over no mark.
      mg-o-btw : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
               → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z* → JP.IO.Between N z z*
      mg-o-btw N mz mz* btw (inj₂ ())
      mg-o-btw N mz mz* btw (inj₁ (pin _ , _ , () , _))
      mg-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (out a , x , _ , nl)) =
        retarget {k} {z} {z*} {val* N k} {φo N k} (φo-val N x)
          (chain {k} {z} {RO.φ N k} {val* N k} {z*} (btw (out a , x , tt , λ l → nl (src-late← x l)))
            (past-ext {RO.φ N k} {z*} (sub c₁) (ix 1 ∷ ix 0 ∷ []) (src-off* N mz* (proj₂ (val-img N x)))))
        where module RO = Rel (Out.rel Os)
      mg-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (skip , x , _ , nl)) =
        retarget {k} {z} {z*} {srcφ N k} {φo N k} (trans (sym (mg-φ-outer N x (λ ()))) (mg-φ-src N x (λ ()) tt))
          (chain {k} {z} {RO.φ N k} {srcφ N k} {z*} (btw (skip , x , tt , nlo))
            (src-ext N {RO.φ N k} {z*} (mg-skip-off* N mz* x nlo)))
        where
          module RO = Rel (Out.rel Os)
          nlo = λ l → nl (src-late← x l)
      mg-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (end , x , _ , nl)) =
        retarget {k} {z} {z*} {φ′ N k} {φo N k} (sym (mg-φ-outer N x (λ ()))) (mg-o-end N mz mz* btw x nl)

      -- THE OUTER'S PAIR: the source's, at the tree's boundaries on both
      -- sides, the elaborated one's through `each`; each pair the source's.
      mg-outer-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → JP.IO.BCorrX N (OX N)
      mg-outer-bcorr N = record { to = to′ ; from = from′ }
        where
          RO = Out.rel Os
          module IB = Inter (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N)
          X₀ : Pos → Pos → Set₁
          X₀ z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p sp* (oM N) (Rel.φ RO N) (Rel.Late RO N) z z*
          C : IB.BCorrX X₀
          C = RestAt.bcorr-env (Out.rest Os) N
          module C = Inter.BCorrX C

          ox : ∀ {z z*} → X₀ z z* → OX N z z*
          ox (ec , bf) = mkOX ec bf

          tagTo : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd RO N b g → Rel.Bd* RO N b* g* → IB.TagToX X₀ g g* → JP.IO.TagToX N (OX N) g g*
          tagTo _ _ _ _ IB.plain-free             = Inter.plain-free
          tagTo x y _ _ (IB.both-held btw x′)   = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) (ox x′)

          tagFrom : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd RO N b g → Rel.Bd* RO N b* g* → IB.TagFromX X₀ g g* → JP.IO.TagFromX N (OX N) g g*
          tagFrom _ _ _ _ IB.elab-free            = Inter.elab-free
          tagFrom x y _ _ (IB.both-held btw x′) = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) (ox x′)

          to′ : ∀ {b g} → BdoM N b g → Σ Pos λ b* → Σ Tag λ g* → BdoM* N b* g* × JP.IO.Between N b b* × JP.IO.PutAfter N b b* × OX N b b* × JP.IO.TagToX N (OX N) g g*
          to′ x =
            let x₀ = SameBd.from (Out.bd-pin Os) x
                (b* , g* , y , btw , pa , xr , tg) = C.to x₀
                y′ = SameBd.to (Out.bd-pin* Os) y
            in b* , g* , mg-each-bd← N y′ , mg-o-btw N (mark x) (mark y′) btw , mg-o-pa N (mark x) (mark y′) btw pa , ox xr , tagTo x y′ x₀ y tg

          from′ : ∀ {b* g*} → BdoM* N b* g* → Σ Pos λ b → Σ Tag λ g → BdoM N b g × JP.IO.Between N b b* × JP.IO.PutBefore N b b* × OX N b b* × JP.IO.TagFromX N (OX N) g g*
          from′ y =
            let y′ = mg-each-bd→ N y
                y₀ = SameBd.from (Out.bd-pin* Os) y′
                (b , g , x , btw , pb , xr , tg) = C.from y₀
                x′ = SameBd.to (Out.bd-pin Os) x
            in b , g , x′ , mg-o-btw N (mark x′) (mark y′) btw , mg-o-pb N (mark x′) (mark y′) btw pb , ox xr , tagFrom x′ y′ x y₀ tg

      -- A VALUE'S LANE'S PAIR: its record's, at the tree's boundaries on
      -- both sides, the elaborated one's through `laneˢ` (`LaneBd`).  A
      -- lane row's image is the record's under a reader label, off the
      -- record's marks; a placement one label under the record's, which
      -- lands on an elaborated row, so off them too.
      -- A value's elaborated lane's boundaries, under its elaborated value.
      bdl*-sv : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → st* N q ≡ val* N q ⊕ [ ix 1 ]
      bdl*-sv N xo = st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N xo))

      bdl*-to : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} → oM N q (out a) → BdL* a (st* N q) N b g → BdLM* N (val* N q) a b g
      bdl*-to N {q} {a} {b} {g} xo y = subst (λ w → BdL* a w N b g) (bdl*-sv N xo) y

      bdl*-from : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a b g} → oM N q (out a) → BdLM* N (val* N q) a b g → BdL* a (st* N q) N b g
      bdl*-from N {q} {a} {b} {g} xo y = subst (λ w → BdL* a w N b g) (sym (bdl*-sv N xo)) y

      mg-lane-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a*} → oM N q (out a) → oM* N (φo N q) (out a*) → JP.IL.BCorrX N q a (φo N q) a* (LX N q a)
      mg-lane-bcorr N {q} {a} {a*} xo x* =
        subst₂ (λ q* a′ → JP.IL.BCorrX N q a q* a′ (LX N q a)) (sym (φo-val N xo)) (sym a≡) lcorr
        where
          a≡ : a* ≡ a
          a≡ = each-func (subst (λ w → oM* N w (out a*)) (φo-val N xo) x*) (each-row xo)
          R = RC N xo
          instance
            rcI : OkAt (LaneRec.Sl R) N
            rcI = rc-ok N xo
          RL′ = Out.rel (LaneRec.lane R)
          module LA = LaneBd.Over.At n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc (lv-of {Ψ = maps env} {y = p} {y* = p*} lk)
            a (st* N q) (LaneRec.adm* R)
          module IR = Inter (Own (TR (LaneRec.tab R)) (Rel.Late RL′ N)) (Rel.φ RL′ N) (OwnPut (TR (LaneRec.tab R)) (Rel.Put RL′ N)) (Rel.Bd RL′ N) (Rel.Bd* RL′ N)
          XR : Pos → Pos → Set₁
          XR z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (TR (LaneRec.tab R)) (Rel.φ RL′ N) (Rel.Late RL′ N) z z*
          C : IR.BCorrX XR
          C = RestAt.bcorr-env (Out.rest (LaneRec.lane R)) N
          module C = Inter.BCorrX C

          btw : ∀ {z z*} → Mark (Rel.Bd* RL′ N) z* → IR.Between z z* → JP.IL.Between N q a (val* N q) a z z*
          btw {z} {z*} mz* b {k} (inj₁ (e , (y , ly) , un , nl)) =
            retarget {k} {z} {z*} {Rel.φ RL′ N k ⊕ˡ lZs R k} {φ′ N k} (trans (lane-φ xo y ly) (lφ-ˡ R k))
              (chain {k} {z} {Rel.φ RL′ N k} {Rel.φ RL′ N k ⊕ˡ lZs R k} {z*} (b o) (ext⇔ (lZs R k) (off*-mark RL′ o mz*)))
            where
              o : Own (TR (LaneRec.tab R)) (Rel.Late RL′ N) k
              o = e , y , un , lane-nl xo y ly nl
          btw mz* b (inj₂ ())

          pa : ∀ {z z*} → IR.PutAfter z z* → JP.IL.PutAfter N q a (val* N q) a z z*
          pa {z} {z*} h {k} {l} (inj₁ ((e , y , ly) , pl)) lt =
            h ((e , y) , proj₁ (proj₂ w))
              (≺-trans {proj₁ w} {proj₁ w ⊕ [ proj₁ (proj₂ (proj₂ w)) ]} {z*} (≺-ext (proj₁ w) []) (subst (_≺ z*) (proj₂ (proj₂ (proj₂ w))) lt))
            where w = lput-x {N} {R} {k} {l} (lane-put→ xo y ly pl)
          pa h (inj₂ ()) lt

          pb : ∀ {z z* g*} → Rel.Bd* RL′ N z* g* → IR.PutBefore z z* → JP.IL.PutBefore N q a (val* N q) a z z*
          pb {z} {z*} y h {k} {l} (inj₁ ((e , yk , ly) , pl)) lt =
            subst (_≺ z*) (sym (proj₂ (proj₂ (proj₂ (proj₂ w)))))
              (past-child {proj₁ w} {z*} (proj₁ (proj₂ (proj₂ (proj₂ w)))) (h ((e , yk) , proj₁ (proj₂ w)) lt)
                (Cuts.Bounded.gap (Rel.bounded* RL′) y (proj₂ (proj₁ (proj₂ (proj₂ w))))))
            where w = lput-xr {N} {R} {k} {l} (lane-put→ xo yk ly pl)
          pb y h (inj₂ ()) lt

          lord : ∀ {z z*} → XR z z* → LX N q a z z*
          lord (ec , bf) = mkLX xo ec bf

          tagTo : ∀ {b b* g g*} → Rel.Bd RL′ N b g → Rel.Bd* RL′ N b* g* → IR.TagToX XR g g* → JP.IL.TagToX N q a (val* N q) a (LX N q a) g g*
          tagTo _ _ IR.plain-free          = Inter.plain-free
          tagTo x y (IR.both-held b xr)    = Inter.both-held (btw (mark-q y) b) (lord xr)

          tagFrom : ∀ {b b* g g*} → Rel.Bd RL′ N b g → Rel.Bd* RL′ N b* g* → IR.TagFromX XR g g* → JP.IL.TagFromX N q a (val* N q) a (LX N q a) g g*
          tagFrom _ _ IR.elab-free         = Inter.elab-free
          tagFrom x y (IR.both-held b xr)  = Inter.both-held (btw (mark-q y) b) (lord xr)

          to-at : ∀ {b g} → Rel.Bd RL′ N b g
                → (Σ Pos λ b* → Σ Tag λ g* → Rel.Bd* RL′ N b* g* × IR.Between b b* × IR.PutAfter b b* × XR b b* × IR.TagToX XR g g*)
                → Σ Pos λ b* → Σ Tag λ g* → BdLM* N (val* N q) a b* g* × JP.IL.Between N q a (val* N q) a b b*
                  × JP.IL.PutAfter N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagToX N q a (val* N q) a (LX N q a) g g*
          to-at x′ (b* , g* , y , b , pa′ , xr , tg) =
            b* , g* , bdl*-to N xo (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane R)) y)) , btw (mark y) b , pa pa′ , lord xr , tagTo x′ y tg

          from-at : ∀ {b* g*} → Rel.Bd* RL′ N b* g*
                  → (Σ Pos λ b → Σ Tag λ g → Rel.Bd RL′ N b g × IR.Between b b* × IR.PutBefore b b* × XR b b* × IR.TagFromX XR g g*)
                  → Σ Pos λ b → Σ Tag λ g → BdLM N q a b g × JP.IL.Between N q a (val* N q) a b b*
                    × JP.IL.PutBefore N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagFromX N q a (val* N q) a (LX N q a) g g*
          from-at y′ (b , g , x , bt , pb′ , xr , tg) =
            b , g , SameBd.to (Out.bd-pin (LaneRec.lane R)) x , btw (mark y′) bt , pb y′ pb′ , lord xr , tagFrom x y′ tg

          to′ : ∀ {b g} → BdLM N q a b g → Σ Pos λ b* → Σ Tag λ g* → BdLM* N (val* N q) a b* g* × JP.IL.Between N q a (val* N q) a b b*
              × JP.IL.PutAfter N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagToX N q a (val* N q) a (LX N q a) g g*
          to′ x = to-at x′ (C.to x′)
            where x′ = SameBd.from (Out.bd-pin (LaneRec.lane R)) x

          from′ : ∀ {b* g*} → BdLM* N (val* N q) a b* g* → Σ Pos λ b → Σ Tag λ g → BdLM N q a b g × JP.IL.Between N q a (val* N q) a b b*
                × JP.IL.PutBefore N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagFromX N q a (val* N q) a (LX N q a) g g*
          from′ y = from-at y′ (C.from y′)
            where y′ = SameBd.from (Out.bd-pin* (LaneRec.lane R)) (LA.lane-bd→ (bdl*-from N xo y))

          lcorr : JP.IL.BCorrX N q a (val* N q) a (LX N q a)
          lcorr = record { to = to′ ; from = from′ }

      -- A value's row carries one value.
      mg-o-func : ∀ N {q a a′} → oM N q (out a) → oM N q (out a′) → a ≡ a′
      mg-o-func N x x′ = o-inj (tab-func n s uρ (lw env) ad x x′)
        where
          o-inj : ∀ {a a′} → _≡_ {A = Ev A} (out a) (out a′) → a ≡ a′
          o-inj refl = refl

      -- Every lane's boundary is the merge's.
      mg-laneB : ∀ {N q a b g} → oM N q (out a) → BdLM N q a b g → jbd (mergeᶠ nothing) N b g
      mg-laneB {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB {g = held r} x b₀ = laneH x tt b₀ (λ ())

      mg-laneB* : ∀ {N q a b g} → oM* N q (out a) → BdLM* N q a b g → jbd* (mergeᶠ nothing) N b g
      mg-laneB* {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB* {g = held r} x b₀ = laneH x tt b₀ (λ ())

      module Rx  = Relax oM LM Runs Off
      module Rx* = Relax oM* LM* Runs* Off*

      -- No join row lies over the merge's boundaries: it is a merge row.
      mg-gap : ∀ {N b g y e} → jbd (mergeᶠ nothing) N b g → JP.J.JoinT N y e → ¬ y ⊑ b
      mg-gap {N} b₀ y = Cuts.Bounded.gap (jtree (mergeᶠ nothing)) b₀ (merge-tr← n f s uρ p {N} (proj₂ (Rx.relax (MJs.Joiner.done? mergeJ N) y)))

      mg-gap* : ∀ {N b g y e} → jbd* (mergeᶠ nothing) N b g → JP.J*.JoinT N y e → ¬ y ⊑ b
      mg-gap* {N} b₀ y = Cuts.Bounded.gap (jbounded* (mergeᶠ nothing)) b₀
        (merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} (proj₂ (Rx*.relax (MJs.Joiner.done*? mergeJ N) y)))

      -- No merge row lies over a connect a boundary waits on: the
      -- boundary lies under it, and no row over the boundary.
      -- A value's marker is imaged at its elaborated value's.
      mg-img-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → Σ (Ev (IE B)) (JP.J*.JoinT N (φ′ N (q ⊕ [ ix 0 ])))
      mg-img-val N x = proj₁ im , j*→ (proj₁ (proj₂ im))
        where im = img-mark N x

      mg-held : ∀ {N b r y e} → jbd (mergeᶠ nothing) N b (held r) → JP.J.JoinT N y e → ¬ y ⊑ r
      mg-held {N} b₀ y yr = mg-gap b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jtree (mergeᶠ nothing)) b₀))

      mg-held* : ∀ {N b r y e} ⦃ _ : OkAt Sp N ⦄ → jbd* (mergeᶠ nothing) N b (held r) → JP.J*.JoinT N y e → ¬ y ⊑ r
      mg-held* {N} b₀ y yr = mg-gap* b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jbounded* (mergeᶠ nothing)) b₀))

      -- A lane's row, a merge row at its place.
      mg-lane-row : ∀ N {q a k e} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Σ (Ev B) (Rx.MJ₀.Jc N k)
      mg-lane-row N {e = out _} xo y ly = _ , Joining.lane xo tt (y , ly) (λ ()) tt
      mg-lane-row N {e = skip}  xo y ly = _ , Joining.lane xo tt (y , ly) (λ ()) tt
      mg-lane-row N {e = pin _} xo y ly = _ , Joining.lane xo tt (y , ly) (λ ()) tt
      mg-lane-row N {k = k} {end} xo y ly with MJs.Joiner.done? mergeJ N k
      ... | yesᵈ d = _ , Joining.lend xo tt (y , ly) (λ ()) (λ ()) d
      ... | noᵈ nd = _ , Joining.lpass xo tt (y , ly) (λ ()) (λ ()) nd

      -- No merge row lies over a mark of a lane's.
      mg-row-off : ∀ {N q a z y e} → oM N q (out a) → Mark (BdLM N q a) z → Rx.MJ₀.Jc N y e → ¬ y ⊑ z
      mg-row-off {N} xo (b , g , bd₀ , inj₁ refl) y = Cuts.Bounded.gap (jtree (mergeᶠ nothing)) (mg-laneB xo bd₀) (merge-tr← n f s uρ p {N} y)
      mg-row-off {N} xo (b , g , bd₀ , inj₂ refl) y yr =
        Cuts.Bounded.gap (jtree (mergeᶠ nothing)) (mg-laneB xo bd₀) (merge-tr← n f s uρ p {N} y) (⊑-trans yr (Cuts.Bounded.held-under (jtree (mergeᶠ nothing)) (mg-laneB xo bd₀)))

      -- A source row's image below the source's.
      φo-ˡ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → Unpinned e → Σ (List Label) λ zs* → φo N k ≡ Rel.φ (Out.rel Os) N k ⊕ˡ zs*
      φo-ˡ N {e = out _} x _ = sub c₁ ∷ ix 1 ∷ ix 0 ∷ [] , φo-val N x
      φo-ˡ N {k} {skip} x u  = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {k} {end} x u   = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {e = pin _} x ()

      -- EACH PART'S ROWS CUT THE OTHER PARTS' MARKS ALIKE.  An outer
      -- boundary's pair under no value's row is fair to its lane, so the
      -- lane's rows order against it (`RestAt.twin`, `RestAt.put-ahead`);
      -- over the row, or over a row of the lane's, its image is so too
      -- (`LaneOver`).  A lane's pair orders against every pair fair to the
      -- lane, which the source's other rows and puts are (`below`), and
      -- another lane's (`lane-fair`); its own value cuts its marks as its
      -- image does (`mg-lane-val`).

      -- A lane row past a boundary over its value's row.
      row-past : ∀ {N q a z k} → oM N q (out a) → z ⊑ q → (q ⊕ [ ix 1 ]) ≺ k → ¬ k ≺ z
      row-past {q = q} {z = z} {k} _ zq ly lt = ≺-absurd {k} {z} lt (≼-≺-≺ {z} {q} {k} (⊑-≼ zq) (≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) ly))

      -- And what follows its elaborated lane past the image.
      img-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z* q a l} → LO.OBd N z z* → oM N q (out a) → z ⊑ q → laneX (st* N q) ≼ l → ¬ l ≺ z*
      img-past N {z} {z*} {q} {l = l} bf xo zq af lt =
        ≺-irrefl {l} (≺-≼-≺ {l} {z*} {l} lt (≼-trans {z*} {laneX (st* N q)} {l} (⊑-≼ (⊑-trans (LO.bd-val N bf xo zq) (val*-⊑-lane N xo))) af))

      mg-outer-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.Between N z z* → OX N z z* → JP.Lanes N z z*
      mg-outer-lane N {z} {z*} mz _ _ (mkOX _ bf) {q} {a} xo {k} (e , (y , ly) , un , nl) =
        dec (⊑? z q) (λ u → (λ lt → ⊥-elim (row-past xo u ly lt)) , (λ lt* → ⊥-elim (img-past N {l = φ′ N k} bf xo u af lt*)))
          (λ nu → dec (⊑? z k) under-it (λ nk →
            let tw = twin-sym (twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (LO.bd-lane N bf xo nu) (inj₁ nk) y un nl₀))
            in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)))
        where
          R = Out.rel (LaneRec.lane (RC N xo))
          nl₀ = lane-nl xo y ly nl
          φ-at : φ′ N k ≡ Rel.φ R N k ⊕ˡ lZs (RC N xo) k
          φ-at = trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)
          φ⊑ : Rel.φ R N k ⊑ φ′ N k
          φ⊑ = subst (Rel.φ R N k ⊑_) (sym φ-at) (⊑-⊕ˡ (Rel.φ R N k) (lZs (RC N xo) k))
          af : laneX (st* N q) ≼ φ′ N k
          af = ≼-trans {laneX (st* N q)} {Rel.φ R N k} {φ′ N k} (Rel.after-φ R ⦃ rc-ok N xo ⦄ y un nl₀) (⊑-≼ φ⊑)
          under-it : z ⊑ k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
          under-it zk = (λ lt → ⊥-elim (≺-irrefl {k} (≺-≼-≺ {k} {z} {k} lt (⊑-≼ zk))))
                      , (λ lt* → ⊥-elim (≺-irrefl {φ′ N k} (≺-≼-≺ {φ′ N k} {z*} {φ′ N k} lt* (⊑-≼ (⊑-trans (LO.lane-over N mz bf xo y un nl₀ zk) φ⊑)))))

      mg-outer-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutBefore N z z* → OX N z z* → JP.LanesP N z z*
      mg-outer-lane-put N {z} {z*} _ _ _ (mkOX _ bf) {q} xo {k} {l} ((e , (y , ly)) , pl) lt =
        dec (⊑? z q) (λ u → ⊥-elim (row-past xo u ly lt)) (λ nu → go nu (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)))
        where
          nk : ¬ z ⊑ k
          nk zk = ≺-irrefl {k} (≺-≼-≺ {k} {z} {k} lt (⊑-≼ zk))
          go : ∀ {l} → ¬ z ⊑ q → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go nu (l′ , pu , x , refl) =
            let ah = RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (LO.bd-lane N bf xo nu) nk y pu
            in ord-ext {l′} {z*} (x ∷ []) [] (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)

      mg-lane-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                    → JP.IL.Between N q a (φo N q) a* z z* → LX N q a z z* → Btw (Own (oM N) (Late′ N)) (φo N) z z*
      mg-lane-outer N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX _ _ bf) {k} (e , x , un , nl) =
        dec (k ≟ᵖ q)
          (λ eq → subst (λ w → (w ≺ z → φo N w ≺ z*) × (φo N w ≺ z* → w ≺ z)) (sym eq)
                    (retarget {q} {z} {z*} {val* N q} {φo N q} (φo-val N xo) (mg-lane-val N xo (BdFair.ords bf))))
          (λ ne → subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
                    (let tw = BdFair.ords bf (proj₁ (below N xo) [] (proj₁ zs) x un nlo ne) (inj₂ (leading (src-fresh x))) in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)))
        where
          zs = φo-ˡ N x un
          nlo = λ l → nl (src-late← x l)

      mg-lane-outer-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N q a z z* → PB (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put N {q} {a} {a*} {z} {z*} xo _ mz _ _ (mkLX _ _ bf) {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq , _) =
            subst (_≺ z*) (sym (trans eq (srcAt-ˡ N l′)))
              (Equivalence.to (proj₁ (BdFair.ords bf (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo))))
                (inj₁ (mg-row-off xo mz (Joining.step x₀))))) lt)

      mg-lane-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                   → JP.IL.Between N q a (φo N q) a* z z* → LX N q a z z*
                   → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (JoinJ.Lane oM LM Runs Off N q′ a′) (Late′ N)) (φ′ N) z z*
      mg-lane-lane N xo _ _ _ _ (mkLX _ _ bf) xo′ ne (e′ , (y′ , ly′) , un′ , nl′) =
        let tw = BdFair.ords bf (lane-fair N xo xo′ ne y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′)) (inj₂ (leading (lane-fresh xo′ y′)))
        in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

      mg-lane-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                       → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N q a z z*
                       → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (JoinJ.Lane oM LM Runs Off N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put N {q} {a} {a*} {z} {z*} xo _ mz _ _ (mkLX _ _ bf) {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) lt =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) = Equivalence.to (proj₁ (BdFair.ords bf (proj₂ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ (lane-good N xo xo′ ne)) [] (x ∷ []) y′ pu tt)
                                  (inj₁ (mg-row-off xo mz (proj₂ (mg-lane-row N xo′ y′ ly′)))))) lt

      -- AND BACK: a placement orders against a pair fair to its part both
      -- ways (`Ahead`).
      mg-outer-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OX N z z* → JP.LanesA N z z*
      mg-outer-lane-put← N {z} {z*} mz _ _ (mkOX ec bf) {q} xo {k} {l} ((e , (y , ly)) , pl) lt =
        go (lput-xr {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)) lt
        where
          R = Out.rel (LaneRec.lane (RC N xo))
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put R N k l′ × Σ _ (TR (LaneRec.tab* (RC N xo)) l′) × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k ≺ z
          go (l′ , pu , (_ , r) , x , refl) h =
            dec (⊑? z q) (λ u → ⊥-elim (img-past N {l = l′} bf xo u af h′))
              (λ nu → dec (⊑? z k) (λ zk → ⊥-elim (LO.lane-put-over N {l = l′} mz ec bf xo y pu af zk h′))
                (λ nk → Equivalence.from (proj₁ (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (LO.bd-lane N bf xo nu) nk y pu)) h′))
            where
              h′ : l′ ≺ z*
              h′ = ≺-trans {l′} {l′ ⊕ [ x ]} {z*} (≺-ext l′ []) h
              af = Rel.after* R r

      mg-lane-outer-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                         → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N q a z z* → PA (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put← N {q} {a} {a*} {z} {z*} xo _ mz _ _ (mkLX _ _ bf) {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq , _) =
            Equivalence.from (proj₁ (BdFair.ords bf (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo))))
                (inj₁ (mg-row-off xo mz (Joining.step x₀)))))
              (subst (_≺ z*) (trans eq (srcAt-ˡ N l′)) lt)

      mg-lane-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N q a z z*
                        → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (JoinJ.Lane oM LM Runs Off N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put← N {q} {a} {a*} {z} {z*} xo _ mz _ _ (mkLX _ _ bf) {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k′ ≺ z
          go (l′ , pu , x , refl) = Equivalence.from (proj₁ (BdFair.ords bf (proj₂ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ (lane-good N xo xo′ ne)) [] (x ∷ []) y′ pu tt)
                                  (inj₁ (mg-row-off xo mz (proj₂ (mg-lane-row N xo′ y′ ly′))))))

      module RS = Rel (Out.rel Os)

      -- Before the elaborated joiner's hangs at a cut.
      CQ : ℕ → Pos → Set
      CQ N z = Cuts.Clear (λ M → TR (Q′ M)) (jbd* op) N z

      clear-≼ : ∀ {N} z w → z ≼ w → CQ N w → CQ N z
      clear-≼ z w h cl bd = ≼-≺-≺ {z} {w} h (cl bd)

      -- Declared over an abstract lane record, then applied: a record's
      -- field types unfold every transparent name in them, and a value's
      -- lane record (`valRec`) unfolds into its whole lane.
      module HangsBy (RC′ : ∀ N {q a} → oM N q (out a) → LaneRec N) where
        -- A value's elaborated lane, read at a cut whose lane is the same
        -- lane's, is clear where the joiner is if its boundaries are the
        -- joiner's: they are `laneˢ`'s (`LaneBd.lane-bd←`).
        LaneClear : (N N′ : ℕ) → ∀ {q a} → oM N′ q (out a) → Pos → Set
        LaneClear N N′ {q} {a} xo′ z =
          Cuts.Clear (λ M → TR (Tab* n ρι⁴ (f a) (λ N″ → trig (st* N′ q) N″ ∷ ρ*c N″) (laneX (st* N′ q)) M)) (Rel.Bd* (Out.rel (LaneRec.lane (RC′ N′ xo′)))) N z

        -- Where a lane's row hangs: at its image, shown, or where placed.
        ZRow : ∀ N {q a} → oM N q (out a) → Pos → Ev B → Pos → Set
        ZRow N xo k e z = (z ≡ Rel.φ (Out.rel (LaneRec.lane (RC′ N xo))) N k × Unpinned e × ¬ RL (RC′ N xo) k) ⊎ Rel.Put (Out.rel (LaneRec.lane (RC′ N xo))) N k z

        -- WHAT A JOINER OWES ITS HANGS: its boundaries the join's; a lane
        -- cut alike across a pair and staying cut; its end decided as its
        -- image's, and alike in two cuts agreeing up to it; and a running,
        -- uncut lane row's lane running, uncut and clear in a shallower cut
        -- before which its image or placement lies.
        record Hangs : Set₁ where
          field
            bd→  : ∀ N {b g} → JP.JBd N b g → jbd op N b g
            bd←  : ∀ N {b g} → jbd op N b g → JP.JBd N b g
            bd*→ : ∀ N {b g} → JP.JBd* N b g → jbd* op N b g
            bd*← : ∀ N {b g} → jbd* op N b g → JP.JBd* N b g
            off*-up : ∀ N {q k k′} → Off* N q k → k ≺ k′ → Off* N q k′
            cut→ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z)
                 → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ Off N q z → ¬ Off* N (φo N q) z*
            cut← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → JP.IJ.Between N z z* → (∀ {y e} → JP.J.JoinT N y e → ¬ y ⊑ z)
                 → (∀ {y e} → JP.J*.JoinT N y e → ¬ y ⊑ z*) → ¬ Off* N (φo N q) z* → ¬ Off N q z
            done-src  : ∀ N ⦃ _ : OkAt Sp N ⦄ {c} → oM N c end → MJ.J.Done N c ⇔ MJ*.J.Done N (srcφ N c)
            done-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a c} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c
                      → MJ.J.Done N c ⇔ MJ*.J.Done N (lφ (RC′ N xo) c)
            done*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
            lane-clear : ∀ {N N′ q a k e m z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q
                       → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Runs N′ q → ¬ Off N′ q m → m ≼ k → ¬ Off N′ q k
                       → ZRow N′ xo′ k e z → laneX (st* N′ q) ≼ z → CQ N z
                       → Runs N q × ¬ Off N q m × LaneClear N N′ xo′ z
            off? : ∀ N q k → Dec (Off N q k)
            left-cut : ∀ {N N′ q a k r l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k (pin r) → (q ⊕ [ ix 1 ]) ≺ k
                     → Runs N′ q → ¬ Off N′ q r → T (inside r k) → Off N′ q k → Put′ N′ k l → CQ N l
                     → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k (pin r) × Put′ N k l × Runs N q × ¬ Off N q r × (Late′ N′ k → Late′ N k)

      open HangsBy RC public

      -- A value's elaborated lane is clear at a cut whose lane is the same
      -- lane's wherever its own boundaries lie past the hang point.
      lane-clear-of : ∀ {N N′ q a z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q
                    → (∀ {b g} → BdLM* N (val* N q) a b g → z ≺ b) → LaneClear N N′ xo′ z
      lane-clear-of {N} {N′} {q} {a} {z} xo xo′ st≡ gb {b} {g} y =
        gb (bdl*-to N xo (subst (λ w → BdL* a w N b g) (sym st≡)
             (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane (RC N′ xo′))) y))))
        where module LA = LB.At a (st* N′ q) (LaneRec.adm* (RC N′ xo′))

      lane-clear-by : ∀ {N N′ q a z} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q
                    → (∀ {b g} → BdLM* N (val* N q) a b g → jbd* op N b g) → CQ N z → LaneClear N N′ xo′ z
      lane-clear-by {N} {N′} {q} {a} {z} xo xo′ st≡ gb cl = lane-clear-of {N} {N′} {q} {a} {z} xo xo′ st≡ (λ {b} {g} y → cl (gb y))

      -- Another value orders against a lane's row as its image does
      -- against where the row hangs: fair to the lane (`below`).
      val-fair : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e z q′ a′} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → ZRow N xo k e z
               → oM N q′ (out a′) → ¬ q′ ≡ q → q′ ≺ k ⇔ val* N q′ ≺ z
      val-fair N xo y (inj₁ (refl , un , nl)) x′ ne =
        proj₁ (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
          (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (Rel.corr (Out.rel Os) N) x′ (λ ())) ne) (inj₂ (leading (src-fresh x′))) y un nl)
      val-fair N xo y (inj₂ pu) x′ ne = ord-back (proj₁ ah) (proj₁ (proj₂ (proj₂ ah))) (proj₂ (proj₂ (proj₂ ah)))
        where
          ah = RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                 (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (Rel.corr (Out.rel Os) N) x′ (λ ())) ne) (src-nlane xo y x′ ne) y pu

      -- A shallower cut's value before a deeper cut's lane row, the lane
      -- clear in the shallower where the row hangs, is imaged before it:
      -- the row settles there (`rel-pull`, `rel-put-pull`), on the same
      -- lane's record (`mg-lane-same`).
      val-before : ∀ {N N′ q a k e z q′ a′} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q
                 → LM a (q ⊕ [ ix 1 ]) N′ k e → ZRow N′ xo′ k e z → LaneClear N N′ xo′ z → oM N q′ (out a′) → ¬ q′ ≡ q → q′ ≺ k → val* N q′ ≺ z
      val-before {N} {N′} {q} {a} {k} {e} {q′ = q′} le xo xo′ st≡ y′ (inj₁ (refl , un , nl)) lc x ne lt =
        subst (val* N q′ ≺_) φ≡ (Equivalence.to (val-fair N xo (proj₁ pr) (inj₁ (refl , un , Same.nl→ sm (proj₁ (proj₂ pr)))) x ne) lt)
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          pr = rel-pull R′ ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ un nl lc
          sm = mg-lane-same xo xo′ st≡ N k
          φ≡ : Rel.φ (Out.rel (LaneRec.lane (RC N xo))) N k ≡ Rel.φ R′ N′ k
          φ≡ = trans (sym (Same.φ≡ sm)) (proj₁ (proj₂ (proj₂ pr)))
      val-before {N} {N′} {q} {a} {k} le xo xo′ st≡ y′ (inj₂ pu) lc x ne lt =
        Equivalence.to (val-fair N xo (proj₁ pp) (inj₂ (Same.put→ (mg-lane-same xo xo′ st≡ N k) (proj₁ (proj₂ pp)))) x ne) lt
        where pp = rel-put-pull (Out.rel (LaneRec.lane (RC N′ xo′))) ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ pu lc
