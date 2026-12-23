{-# OPTIONS --guardedness #-}

-- A JOINER'S HANGS (`HangBy.rel`): the plain merge's pair and its rows'
-- settling across cuts, over any joiner whose lanes run and are cut off
-- as its `Joiner` says.  What the joiner owes beyond its correspondence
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
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; EmissionSet; module Joining)
open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
open import simultaneous.MergeEach using (out-agree; end-agree)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊑-snoc; ⊑-refl; InvAt; inside-⊑)
open import denotation.Laws.BoundedInv using (first-child)
open import simultaneous.TakeCut using (inst-⊕)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-trans; ≼-≺-≺; ≼-refl; ≺→≼; AgreeTo; upto; ≼-or-≻; ≺-irrefl; ≼-split; ticks; ≺-absurd)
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
open import simultaneous.TableCorr using (OkAt; Rel; Corr; nl-ev; Across; off*-mark; Stable; steady-of; across-of; rel-pull; rel-put-pull; Same)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; module SubX)
open import simultaneous.TableEnv using (LinkedOn; lv-of; Ren; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; Aligned; EnvR; maps;
  lw; lw*; Admits; tab-func; tab-at; admits-row; dbd; SameBd; Out; wk; _⊕ˡ_; RestAt; Order;
  twin-sym; ord-ext; ⊑-⊕ˡ; EnvCut; BdFair; Fair; LaneFree; shownᵇ; Twin; twin-ext; linked-l; linked-r;
  linked-r*; lt-up)
open import Function using (Equivalence; _⇔_; mk⇔)
open import simultaneous.MergeCorr using (dec; skip-out)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)
import denotation.EmissionSet as ES
open import simultaneous.MergeCorr using (module MergeCorr)
open import simultaneous.MergeHeld using (module MergeHeld)
open import simultaneous.TableFlat using (module Flat; unpin-pin←)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.MergeParts using (⊕ˡ-++)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.LaneBd using (module LaneBd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- A path continued below a label is a path of one label more.
cons-of : ∀ (as : List Label) b bs → Σ Label λ h → Σ (List Label) λ t → as ++ (b ∷ bs) ≡ h ∷ t
cons-of []       b bs = b , bs , refl
cons-of (a ∷ as) b bs = a , as ++ (b ∷ bs) , refl

-- Apart from a position, a row and its descendants order alike against
-- it.
past-ext : ∀ {o b} l ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ (l ∷ ls)) ≺ b) × ((o ⊕ˡ (l ∷ ls)) ≺ b → o ≺ b)
past-ext {o} {b} l []         nb = (λ lt → past-child l lt nb) , λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) lt
past-ext {o} {b} l (l′ ∷ ls) nb =
  let (fw , bw) = past-ext {o ⊕ [ l ]} {b} l′ ls (λ h → nb (⊑-trans (⊑-snoc⁺ o) h))
  in (λ lt → fw (past-child l lt nb)) , (λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) (bw lt))

-- Apart from a position, a row and any descendant order alike against
-- it.
ext⇔ : ∀ {o b} ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ ls) ≺ b) × ((o ⊕ˡ ls) ≺ b → o ≺ b)
ext⇔ []       _  = (λ lt → lt) , (λ lt → lt)
ext⇔ {o} {b} (l ∷ ls) nb = past-ext {o} {b} l ls nb

-- A guard is not over its body.
sib-apart : ∀ x → ¬ (x ⊕ [ ix 0 ]) ⊑ (x ⊕ [ ix 1 ])
sib-apart x le with ⊑-snoc x le
... | inj₁ up = lt-up (≺-ext x []) up
... | inj₂ eq = ≺-irrefl {x ⊕ [ ix 1 ]} (subst (_≺ (x ⊕ [ ix 1 ])) eq (ticks x 0))

-- Two guards and their bodies, ordered alike.
sib-twin : ∀ x x* → Twin (x ⊕ [ ix 0 ]) (x* ⊕ [ ix 0 ]) (x ⊕ [ ix 1 ]) (x* ⊕ [ ix 1 ])
sib-twin x x* =
    mk⇔ (λ _ → ticks x* 0) (λ _ → ticks x 0)
  , mk⇔ (λ _ → trans (inst-⊕ x* [ ix 0 ]) (sym (inst-⊕ x* [ ix 1 ]))) (λ _ → trans (inst-⊕ x [ ix 0 ]) (sym (inst-⊕ x [ ix 1 ])))
  , sib-apart x , lt-up (ticks x 0) , sib-apart x* , lt-up (ticks x* 0)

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
ord-off : ∀ {t u u* z z*} → Order t u u* z z* → ¬ u* ⊑ z*
ord-off {true}  (_ , _ , _ , _ , a , _) = a
ord-off {false} (_ , a , _)             = a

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
      module MJn = MergeCorr.Joiners.Joins n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J

      open MJs using (oM; oM*; LM; LM*; RC; RL; mergeJ; rc-ok; rc-ok<; mg-lane-same; each-func) renaming (mg-val← to mc-val←) public
      open MJn using (Q′; φ′; Late′; Put′; bk′; pb-few′; mg-φ-src; mg-φ-mark; src-late←; src-late→; img-mark; j*→; lane-nl; lane-put→;
        j→; j←; mark-late; lane-φ; lane-late→; no-opin; src-put←; lane-row; lane-put←; Part; pmark; psrc; plane; phand; part; unp₀;
        held-apart; module MJ; module MJ*; op; Runs; Off; Runs*; Off*; runs→; runs←; off-up; tr←; tr*←) public
      open MergeOrd.OrdBy n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk J using (lx-eq; mg-after-φ; mg-in-bk; mg-put-split; LFair; LS; below; lane-fair; twin-lane; mark-twin; lput-x;
        srcAt-ˡ; srcZs; SrcPut; src-put; outer-put; lφ-ˡ; lZs; lput-xr; module Fields) public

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

      -- A VALUE'S LANE SUBSCRIBED UNDER A PAIR (a connect's burst holding
      -- over the value's row): its rows' images and its placements lie past
      -- the elaborated pair, its shown rows' subscriptions fair to it where
      -- the pair lies over no such row.
      MUnder : ℕ → Pos → A → Pos → Pos → Set₁
      MUnder N q a z z* = (∀ {k e} → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k → z* ≺ φ′ N k)
                        × (∀ {k e l} → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Put′ N k l → z* ≼ l)
                        × (∀ {y e l ls l* ls*} → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                           → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*)

      postulate
        mg-o-under : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd (Out.rel Os) N) z → Mark (Rel.Bd* (Out.rel Os) N) z*
                   → Inter.Between (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) (Rel.Bd (Out.rel Os) N) (Rel.Bd* (Out.rel Os) N) z z*
                   → EnvCut (maps env) ρ N z z* → BdFair (maps env) ρ N p sp* (oM N) (Rel.φ (Out.rel Os) N) (Rel.Late (Out.rel Os) N) z z*
                   → ∀ {q a} → oM N q (out a) → z ⊑ (q ⊕ [ ix 1 ]) → MUnder N q a z z*
        -- AN OUTER PAIR UNDER NO LANE OF A READER IN A VALUE'S LANE: the
        -- source's positions are the source's.
        mg-o-free : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (Rel.Bd (Out.rel Os) N) z → Mark (Rel.Bd* (Out.rel Os) N) z*
                  → ∀ {q a} → oM N q (out a) → ¬ z ⊑ (q ⊕ [ ix 1 ]) → LaneFree ρ N (q ⊕ [ ix 1 ]) z

      -- An outer boundary's pair fair to every value's lane; a lane's
      -- ordered against every pair fair to the lane, and against the
      -- lane's own value and its image, its elaborated mark under no
      -- image of the lane's own rows.
      OFair : ℕ → Pos → Pos → Set₁
      OFair N z z* = ∀ {q a} → oM N q (out a) → (¬ z ⊑ (q ⊕ [ ix 1 ]) → LFair N q true z z*) × (z ⊑ (q ⊕ [ ix 1 ]) → MUnder N q a z z*)

      LOrd : ℕ → Pos → A → Pos → Pos → Set₁
      LOrd N q a z z* = (∀ {b u u*} → LFair N q b u u* → Order b u u* z z*) × ((q ≺ z → φo N q ≺ z*) × (φo N q ≺ z* → q ≺ z))
                      × (∀ {k e} → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k → ¬ φ′ N k ⊑ z*)

      -- What more each part's pairs carry: an outer pair the source's
      -- (`RestAt.bcorr-env`); a lane's pair its lane's, its shown rows
      -- read as the join's.  Records, so that a consumer's copy compares
      -- with this one by name and never by contents.
      record OX (N : ℕ) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkOX
        field
          o-fair : OFair N z z*
          o-cut  : EnvCut (maps env) ρ N z z*
          o-bd   : BdFair (maps env) ρ N p sp* (oM N) (Rel.φ (Out.rel Os) N) (Rel.Late (Out.rel Os) N) z z*

      record LX (N : ℕ) (q : Pos) (a : A) (z z* : Pos) : Set₁ where
        no-eta-equality ; pattern
        constructor mkLX
        field
          l-ord  : LOrd N q a z z*
          l-cut  : EnvCut (maps env) ρ N z z*
          l-rows : ∀ {y e l ls l* ls*} → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                 → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
          l-lanes : ∀ {w w*} → LFair N q true w w* → LaneFree ρ N w z → Fair (maps env) ρ N w w* true z z*

      -- A PAIR ORDERING WHAT IS FAIR TO A VALUE'S LANE CUTS THE VALUE AS
      -- ITS IMAGE: the value's guard, under its row and before the lane,
      -- is fair to the lane (`RestAt.fair-mark`); the value lies just before
      -- its guard, which the pair lies over on neither side.
      mg-lane-val : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a z z*} → oM N q (out a) → (∀ {b u u*} → LFair N q b u u* → Order b u u* z z*)
                  → (q ≺ z → val* N q ≺ z*) × (val* N q ≺ z* → q ≺ z)
      mg-lane-val N {q} {a} {z} {z*} xo ord = fw , bw
        where
          v = val* N q
          nl = nl-ev (Rel.corr (Out.rel Os) N) xo (λ ())
          tw : Twin (q ⊕ [ ix 0 ]) (v ⊕ [ ix 0 ]) z z*
          tw = ord {true} (RestAt.fair-mark (Out.rest Os) N xo tt nl ([ ix 0 ] , refl)
                 (⊑-trans (⊑-⊕ˡ (Rel.φ (Out.rel Os) N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ([ ix 0 ] , refl))
                 (linked-r (linked-r* (linked-l (RestAt.linked (Out.rest Os) N xo tt nl) (ix 0)) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) (ix 0))
                 (subst (λ w → Twin (q ⊕ [ ix 0 ]) (v ⊕ [ ix 0 ]) (q ⊕ [ ix 1 ]) (laneX w)) (sym (st*-val (proj₁ (MergeHeld.mg-valAt n f s ρ uρ ρι ρ* uρ* env p p* ad ad* N xo))))
                   (twin-ext [] [] [] (ix 0 ∷ ix 1 ∷ laneXt (v ⊕ [ ix 1 ])) (sib-twin q v))))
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
      -- sides, the elaborated one's through `each`; each pair fair to every
      -- value's lane, as the source's are to a subscription under a value.
      mg-outer-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → JP.IO.BCorrX N (OX N)
      mg-outer-bcorr N = record { to = to′ ; from = from′ }
        where
          RO = Out.rel Os
          module IB = Inter (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N)
          X₀ : Pos → Pos → Set₁
          X₀ z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p sp* (oM N) (Rel.φ RO N) (Rel.Late RO N) z z*
          C : IB.BCorrX X₀
          C = RestAt.bcorr-env (Out.rest Os) N
          module C = IB.BCorrX C

          -- the source's pair, fair to a lane over it, past one under it
          ox : ∀ {z z*} → Mark (Rel.Bd RO N) z → Mark (Rel.Bd* RO N) z* → IB.Between z z* → X₀ z z* → OX N z z*
          ox {z} mz mz* btw x = mkOX
              (λ {q} {a} xo →
                  (λ nz → subst (λ w → Fair (maps env) ρ N (q ⊕ [ ix 1 ]) w true _ _) (lx-eq N xo)
                    (proj₁ (proj₂ x) {l = ix 1} {ls = []} {l* = sub c₁} {ls* = LS (st* N q)} xo tt (nl-ev (Rel.corr RO N) xo (λ ()))
                      (λ zq → nz (⊑-trans zq (⊑-snoc⁺ q))) (mg-o-free N mz mz* xo nz)))
                , mg-o-under N mz mz* btw (proj₁ x) (proj₂ x) xo)
              (proj₁ x) (proj₂ x)

          tagTo : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd RO N b g → Rel.Bd* RO N b* g* → IB.TagToX X₀ g g* → JP.IO.TagToX N (OX N) g g*
          tagTo _ _ _ _ IB.plain-free             = Inter.plain-free
          tagTo x y x₀ y₀ (IB.both-held btw x′)   = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) (ox (mark-q x₀) (mark-q y₀) btw x′)

          tagFrom : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g* → Rel.Bd RO N b g → Rel.Bd* RO N b* g* → IB.TagFromX X₀ g g* → JP.IO.TagFromX N (OX N) g g*
          tagFrom _ _ _ _ IB.elab-free            = Inter.elab-free
          tagFrom x y x₀ y₀ (IB.both-held btw x′) = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) (ox (mark-q x₀) (mark-q y₀) btw x′)

          to′ : ∀ {b g} → BdoM N b g → Σ Pos λ b* → Σ Tag λ g* → BdoM* N b* g* × JP.IO.Between N b b* × JP.IO.PutAfter N b b* × OX N b b* × JP.IO.TagToX N (OX N) g g*
          to′ x =
            let x₀ = SameBd.from (Out.bd-pin Os) x
                (b* , g* , y , btw , pa , xr , tg) = C.to x₀
                y′ = SameBd.to (Out.bd-pin* Os) y
            in b* , g* , mg-each-bd← N y′ , mg-o-btw N (mark x) (mark y′) btw , mg-o-pa N (mark x) (mark y′) btw pa , ox (mark x₀) (mark y) btw xr , tagTo x y′ x₀ y tg

          from′ : ∀ {b* g*} → BdoM* N b* g* → Σ Pos λ b → Σ Tag λ g → BdoM N b g × JP.IO.Between N b b* × JP.IO.PutBefore N b b* × OX N b b* × JP.IO.TagFromX N (OX N) g g*
          from′ y =
            let y′ = mg-each-bd→ N y
                y₀ = SameBd.from (Out.bd-pin* Os) y′
                (b , g , x , btw , pb , xr , tg) = C.from y₀
                x′ = SameBd.to (Out.bd-pin Os) x
            in b , g , x′ , mg-o-btw N (mark x′) (mark y′) btw , mg-o-pb N (mark x′) (mark y′) btw pb , ox (mark x) (mark y₀) btw xr , tagFrom x′ y′ x y₀ tg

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
          module LA = LB.At a (st* N q) (LaneRec.adm* R)
          module IR = Inter (Own (TR (LaneRec.tab R)) (Rel.Late RL′ N)) (Rel.φ RL′ N) (OwnPut (TR (LaneRec.tab R)) (Rel.Put RL′ N)) (Rel.Bd RL′ N) (Rel.Bd* RL′ N)
          XR : Pos → Pos → Set₁
          XR z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N (q ⊕ [ ix 1 ]) (laneX (st* N q)) (TR (LaneRec.tab R)) (Rel.φ RL′ N) (Rel.Late RL′ N) z z*
          C : IR.BCorrX XR
          C = RestAt.bcorr-env (Out.rest (LaneRec.lane R)) N
          module C = IR.BCorrX C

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

          lord : ∀ {z z*} → Mark (Rel.Bd RL′ N) z → Mark (Rel.Bd* RL′ N) z* → IR.Between z z* → XR z z* → LX N q a z z*
          lord {z} {z*} _ mz* _ (ec , bf) = mkLX
              ( proj₁ (proj₂ bf)
              , retarget {q} {z} {z*} {val* N q} {φo N q} (φo-val N xo) (mg-lane-val N xo (proj₁ (proj₂ bf)))
              , λ {k} {e} y ly un nl h → off*-mark RL′ (e , y , un , lane-nl xo y ly nl) mz*
                  (⊑-trans (⊑-⊕ˡ (Rel.φ RL′ N k) (lZs R k)) (subst (_⊑ z*) (trans (lane-φ xo y ly) (lφ-ˡ R k)) h)))
              ec (λ {y} {e} {l} {ls} {l*} {ls*} → shown {y} {e} {l} {ls} {l*} {ls*}) (proj₂ (proj₂ bf))
            where
              shown : ∀ {y e l ls l* ls*} → LM a (q ⊕ [ ix 1 ]) N y e → (q ⊕ [ ix 1 ]) ≺ y → T (shownᵇ e) → ¬ Late′ N y → ¬ z ⊑ y
                    → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
              shown {y} {e} {l} {ls} {l*} {ls*} y′ ly sh nl nz lf = go (cons-of (lZs R y) l* ls*)
                where
                  go : (Σ Label λ h → Σ (List Label) λ t → lZs R y ++ (l* ∷ ls*) ≡ h ∷ t)
                     → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
                  go (h , t , eq) = subst (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) v true z z*)
                    (trans (cong (Rel.φ RL′ N y ⊕ˡ_) (sym eq))
                      (trans (⊕ˡ-++ (Rel.φ RL′ N y) (lZs R y) (l* ∷ ls*)) (cong (_⊕ˡ (l* ∷ ls*)) (sym (trans (lane-φ xo y′ ly) (lφ-ˡ R y))))))
                    (proj₁ bf {y} {e} {l} {ls} {h} {t} y′ sh (lane-nl xo y′ ly nl) nz lf)

          tagTo : ∀ {b b* g g*} → Rel.Bd RL′ N b g → Rel.Bd* RL′ N b* g* → IR.TagToX XR g g* → JP.IL.TagToX N q a (val* N q) a (LX N q a) g g*
          tagTo _ _ IR.plain-free          = Inter.plain-free
          tagTo x y (IR.both-held b xr)    = Inter.both-held (btw (mark-q y) b) (lord (mark-q x) (mark-q y) b xr)

          tagFrom : ∀ {b b* g g*} → Rel.Bd RL′ N b g → Rel.Bd* RL′ N b* g* → IR.TagFromX XR g g* → JP.IL.TagFromX N q a (val* N q) a (LX N q a) g g*
          tagFrom _ _ IR.elab-free         = Inter.elab-free
          tagFrom x y (IR.both-held b xr)  = Inter.both-held (btw (mark-q y) b) (lord (mark-q x) (mark-q y) b xr)

          to-at : ∀ {b g} → Rel.Bd RL′ N b g
                → (Σ Pos λ b* → Σ Tag λ g* → Rel.Bd* RL′ N b* g* × IR.Between b b* × IR.PutAfter b b* × XR b b* × IR.TagToX XR g g*)
                → Σ Pos λ b* → Σ Tag λ g* → BdLM* N (val* N q) a b* g* × JP.IL.Between N q a (val* N q) a b b*
                  × JP.IL.PutAfter N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagToX N q a (val* N q) a (LX N q a) g g*
          to-at x′ (b* , g* , y , b , pa′ , xr , tg) =
            b* , g* , bdl*-to N xo (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane R)) y)) , btw (mark y) b , pa pa′ , lord (mark x′) (mark y) b xr , tagTo x′ y tg

          from-at : ∀ {b* g*} → Rel.Bd* RL′ N b* g*
                  → (Σ Pos λ b → Σ Tag λ g → Rel.Bd RL′ N b g × IR.Between b b* × IR.PutBefore b b* × XR b b* × IR.TagFromX XR g g*)
                  → Σ Pos λ b → Σ Tag λ g → BdLM N q a b g × JP.IL.Between N q a (val* N q) a b b*
                    × JP.IL.PutBefore N q a (val* N q) a b b* × LX N q a b b* × JP.IL.TagFromX N q a (val* N q) a (LX N q a) g g*
          from-at y′ (b , g , x , bt , pb′ , xr , tg) =
            b , g , SameBd.to (Out.bd-pin (LaneRec.lane R)) x , btw (mark y′) bt , pb y′ pb′ , lord (mark x) (mark y′) bt xr , tagFrom x y′ tg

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

      -- A source row's image below the source's.
      φo-ˡ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → oM N k e → Unpinned e → Σ (List Label) λ zs* → φo N k ≡ Rel.φ (Out.rel Os) N k ⊕ˡ zs*
      φo-ˡ N {e = out _} x _ = sub c₁ ∷ ix 1 ∷ ix 0 ∷ [] , φo-val N x
      φo-ˡ N {k} {skip} x u  = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {k} {end} x u   = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {e = pin _} x ()

      -- EACH PART'S ROWS CUT THE OTHER PARTS' MARKS ALIKE.  An outer
      -- boundary's pair is fair to every lane, so the lane's rows order
      -- against it (`RestAt.twin`, `RestAt.put-ahead`); a lane's pair orders
      -- against every pair fair to the lane, which the source's other rows
      -- and puts are (`below`), and another lane's (`lane-fair`).  The
      -- lane's own value cuts its marks as its image does (`LOrd`).
      mg-outer-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.Between N z z* → OX N z z* → JP.Lanes N z z*
      mg-outer-lane N {z} {z*} _ _ _ (mkOX of _ _) {q} xo {k} (e , (y , ly) , un , nl) =
        dec (⊑? z (q ⊕ [ ix 1 ]))
          (λ u → (λ lt → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {q ⊕ [ ix 1 ]} {k} (⊑-≼ u) ly)))
               , (λ lt* → ⊥-elim (≺-absurd {φ′ N k} {z*} lt* (proj₁ (proj₂ (of xo) u) y ly un nl))))
          (λ nu → let tw = twin-sym (twin-lane N xo y ly (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) y un (lane-nl xo y ly nl)))
                  in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw))

      mg-outer-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutBefore N z z* → OX N z z* → JP.LanesP N z z*
      mg-outer-lane-put N {z} {z*} _ _ _ (mkOX of _ _) {q} xo {k} {l} ((e , (y , ly)) , pl) lt =
        dec (⊑? z (q ⊕ [ ix 1 ])) (λ u → ⊥-elim (≺-absurd {k} {z} lt (≼-≺-≺ {z} {q ⊕ [ ix 1 ]} {k} (⊑-≼ u) ly)))
          (λ nu → go nu (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)))
        where
          go : ∀ {l} → ¬ z ⊑ (q ⊕ [ ix 1 ]) → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go nu (l′ , pu , x , refl) =
            let ah = RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) y pu
            in ord-ext {l′} {z*} (x ∷ []) [] (proj₁ (proj₂ ah)) (Equivalence.to (proj₁ ah) lt)

      mg-lane-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                    → JP.IL.Between N q a (φo N q) a* z z* → LX N q a z z* → Btw (Own (oM N) (Late′ N)) (φo N) z z*
      mg-lane-outer N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX xl _ _ _) {k} (e , x , un , nl) =
        dec (k ≟ᵖ q)
          (λ eq → subst (λ w → (w ≺ z → φo N w ≺ z*) × (φo N w ≺ z* → w ≺ z)) (sym eq) (proj₁ (proj₂ xl)))
          (λ ne → subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
                    (let tw = proj₁ xl (proj₁ (below N xo) [] (proj₁ zs) x un nlo ne) in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)))
        where
          zs = φo-ˡ N x un
          nlo = λ l → nl (src-late← x l)

      mg-lane-outer-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N q a z z* → PB (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX xl _ _ _) {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq , _) =
            subst (_≺ z*) (sym (trans eq (srcAt-ˡ N l′)))
              (Equivalence.to (proj₁ (proj₁ xl (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo)))))) lt)

      mg-lane-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                   → JP.IL.Between N q a (φo N q) a* z z* → LX N q a z z*
                   → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (JoinJ.Lane oM LM Runs Off N q′ a′) (Late′ N)) (φ′ N) z z*
      mg-lane-lane N xo _ _ _ _ (mkLX xl _ _ _) xo′ ne (e′ , (y′ , ly′) , un′ , nl′) =
        let tw = proj₁ xl (lane-fair N xo xo′ ne y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′))
        in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

      mg-lane-lane-put : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                       → JP.IL.PutBefore N q a (φo N q) a* z z* → LX N q a z z*
                       → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (JoinJ.Lane oM LM Runs Off N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX xl _ _ _) {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) lt =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          F₀ = subst (λ w → Fair (maps env) ρ N (q′ ⊕ [ ix 1 ]) (laneX (st* N q′)) true (q ⊕ [ ix 1 ]) w) (lx-eq N xo)
                 (proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (Rel.corr (Out.rel Os) N) xo (λ ())) (λ e → ne (sym e)))
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) = Equivalence.to (proj₁ (proj₁ xl (proj₂ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ F₀) [] (x ∷ []) y′ pu tt))) lt

      -- AND BACK: a placement orders against a pair fair to its part both
      -- ways (`Ahead`).
      mg-outer-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OX N z z* → JP.LanesA N z z*
      mg-outer-lane-put← N {z} {z*} _ _ _ (mkOX of _ _) {q} xo {k} {l} ((e , (y , ly)) , pl) lt =
        dec (⊑? z (q ⊕ [ ix 1 ])) (λ u → ⊥-elim (proj₁ (proj₂ (proj₂ (of xo) u)) y ly pl lt))
          (λ nu → go nu (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl)) lt)
        where
          go : ∀ {l} → ¬ z ⊑ (q ⊕ [ ix 1 ]) → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k ≺ z
          go nu (l′ , pu , x , refl) h =
            Equivalence.from (proj₁ (RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄ (proj₁ (of xo) nu) y pu))
              (≺-trans {l′} {l′ ⊕ [ x ]} {z*} (≺-ext l′ []) h)

      mg-lane-outer-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                         → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N q a z z* → PA (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put← N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX xl _ _ _) {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq , _) =
            Equivalence.from (proj₁ (proj₁ xl (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo))))))
              (subst (_≺ z*) (trans eq (srcAt-ˡ N l′)) lt)

      mg-lane-lane-put← : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutAfter N q a (φo N q) a* z z* → LX N q a z z*
                        → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (JoinJ.Lane oM LM Runs Off N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put← N {q} {a} {a*} {z} {z*} xo _ _ _ _ (mkLX xl _ _ _) {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          F₀ = subst (λ w → Fair (maps env) ρ N (q′ ⊕ [ ix 1 ]) (laneX (st* N q′)) true (q ⊕ [ ix 1 ]) w) (lx-eq N xo)
                 (proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (Rel.corr (Out.rel Os) N) xo (λ ())) (λ e → ne (sym e)))
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z* → k′ ≺ z
          go (l′ , pu , x , refl) = Equivalence.from (proj₁ (proj₁ xl (proj₂ (RestAt.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N ⦃ rc-ok N xo′ ⦄ F₀) [] (x ∷ []) y′ pu tt)))

      module RS = Rel (Out.rel Os)

      -- Before the elaborated joiner's hangs at a cut.
      CQ : ℕ → Pos → Set
      CQ N z = Cuts.Clear (λ M → TR (Q′ M)) (jbd* op) N z

      clear-≼ : ∀ {N} z w → z ≼ w → CQ N w → CQ N z
      clear-≼ z w h cl bd = ≼-≺-≺ {z} {w} h (cl bd)

      -- A value lies under its elaborated lane's subscription.
      val*-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → val* N q ⊑ laneX (st* N q)
      val*-⊑-lane N {q} xo = subst (λ w → val* N q ⊑ laneX w) (sym (bdl*-sv N xo))
        (⊑-trans (⊑-snoc⁺ (val* N q)) (⊑-⊕ˡ (val* N q ⊕ [ ix 1 ]) (ix 0 ∷ ix 1 ∷ laneXt (val* N q ⊕ [ ix 1 ]))))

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
                     → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k (pin r) × Put′ N k l × Runs N q × ¬ Off N q r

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
          (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (Rel.corr (Out.rel Os) N) x′ (λ ())) ne) y un nl)
      val-fair N xo y (inj₂ pu) x′ ne = ord-back (proj₁ ah) (proj₁ (proj₂ (proj₂ ah))) (proj₂ (proj₂ (proj₂ ah)))
        where
          ah = RestAt.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                 (proj₁ (below N xo) [] (sub c₁ ∷ ix 1 ∷ ix 0 ∷ []) x′ tt (nl-ev (Rel.corr (Out.rel Os) N) x′ (λ ())) ne) y pu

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

  ----------------------------------------------------------------------
  -- A JOINER'S HANGS, given what it owes.
  module HangBy {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                (J : MergeCorr.Joiners.Joiner n f s ρ uρ ρι ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (H : Base.Hangs Os Ls Lc al lk J) where
      open Base Os Ls Lc al lk J
      open Hangs H
      open Fields (λ N {c} → done-src N {c}) (λ N {q} {a} {c} → done-lane N {q} {a} {c}) using (j-corr)

      -- THE JOINER'S PAIR, its pairs carrying whatever its parts' carry
      -- to: the merge's pair, over its own rows, at the tree's boundaries.
      mg-bcorrX : ∀ N ⦃ _ : OkAt Sp N ⦄ {ℓ} (JX : Pos → Pos → Set ℓ) → (∀ {z z*} → OX N z z* → JX z z*)
                → (∀ {q a z z*} → oM N q (out a) → LX N q a z z* → JX z z*)
                → Inter.BCorrX (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N) JX
      mg-bcorrX N JX xO xL =
        SubX.restrict {Row = Own (TR (Pd op N)) (Late′ N)} {Row′ = JP.JRow N} {φ = φ′ N} {Puts = OwnPut (TR (Pd op N)) (Put′ N)} {Puts′ = JP.JPut N}
                     {Bd = JP.JBd N} {Bd* = JP.JBd* N} row put (bd→ N) (bd← N) (bd*→ N) (bd*← N)
        (MP.CX.corrX JX xO xL)
        where
          module MP = JP.Pair N (OX N) (λ {q} {a} _ → LX N q a) (mg-outer-bcorr N) (mg-val→ N) (mg-val← N)
              (λ x r → subst (Runs* N) (sym (φo-val N x)) (runs→ N x r)) (λ x r* → runs← N x (subst (Runs* N) (φo-val N x) r*))
              (mg-o-func N) (mg-lane-bcorr N)
              (mg-φ-outer N) (mg-φ-val N) (λ _ _ → refl) (λ ()) (λ ()) (mg-nl-out N) (λ l → l) (λ _ _ l → l)
              (λ j pl → [ inj₁ , (λ s → inj₂ (inj₁ s)) ]′ (mg-put-split N j pl)) (mg-img-val N) (λ _ _ ()) (λ _ _ _ _ ()) (λ _ _ ())
              (λ b₀ → mg-gap (outerB b₀)) (λ b₀ → mg-gap* (outerB b₀)) (λ b₀ → mg-held (outerB b₀)) (λ b₀ → mg-held* (outerB b₀))
              (λ x b₀ → mg-gap (mg-laneB x b₀)) (λ x b₀ → mg-gap* (mg-laneB* x b₀))
              (λ x b₀ → mg-held (laneH x tt b₀ (λ ()))) (λ x b₀ → mg-held* (laneH x tt b₀ (λ ())))
              (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded true n (f a) ρ uρ (lw env) (q ⊕ [ ix 1 ]) (admits-row n s uρ (lw env) ad x)) b₀)
              (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded false n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c Dc (q ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x)) b₀)
              (cut→ N) (cut← N) (λ {q} {k} {k′} c lt → off-up N c (≺→≼ {k} {k′} lt)) (off*-up N)
              (mg-outer-lane N) (mg-outer-lane-put N) (mg-outer-lane-put← N) (mg-lane-outer N) (mg-lane-outer-put N) (mg-lane-outer-put← N)
              (mg-lane-lane N) (mg-lane-lane-put N) (mg-lane-lane-put← N)
          row : ∀ {k} → Own (TR (Pd op N)) (Late′ N) k → JP.JRow N k
          row (e , x , un , nl) = inj₁ (e , j→ x , un , nl)

          put : ∀ {k l} → OwnPut (TR (Pd op N)) (Put′ N) k l → JP.JPut N k l
          put ((e , x) , pl) = inj₁ ((e , j→ x) , pl)

      mg-bcorr : ∀ N ⦃ _ : OkAt Sp N ⦄ → Inter.BCorr (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
      mg-bcorr N = Inter.forget (Own (TR (Pd op N)) (Late′ N)) (φ′ N) (OwnPut (TR (Pd op N)) (Put′ N)) (jbd op N) (jbd* op N)
                     (mg-bcorrX N (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt))

      -- THE MERGE'S ROWS SETTLE AS ITS PARTS' DO.  A row whose image lies
      -- before a shallower cut's elaborated hangs is the shallower cut's,
      -- alike: a marker or an outer row by the source's record
      -- (`rel-pull`), its image through the shared hot settled with it
      -- (`src-at-same`); a lane's row by its value's, then by its lane's
      -- (`lane-row-pull`); a completion as every part's completion
      -- (`done*-agree`).  A placed row likewise.  With one cut's
      -- pair that gives the merge's hangs across cuts (`across-of`).
      src-cl : ∀ {N z} ⦃ _ : OkAt Sp N ⦄ → CQ N z → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N z
      src-cl {N} cl bd = cl (bd*→ N (outerB (mg-each-bd← N (SameBd.to (Out.bd-pin* Os) bd))))

      src-at-same : ∀ {N N′ l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N l → srcAt N l ≡ srcAt N′ l
      src-at-same {N} {N′} {l} le cl =
        cong (λ c → if c then (l ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else l ⊕ [ sub c₁ ])
          (out-agree (Tab n s* ρ*s sp* N) (Tab n s* ρ*s sp* N′) (λ {e} y → proj₁ (upto ag {l} {e} (≼-refl {l})) y)
                     (λ {e} y → proj₂ (upto ag {l} {e} (≼-refl {l})) y))
        where ag = Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l} cl le

      src-⊑-val : ∀ N q → RS.φ N q ⊑ val* N q
      src-⊑-val N q = ⊑-⊕ˡ (RS.φ N q) (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])

      mark-⊑ : ∀ N {q a} → oM N q (out a) → RS.φ N q ⊑ φ′ N (q ⊕ [ ix 0 ])
      mark-⊑ N {q} xo = subst (RS.φ N q ⊑_) (sym (mg-φ-mark N xo)) (⊑-trans (src-⊑-val N q) (⊑-snoc⁺ (val* N q)))

      src-⊑ : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RS.φ N k ⊑ φ′ N k
      src-⊑ N {k} x ne u = subst (RS.φ N k ⊑_) (sym (trans (mg-φ-src N x ne u) (srcAt-ˡ N (RS.φ N k)))) (⊑-⊕ˡ (RS.φ N k) (srcZs N (RS.φ N k)))

      val-⊑-lane : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a} → oM N q (out a) → RS.φ N q ⊑ laneX (st* N q)
      val-⊑-lane N {q} xo = ⊑-trans (src-⊑-val N q) (val*-⊑-lane N xo)

      lane-⊑ : ∀ N ⦃ _ : OkAt Sp N ⦄ {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k
             → RS.φ N q ≼ φ′ N k
      lane-⊑ N {q} {k = k} xo y ly un nl =
        ≼-trans {RS.φ N q} {laneX (st* N q)} {φ′ N k}
          (⊑-≼ (val-⊑-lane N xo))
          (subst (laneX (st* N q) ≼_) (sym (trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)))
             (≼-trans {laneX (st* N q)} {φL k} {φL k ⊕ˡ lZs (RC N xo) k} (Rel.after-φ RL′ ⦃ rc-ok N xo ⦄ y un (lane-nl xo y ly nl)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs (RC N xo) k)))))
        where
          RL′ = Out.rel (LaneRec.lane (RC N xo))
          φL = Rel.φ RL′ N

      src-φ-same : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N k e → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RS.φ N k ≡ RS.φ N′ k
                 → CQ N (φ′ N′ k) → φ′ N k ≡ φ′ N′ k
      src-φ-same {N} {N′} {k} le x x′ ne u eq cl* =
        trans (mg-φ-src N x ne u) (trans (cong (srcAt N) eq)
          (trans (src-at-same {l = RS.φ N′ k} le (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))) (sym (mg-φ-src N′ x′ ne u))))

      src-pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
               → oM N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      src-pull {N′ = N′} {k} le x′ ne u nl cl* =
        let (x , nlo , eq , _) = rel-pull (Out.rel Os) le x′ u (λ l → nl (src-late← x′ l)) (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))
        in x , (λ l → nlo (src-late→ x l)) , src-φ-same le x x′ ne u eq cl*

      -- A lane's end is tested alike in a shallower cut its lane's row
      -- settles in.
      end-same : ∀ {N N′ q a k} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a))
               → Cuts.Clear (λ M → TR (Tab n (f a) ρ (q ⊕ [ ix 1 ]) M)) (Rel.Bd (Out.rel (LaneRec.lane (RC N′ xo′)))) N k
               → endAt (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) k ≡ endAt (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N′) k
      end-same {N} {N′} {q} {a} {k} le xo′ clk =
        end-agree (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N) (Tab n (f a) ρ (q ⊕ [ ix 1 ]) N′)
          (proj₁ (upto ag {k} {end} (≼-refl {k}))) (proj₂ (upto ag {k} {end} (≼-refl {k})))
        where
          ag : AgreeTo k (LM a (q ⊕ [ ix 1 ]) N) (LM a (q ⊕ [ ix 1 ]) N′)
          ag = Cuts.Bounded.fwd (Rel.bounded (Out.rel (LaneRec.lane (RC N′ xo′)))) {N} {k} clk le

      -- A lane's placed row settles where its placement does: its value
      -- before the placement, which lies in its elaborated lane, settles
      -- (`rel-pull`); the lane's row settles by its lane's record
      -- (`rel-put-pull`), placed alike in the shallower cut's lane
      -- (`mg-lane-same`).
      lane-put-pull : ∀ {N N′ q a k e₀ l m} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                    → Runs N′ q → ¬ Off N′ q m → m ≼ k → ¬ Off N′ q k → Put′ N′ k l → CQ N l
                    → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l × Runs N q × ¬ Off N q m
      lane-put-pull {N} {N′} {q} {a} {k} {e₀} {l} {m} le xo′ y′ ly rn′ nc′ mk nck pl cl* = xo , y , lane-put← xo y ly lp , proj₁ ls , proj₁ (proj₂ ls)
        where
          lp′ = lane-put→ xo′ y′ ly pl
          l′ : Pos
          l′ = proj₁ (proj₁ lp′)
          P′ = proj₁ (proj₂ (proj₁ lp′))
          bnd : laneX (st* N′ q) ≼ l′
          bnd = proj₁ (proj₂ (proj₂ (proj₁ lp′)))
          fm = proj₁ (proj₂ (proj₂ (proj₂ (proj₁ lp′))))
          rw = proj₂ (proj₂ (proj₂ (proj₂ (proj₁ lp′))))
          step : ∀ {x} → l ≡ l′ ⊕ [ x ] → l′ ≼ l
          step e = subst (l′ ≼_) (sym e) (⊑-≼ (⊑-snoc⁺ l′))
          up≼ : ∀ {u} → (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l′ ≼ l
          up≼ (inj₁ e) = step e
          up≼ (inj₂ e) = step e
          cl′ : CQ N l′
          cl′ = clear-≼ l′ l (up≼ fm) cl*
          hq : RS.φ N′ q ≼ l′
          hq = ≼-trans {RS.φ N′ q} {laneX (st* N′ q)} {l′} (⊑-≼ (val-⊑-lane N′ xo′)) bnd
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) l′ hq cl′))
          xo : oM N q (out a)
          xo = proj₁ pr
          st≡ : st* N q ≡ st* N′ q
          st≡ = trans (bdl*-sv N xo) (trans (cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) (proj₁ (proj₂ (proj₂ pr)))) (sym (bdl*-sv N′ xo′)))
          ne′ = proj₁ (proj₂ lp′)
          sp′ = proj₂ (proj₂ lp′)
          ls = lane-clear le xo xo′ st≡ y′ ly rn′ nc′ mk nck (inj₂ P′) bnd cl′
          lc = proj₂ (proj₂ ls)
          pp = rel-put-pull (Out.rel (LaneRec.lane (RC N′ xo′))) ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ P′ lc
          y : LM a (q ⊕ [ ix 1 ]) N k e₀
          y = proj₁ pp
          up : ∀ {e} → LM a (q ⊕ [ ix 1 ]) N k e → LM a (q ⊕ [ ix 1 ]) N′ k e
          up x = subst (LM a (q ⊕ [ ix 1 ]) N′ k) (sym (InvAt.func (tab-at n (f a) uρ (lw env) (LaneRec.adm (RC N xo)) N) x y)) y′
          lp : lPut (RC N xo) k l
          lp = (l′ , Same.put→ (mg-lane-same xo xo′ st≡ N k) (proj₁ (proj₂ pp))
                   , subst (λ u → laneX u ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) × Σ _ λ e* → TR (tabE a u N) l′ e* × (l ≡ l′ ⊕ [ sub (readerR u) ] → ¬ e* ≡ end)
                                × (∀ {r} → LM a (q ⊕ [ ix 1 ]) N k (pin r) → Σ Pos λ p′ → e* ≡ pin p′ × l ≡ l′ ⊕ [ ix 0 ])) (sym st≡)
                       (bnd , fm , proj₁ rw , proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel (LaneRec.lane (RC N′ xo′)))) {N} {l′} lc le)
                                                     {l′} {proj₁ rw} (≼-refl {l′})) (proj₁ (proj₂ rw)) , proj₁ (proj₂ (proj₂ rw))
                       , λ x → proj₂ (proj₂ (proj₂ rw)) (up x)))
             , trans (end-same le xo′ (proj₂ (proj₂ pp))) ne′
             , λ x → sp′ (up x)

      -- No lane's end is placed.
      end-put : ∀ {N q a c l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c → Put′ N c l → ⊥
      end-put {N} xo y ly pl = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) y)) (proj₁ (proj₂ (lane-put→ xo y ly pl)))) tt

      -- A lane's row settles where its value has: by its lane's record
      -- (`rel-pull`), the shallower cut's lane being the same lane's
      -- (`mg-lane-same`), its end tested alike.
      lane-row-pull : ∀ {N N′ q a k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → RS.φ N q ≡ RS.φ N′ q
                    → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N′ xo′) k → Runs N′ q → ¬ Off N′ q k
                    → CQ N (lφ (RC N′ xo′) k)
                    → LM a (q ⊕ [ ix 1 ]) N k e × ¬ RL (RC N xo) k × lφ (RC N xo) k ≡ lφ (RC N′ xo′) k × Runs N q × ¬ Off N q k
      lane-row-pull {N} {N′} {q} {a} {k} {e} le xo xo′ eq y′ ly un nl′ rn′ nc′ cl* =
        proj₁ pr , Same.nl→ sm (proj₁ (proj₂ pr)) ,
        trans (lφ-ˡ (RC N xo) k) (trans (cong₂ _⊕ˡ_ (trans (sym (Same.φ≡ sm)) (proj₁ (proj₂ (proj₂ pr)))) zs≡) (sym (lφ-ˡ (RC N′ xo′) k)))
        , proj₁ ls , proj₁ (proj₂ ls)
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          st≡ : st* N q ≡ st* N′ q
          st≡ = trans (bdl*-sv N xo) (trans (cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) eq) (sym (bdl*-sv N′ xo′)))
          φ⊑ : Rel.φ R′ N′ k ⊑ lφ (RC N′ xo′) k
          φ⊑ = subst (Rel.φ R′ N′ k ⊑_) (sym (lφ-ˡ (RC N′ xo′) k)) (⊑-⊕ˡ (Rel.φ R′ N′ k) (lZs (RC N′ xo′) k))
          ls = lane-clear le xo xo′ st≡ y′ ly rn′ nc′ (≼-refl {k}) nc′ (inj₁ (refl , un , nl′)) (Rel.after-φ R′ ⦃ rc-ok N′ xo′ ⦄ y′ un nl′)
                 (clear-≼ (Rel.φ R′ N′ k) (lφ (RC N′ xo′) k) (⊑-≼ φ⊑) cl*)
          pr = rel-pull R′ ⦃ rc-ok< xo′ xo st≡ ⦄ ⦃ rc-ok N′ xo′ ⦄ le y′ un nl′ (proj₂ (proj₂ ls))
          sm = mg-lane-same xo xo′ st≡ N k
          zs≡ : lZs (RC N xo) k ≡ lZs (RC N′ xo′) k
          zs≡ = cong₂ (λ b r → if b then sub (readerR r) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR r) ∷ []) (end-same le xo′ (proj₂ (proj₂ (proj₂ pr)))) st≡

      -- A completion settles as its image's does.
      done-via : ∀ {N N′ c z z′} → N ≤ N′ → (MJ.J.Done N c ⇔ MJ*.J.Done N z) → (MJ.J.Done N′ c ⇔ MJ*.J.Done N′ z′) → z ≡ z′ → CQ N z′
               → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-via le e e′ refl cl =
        (λ d′ → Equivalence.from e (proj₂ (done*-agree le cl) (Equivalence.to e′ d′)))
        , (λ d → Equivalence.from e′ (proj₁ (done*-agree le cl) (Equivalence.to e d)))

      done-o : ∀ {N N′ c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → oM N c end → oM N′ c end → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-o {N} {N′} le x x′ eq cl* =
        done-via le (done-src N x) (done-src N′ x′)
          (trans (sym (mg-φ-src N x (λ ()) tt)) (trans eq (mg-φ-src N′ x′ (λ ()) tt)))
          (subst (CQ N) (mg-φ-src N′ x′ (λ ()) tt) cl*)

      done-l : ∀ {N N′ q a c} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N c end) (y′ : LM a (q ⊕ [ ix 1 ]) N′ c end)
             → (ly : (q ⊕ [ ix 1 ]) ≺ c) → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-l {N} {N′} le xo xo′ y y′ ly eq cl* =
        done-via le (done-lane N xo y ly) (done-lane N′ xo′ y′ ly)
          (trans (sym (lane-φ xo y ly)) (trans eq (lane-φ xo′ y′ ly)))
          (subst (CQ N) (lane-φ xo′ y′ ly) cl*)

      lane-pull : ∀ {N N′ q a k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
                → ¬ Late′ N′ k → Runs N′ q → ¬ Off N′ q k → CQ N (φ′ N′ k)
                → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k × Runs N q × ¬ Off N q k
      lane-pull {N} {N′} {q} {a} {k} {e} le xo′ y′ ly un nl rn′ nc′ cl* =
        xo , y , (λ l → nlL (lane-late→ xo y ly l)) , trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly))) , proj₁ rn-nc , proj₂ rn-nc
        where
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) (φ′ N′ k) (lane-⊑ N′ xo′ y′ ly un nl) cl*))
          xo : oM N q (out a)
          xo = proj₁ pr
          eq : RS.φ N q ≡ RS.φ N′ q
          eq = proj₁ (proj₂ (proj₂ pr))
          lr = lane-row-pull le xo xo′ eq y′ ly un (lane-nl xo′ y′ ly nl) rn′ nc′ (subst (CQ N) (lane-φ xo′ y′ ly) cl*)
          y : LM a (q ⊕ [ ix 1 ]) N k e
          y = proj₁ lr
          nlL : ¬ RL (RC N xo) k
          nlL = proj₁ (proj₂ lr)
          eqL : lφ (RC N xo) k ≡ lφ (RC N′ xo′) k
          eqL = proj₁ (proj₂ (proj₂ lr))
          rn-nc : Runs N q × ¬ Off N q k
          rn-nc = proj₂ (proj₂ (proj₂ lr))

      pull-j : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
             → TR ((Pd op) N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      pull-j {N} {N′} le (Joining.val {q} xo′) _ nl cl* =
        let (xo , _ , eq , _) = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) (φ′ N′ (q ⊕ [ ix 0 ])) (⊑-≼ (mark-⊑ N′ xo′)) cl*))
        in j← (Joining.val xo) tt , mark-late xo
         , trans (mg-φ-mark N xo) (trans (cong (λ z → (z ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 0 ]) eq) (sym (mg-φ-mark N′ xo′)))
      pull-j le (Joining.step x′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl* in j← (Joining.step x) un , nl₀ , eq
      pull-j le (Joining.opin _) () _ _
      pull-j le (Joining.oend x′ d′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) un nl cl*
        in j← (Joining.oend x (proj₁ (done-o le x x′ eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.opass x′ nd′) un nl cl* =
        let (x , nl₀ , eq) = src-pull le x′ (λ ()) tt nl cl*
        in j← (Joining.opass x (λ d → nd′ (proj₂ (done-o le x x′ eq cl*) d))) un , nl₀ , eq
      pull-j le (Joining.lane xo′ rn′ (y′ , ly) nc′ w) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly un nl rn′ nc′ cl* in j← (Joining.lane xo rn (y , ly) nc w) un , nl₀ , eq
      pull-j le (Joining.lend xo′ rn′ (y′ , ly) nc′ _ d′) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly un nl rn′ nc′ cl*
        in j← (Joining.lend xo rn (y , ly) nc (λ ()) (proj₁ (done-l le xo xo′ y y′ ly eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.lpass xo′ rn′ (y′ , ly) nc′ _ nd′) un nl cl* =
        let (xo , y , nl₀ , eq , rn , nc) = lane-pull le xo′ y′ ly tt nl rn′ nc′ cl*
        in j← (Joining.lpass xo rn (y , ly) nc (λ ()) (λ d → nd′ (proj₂ (done-l le xo xo′ y y′ ly eq cl*) d))) un , nl₀ , eq
      pull-j le (Joining.left _ _ _ _ _) () _ _
      pull-j le (Joining.hand _ _ _ _ ()) _ _ _
      pull-j le (Joining.run () _) _ _ _
      pull-j le (Joining.rend () _ _) _ _ _
      pull-j le (Joining.rpass () _ _) _ _ _
      pull-j le (Joining.rhand () _) _ _ _

      end-skip : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
      end-skip ()

      -- A cut lane's pinned row before its cut is the joiner's.
      left-row : ∀ {N q a k r} (xo : oM N q (out a)) → Runs N q → LM a (q ⊕ [ ix 1 ]) N k (pin r) → (q ⊕ [ ix 1 ]) ≺ k → ¬ Off N q r
               → T (inside r k) → TR ((Pd op) N) k (pin r)
      left-row {N} xo rn y ly nc ins =
        unpin-pin← (srcPins N) (P op N) (tr← (Joining.left xo rn (y , ly) nc ins))
          (λ m → held-apart xo y ly (inj₁ (_ , proj₂ (src-pk→ m) , (λ ()))))

      put-j : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → MJ.Jc N′ k e → TR ((Pd op) N′) k e → Put′ N′ k l → CQ N l
            → Σ (Ev B) (λ e′ → TR ((Pd op) N) k e′) × Put′ N k l
      put-j {N′ = N′} le (Joining.val xo′) _ pl _ = ⊥-elim (RS.flat xo′ (proj₁ (proj₂ (outer-put N′ (inj₂ (_ , _ , xo′ , refl)) pl))))
      put-j {N} {N′} {k} {l = l} le (Joining.step x′) _ pl cl* =
        let (l′ , x₁ , pu , eq , (e′ , r′)) = src-put N′ x′ pl
            clr = src-cl {z = l′} (clear-≼ l′ l (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N′ l′))) (⊑-⊕ˡ l′ (srcZs N′ l′)))) cl*)
            (x , pu₀ , _) = rel-put-pull (Out.rel Os) le x₁ pu clr
            r = proj₂ (upto (Cuts.Bounded.fwd (Rel.bounded* (Out.rel Os)) {N} {l′} clr le) {l′} {e′} (≼-refl {l′})) r′
        in (skip , j← (Joining.step x) tt) , subst (Put′ N k) (trans (src-at-same {l = l′} le clr) (sym eq)) (src-put← x pu₀ r)
      put-j le (Joining.opin x′) x _ _ = ⊥-elim (no-opin x x′)
      put-j {N′ = N′} le (Joining.oend x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N′ = N′} le (Joining.opass x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {k = k} le (Joining.lane xo′ rn′ (y′ , ly) nc′ w) _ pl cl* =
        let (xo , y , pu , rn , nc) = lane-put-pull le xo′ y′ ly rn′ nc′ (≼-refl {k}) nc′ pl cl* in (_ , lane-row xo rn y ly nc w) , pu
      put-j le (Joining.lend xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j le (Joining.lpass xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j {N} {N′} {k} {l = l} le (Joining.left {q = q} {r = r} xo′ rn′ (y′ , ly) nc′ ins) _ pl cl* = row (off? N′ q k)
        where
          row : Dec (Off N′ q k) → Σ (Ev B) (λ e′ → TR ((Pd op) N) k e′) × Put′ N k l
          row (noᵈ nck) = let (xo , y , pu , rn , nc) = lane-put-pull le xo′ y′ ly rn′ nc′ (⊑-≼ (inside-⊑ r k ins)) nck pl cl* in (_ , left-row xo rn y ly nc ins) , pu
          row (yesᵈ ck) = let (xo , y , pu , rn , nc) = left-cut le xo′ y′ ly rn′ nc′ ins ck pl cl* in (_ , left-row xo rn y ly nc ins) , pu
      put-j le (Joining.hand _ _ _ _ ()) _ _ _
      put-j le (Joining.run () _) _ _ _
      put-j le (Joining.rend () _ _) _ _ _
      put-j le (Joining.rpass () _ _) _ _ _
      put-j le (Joining.rhand () _) _ _ _

      stable : Stable Sp (λ N → TR ((Pd op) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      stable = record
        { pull     = λ le x un nl cl* → pull-j le (j→ x) un nl cl*
        ; put-pull = λ le x pl cl* → put-j le (j→ x) x pl cl* }

      mg-across : Across Sp (λ N → TR ((Pd op) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd op) (jbd* op)
      mg-across = across-of mg-bcorr stable

      mg-got : ∀ N → Got ((Pd op) N)
      mg-got N = pd-got op N

      mg-pin-in : ∀ {N l r} → TR ((Pd op) N) l (pin r) → T (inside r l)
      mg-pin-in {N} = pd-pin-in {op} {N}

      mg-after : ∀ {N k e} → TR ((Pd op) N) k e → p ≼ k
      mg-after {N} = pd-after {op} {N}

      mg-got* : ∀ N → Got (Q′ N)
      mg-got* N = got-ok (3 + N) n (core op) {ρ*c N} (uρ*c N) c₁

      mg-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
      mg-pin-in* {N} = pin-ok (3 + N) n (core op) {ρ*c N} c₁

      mg-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
      mg-after* {N} = after-ok (3 + N) n (core op) {ρ*c N} c₁

      mg-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
      mg-pin-after* {N} = pin-after-ok (3 + N) n (core op) {ρ*c N} c₁

      -- A PUT SKIP'S IMAGE lies over no boundary of the elaborated merge:
      -- an outer row's is the source's, below it; past that, a boundary's
      -- partner pair is ordered apart from every pair fair to its lane,
      -- which another part's rows are, and a lane's own pair keeps its
      -- rows' images off its mark (`LOrd`).
      mg-put-off* : ∀ {N y l b g} ⦃ _ : OkAt Sp N ⦄ → TR ((Pd op) N) y skip → ¬ Late′ N y → Put′ N y l → jbd* op N b g → ¬ φ′ N y ⊑ b
      mg-put-off* {N} {y} x nl pl b₀ = go (part (j→ x)) (bd*← N b₀)
        where
          lane-pair : ∀ {q* a* b g} → oM* N q* (out a*) → BdLM* N q* a* b g
                    → (∀ {q a} → oM N q (out a) → ∀ {b′} → LOrd N q a b′ b → ⊥) → ⊥
          lane-pair {q*} {a*} {b} {g} x* bl k = pick (mg-val← N x*)
            where
              pick : (Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q) → ⊥
              pick (q , a , xo , e) =
                k xo (LX.l-ord (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (Inter.BCorrX.from (mg-lane-bcorr N xo (subst (λ v → oM* N v (out a*)) e x*))
                                                                                    (subst (λ v → BdLM* N v a* b g) e bl)))))))))

          outer : ∀ {e₀ b g} → oM N y e₀ → (∀ {a} → ¬ e₀ ≡ out a) → Unpinned e₀ → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          outer {e₀} {b} {g} x₀ ne u₀ bd h = on bd
            where
              nlo = λ l → nl (src-late← x₀ l)
              zs = φo-ˡ N x₀ u₀
              φ≡ : φ′ N y ≡ Rel.φ (Out.rel Os) N y ⊕ˡ proj₁ zs
              φ≡ = trans (mg-φ-outer N x₀ ne) (proj₂ zs)
              lane : ∀ {q* a*} → oM* N q* (out a*) → BdLM* N q* a* b g → ⊥
              lane x* bl = lane-pair x* bl λ {q} {a} xo lo →
                ord-off {true} (proj₁ lo {true} (proj₁ (below N xo) [] (proj₁ zs) x₀ u₀ nlo (λ e → ne (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e) xo)))))
                  (subst (_⊑ _) φ≡ h)
              on : JP.JBd* N b g → ⊥
              on (outerB b₁)      = off*-mark (Out.rel Os) (e₀ , x₀ , u₀ , nlo) (_ , _ , SameBd.from (Out.bd-pin* Os) (mg-each-bd→ N b₁) , inj₁ refl)
                                      (⊑-trans (src-⊑ N x₀ ne u₀) h)
              on (laneB x* _ bl _) = lane x* bl
              on (laneH x* _ bl _) = lane x* bl

          inlane : ∀ {q a e₀ b g} → oM N q (out a) → LM a (q ⊕ [ ix 1 ]) N y e₀ → (q ⊕ [ ix 1 ]) ≺ y → (¬ e₀ ≡ end → e₀ ≡ skip)
                 → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          inlane {q} {a} {b = b} {g} xo ly lq ee bd h = on bd
            where
              un = unp₀ ee tt
              nlL = lane-nl xo ly lq nl
              lane : ∀ {q* a*} → oM* N q* (out a*) → BdLM* N q* a* b g → ⊥
              lane x* bl = lane-pair x* bl λ {q′} {a′} xo′ lo → dec (q′ ≟ᵖ q)
                (λ { refl → proj₂ (proj₂ lo) (subst (λ v → LM v (q ⊕ [ ix 1 ]) N y _) (mg-o-func N xo xo′) ly) lq un nl h })
                (λ ne → ord-off {true} (proj₁ lo {true} (lane-fair N xo′ xo (λ e → ne (sym e)) ly lq un nlL)) h)
              on : JP.JBd* N b g → ⊥
              on (outerB b₁) =
                let fb = Inter.BCorrX.from (mg-outer-bcorr N) b₁
                    ofx = OX.o-fair (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ fb)))))) xo
                in dec (⊑? (proj₁ fb) (q ⊕ [ ix 1 ]))
                     (λ u → ⊑-≼ h (proj₁ (proj₂ ofx u) ly lq un nl))
                     (λ nu → proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (twin-lane N xo ly lq (RestAt.twin (Out.rest (LaneRec.lane (RC N xo))) N ⦃ rc-ok N xo ⦄
                        (proj₁ ofx nu) ly un nlL)))))) h)
              on (laneB x* _ bl _) = lane x* bl
              on (laneH x* _ bl _) = lane x* bl

          go : ∀ {b g} → Part N y skip → JP.JBd* N b g → ¬ φ′ N y ⊑ b
          go (pmark xo)          _  = ⊥-elim (RO.flat xo (proj₁ (proj₂ (outer-put N (inj₂ (_ , _ , xo , refl)) pl))))
            where module RO = Rel (Out.rel Os)
          go (psrc x₀ ne up)     bd = outer x₀ ne (up tt) bd
          go (plane xo ly lq ee _) bd = inlane xo ly lq ee bd
          go (phand _ _ _ _ _ ()) bd

      rel : Rel Sp (Pd op) Q′ p c₁
      rel = record
        { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = j-corr ; bk = bk′ ; in-bk = mg-in-bk ; pb-few = pb-few′
        ; func = pd-func {op} ; func* = core-func {op} ; flat = pd-flat {op} ; flat* = core-flat {op}
        ; pin-in = mg-pin-in ; pin-in* = mg-pin-in* ; got = mg-got ; got* = mg-got*
        ; after = mg-after ; after* = mg-after* ; after-φ = mg-after-φ ; pin-after* = mg-pin-after*
        ; Bd = jbd op ; Bd* = jbd* op ; bounded = jbounded op ; bounded* = jbounded* op ; bcorr = mg-bcorr ; across = mg-across ; steady = steady-of stable ; skip-off* = mg-put-off* }

