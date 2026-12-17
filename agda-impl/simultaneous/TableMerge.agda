{-# OPTIONS --guardedness #-}

-- THE PLAIN MERGE'S CORE (`Over.mg-rel`): every value's lane subscribed
-- under its row, every lane row shown; `simultaneous.TableJoin` hands it
-- to `flat-core`.
module simultaneous.TableMerge where

open import Data.Bool using (T; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended; module Joining)
open import simultaneous.LaneEndSched using (laneX; laneXt; readerR)
open import simultaneous.MergeEach using (out-agree; end-agree)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; InvAt; PinBy)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≼-trans; ≼-≺-≺; ≼-refl; ≺→≼; AgreeTo; upto; ≼-or-≻; ≼-split; ≺-absurd; ≺-irrefl)
open import simultaneous.Horizon using (Tag; free; held; module Cuts; past-child)
open import simultaneous.HorizonTree using (Cut; bd)
open import simultaneous.HorizonJoin using (module MergeJ; module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.HorizonJoinPair using (module JoinPair)
open import simultaneous.HorizonConn using (Mark; mark; mark-q; retarget)
open import simultaneous.TreeBounded using (tree-bounded)
open import simultaneous.CutParts using (merge-tr→; merge-tr←)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableCorr using (Rel; Corr; nl-ev; Across; off*-mark; Stable; steady-of; LeadClear; across-of; rel-pull; rel-put-pull; Same)
open import simultaneous.TableKit using (TR; Got; ends) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; module Sub)
open import simultaneous.TableEnv using (Ren; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; Linked; Aligned; EnvR; maps; lw; lw*;
  Admits; tab-func; tab-at; admits-row; dbd; SameBd; Out; wk; _⊕ˡ_; Rest; Order; twin-sym; ord-ext; ⊑-⊕ˡ)
open import Function using (Equivalence; _⇔_)
open import simultaneous.MergeCorr using (dec; skip-out)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.ShareBd using (module ShareBd)
open import simultaneous.LaneBd using (module LaneBd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- Apart from a position, a row and its descendants order alike against
-- it.
past-ext : ∀ {o b} l ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ (l ∷ ls)) ≺ b) × ((o ⊕ˡ (l ∷ ls)) ≺ b → o ≺ b)
past-ext {o} {b} l []         no = (λ lt → past-child l lt no) , λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) lt
past-ext {o} {b} l (l′ ∷ ls) no =
  let (fw , bw) = past-ext {o ⊕ [ l ]} {b} l′ ls (λ h → no (⊑-trans (⊑-snoc⁺ o) h))
  in (λ lt → fw (past-child l lt no)) , (λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) (bw lt))

-- An unpinned row follows no end.
pinby-un : ∀ {X : Set} {c} {e : Ev X} → Unpinned e → PinBy c e → ⊥
pinby-un {e = out _} _ (_ , () , _)
pinby-un {e = end}   _ (_ , () , _)
pinby-un {e = skip}  _ (_ , () , _)
pinby-un {e = pin _} ()

-- Two orderings chained.
chain : ∀ {k z w w′ z*} → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z) → (w ≺ z* → w′ ≺ z*) × (w′ ≺ z* → w ≺ z*)
      → (k ≺ z → w′ ≺ z*) × (w′ ≺ z* → k ≺ z)
chain (f , g) (f′ , g′) = (λ lt → f′ (f lt)) , (λ lt → g (g′ lt))

module MergeTab {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  module MCo = MergeOrd n f s ρ uρ ρι ρ* uρ* env p p* ad ad*
  open ShareBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (share-bd→; share-bd←)
  module LBo = LaneBd n f s ρ uρ ρι ρ* uρ* env p p* ad ad*

  ----------------------------------------------------------------------
  -- THE PLAIN MERGE: every value's lane subscribed under its row, every
  -- lane row shown.
  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*) where
      open Parts Os Ls Lc
      module LB = LBo.Over Os Ls Lc

      open MCo.Over Os Ls Lc al lk using (Q′; φ′; Late′; Put′; bk′; pb-few′; oM; oM*; LM; LM*; mg-φ-src; mg-φ-mark; src-late←; src-late→; img-mark; j*→; RC; lane-nl; lane-put→;
        j→; j←; mark-late; lane-φ; lane-late→; no-opin; src-put←; RL; lane-same; lane-row; lane-put←; module MJ; module MJ*)
        renaming (mg-val← to mc-val←)
      open MCo.OverOrd Os Ls Lc al lk using (mg-corr; mg-after-φ; mg-in-bk; mg-put-split; LFair; LS; below; lane-fair; twin-lane; lput-x;
        srcAt-ˡ; srcZs; SrcPut; src-put; outer-put; lφ-ˡ; lZs; done-src; done-lane)
      open MCo using (mg-is-val; mg-not-val)

      -- THE MERGE'S HANGS: its outer's boundaries, and each running
      -- lane's; each partnered with its image's.  The merge is the join of
      -- its parts on both sides (`merge-tr→`), its boundaries the tree's,
      -- so its pair is `JoinPair`'s over the parts' pairs at the tree's
      -- boundaries, restricted to the rows the listing shows.
      BdoM BdoM* : ℕ → Pos → Tag → Set
      BdoM  N = bd n s ρ uρ (dbd (lw env)) p N
      BdoM* N = bd n eachS ρ*c uρ*c (dbd Dc) c₁ N

      BdLM BdLM* : ℕ → Pos → A → Pos → Tag → Set
      BdLM  N q a = bd n (f a) ρ uρ (dbd (lw env)) (q ⊕ [ ix 1 ]) N
      BdLM* N q a = bd n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c (dbd Dc) (q ⊕ [ ix 1 ]) N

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

      module JP (N : ℕ) = JoinPair (MergeJ.Lane oM LM N) (oM N) (Ended (oM N)) (λ _ → ⊤) (λ _ _ → ⊥)
        (MergeJ.Lane oM* LM* N) (oM* N) (Ended (oM* N)) (λ _ → ⊤) (λ _ _ → ⊥)
        (BdoM N) (BdLM N) (BdoM* N) (BdLM* N) (λ _ → ⊥) (λ _ _ → ⊥)
        (φo N) (φ′ N) (λ _ _ → φ′ N) (Late′ N) (Late′ N) (λ _ _ → Late′ N) (Put′ N) (Put′ N) (λ _ _ → Put′ N)

      -- An outer boundary's pair fair to every value's lane; a lane's
      -- ordered against every pair fair to the lane, and against the
      -- lane's own value and its image.
      OFair : ℕ → Pos → Pos → Set₁
      OFair N z z* = ∀ {q a} → oM N q (out a) → LFair N q true z z*

      LOrd : ℕ → Pos → A → Pos → Pos → Set₁
      LOrd N q _ z z* = (∀ {b u u*} → LFair N q b u u* → Order b u u* z z*) × (q ≺ z → φo N q ≺ z*) × (φo N q ≺ z* → q ≺ z)

      postulate
        -- An outer row's placement is the source's under the shared hot,
        -- ordered by the source's, or the row's own image: for an own row
        -- ordered by the source's rows, for a late or pinned one by
        -- nothing `Corr` says, since the source's map at a row it does not
        -- image is unconstrained.
        mg-o-pb  : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
                 → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
                 → PB (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutBefore N z z*
        -- the lane's pair at the tree's boundaries, ordered against every
        -- pair fair to the lane
        mg-lane-bcorr  : ∀ N {q a a*} → oM N q (out a) → oM* N (φo N q) (out a*) → JP.IL.BCorrX N q a (φo N q) a* (LOrd N q a)
        -- a put skip's image over no boundary of the elaborated merge
        mg-put-off* : ∀ {N y l b g} → TR ((Pd (mergeᶠ nothing)) N) y skip → ¬ Late′ N y → Put′ N y l → jbd* (mergeᶠ nothing) N b g → ¬ φ′ N y ⊑ b
        -- each part's placements after the other parts' marks alike
        mg-outer-lane-put← : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OFair N z z* → JP.LanesA N z z*
        mg-lane-outer-put← : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                           → JP.IL.PutAfter N q a (φo N q) a* z z* → LOrd N q a z z* → PA (OwnPut (oM N) (Put′ N)) z z*
        mg-lane-lane-put← : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                          → JP.IL.PutAfter N q a (φo N q) a* z z* → LOrd N q a z z*
                          → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (MergeJ.Lane oM LM N q′ a′) (Put′ N)) z z*

      -- A put outer row is the source's, its placement under the source's:
      -- past it, so the source's lies before what it does.
      mg-o-pa : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
              → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
              → PA (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutAfter N z z*
      mg-o-pa N _ _ _ _ (inj₂ ())
      mg-o-pa N {z} {z*} _ _ _ pa {k} {l} (inj₁ ((_ , x) , pl)) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → k ≺ z
          go (l′ , x₀ , pu , eq) =
            pa ((skip , x₀) , pu) (≼-≺-≺ {l′} {l} {z*} (subst (l′ ≼_) (sym (trans eq (srcAt-ˡ N l′))) (⊑-≼ (⊑-⊕ˡ l′ (srcZs N l′)))) lt)

      -- A value's image is its value's row in the elaborated outer.
      φo-val : ∀ N {q a} → oM N q (out a) → φo N q ≡ val* N q
      φo-val N {q} x = cong (λ c → if c then val* N q else φ′ N q) (mg-is-val N x)

      -- Every value of the elaborated outer is a value's image.
      mg-val← : ∀ N {q* a*} → oM* N q* (out a*) → Σ Pos λ q → Σ A λ a → oM N q (out a) × q* ≡ φo N q
      mg-val← N y with mc-val← N y
      ... | q , a , x , eq = q , a , x , trans eq (sym (φo-val N x))

      -- A value's marker under its image.
      mg-φ-val : ∀ N {q a} → oM N q (out a) → φ′ N (q ⊕ [ ix 0 ]) ≡ φo N q ⊕ [ ix 0 ]
      mg-φ-val N x = trans (mg-φ-mark N x) (cong (_⊕ [ ix 0 ]) (sym (φo-val N x)))

      mg-nl-out : ∀ N {q a} → oM N q (out a) → ¬ Late′ N q
      mg-nl-out N x l = nl-ev (Rel.corr (Out.rel Os) N) x (λ ()) (src-late→ x l)

      mg-val→ : ∀ N {q a} → oM N q (out a) → Σ A λ a* → oM* N (φo N q) (out a*)
      mg-val→ N {a = a} x = a , subst (λ z → oM* N z (out a)) (sym (φo-val N x)) (each-row x)

      -- The merge reads its outer's other rows where the outer's map does.
      mg-φ-outer : ∀ N {k e} → oM N k e → (∀ {a} → ¬ e ≡ out a) → φ′ N k ≡ φo N k
      mg-φ-outer N {k} x nv = cong (λ c → if c then val* N k else φ′ N k) (sym (mg-not-val N x nv))

      -- An image of the source's values lies over no mark of its
      -- elaborated boundaries.
      module TBs = Cuts.Bounded (tree-bounded n s* ρ*s uρ*s Ds sp* adS)

      src-off* : ∀ N {z* y e} → Mark (BdS* N) z* → Cut n s* ρ*s sp* N y e → ¬ y ⊑ z*
      src-off* N (_ , _ , bd , inj₁ refl) y = TBs.gap bd y
      src-off* N (_ , _ , bd , inj₂ refl) y yr = TBs.gap bd y (⊑-trans yr (TBs.held-under bd))

      -- Nor does a skip of the source's.
      mg-skip-off* : ∀ N {z* k} → Mark (BdS* N) z* → oM N k skip → ¬ Rel.Late (Out.rel Os) N k → ¬ Rel.φ (Out.rel Os) N k ⊑ z*
      mg-skip-off* N (b , g , bd , eq) x nlo = off*-mark (Out.rel Os) (skip , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) bd , eq)

      val-img : ∀ N {k a} → oM N k (out a) → Σ (Ev (IE A)) (Cut n s* ρ*s sp* N (Rel.φ (Out.rel Os) N k))
      val-img N x = [ (λ { ((e′ , y , _) , _) → e′ , y }) , (λ { (() , _) }) ]′ (Corr.row→ (Rel.corr (Out.rel Os) N) x tt)

      -- A source row's image is a descendant of the source's: past a
      -- boundary it lies over not exactly when the source's is.
      src-ext : ∀ N {k b} → ¬ Rel.φ (Out.rel Os) N k ⊑ b
              → (Rel.φ (Out.rel Os) N k ≺ b → srcφ N k ≺ b) × (srcφ N k ≺ b → Rel.φ (Out.rel Os) N k ≺ b)
      src-ext N {k} {b} no = go (outAt (Tab n s* ρ*s sp* N) o)
        where
          o = Rel.φ (Out.rel Os) N k
          go : ∀ c → (o ≺ b → (if c then (o ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else o ⊕ [ sub c₁ ]) ≺ b)
                   × ((if c then (o ⊕ [ sub c₁ ]) ⊕ [ ix 0 ] else o ⊕ [ sub c₁ ]) ≺ b → o ≺ b)
          go true  = past-ext {o} {b} (sub c₁) (ix 0 ∷ []) no
          go false = past-ext {o} {b} (sub c₁) [] no

      -- THE SOURCE'S END, read through the shared hot, which ends where the
      -- source does: below the image of an end, which lies over no mark.
      mg-o-end : ∀ N {z z* k} → Mark (BdoM N) z → Mark (BdS* N) z*
               → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
               → oM N k end → ¬ Late′ N k → (k ≺ z → φ′ N k ≺ z*) × (φ′ N k ≺ z* → k ≺ z)
      mg-o-end N {z} {z*} {k} mz (b , g , bd , eq) btw x nl =
        retarget {k} {z} {z*} {srcφ N k} {φ′ N k} (mg-φ-src N x (λ ()) tt)
          (chain {k} {z} {RO.φ N k} {srcφ N k} {z*} (btw (end , x , tt , nlo))
            (src-ext N {k} {z*} (off*-mark (Out.rel Os) (end , x , tt , nlo) (b , g , SameBd.from (Out.bd-pin* Os) bd , eq))))
        where
          module RO = Rel (Out.rel Os)
          nlo = λ l → nl (src-late← x l)

      -- THE MERGE'S OUTER ROWS cut a pair of the source's boundaries alike
      -- where the source's rows do: a value at its elaborated value, a
      -- skip through the shared hot, each a descendant of the source's
      -- image, which lies over no mark.
      mg-o-btw : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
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
            (src-ext N {k} {z*} (mg-skip-off* N mz* x nlo)))
        where
          module RO = Rel (Out.rel Os)
          nlo = λ l → nl (src-late← x l)
      mg-o-btw N {z} {z*} mz mz* btw {k} (inj₁ (end , x , _ , nl)) =
        retarget {k} {z} {z*} {φ′ N k} {φo N k} (sym (mg-φ-outer N x (λ ()))) (mg-o-end N mz mz* btw x nl)

      -- THE OUTER'S PAIR: the source's, at the tree's boundaries on both
      -- sides, the elaborated one's through `each`; each pair fair to every
      -- value's lane, as the source's are to a subscription under a value.
      mg-outer-bcorr : ∀ N → JP.IO.BCorrX N (OFair N)
      mg-outer-bcorr N = record { to = to′ ; from = from′ }
        where
          RO = Out.rel Os
          C : Inter.BCorrX (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N) (OFair N)
          C = Inter.weakenX (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N)
                (λ x {q} xo → proj₁ (proj₂ x) {l = ix 1} {ls = []} {l* = sub c₁} {ls* = LS (st* N q)} xo tt (nl-ev (Rel.corr RO N) xo (λ ())))
                (Rest.bcorr-env (Out.rest Os) N)
          module C = Inter.BCorrX C

          tagTo : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g*
                → Inter.TagToX (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N) (OFair N) g g*
                → JP.IO.TagToX N (OFair N) g g*
          tagTo _ _ Inter.plain-free           = Inter.plain-free
          tagTo x y (Inter.both-held btw of)   = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) of

          tagFrom : ∀ {b b* g g*} → BdoM N b g → BdS* N b* g*
                  → Inter.TagFromX (Own (oM N) (Rel.Late RO N)) (Rel.φ RO N) (OwnPut (oM N) (Rel.Put RO N)) (Rel.Bd RO N) (Rel.Bd* RO N) (OFair N) g g*
                  → JP.IO.TagFromX N (OFair N) g g*
          tagFrom _ _ Inter.elab-free          = Inter.elab-free
          tagFrom x y (Inter.both-held btw of) = Inter.both-held (mg-o-btw N (mark-q x) (mark-q y) btw) of

          to′ : ∀ {b g} → BdoM N b g → Σ Pos λ b* → Σ Tag λ g* → BdoM* N b* g* × JP.IO.Between N b b* × JP.IO.PutAfter N b b* × OFair N b b* × JP.IO.TagToX N (OFair N) g g*
          to′ x =
            let (b* , g* , y , btw , pa , of , tg) = C.to (SameBd.from (Out.bd-pin Os) x)
                y′ = SameBd.to (Out.bd-pin* Os) y
            in b* , g* , mg-each-bd← N y′ , mg-o-btw N (mark x) (mark y′) btw , mg-o-pa N (mark x) (mark y′) btw pa , of , tagTo x y′ tg

          from′ : ∀ {b* g*} → BdoM* N b* g* → Σ Pos λ b → Σ Tag λ g → BdoM N b g × JP.IO.Between N b b* × JP.IO.PutBefore N b b* × OFair N b b* × JP.IO.TagFromX N (OFair N) g g*
          from′ y =
            let y′ = mg-each-bd→ N y
                (b , g , x , btw , pb , of , tg) = C.from (SameBd.from (Out.bd-pin* Os) y′)
                x′ = SameBd.to (Out.bd-pin Os) x
            in b , g , x′ , mg-o-btw N (mark x′) (mark y′) btw , mg-o-pb N (mark x′) (mark y′) btw pb , of , tagFrom x′ y′ tg

      -- A value's row carries one value.
      mg-o-func : ∀ N {q a a′} → oM N q (out a) → oM N q (out a′) → a ≡ a′
      mg-o-func N x x′ with tab-func n s uρ (lw env) ad x x′
      ... | refl = refl

      -- A boundary of a running lane is the merge's.
      mg-laneB : ∀ {N q a b g} → oM N q (out a) → BdLM N q a b g → jbd (mergeᶠ nothing) N b g
      mg-laneB {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB {g = held r} x b₀ = laneH x tt b₀ (λ ())

      mg-laneB* : ∀ {N q a b g} → oM* N q (out a) → BdLM* N q a b g → jbd* (mergeᶠ nothing) N b g
      mg-laneB* {g = free}   x b₀ = laneB x tt b₀ (λ ())
      mg-laneB* {g = held r} x b₀ = laneH x tt b₀ (λ ())

      -- No merge row lies over the merge's boundaries.
      mg-gap : ∀ {N b g y e} → jbd (mergeᶠ nothing) N b g → JP.J.JoinT N y e → ¬ y ⊑ b
      mg-gap {N} b₀ y = Cuts.Bounded.gap (jtree (mergeᶠ nothing)) b₀ (merge-tr← n f s uρ p {N} y)

      mg-gap* : ∀ {N b g y e} → jbd* (mergeᶠ nothing) N b g → JP.J*.JoinT N y e → ¬ y ⊑ b
      mg-gap* {N} b₀ y = Cuts.Bounded.gap (jbounded* (mergeᶠ nothing)) b₀ (merge-tr← n (λ a → laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) eachS {ρ*c} uρ*c c₁ {N} y)

      -- No merge row lies over a connect a boundary waits on: the
      -- boundary lies under it, and no row over the boundary.
      -- A value's marker is imaged at its elaborated value's.
      mg-img-val : ∀ N {q a} → oM N q (out a) → Σ (Ev (IE B)) (JP.J*.JoinT N (φ′ N (q ⊕ [ ix 0 ])))
      mg-img-val N x = proj₁ im , j*→ (proj₁ (proj₂ im))
        where im = img-mark N x

      mg-held : ∀ {N b r y e} → jbd (mergeᶠ nothing) N b (held r) → JP.J.JoinT N y e → ¬ y ⊑ r
      mg-held {N} b₀ y yr = mg-gap b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jtree (mergeᶠ nothing)) b₀))

      mg-held* : ∀ {N b r y e} → jbd* (mergeᶠ nothing) N b (held r) → JP.J*.JoinT N y e → ¬ y ⊑ r
      mg-held* {N} b₀ y yr = mg-gap* b₀ y (⊑-trans yr (Cuts.Bounded.held-under (jbounded* (mergeᶠ nothing)) b₀))

      -- A source row's image below the source's.
      φo-ˡ : ∀ N {k e} → oM N k e → Unpinned e → Σ (List Label) λ zs* → φo N k ≡ Rel.φ (Out.rel Os) N k ⊕ˡ zs*
      φo-ˡ N {e = out _} x _ = sub c₁ ∷ ix 1 ∷ ix 0 ∷ [] , φo-val N x
      φo-ˡ N {k} {skip} x u  = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {k} {end} x u   = srcZs N (Rel.φ (Out.rel Os) N k) , trans (sym (mg-φ-outer N x (λ ()))) (trans (mg-φ-src N x (λ ()) u) (srcAt-ˡ N (Rel.φ (Out.rel Os) N k)))
      φo-ˡ N {e = pin _} x ()

      -- EACH PART'S ROWS CUT THE OTHER PARTS' MARKS ALIKE.  An outer
      -- boundary's pair is fair to every lane, so the lane's rows order
      -- against it (`Rest.twin`, `Rest.put-ahead`); a lane's pair orders
      -- against every pair fair to the lane, which the source's other rows
      -- and puts are (`below`), and another lane's (`lane-fair`).  The
      -- lane's own value cuts its marks as its image does (`LOrd`).
      mg-outer-lane : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.Between N z z* → OFair N z z* → JP.Lanes N z z*
      mg-outer-lane N _ _ _ of xo (e , (y , ly) , un , nl) =
        let tw = twin-sym (twin-lane N xo y ly (Rest.twin (Out.rest (LaneRec.lane (RC N xo))) N (of xo) y un (lane-nl xo y ly nl)))
        in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

      mg-outer-lane-put : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutBefore N z z* → OFair N z z* → JP.LanesP N z z*
      mg-outer-lane-put N {z} {z*} _ _ _ of {q} xo {k} {l} ((e , (y , ly)) , pl) lt = go (lput-x {N} {RC N xo} {k} {l} (lane-put→ xo y ly pl))
        where
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo))) N k l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) =
            let ah = Rest.put-ahead (Out.rest (LaneRec.lane (RC N xo))) N (of xo) y pu
            in ord-ext {l′} {z*} (x ∷ []) [] (proj₁ (proj₂ ah)) (proj₁ ah lt)

      mg-lane-outer : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                    → JP.IL.Between N q a (φo N q) a* z z* → LOrd N q a z z* → Btw (Own (oM N) (Late′ N)) (φo N) z z*
      mg-lane-outer N {q} {a} {a*} {z} {z*} xo _ _ _ _ xl {k} (e , x , un , nl) =
        dec (k ≟ᵖ q)
          (λ eq → subst (λ w → (w ≺ z → φo N w ≺ z*) × (φo N w ≺ z* → w ≺ z)) (sym eq) (proj₂ xl))
          (λ ne → subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
                    (let tw = proj₁ xl (proj₁ (below N xo) [] (proj₁ zs) x un nlo ne) in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)))
        where
          zs = φo-ˡ N x un
          nlo = λ l → nl (src-late← x l)

      mg-lane-outer-put : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutBefore N q a (φo N q) a* z z* → LOrd N q a z z* → PB (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ xl {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq) =
            subst (_≺ z*) (sym (trans eq (srcAt-ˡ N l′)))
              (proj₁ (proj₁ xl (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo))))) lt)

      mg-lane-lane : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                   → JP.IL.Between N q a (φo N q) a* z z* → LOrd N q a z z*
                   → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (MergeJ.Lane oM LM N q′ a′) (Late′ N)) (φ′ N) z z*
      mg-lane-lane N xo _ _ _ _ xl xo′ ne (e′ , (y′ , ly′) , un′ , nl′) =
        let tw = proj₁ xl (lane-fair N xo xo′ ne y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′))
        in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

      mg-lane-lane-put : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                       → JP.IL.PutBefore N q a (φo N q) a* z z* → LOrd N q a z z*
                       → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (MergeJ.Lane oM LM N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ xl {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) lt =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          F₀ = proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (Rel.corr (Out.rel Os) N) xo (λ ())) (λ e → ne (sym e))
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) = proj₁ (proj₁ xl (proj₂ (Rest.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N F₀) [] (x ∷ []) y′ pu tt)) lt

      mg-bcorr : ∀ N → Inter.BCorr (Own (TR ((Pd (mergeᶠ nothing)) N)) (Late′ N)) (φ′ N) (OwnPut (TR ((Pd (mergeᶠ nothing)) N)) (Put′ N)) (jbd (mergeᶠ nothing) N) (jbd* (mergeᶠ nothing) N)
      mg-bcorr N = Sub.restrict {Row = Own (TR ((Pd (mergeᶠ nothing)) N)) (Late′ N)} {Row′ = JP.JRow N} {φ = φ′ N} {Puts = OwnPut (TR ((Pd (mergeᶠ nothing)) N)) (Put′ N)} {Puts′ = JP.JPut N}
                     {Bd = jbd (mergeᶠ nothing) N} {Bd* = jbd* (mergeᶠ nothing) N} row put
        (JP.Pair.corr N (OFair N) (LOrd N) (mg-outer-bcorr N) (mg-val→ N) (mg-val← N) (λ _ _ → tt) (λ _ _ → tt) (mg-o-func N) (mg-lane-bcorr N)
          (mg-φ-outer N) (mg-φ-val N) (λ _ _ → refl) (λ ()) (λ ()) (mg-nl-out N) (λ l → l) (λ _ _ l → l)
          (mg-put-split N) (mg-img-val N)
          (λ b₀ → mg-gap (outerB b₀)) (λ b₀ → mg-gap* (outerB b₀)) (λ b₀ → mg-held (outerB b₀)) (λ b₀ → mg-held* (outerB b₀))
          (λ x b₀ → mg-gap (mg-laneB x b₀)) (λ x b₀ → mg-gap* (mg-laneB* x b₀))
          (λ x b₀ → mg-held (laneH x tt b₀ (λ ()))) (λ x b₀ → mg-held* (laneH x tt b₀ (λ ())))
          (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded n (f a) ρ uρ (lw env) (q ⊕ [ ix 1 ]) (admits-row n s uρ (lw env) ad x)) b₀)
          (λ {q} {a} x b₀ → Cuts.Bounded.held-in (tree-bounded n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a) k′ c′)) ρ*c uρ*c Dc (q ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x)) b₀)
          (λ _ _ _ ()) (λ _ _ _ ()) (λ ()) (λ ())
          (mg-outer-lane N) (mg-outer-lane-put N) (mg-outer-lane-put← N) (mg-lane-outer N) (mg-lane-outer-put N) (mg-lane-outer-put← N)
          (mg-lane-lane N) (mg-lane-lane-put N) (mg-lane-lane-put← N))
        where
          row : ∀ {k} → Own (TR ((Pd (mergeᶠ nothing)) N)) (Late′ N) k → JP.JRow N k
          row (e , x , un , nl) = inj₁ (e , merge-tr→ n f s uρ p (pd-sub {mergeᶠ nothing} {N} x) , un , nl)

          put : ∀ {k l} → OwnPut (TR ((Pd (mergeᶠ nothing)) N)) (Put′ N) k l → JP.JPut N k l
          put ((e , x) , pl) = inj₁ ((e , merge-tr→ n f s uρ p (pd-sub {mergeᶠ nothing} {N} x)) , pl)

      -- A LEADING ROW CLEARS AS ITS PARTS DO: a boundary of the merge is its
      -- outer's or a running lane's, and the image's clearance restricts to
      -- the image's outer and to the image value's lane.
      ClearO ClearO* : ℕ → Pos → Set
      ClearO  N k = ∀ {b g} → BdoM N b g → k ≺ b
      ClearO* N k = ∀ {b g} → BdoM* N b g → k ≺ b

      ClearL : ℕ → Pos → A → Pos → Set
      ClearL N q a k = ∀ {b g} → BdLM N q a b g → k ≺ b

      ClearL* : ℕ → Pos → A → Pos → Set
      ClearL* N q a k = ∀ {b g} → BdLM* N q a b g → k ≺ b

      postulate
        mg-outer-lead : ∀ {N k e m e*} → TR ((Pd (mergeᶠ nothing)) N) k e → Unpinned e → ¬ Late′ N k
                      → (∀ {k′ e′} → TR ((Pd (mergeᶠ nothing)) N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
                      → TR (Q′ N) m e* → instantOf m ≡ instantOf (φ′ N k) → ClearO* N m → ClearO N k
        mg-lane-lead  : ∀ {N k e m e* q a a*} → TR ((Pd (mergeᶠ nothing)) N) k e → Unpinned e → ¬ Late′ N k
                      → (∀ {k′ e′} → TR ((Pd (mergeᶠ nothing)) N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
                      → TR (Q′ N) m e* → instantOf m ≡ instantOf (φ′ N k)
                      → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL* N (val* N q) a* m → ClearL N q a k

      mg-clear : ∀ {N k} → ClearO N k → (∀ {q a a*} → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL N q a k)
               → Cuts.Clear (λ M → TR ((Pd (mergeᶠ nothing)) M)) (jbd (mergeᶠ nothing)) N k
      mg-clear co cl (outerB b₀)      = co b₀
      mg-clear co cl (laneB x _ b₀ _) = cl x (each-row x) b₀
      mg-clear co cl (laneH x _ b₀ _) = cl x (each-row x) b₀

      mg-lead : LeadClear (λ N → TR ((Pd (mergeᶠ nothing)) N)) (λ N → TR (Q′ N)) φ′ Late′ (jbd (mergeᶠ nothing)) (jbd* (mergeᶠ nothing))
      mg-lead {N} {k} {e} {m} {e*} x un nl ld mq ie cl* = mg-clear {N} {k}
        (mg-outer-lead {N} {k} {e} {m} {e*} x un nl ld mq ie (λ b₀ → cl* (outerB b₀)))
        (λ {q} {a} {a*} x₀ x₀* → mg-lane-lead {N} {k} {e} {m} {e*} {q} {a} {a*} x un nl ld mq ie x₀ x₀* (λ b₀ → cl* (mg-laneB* x₀* b₀)))

      -- THE MERGE'S ROWS SETTLE AS ITS PARTS' DO.  A row whose image lies
      -- before a shallower cut's elaborated hangs is the shallower cut's,
      -- alike: a marker or an outer row by the source's record
      -- (`rel-pull`), its image through the shared hot settled with it
      -- (`src-at-same`); a lane's row by its value's, then by its lane's
      -- (`lane-row-pull`); a completion as every part's completion
      -- (`done*-agree`).  A placed row likewise.  With one cut's
      -- pair that gives the merge's hangs across cuts (`across-of`).
      module RS = Rel (Out.rel Os)

      CQ : ℕ → Pos → Set
      CQ N z = Cuts.Clear (λ M → TR (Q′ M)) (jbd* (mergeᶠ nothing)) N z

      clear-≼ : ∀ {N} z w → z ≼ w → CQ N w → CQ N z
      clear-≼ z w h cl bd = ≼-≺-≺ {z} {w} h (cl bd)

      src-cl : ∀ {N z} → CQ N z → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N z
      src-cl {N} cl bd = cl (outerB (mg-each-bd← N (SameBd.to (Out.bd-pin* Os) bd)))

      src-at-same : ∀ {N N′ l} → N ≤ N′ → Cuts.Clear (λ M → Cut n s* ρ*s sp* M) (Rel.Bd* (Out.rel Os)) N l → srcAt N l ≡ srcAt N′ l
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

      val-⊑-lane : ∀ N q → RS.φ N q ⊑ laneX (st* N q)
      val-⊑-lane N q = ⊑-trans (src-⊑-val N q) (⊑-trans (⊑-snoc⁺ (val* N q)) (⊑-⊕ˡ (st* N q) (ix 0 ∷ ix 1 ∷ laneXt (st* N q))))

      lane-⊑ : ∀ N {q a k e} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ Late′ N k
             → RS.φ N q ≼ φ′ N k
      lane-⊑ N {q} {k = k} xo y ly un nl =
        ≼-trans {RS.φ N q} {laneX (st* N q)} {φ′ N k}
          (⊑-≼ (val-⊑-lane N q))
          (subst (laneX (st* N q) ≼_) (sym (trans (lane-φ xo y ly) (lφ-ˡ (RC N xo) k)))
             (≼-trans {laneX (st* N q)} {φL k} {φL k ⊕ˡ lZs (RC N xo) k} (Rel.after-φ RL′ y un (lane-nl xo y ly nl)) (⊑-≼ (⊑-⊕ˡ (φL k) (lZs (RC N xo) k)))))
        where
          RL′ = Out.rel (LaneRec.lane (RC N xo))
          φL = Rel.φ RL′ N

      src-φ-same : ∀ {N N′ k e} → N ≤ N′ → oM N k e → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → RS.φ N k ≡ RS.φ N′ k
                 → CQ N (φ′ N′ k) → φ′ N k ≡ φ′ N′ k
      src-φ-same {N} {N′} {k} le x x′ ne u eq cl* =
        trans (mg-φ-src N x ne u) (trans (cong (srcAt N) eq)
          (trans (src-at-same {l = RS.φ N′ k} le (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))) (sym (mg-φ-src N′ x′ ne u))))

      src-pull : ∀ {N N′ k e} → N ≤ N′ → oM N′ k e → (∀ {a} → ¬ e ≡ out a) → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
               → oM N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      src-pull {N′ = N′} {k} le x′ ne u nl cl* =
        let (x , nlo , eq , _) = rel-pull (Out.rel Os) le x′ u (λ l → nl (src-late← x′ l)) (src-cl {z = RS.φ N′ k} (clear-≼ (RS.φ N′ k) (φ′ N′ k) (⊑-≼ (src-⊑ N′ x′ ne u)) cl*))
        in x , (λ l → nlo (src-late→ x l)) , src-φ-same le x x′ ne u eq cl*

      -- A lane row's image precedes its lane's elaborated end: the end is
      -- the plain end's image (`Corr.shown←`), which no unpinned row
      -- follows (`InvAt.quiet`), and images keep order (`Corr.mono`).
      row-≼-end : ∀ {N′ q a k e E} (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e → Unpinned e → ¬ RL (RC N′ xo′) k
                → TR (Tab* n ρι⁴ (f a) (λ N″ → trig (st* N′ q) N″ ∷ ρ*c N″) (laneX (st* N′ q)) N′) E end
                → Rel.φ (Out.rel (LaneRec.lane (RC N′ xo′))) N′ k ≼ E
      row-≼-end {N′} {q} {a} {k} {e} {E} xo′ y un nl yE lt = go (≼-or-≻ k c)
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          C = Rel.corr R′ N′
          sh = Corr.shown← C yE tt
          c : Pos
          c = proj₁ sh
          Ec : E ≡ Rel.φ R′ N′ c
          Ec = proj₁ (proj₂ (proj₂ sh))
          xc = proj₁ (proj₂ (proj₂ (proj₂ sh)))
          unc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sh))))
          nlc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          mc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          xe : LM a (q ⊕ [ ix 1 ]) N′ c end
          xe = subst (LM a (q ⊕ [ ix 1 ]) N′ c) (ends unc mc) xc
          lt′ : Rel.φ R′ N′ c ≺ Rel.φ R′ N′ k
          lt′ = subst (_≺ Rel.φ R′ N′ k) Ec lt
          go : k ≼ c ⊎ c ≺ k → ⊥
          go (inj₂ ck) = pinby-un un (InvAt.quiet (tab-at n (f a) uρ (lw env) (LaneRec.adm (RC N′ xo′)) N′) xe y ck)
          go (inj₁ kc) = go′ (≼-split {k} {c} kc)
            where
              go′ : k ≺ c ⊎ k ≡ c → ⊥
              go′ (inj₁ k≺c) = ≺-absurd {Rel.φ R′ N′ c} {Rel.φ R′ N′ k} lt′ (Corr.mono C y xc un unc nl nlc k≺c)
              go′ (inj₂ eq)  = ≺-irrefl {Rel.φ R′ N′ c} (subst (λ w → Rel.φ R′ N′ c ≺ Rel.φ R′ N′ w) eq lt′)

      -- A lane's put of a row its lane is live at precedes its lane's
      -- elaborated end: the end is the plain end's image (`Corr.shown←`),
      -- after the row, a skip or a pin put no later than a later row's
      -- image.
      lane-put-end : ∀ {N′ q a k e l′ E} (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e
                   → (∀ {c} → LM a (q ⊕ [ ix 1 ]) N′ c end → k ≼ c) → endAt (LaneRec.tab (RC N′ xo′)) k ≡ false
                   → (e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r) → Rel.Put (Out.rel (LaneRec.lane (RC N′ xo′))) N′ k l′
                   → TR (Tab* n ρι⁴ (f a) (λ N″ → trig (st* N′ q) N″ ∷ ρ*c N″) (laneX (st* N′ q)) N′) E end → l′ ≼ E
      lane-put-end {N′} {q} {a} {k} {e} {l′} {E} xo′ y lv ne sp P′ yE = subst (l′ ≼_) (sym Ec) (go (≼-split {k} {c} (lv xe)))
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          C = Rel.corr R′ N′
          sh = Corr.shown← C yE tt
          c : Pos
          c = proj₁ sh
          Ec : E ≡ Rel.φ R′ N′ c
          Ec = proj₁ (proj₂ (proj₂ sh))
          xc = proj₁ (proj₂ (proj₂ (proj₂ sh)))
          unc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ sh))))
          nlc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          mc = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ sh)))))
          xe : LM a (q ⊕ [ ix 1 ]) N′ c end
          xe = subst (LM a (q ⊕ [ ix 1 ]) N′ c) (ends unc mc) xc
          bef : ∀ {e₁} → LM a (q ⊕ [ ix 1 ]) N′ k e₁ → (e₁ ≡ skip ⊎ Σ Pos λ r → e₁ ≡ pin r) → k ≺ c → l′ ≼ Rel.φ R′ N′ c
          bef y₁ (inj₁ refl)       kc = Corr.put-before C y₁ P′ xc unc nlc kc
          bef y₁ (inj₂ (_ , refl)) kc = Corr.pin-before C y₁ P′ xc unc nlc kc
          go : k ≺ c ⊎ k ≡ c → l′ ≼ Rel.φ R′ N′ c
          go (inj₁ kc)   = bef y sp kc
          go (inj₂ eq) = ⊥-elim (subst T (trans (sym (endAt-I (LaneRec.tab (RC N′ xo′)) xe)) (subst (λ w → endAt (LaneRec.tab (RC N′ xo′)) w ≡ false) eq ne)) tt)

      postulate
        -- A lane's pin past its lane's end settles where its placement
        -- does.
        lane-pin-pull : ∀ {N N′ q a k e₀ l c} → N ≤ N′ → oM N′ q (out a) → LM a (q ⊕ [ ix 1 ]) N′ k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                      → LM a (q ⊕ [ ix 1 ]) N′ c end → c ≺ k → Put′ N′ k l → CQ N l
                      → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l

      -- A POINT BEFORE THE MERGE'S ELABORATED HANGS, AND BEFORE ITS LANE'S
      -- END IN A DEEPER CUT, LIES BEFORE ITS ELABORATED LANE'S.  A lane
      -- boundary not past the point is kept by `laneˢ` (`LaneBd.lane-bd←`),
      -- so is the merge's: no `laneDone` precedes its hold, which would put
      -- the deeper cut's end before the point (`LaneBd.fail-end`), and its
      -- frame is alive there, ending only past a `laneDone`.
      lane-clear* : ∀ {N N′ q a z} → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → st* N q ≡ st* N′ q → CQ N z
                  → (∀ {e} → TR (Tab* n ρι⁴ (f a) (λ N″ → trig (st* N′ q) N″ ∷ ρ*c N″) (laneX (st* N′ q)) N′) e end → z ≼ e)
                  → Cuts.Clear (λ M → TR (Tab* n ρι⁴ (f a) (λ N″ → trig (st* N′ q) N″ ∷ ρ*c N″) (laneX (st* N′ q)) M))
                               (Rel.Bd* (Out.rel (LaneRec.lane (RC N′ xo′)))) N z
      lane-clear* {N} {N′} {q} {a} {z} le xo xo′ st≡ cl bnd {b} {g} y = [ kept , (λ zb → zb) ]′ (≼-or-≻ b z)
        where
          module LA = LB.At a (st* N′ q) (LaneRec.adm* (RC N′ xo′))
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          to-N : ∀ {b′ g′} → bd n (laneˢ LA.x) ρ*c uρ*c (dbd Dc) (st* N′ q) N b′ g′ → BdLM* N (val* N q) a b′ g′
          to-N {b′} {g′} = subst (λ w → bd n (laneˢ LA.x) ρ*c uρ*c (dbd Dc) w N b′ g′) (sym st≡)
          tcl : LA.TC.Clear′ N z
          tcl bd′ = cl (mg-laneB* (each-row xo) (to-N bd′))
          tp-≼ : ∀ g′ → Rel.Bd* R′ N b g′ → LA.tp g′ b ≼ b
          tp-≼ free     _  = ≼-refl {b}
          tp-≼ (held r) y′ = ⊑-≼ (Cuts.Bounded.held-under (Rel.bounded* R′) y′)
          module K (bz : b ≼ z) where
            tpz : LA.tp g b ≼ z
            tpz = ≼-trans {LA.tp g b} {b} {z} (tp-≼ g y) bz
            nF : ¬ LA.Fl N (LA.tp g b)
            nF fl = let r = LA.fail-end le tcl fl tpz in bnd (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
            alv : LA.Al N (LA.tp g b)
            alv {c′} bc = [ (λ ct → ⊥-elim (nF (LA.TC.failed-≼ {N} {c′} {LA.tp g b} ct (LA.body-done bc)))) , (λ lt → lt) ]′ (≼-or-≻ c′ (LA.tp g b))
          kept : b ≼ z → z ≺ b
          kept bz = cl (mg-laneB* (each-row xo) (to-N (LA.lane-bd← (SameBd.to (Out.bd-pin* (LaneRec.lane (RC N′ xo′))) y) (K.nF bz) (K.alv bz))))

      -- A lane's end is tested alike in a shallower cut its lane's row
      -- settles in.
      end-same : ∀ {N N′ q a k} → N ≤ N′ → (xo′ : oM N′ q (out a))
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
      -- (`lane-same`).
      lane-live-pull : ∀ {N N′ q a k e₀ l} → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                     → (∀ {c} → LM a (q ⊕ [ ix 1 ]) N′ c end → k ≼ c) → Put′ N′ k l → CQ N l
                     → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l
      lane-live-pull {N} {N′} {q} {a} {k} {e₀} {l} le xo′ y′ ly lv pl cl* = xo , y , lane-put← xo y ly lp
        where
          lp′ = lane-put→ xo′ y′ ly pl
          l′ : Pos
          l′ = proj₁ (proj₁ lp′)
          P′ = proj₁ (proj₂ (proj₁ lp′))
          bnd : laneX (st* N′ q) ≼ l′
          bnd = proj₁ (proj₂ (proj₂ (proj₁ lp′)))
          fm = proj₂ (proj₂ (proj₂ (proj₁ lp′)))
          step : ∀ {x} → l ≡ l′ ⊕ [ x ] → l′ ≼ l
          step e = subst (l′ ≼_) (sym e) (⊑-≼ (⊑-snoc⁺ l′))
          up≼ : ∀ {u} → (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ]) → l′ ≼ l
          up≼ (inj₁ e) = step e
          up≼ (inj₂ e) = step e
          cl′ : CQ N l′
          cl′ = clear-≼ l′ l (up≼ fm) cl*
          hq : RS.φ N′ q ≼ l′
          hq = ≼-trans {RS.φ N′ q} {laneX (st* N′ q)} {l′} (⊑-≼ (val-⊑-lane N′ q)) bnd
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) l′ hq cl′))
          xo : oM N q (out a)
          xo = proj₁ pr
          st≡ : st* N q ≡ st* N′ q
          st≡ = cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) (proj₁ (proj₂ (proj₂ pr)))
          ne′ = proj₁ (proj₂ lp′)
          sp′ = proj₂ (proj₂ lp′)
          pp = rel-put-pull (Out.rel (LaneRec.lane (RC N′ xo′))) le y′ P′ (lane-clear* {z = l′} le xo xo′ st≡ cl′ (λ yE → lane-put-end xo′ y′ lv ne′ (sp′ y′) P′ yE))
          y : LM a (q ⊕ [ ix 1 ]) N k e₀
          y = proj₁ pp
          lp : lPut (RC N xo) k l
          lp = (l′ , Same.put→ (lane-same xo xo′ st≡ N k) (proj₁ (proj₂ pp))
                   , subst (λ u → laneX u ≼ l′ × (l ≡ l′ ⊕ [ sub (readerR u) ] ⊎ l ≡ l′ ⊕ [ ix 0 ])) (sym st≡) (bnd , fm))
             , trans (end-same le xo′ (proj₂ (proj₂ pp))) ne′
             , λ x → sp′ (subst (LM a (q ⊕ [ ix 1 ]) N′ k) (sym (InvAt.func (tab-at n (f a) uρ (lw env) (LaneRec.adm (RC N xo)) N) x y)) y′)

      -- A lane's placed row settles where its placement does: where its
      -- lane is live, as `lane-live-pull`; past its lane's end, as a pin.
      lane-put-pull : ∀ {N N′ q a k e₀ l} → N ≤ N′ → oM N′ q (out a) → LM a (q ⊕ [ ix 1 ]) N′ k e₀ → (q ⊕ [ ix 1 ]) ≺ k
                    → Put′ N′ k l → CQ N l
                    → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l
      lane-put-pull {N} {N′} {q} {a} {k} {e₀} {l} le xo′ y′ ly pl cl* = by (live? (LaneRec.tab (RC N′ xo′)) k)
        where
          by : (∀ {c} → LM a (q ⊕ [ ix 1 ]) N′ c end → k ≼ c) ⊎ (Σ Pos λ c → LM a (q ⊕ [ ix 1 ]) N′ c end × c ≺ k)
             → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e₀ × Put′ N k l
          by (inj₁ lv)           = lane-live-pull le xo′ y′ ly lv pl cl*
          by (inj₂ (c , yc , ck)) = lane-pin-pull le xo′ y′ ly yc ck pl cl*

      -- No lane's end is placed.
      end-put : ∀ {N q a c l} (xo : oM N q (out a)) → LM a (q ⊕ [ ix 1 ]) N c end → (q ⊕ [ ix 1 ]) ≺ c → Put′ N c l → ⊥
      end-put {N} xo y ly pl = subst T (trans (sym (endAt-I (LaneRec.tab (RC N xo)) y)) (proj₁ (proj₂ (lane-put→ xo y ly pl)))) tt

      -- A lane's row settles where its value has: by its lane's record
      -- (`rel-pull`), the shallower cut's lane being the same lane's
      -- (`lane-same`), its end tested alike.
      lane-row-pull : ∀ {N N′ q a k e} → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) → RS.φ N q ≡ RS.φ N′ q
                    → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e → ¬ RL (RC N′ xo′) k → CQ N (lφ (RC N′ xo′) k)
                    → LM a (q ⊕ [ ix 1 ]) N k e × ¬ RL (RC N xo) k × lφ (RC N xo) k ≡ lφ (RC N′ xo′) k
      lane-row-pull {N} {N′} {q} {a} {k} {e} le xo xo′ eq y′ ly un nl′ cl* =
        proj₁ pr , Same.nl→ sm (proj₁ (proj₂ pr)) ,
        trans (lφ-ˡ (RC N xo) k) (trans (cong₂ _⊕ˡ_ (trans (sym (Same.φ≡ sm)) (proj₁ (proj₂ (proj₂ pr)))) zs≡) (sym (lφ-ˡ (RC N′ xo′) k)))
        where
          R′ = Out.rel (LaneRec.lane (RC N′ xo′))
          st≡ : st* N q ≡ st* N′ q
          st≡ = cong (λ w → (w ⊕ˡ (sub c₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊕ [ ix 1 ]) eq
          φ⊑ : Rel.φ R′ N′ k ⊑ lφ (RC N′ xo′) k
          φ⊑ = subst (Rel.φ R′ N′ k ⊑_) (sym (lφ-ˡ (RC N′ xo′) k)) (⊑-⊕ˡ (Rel.φ R′ N′ k) (lZs (RC N′ xo′) k))
          pr = rel-pull R′ le y′ un nl′ (lane-clear* {z = Rel.φ R′ N′ k} le xo xo′ st≡ (clear-≼ (Rel.φ R′ N′ k) (lφ (RC N′ xo′) k) (⊑-≼ φ⊑) cl*) (λ yE → row-≼-end xo′ y′ un nl′ yE))
          sm = lane-same xo xo′ st≡ N k
          zs≡ : lZs (RC N xo) k ≡ lZs (RC N′ xo′) k
          zs≡ = cong₂ (λ b r → if b then sub (readerR r) ∷ ix 1 ∷ ix 0 ∷ last ∷ [] else sub (readerR r) ∷ []) (end-same le xo′ (proj₂ (proj₂ (proj₂ pr)))) st≡

      -- The elaborated merge's completion settles before its hangs: its
      -- outer and each running lane agree there.
      done*-agree : ∀ {N N′ z} → N ≤ N′ → CQ N z → (MJ*.J.Done N z → MJ*.J.Done N′ z) × (MJ*.J.Done N′ z → MJ*.J.Done N z)
      done*-agree {N} {N′} {z} le cl = to , from
        where
          oa : AgreeTo z (oM* N) (oM* N′)
          oa = Cuts.Bounded.fwd (tree-bounded n eachS ρ*c uρ*c Dc c₁ ad₁) {N} {z} (λ b₀ → cl (outerB b₀)) le

          la : ∀ {q* a*} → oM* N q* (out a*) → AgreeTo z (LM* a* (q* ⊕ [ ix 1 ]) N) (LM* a* (q* ⊕ [ ix 1 ]) N′)
          la {q*} {a*} x* = Cuts.Bounded.fwd (tree-bounded n (laneˢ (λ k′ c′ → laneSrc ρι⁴ (f a*) k′ c′)) ρ*c uρ*c Dc (q* ⊕ [ ix 1 ]) (admits-row n eachS uρ*c Dc ad₁ x*))
                  {N} {z} (λ b₀ → cl (mg-laneB* x* b₀)) le

          to : MJ*.J.Done N z → MJ*.J.Done N′ z
          to ((c₀ , x₀ , c₀z) , ls) =
            (c₀ , proj₁ (upto oa {c₀} {end} c₀z) x₀ , c₀z)
            , λ {q*} {a*} x*′ _ lt _ →
                let x* = proj₂ (upto oa {q*} {out a*} (≺→≼ {q*} {z} lt)) x*′
                    (c₂ , (y , ly) , cz) = ls x* tt lt (λ ())
                in c₂ , (proj₁ (upto (la x*) {c₂} {end} cz) y , ly) , cz

          from : MJ*.J.Done N′ z → MJ*.J.Done N z
          from ((c₀ , x₀′ , c₀z) , ls′) =
            (c₀ , proj₂ (upto oa {c₀} {end} c₀z) x₀′ , c₀z)
            , λ {q*} {a*} x* _ lt _ →
                let x*′ = proj₁ (upto oa {q*} {out a*} (≺→≼ {q*} {z} lt)) x*
                    (c₂ , (y′ , ly) , cz) = ls′ x*′ tt lt (λ ())
                in c₂ , (proj₂ (upto (la x*) {c₂} {end} cz) y′ , ly) , cz

      -- A completion settles as its image's does.
      done-via : ∀ {N N′ c z z′} → N ≤ N′ → (MJ.J.Done N c ⇔ MJ*.J.Done N z) → (MJ.J.Done N′ c ⇔ MJ*.J.Done N′ z′) → z ≡ z′ → CQ N z′
               → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-via le e e′ refl cl =
        (λ d′ → Equivalence.from e (proj₂ (done*-agree le cl) (Equivalence.to e′ d′)))
        , (λ d → Equivalence.from e′ (proj₁ (done*-agree le cl) (Equivalence.to e d)))

      done-o : ∀ {N N′ c} → N ≤ N′ → oM N c end → oM N′ c end → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-o {N} {N′} le x x′ eq cl* =
        done-via le (done-src N x) (done-src N′ x′)
          (trans (sym (mg-φ-src N x (λ ()) tt)) (trans eq (mg-φ-src N′ x′ (λ ()) tt)))
          (subst (CQ N) (mg-φ-src N′ x′ (λ ()) tt) cl*)

      done-l : ∀ {N N′ q a c} → N ≤ N′ → (xo : oM N q (out a)) (xo′ : oM N′ q (out a)) (y : LM a (q ⊕ [ ix 1 ]) N c end) (y′ : LM a (q ⊕ [ ix 1 ]) N′ c end)
             → (ly : (q ⊕ [ ix 1 ]) ≺ c) → φ′ N c ≡ φ′ N′ c → CQ N (φ′ N′ c)
             → (MJ.J.Done N′ c → MJ.J.Done N c) × (MJ.J.Done N c → MJ.J.Done N′ c)
      done-l {N} {N′} le xo xo′ y y′ ly eq cl* =
        done-via le (done-lane N xo y ly) (done-lane N′ xo′ y′ ly)
          (trans (sym (lane-φ xo y ly)) (trans eq (lane-φ xo′ y′ ly)))
          (subst (CQ N) (lane-φ xo′ y′ ly) cl*)

      lane-pull : ∀ {N N′ q a k e} → N ≤ N′ → (xo′ : oM N′ q (out a)) → LM a (q ⊕ [ ix 1 ]) N′ k e → (q ⊕ [ ix 1 ]) ≺ k → Unpinned e
                → ¬ Late′ N′ k → CQ N (φ′ N′ k)
                → Σ (oM N q (out a)) λ xo → LM a (q ⊕ [ ix 1 ]) N k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
      lane-pull {N} {N′} {q} {a} {k} {e} le xo′ y′ ly un nl cl* =
        xo , y , (λ l → nlL (lane-late→ xo y ly l)) , trans (lane-φ xo y ly) (trans eqL (sym (lane-φ xo′ y′ ly)))
        where
          pr = rel-pull (Out.rel Os) le xo′ tt (nl-ev (RS.corr N′) xo′ (λ ())) (src-cl {z = RS.φ N′ q} (clear-≼ (RS.φ N′ q) (φ′ N′ k) (lane-⊑ N′ xo′ y′ ly un nl) cl*))
          xo : oM N q (out a)
          xo = proj₁ pr
          eq : RS.φ N q ≡ RS.φ N′ q
          eq = proj₁ (proj₂ (proj₂ pr))
          lr = lane-row-pull le xo xo′ eq y′ ly un (lane-nl xo′ y′ ly nl) (subst (CQ N) (lane-φ xo′ y′ ly) cl*)
          y : LM a (q ⊕ [ ix 1 ]) N k e
          y = proj₁ lr
          nlL : ¬ RL (RC N xo) k
          nlL = proj₁ (proj₂ lr)
          eqL : lφ (RC N xo) k ≡ lφ (RC N′ xo′) k
          eqL = proj₂ (proj₂ lr)

      pull-j : ∀ {N N′ k e} → N ≤ N′ → MJ.Jc N′ k e → Unpinned e → ¬ Late′ N′ k → CQ N (φ′ N′ k)
             → TR ((Pd (mergeᶠ nothing)) N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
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
      pull-j le (Joining.lane xo′ _ (y′ , ly) _ w) un nl cl* =
        let (xo , y , nl₀ , eq) = lane-pull le xo′ y′ ly un nl cl* in j← (Joining.lane xo tt (y , ly) (λ ()) w) un , nl₀ , eq
      pull-j le (Joining.lend xo′ _ (y′ , ly) _ _ d′) un nl cl* =
        let (xo , y , nl₀ , eq) = lane-pull le xo′ y′ ly un nl cl*
        in j← (Joining.lend xo tt (y , ly) (λ ()) (λ ()) (proj₁ (done-l le xo xo′ y y′ ly eq cl*) d′)) un , nl₀ , eq
      pull-j le (Joining.lpass xo′ _ (y′ , ly) _ _ nd′) un nl cl* =
        let (xo , y , nl₀ , eq) = lane-pull le xo′ y′ ly tt nl cl*
        in j← (Joining.lpass xo tt (y , ly) (λ ()) (λ ()) (λ d → nd′ (proj₂ (done-l le xo xo′ y y′ ly eq cl*) d))) un , nl₀ , eq
      pull-j le (Joining.left _ _ _ _ _) () _ _
      pull-j le (Joining.hand _ _ _ _ ()) _ _ _
      pull-j le (Joining.run () _) _ _ _
      pull-j le (Joining.rend () _ _) _ _ _
      pull-j le (Joining.rpass () _ _) _ _ _
      pull-j le (Joining.rhand () _) _ _ _

      end-skip : ∀ {X : Set} → _≡_ {A = Ev X} end skip → ⊥
      end-skip ()

      put-j : ∀ {N N′ k e l} → N ≤ N′ → MJ.Jc N′ k e → TR ((Pd (mergeᶠ nothing)) N′) k e → Put′ N′ k l → CQ N l
            → Σ (Ev B) (λ e′ → TR ((Pd (mergeᶠ nothing)) N) k e′) × Put′ N k l
      put-j {N′ = N′} le (Joining.val xo′) _ pl _ = ⊥-elim (RS.flat xo′ (proj₁ (proj₂ (outer-put N′ (inj₂ (_ , _ , xo′ , refl)) pl))))
      put-j {N} {N′} {k} {l = l} le (Joining.step x′) _ pl cl* =
        let (l′ , x₁ , pu , eq) = src-put N′ x′ pl
            clr = src-cl {z = l′} (clear-≼ l′ l (⊑-≼ (subst (l′ ⊑_) (sym (trans eq (srcAt-ˡ N′ l′))) (⊑-⊕ˡ l′ (srcZs N′ l′)))) cl*)
            (x , pu₀ , _) = rel-put-pull (Out.rel Os) le x₁ pu clr
        in (skip , j← (Joining.step x) tt) , subst (Put′ N k) (trans (src-at-same {l = l′} le clr) (sym eq)) (src-put← x pu₀)
      put-j le (Joining.opin x′) x _ _ = ⊥-elim (no-opin x x′)
      put-j {N′ = N′} le (Joining.oend x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j {N′ = N′} le (Joining.opass x′ _) _ pl _ = ⊥-elim (end-skip (RS.func x′ (proj₁ (proj₂ (src-put N′ x′ pl)))))
      put-j le (Joining.lane xo′ _ (y′ , ly) _ w) _ pl cl* =
        let (xo , y , pu) = lane-put-pull le xo′ y′ ly pl cl* in (_ , lane-row xo y ly w) , pu
      put-j le (Joining.lend xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j le (Joining.lpass xo′ _ (y′ , ly) _ _ _) _ pl _ = ⊥-elim (end-put xo′ y′ ly pl)
      put-j le (Joining.left xo′ _ (y′ , ly) _ _) _ pl cl* =
        let (xo , y , pu) = lane-put-pull le xo′ y′ ly pl cl* in (_ , lane-row xo y ly tt) , pu
      put-j le (Joining.hand _ _ _ _ ()) _ _ _
      put-j le (Joining.run () _) _ _ _
      put-j le (Joining.rend () _ _) _ _ _
      put-j le (Joining.rpass () _ _) _ _ _
      put-j le (Joining.rhand () _) _ _ _

      mg-stable : Stable (λ N → TR ((Pd (mergeᶠ nothing)) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd (mergeᶠ nothing)) (jbd* (mergeᶠ nothing))
      mg-stable = record
        { pull     = λ le x un nl cl* → pull-j le (j→ x) un nl cl*
        ; put-pull = λ le x pl cl* → put-j le (j→ x) x pl cl* }

      mg-across : Across (λ N → TR ((Pd (mergeᶠ nothing)) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd (mergeᶠ nothing)) (jbd* (mergeᶠ nothing))
      mg-across = across-of mg-bcorr mg-stable mg-lead

      mg-got : ∀ N → Got ((Pd (mergeᶠ nothing)) N)
      mg-got N = pd-got (mergeᶠ nothing) N

      mg-pin-in : ∀ {N l r} → TR ((Pd (mergeᶠ nothing)) N) l (pin r) → T (inside r l)
      mg-pin-in {N} = pd-pin-in {mergeᶠ nothing} {N}

      mg-after : ∀ {N k e} → TR ((Pd (mergeᶠ nothing)) N) k e → p ≼ k
      mg-after {N} = pd-after {mergeᶠ nothing} {N}

      mg-got* : ∀ N → Got (Q′ N)
      mg-got* N = got-ok (3 + N) n (core (mergeᶠ nothing)) {ρ*c N} (uρ*c N) c₁

      mg-pin-in* : ∀ {N l r} → TR (Q′ N) l (pin r) → T (inside r l)
      mg-pin-in* {N} = pin-ok (3 + N) n (core (mergeᶠ nothing)) {ρ*c N} c₁

      mg-after* : ∀ {N l e} → TR (Q′ N) l e → c₁ ≼ l
      mg-after* {N} = after-ok (3 + N) n (core (mergeᶠ nothing)) {ρ*c N} c₁

      mg-pin-after* : ∀ {N l r} → TR (Q′ N) l (pin r) → c₁ ≼ r
      mg-pin-after* {N} = pin-after-ok (3 + N) n (core (mergeᶠ nothing)) {ρ*c N} c₁

      mg-rel : Rel (Pd (mergeᶠ nothing)) Q′ p c₁
      mg-rel = record
        { φ = φ′ ; Put = Put′ ; Late = Late′ ; corr = mg-corr ; bk = bk′ ; in-bk = mg-in-bk ; pb-few = pb-few′
        ; func = pd-func {(mergeᶠ nothing)} ; func* = core-func {(mergeᶠ nothing)} ; flat = pd-flat {(mergeᶠ nothing)} ; flat* = core-flat {(mergeᶠ nothing)}
        ; pin-in = mg-pin-in ; pin-in* = mg-pin-in* ; got = mg-got ; got* = mg-got*
        ; after = mg-after ; after* = mg-after* ; after-φ = mg-after-φ ; pin-after* = mg-pin-after*
        ; Bd = jbd (mergeᶠ nothing) ; Bd* = jbd* (mergeᶠ nothing) ; bounded = jbounded (mergeᶠ nothing) ; bounded* = jbounded* (mergeᶠ nothing) ; bcorr = mg-bcorr ; across = mg-across ; steady = steady-of mg-stable ; skip-off* = mg-put-off* }

