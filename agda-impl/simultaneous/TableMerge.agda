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
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)

open import Tree using (Obs; mergeᶠ)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; inside; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned; pin; _≼_; _≺_; Ev; out; skip; end; Ended)
open import simultaneous.Readings using (instantOf)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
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
open import simultaneous.TableCorr using (Rel; Corr; nl-ev; Across; Steady; off*-mark)
open import simultaneous.TableKit using (TR; Got) renaming (M to Matches)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA; module Sub)
open import simultaneous.TableEnv using (Ren; Tab; got-ok; pin-ok; after-ok; pin-after-ok; Linked; Aligned; EnvR; maps; lw; lw*;
  Admits; tab-func; admits-row; dbd; SameBd; Out; wk; _⊕ˡ_; Rest; Order; twin-sym; ord-ext)
open import Function using (Equivalence)
open import simultaneous.MergeCorr using (dec; skip-out)
open JoinBd using (outerB; laneB; laneH)


open import Relation.Nullary using (¬_)
import denotation.EmissionSet as ES
open import simultaneous.TableFlat using (module Flat)
open import simultaneous.MergeOrd using (module MergeOrd)
open import simultaneous.ShareBd using (module ShareBd)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; each; laneˢ; laneSrc; closer; combined; trackers)

-- Apart from a position, a row and its descendants order alike against
-- it.
past-ext : ∀ {o b} l ls → ¬ o ⊑ b → (o ≺ b → (o ⊕ˡ (l ∷ ls)) ≺ b) × ((o ⊕ˡ (l ∷ ls)) ≺ b → o ≺ b)
past-ext {o} {b} l []         no = (λ lt → past-child l lt no) , λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) lt
past-ext {o} {b} l (l′ ∷ ls) no =
  let (fw , bw) = past-ext {o ⊕ [ l ]} {b} l′ ls (λ h → no (⊑-trans (⊑-snoc⁺ o) h))
  in (λ lt → fw (past-child l lt no)) , (λ lt → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) (bw lt))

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

  ----------------------------------------------------------------------
  -- THE PLAIN MERGE: every value's lane subscribed under its row, every
  -- lane row shown.
  module Over (Os : Src) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ p p*) (lk : Linked p p*) where
      open Parts Os Ls Lc

      open MCo.Over Os Ls Lc al lk using (Q′; φ′; Late′; Put′; bk′; pb-few′; oM; oM*; LM; LM*; mg-φ-src; mg-φ-mark; src-late←; src-late→; img-mark; j*→; RC; lane-nl; lane-put→)
        renaming (mg-val← to mc-val←)
      open MCo.OverOrd Os Ls Lc al lk using (mg-corr; mg-after-φ; mg-in-bk; mg-put-split; LFair; LS; below; lane-fair; twin-lane; lput-x;
        srcAt-ˡ; srcZs; SrcPut; src-put)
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
      -- ordered against every pair fair to the lane.
      OFair : ℕ → Pos → Pos → Set₁
      OFair N z z* = ∀ {q a} → oM N q (out a) → LFair N q true z z*

      LOrd : ℕ → Pos → A → Pos → Pos → Set₁
      LOrd N q _ z z* = ∀ {b u u*} → LFair N q b u u* → Order b u u* z z*

      postulate
        -- An outer row's placement is the source's under the shared hot,
        -- ordered by the source's, or the row's own image: for an own row
        -- ordered by the source's rows, for a late or pinned one by
        -- nothing `Corr` says, since the source's map at a row it does not
        -- image is unconstrained.
        mg-o-pb  : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
                 → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
                 → PB (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutBefore N z z*
        mg-o-pa  : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdS* N) z*
                 → Btw (Own (oM N) (Rel.Late (Out.rel Os) N)) (Rel.φ (Out.rel Os) N) z z*
                 → PA (OwnPut (oM N) (Rel.Put (Out.rel Os) N)) z z* → JP.IO.PutAfter N z z*
        -- the lane's pair at the tree's boundaries, ordered against every
        -- pair fair to the lane
        mg-lane-bcorr  : ∀ N {q a a*} → oM N q (out a) → oM* N (φo N q) (out a*) → JP.IL.BCorrX N q a (φo N q) a* (LOrd N q a)
        -- a lane's marks lie after its value, their partners after the
        -- value's image
        mg-lane-own : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                    → q ≺ z × φo N q ≺ z*
        -- a put skip's image over no boundary of the elaborated merge
        mg-put-off* : ∀ {N y l b g} → TR ((Pd (mergeᶠ nothing)) N) y skip → ¬ Late′ N y → Put′ N y l → jbd* (mergeᶠ nothing) N b g → ¬ φ′ N y ⊑ b
        -- each part's placements after the other parts' marks alike
        mg-outer-lane-put← : ∀ N {z z*} → Mark (BdoM N) z → Mark (BdoM* N) z* → JP.IO.PutAfter N z z* → OFair N z z* → JP.LanesA N z z*
        mg-lane-outer-put← : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                           → JP.IL.PutAfter N q a (φo N q) a* z z* → LOrd N q a z z* → PA (OwnPut (oM N) (Put′ N)) z z*
        mg-lane-lane-put← : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                          → JP.IL.PutAfter N q a (φo N q) a* z z* → LOrd N q a z z*
                          → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PA (OwnPut (MergeJ.Lane oM LM N q′ a′) (Put′ N)) z z*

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
      -- lane's own value lies before its marks (`mg-lane-own`).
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
      mg-lane-outer N {q} {a} {a*} {z} {z*} xo xo* m m* _ xl {k} (e , x , un , nl) =
        dec (k ≟ᵖ q)
          (λ eq → subst (λ w → (w ≺ z → φo N w ≺ z*) × (φo N w ≺ z* → w ≺ z)) (sym eq) ((λ _ → proj₂ own) , (λ _ → proj₁ own)))
          (λ ne → subst (λ w → (k ≺ z → w ≺ z*) × (w ≺ z* → k ≺ z)) (sym (proj₂ zs))
                    (let tw = xl (proj₁ (below N xo) [] (proj₁ zs) x un nlo ne) in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)))
        where
          own = mg-lane-own N xo xo* m m*
          zs = φo-ˡ N x un
          nlo = λ l → nl (src-late← x l)

      mg-lane-outer-put : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                        → JP.IL.PutBefore N q a (φo N q) a* z z* → LOrd N q a z z* → PB (OwnPut (oM N) (Put′ N)) z z*
      mg-lane-outer-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ xl {k} {l} ((e , x) , pl) lt = go (src-put N x pl)
        where
          go : SrcPut N k l → l ≺ z*
          go (l′ , x₀ , pu , eq) =
            subst (_≺ z*) (sym (trans eq (srcAt-ˡ N l′)))
              (proj₁ (xl (proj₂ (below N xo) [] (srcZs N l′) x₀ pu (λ e′ → skip-out (Rel.func (Out.rel Os) x₀ (subst (λ w → oM N w (out a)) (sym e′) xo))))) lt)

      mg-lane-lane : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                   → JP.IL.Between N q a (φo N q) a* z z* → LOrd N q a z z*
                   → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → Btw (Own (MergeJ.Lane oM LM N q′ a′) (Late′ N)) (φ′ N) z z*
      mg-lane-lane N xo _ _ _ _ xl xo′ ne (e′ , (y′ , ly′) , un′ , nl′) =
        let tw = xl (lane-fair N xo xo′ ne y′ ly′ un′ (lane-nl xo′ y′ ly′ nl′))
        in Equivalence.to (proj₁ tw) , Equivalence.from (proj₁ tw)

      mg-lane-lane-put : ∀ N {q a a* z z*} → oM N q (out a) → oM* N (φo N q) (out a*) → Mark (BdLM N q a) z → Mark (BdLM* N (φo N q) a*) z*
                       → JP.IL.PutBefore N q a (φo N q) a* z z* → LOrd N q a z z*
                       → ∀ {q′ a′} → oM N q′ (out a′) → ¬ q′ ≡ q → PB (OwnPut (MergeJ.Lane oM LM N q′ a′) (Put′ N)) z z*
      mg-lane-lane-put N {q} {a} {a*} {z} {z*} xo _ _ _ _ xl {q′} xo′ ne {k′} {l} ((e′ , (y′ , ly′)) , pl) lt =
        go (lput-x {N} {RC N xo′} {k′} {l} (lane-put→ xo′ y′ ly′ pl))
        where
          F₀ = proj₁ (below N xo′) (ix 1 ∷ []) (sub c₁ ∷ LS (st* N q)) xo tt (nl-ev (Rel.corr (Out.rel Os) N) xo (λ ())) (λ e → ne (sym e))
          go : ∀ {l} → (Σ Pos λ l′ → Rel.Put (Out.rel (LaneRec.lane (RC N xo′))) N k′ l′ × Σ Label λ x → l ≡ l′ ⊕ [ x ]) → l ≺ z*
          go (l′ , pu , x , refl) = proj₁ (xl (proj₂ (Rest.fair-apart (Out.rest (LaneRec.lane (RC N xo′))) N F₀) [] (x ∷ []) y′ pu tt)) lt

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

      -- THE MERGE CLEARS ACROSS CUTS AS ITS PARTS DO: a boundary of the
      -- merge is its outer's or a running lane's, and the image's clearance
      -- restricts to the image's outer and to the image value's lane.
      ClearO ClearO* : ℕ → Pos → Set
      ClearO  N k = ∀ {b g} → BdoM N b g → k ≺ b
      ClearO* N k = ∀ {b g} → BdoM* N b g → k ≺ b

      ClearL : ℕ → Pos → A → Pos → Set
      ClearL N q a k = ∀ {b g} → BdLM N q a b g → k ≺ b

      ClearL* : ℕ → Pos → A → Pos → Set
      ClearL* N q a k = ∀ {b g} → BdLM* N q a b g → k ≺ b

      postulate
        mg-outer-back : ∀ {N N′ k e} → N ≤ N′ → TR ((Pd (mergeᶠ nothing)) N′) k e → Unpinned e → ¬ Late′ N′ k → ClearO* N (φ′ N′ k) → ClearO N k
        mg-lane-back  : ∀ {N N′ k e q a a*} → N ≤ N′ → TR ((Pd (mergeᶠ nothing)) N′) k e → Unpinned e → ¬ Late′ N′ k
                      → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL* N (val* N q) a* (φ′ N′ k) → ClearL N q a k
        mg-outer-put  : ∀ {N N′ k e l} → N ≤ N′ → TR ((Pd (mergeᶠ nothing)) N′) k e → Put′ N′ k l → ClearO* N l → ClearO N k
        mg-lane-put   : ∀ {N N′ k e l q a a*} → N ≤ N′ → TR ((Pd (mergeᶠ nothing)) N′) k e → Put′ N′ k l
                      → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL* N (val* N q) a* l → ClearL N q a k
        mg-outer-lead : ∀ {N k e m e*} → TR ((Pd (mergeᶠ nothing)) N) k e → Unpinned e → ¬ Late′ N k
                      → (∀ {k′ e′} → TR ((Pd (mergeᶠ nothing)) N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
                      → TR (Q′ N) m e* → instantOf m ≡ instantOf (φ′ N k) → ClearO* N m → ClearO N k
        mg-lane-lead  : ∀ {N k e m e* q a a*} → TR ((Pd (mergeᶠ nothing)) N) k e → Unpinned e → ¬ Late′ N k
                      → (∀ {k′ e′} → TR ((Pd (mergeᶠ nothing)) N) k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
                      → TR (Q′ N) m e* → instantOf m ≡ instantOf (φ′ N k)
                      → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL* N (val* N q) a* m → ClearL N q a k

      mg-clear : ∀ {N k} → ClearO N k → (∀ {q a a*} → oM N q (out a) → oM* N (val* N q) (out a*) → ClearL N q a k)
               → Cuts.Clear (λ M → TR ((Pd (mergeᶠ nothing)) M)) (jbd (mergeᶠ nothing)) N k
      mg-clear     co cl (outerB b₀)      = co b₀
      mg-clear co cl (laneB x _ b₀ _) = cl x (each-row x) b₀
      mg-clear co cl (laneH x _ b₀ _) = cl x (each-row x) b₀

      mg-across : Across (λ N → TR ((Pd (mergeᶠ nothing)) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd (mergeᶠ nothing)) (jbd* (mergeᶠ nothing))
      mg-across = record
        { back-clear = λ {N} {N′} {k} {e} le x un nl cl* → mg-clear {N} {k}
            (mg-outer-back {N} {N′} {k} {e} le x un nl (λ b₀ → cl* (outerB b₀)))
            (λ {q} {a} {a*} x₀ x₀* → mg-lane-back {N} {N′} {k} {e} {q} {a} {a*} le x un nl x₀ x₀* (λ b₀ → cl* (mg-laneB* x₀* b₀)))
        ; put-clear  = λ {N} {N′} {k} {e} {l} le x pl cl* → mg-clear {N} {k}
            (mg-outer-put {N} {N′} {k} {e} {l} le x pl (λ b₀ → cl* (outerB b₀)))
            (λ {q} {a} {a*} x₀ x₀* → mg-lane-put {N} {N′} {k} {e} {l} {q} {a} {a*} le x pl x₀ x₀* (λ b₀ → cl* (mg-laneB* x₀* b₀)))
        ; lead-clear = λ {N} {k} {e} {m} {e*} x un nl ld mq ie cl* → mg-clear {N} {k}
            (mg-outer-lead {N} {k} {e} {m} {e*} x un nl ld mq ie (λ b₀ → cl* (outerB b₀)))
            (λ {q} {a} {a*} x₀ x₀* → mg-lane-lead {N} {k} {e} {m} {e*} {q} {a} {a*} x un nl ld mq ie x₀ x₀* (λ b₀ → cl* (mg-laneB* x₀* b₀))) }

      postulate
        -- a merge row before the elaborated hangs imaged alike at both cuts
        mg-steady : Steady (λ N → TR ((Pd (mergeᶠ nothing)) N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ (jbd* (mergeᶠ nothing))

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
        ; Bd = jbd (mergeᶠ nothing) ; Bd* = jbd* (mergeᶠ nothing) ; bounded = jbounded (mergeᶠ nothing) ; bounded* = jbounded* (mergeᶠ nothing) ; bcorr = mg-bcorr ; across = mg-across ; steady = mg-steady ; skip-off* = mg-put-off* }

