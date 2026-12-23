{-# OPTIONS --guardedness #-}

-- THE FLATMAP'S ORDER FACTS THROUGH ITS LAYERS (`flatmap-layer`): the
-- lanes' flatMap's (`core-order`) carried out through the combined
-- scan, the closer and the share, each layer's record anchored at the
-- flatMap's own subscription; and the flatMap's case (`flat-rel`),
-- assembled from them.
module simultaneous.LayerRest where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (any?; here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
import Data.List as L
open import Data.Nat using (ℕ; _+_; s≤s)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; switchᶠ; exhaustᶠ; of; connected)
open import denotation.Position using (Pos; Label; ix; sub; last; root; _⊕_; _≟ᵖ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; <ᵖ-ix)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (valuesOf)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; skip; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (Ok; _⊑_; ⊑-trans; ⊕-cancelˡ; ⊕-assoc; ⊕-identityʳ; InvAt; Lawful; world-after; W; W⁼; InvD; Hots;
  ⊕-injˡ; ⊕-injʳ; self; up; plain; plain-ix; anc-lin; anc-trans; world-anc; world-anc⁼; shrink;
  ⊑-inside)
open import simultaneous.RowUnder using (module Under)
import denotation.Laws.Worlds as Wd
open import simultaneous.InvReads using (inv-capproxʳ; lane-r; lsrc-reads; Vars; Reads)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Reads using (each-cut; listed-cut; row-is; after-is; capprox-reads) renaming (module Reads to EvReads)
open import denotation.Laws.Worlds.Leaves using (of-end)
open import simultaneous.CombSent using (module EachAt)
open import simultaneous.ConcatTwo using (module Two; starts₀)
import denotation.EmissionSet as ES
open import adequacy.LaneEnd using (join-end; done-over)
open import quickcheck.Tabled.Exact.Base using (complete; sound)
open import simultaneous.LaneEndSched using (tr-in)
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-trans; ≺-trans; ≺-irrefl; ≺-ext)
open import denotation.Laws.Count using (⊑?)
import quickcheck.Tabled as Tb
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableCorr using (OkAt; Rel; Corr; Same; same; φ≡; nl→; put→)
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.Horizon using (Tag; free; held)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import simultaneous.HorizonTree using (EnvB; module FlatW)
open import simultaneous.TreeBounded using (env-elim; env-in)
open import simultaneous.TableEnv using (tab-at; den-ex; den; den-ok; admits-at; w-mono; HotD; admits-step; Ren; Maps; RestAt; Out; out; same-bd; Full; Coh; Tab; Tab*; wk; fair-dn; fair-ord; before-lane; Alike; alike; cut; cut-put; EnvR; maps; lw; lw*; Admits; EnvCut; BdFair; LaneFree;
  Aligned; LinkedOn; AlignedAt; alignedAt-r*; Linked; linked-r*; Lvl; Fair; Order; Twin; Parts; shownᵇ; _⊕ˡ_; ⊑-⊕ˡ; ⊑-cmp; ⊕-ˡ;
  apart-ext; ord-ext; ahead-back; flat-ap; img-row; ord-down; ahead-up; Ahead; Placed; PutPast; dbd; FairAll; HangTo; HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ; if-≡; module TabRows; unpin-pin←; in-if)
open import simultaneous.TableRows using (proper⊆; part-≺; rejoin-inv)
open import simultaneous.MergeEach using (unpin-end; rejoin-end)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.TableLayers using (module Layers; module FlatRel; fbd-same; src-coh; core-coh)
open import simultaneous.MergeParts using (⊕ˡ-++)
open TabRows using (endAt; endAt-E)
open import simultaneous.JoinRest using (lvl-sub*; pl-sub*)
open import simultaneous.MergeCorr using (dec)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; laneˢ; laneSrc)

-- A JOINER ENDS PAST ITS OUTER'S END.
fm-ended : ∀ op {X Y : Set} (F : X → ES.Den Y) (O : ES.Den X) p {k} → ES.enter (ES.Op.flatMap op F O) p k end → ES.Ended (ES.enter O p) k
fm-ended (mergeᶠ nothing)  F O p x = done-over (mergeᶠ nothing) {F = F} {O = ES.enter O p} (join-end (mergeᶠ nothing) F (ES.enter O p) (proj₁ x))
fm-ended (mergeᶠ (just m)) F O p x = done-over (mergeᶠ (just m)) {F = F} {O = ES.enter O p} (join-end (mergeᶠ (just m)) F (ES.enter O p) (proj₁ x))
fm-ended switchᶠ                 F O p x = done-over switchᶠ {F = F} {O = ES.enter O p} (join-end switchᶠ F (ES.enter O p) (proj₁ x))
fm-ended exhaustᶠ                F O p x = done-over exhaustᶠ {F = F} {O = ES.enter O p} (join-end exhaustᶠ F (ES.enter O p) (proj₁ x))

-- THE JOINER OVER AN `each` OF A HOT, its branches read off the tree: a
-- branch function spelled at the use meets the tree's own only by
-- unfolding the denotation, so the branches are never spelled.
core-under-at : ∀ {Γ X Y Z} (H : Pos → Set) (c₁ es : Pos) (ok : Ok H c₁) (no-c₁ : W⁼ H c₁ es → ⊥) K n
                {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → {H′ : Pos → Set} → Lawful t → t es end → (c₁ ⊕ [ last ]) ≺ es → InvD H (ES.hot t)
              → (∀ {h} → H′ h → H h) → (∀ {h} → H′ h → ¬ es ⊑ h)
              → (U : Vars Γ) → (∀ a → Reads n U (g a)) → (∀ {W} (j : W ∈ Γ) → U j → InvD H′ (lookup ρ j))
              → ∀ {l e} → ES.enter (capprox K n o ρ) c₁ l e → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
core-under-at H c₁ es ok no-c₁ K n {op = op} {g = g} {i} gv refl ρ t eq L te lp It i₁ i₂ U rg ux {l} {e} x le =
  Under.CoreUnder.core-under H c₁ es ok no-c₁ t gv (λ a → capprox K n (g a) ρ) L te lp It i₁ i₂
    (λ a → inv-capproxʳ K n (g a) ρ U (rg a) ux) op
    (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ l e) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x)) le

-- A JOINER OVER AN `each` OF A HOT ENDS PAST THE HOT'S END, its
-- branches read off the tree as `core-under-at`'s are.
each-ended-at : ∀ {Γ X Y Z} c₁ K n {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → ∀ {k} → ES.enter (capprox K n o ρ) c₁ k end → ES.Ended (ES.enter (ES.hot t) c₁) k
each-ended-at c₁ K n {op = op} {g = g} {i} gv refl ρ t eq {k} x = proj₁ E₁ , proj₁ (proj₂ E₁) , ≼-trans {proj₁ E₁} {proj₁ E₀} {k} (proj₂ (proj₂ E₁)) (proj₂ (proj₂ E₀))
  where
    O : ES.Den _
    O = ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t)
    E₀ : ES.Ended (ES.enter O c₁) k
    E₀ = fm-ended op (λ a → capprox K n (g a) ρ) O c₁
           (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ k end) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x))
    E₁ : ES.Ended (ES.enter (ES.hot t) c₁) (proj₁ E₀)
    E₁ = fm-ended (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t) c₁ (proj₁ (proj₂ E₀))

-- AN `each` OVER A LAWFUL HOT ENDS WHERE ITS READING OF THE HOT DOES:
-- a lane's end lies before the reading's.
module EachTail {X Y : Set} (g : X → List Y) (t : ES.EmissionSet X) (L : Lawful t) (s : Pos) where
  private
    module Mg = ES.Merge (λ x → ES.Op.of (g x)) (ES.enter (ES.hot t) s)

  each-at-end : ∀ {c} → ES.enter (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (g x)) (ES.hot t)) s c end → ES.enter (ES.hot t) s c end
  each-at-end (Mg.oend r _ , _) = r
  each-at-end (Mg.lane _ _ _ _ () , _)
  each-at-end (Mg.lend {q} {a} (ES.shown x _ sr , _) _ (l , _) _ _ ((_ , (rj , _) , c₀c) , _) , _) with of-end (q ⊕ [ ix 1 ]) 0 (g a) (proj₁ l)
  ... | refl = ⊥-elim (EachAt.lane-past g t L s x sr rj c₀c)
  each-at-end (Mg.run () _ , _)
  each-at-end (Mg.rend () _ _ , _)

-- A CONCAT ENDS UNDER ITS FIRST LANE'S END, where that lane ends under
-- some `Z` past its second value and its own end, and its second lane
-- ends under its subscription: never at its outer's end, which comes
-- first, nor in a second lane started before the first ends.
module ConcatUnder {B : Set} (F : Bool → ES.Den B) (Q : Pos) (Z : Pos → Set)
  (fst-end   : ∀ {c} → ES.After (F true) (Q ⊕ [ ix 0 ] ⊕ [ ix 1 ]) c end → Σ Pos λ z → Z z × z ⊑ c)
  (past-z    : ∀ {z} → Z z → (Q ⊕ [ ix 1 ]) ≺ z × (Q ⊕ [ last ]) ≺ z)
  (snd-under : ∀ {s c} → ES.After (F false) s c end → s ⊑ c) where
  open ES.Bounded 1 F (ES.enter (ES.Op.of (true ∷ false ∷ [])) Q)
  module T2 = Two F (ES.enter (ES.Op.of (true ∷ false ∷ [])) Q) Q true false (λ y → y) (λ y → y)

  ≺-⊑ : ∀ {x z c} → z ⊑ c → x ≺ z → x ≺ c
  ≺-⊑ {x} {z} ([] , refl) lt = subst (x ≺_) (sym (⊕-identityʳ z)) lt
  ≺-⊑ {x} {z} ((l ∷ w) , refl) lt = ≺-trans {x} {z} {z ⊕ (l ∷ w)} lt (≺-ext z w)

  fst-past : ∀ {c} → ES.After (F true) (T2.q₀ ⊕ [ ix 1 ]) c end → T2.q₁ ≺ c × T2.qL ≺ c
  fst-past aft with fst-end aft
  ... | z , zz , zc = ≺-⊑ {T2.q₁} {z} zc (proj₁ (past-z zz)) , ≺-⊑ {T2.qL} {z} zc (proj₂ (past-z zz))

  lane₀ : ∀ {c} → Lane T2.q₀ true c end → ES.After (F true) (T2.q₀ ⊕ [ ix 1 ]) c end
  lane₀ (i , s , (n , st) , aft) with T2.nth-c n
  ... | T2.n₀ with starts₀ st
  ...   | refl = aft

  snd : ∀ {s c} → Starts 1 T2.q₁ (Sched 1) s → ES.After (F false) s c end → Σ Pos λ z → Z z × z ⊑ c
  snd (room (s≤s ())) _
  snd (freed _ (inj₁ (c₀ , ec , lt))) _ = ⊥-elim (≺-irrefl {T2.q₁} (≺-trans {T2.q₁} {c₀} {T2.q₁} (proj₁ (fst-past (T2.end-of ec))) lt))
  snd (freed _ (inj₂ ())) _
  snd (queued {c₀} _ _ (inj₁ (_ , ec , refl)) _ _) aft with fst-end (T2.end-of ec)
  ... | z , zz , zc = z , zz , ⊑-trans {z} {c₀} zc (⊑-trans {c₀} {c₀ ⊕ [ ix 1 ]} ([ ix 1 ] , refl) (snd-under aft))
  snd (queued _ _ (inj₂ ()) _ _) _

  concat-under : ∀ {c} → JoinT c end → Σ Pos λ z → Z z × z ⊑ c
  concat-under (oend xo dn) with T2.o-row xo
  ... | T2.rL with proj₂ dn T2.ob₀ (0 , true , T2.nth₀) (part-≺ Q [] [] refl) (λ ())
  ...   | c₀ , l₀ , c₀qL = ⊥-elim (c₀qL (proj₂ (fst-past (lane₀ l₀))))
  concat-under (lane _ _ _ _ ())
  concat-under (lend xo ru (i , s , (n , st) , aft) nc nh dn) with T2.nth-c n
  ... | T2.n₀ with starts₀ st
  ...   | refl = fst-end aft
  concat-under (lend xo ru (i , s , (n , st) , aft) nc nh dn) | T2.n₁ = snd st aft
  concat-under (run () _)
  concat-under (rend () _ _)

-- A LAYER: a record with its order facts, paired where they share one
-- name, so a consumer meets the layer's tables and never its record.
record Layer {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (Sp : ℕ → Set) (Pt : ℕ → Maybe (Tb.Listed A)) (Qt : ℕ → Maybe (Tb.Listed (IE A)))
             (p p* c : Pos) : Set₁ where
  field
    rel  : Rel Sp Pt Qt p c
    rest : RestAt Ψ ρ p p* rel

module LayerRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Pd; P; Src; Lanes; LanesCoh; srcPins; pd-keep; src-show; sp*; ρ*s; uρ*s; shared; Ds; ad₄; shD; Dh; uρ*h; Dc; core; inner; body; ρ*c; ρ*h; c₁; c₂; c₃; sh-tab; cl-tab; uρ*c; pd-sub; core-flat; ρι⁴; ad₁)
  open Layers n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CloseTab; module CombTab; module ShareTab; cA; rB; reEmit; ιβ*)

  ----------------------------------------------------------------------
  -- THE COMBINED SCAN (`CombRest`) re-emits each row of the lanes'
  -- flatMap under its own, so every fact about a row but the end carries
  -- down that path; the end's image is the scan's own end, past the last
  -- of its branches' ends.
  module CombRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CB = CombTab op Os Ls Lc al lk
    R = CB.R
    Rs = CB.Rs
    R′ = CB.rel′

    -- the path a re-emit walks under the lanes' flatMap's image
    rs : List Label
    rs = sub (rB 1) ∷ ix 1 ∷ ix 0 ∷ []

    End : ℕ → Pos → Set
    End N k = endAt (Pd op N) k ≡ true

    -- The lanes' flatMap's listing.
    CoreQ : ℕ → Maybe (Tb.Listed (IE B))
    CoreQ N = listC (3 + N) n (core op) (ρ*c N) c₁

    -- Before and apart from a position.
    Past : Pos → Pos → Set
    Past l′ z = z ≺ l′ × ¬ z ⊑ l′

    -- A branch's end, read by the scan at `rB i` after it happens, lies
    -- before and apart from a position.
    ReadPast : Pos → ℕ → Pos → Set
    ReadPast l′ i e = T (rB i <ᵖ e) → Past l′ (e ⊕ [ sub (rB i) ])

    X X′ : ℕ → Pos → Pos → Set₁
    X  N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (Rel.φ R N) (Rel.Late R N) z z*
    X′ N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (CB.φ′ N) (Rel.Late R N) z z*

    postulate
      -- a row the combined run shows at a put's image is the lanes'
      -- flatMap's at the put, alike
      cb-row←       : ∀ N {k l′ l e′} → Rel.Put R N k l′ → (l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ]) → TR (CB.Q′ N) l e′
                    → TR (listC (3 + N) n (core op) (ρ*c N) c₁) l′ e′
      -- no put of the lanes' flatMap lies under the scan's read of a row's image
      cb-put-under  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l′ k′ e′} → TR (Pd op N) k e → Rel.Put R N k l′ → TR (Pd op N) k′ e′ → Unpinned e′
                    → ¬ Rel.Late R N k′ → ¬ (Rel.φ R N k′ ⊕ [ sub (rB 1) ]) ⊑ l′
      -- THE SCAN'S END stands for the lanes' flatMap's end: linked to it,
      -- cut alike, apart from every other image and put, ordered against
      -- every pair seen as another part's as the end is
      cb-end-linked : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → Linked k (CB.φ′ N k)
      cb-end-cuts   : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → End N k → AlignedAt (maps env) ρ N k (CB.φ′ N k)
      cb-end-seen   : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p
                    → ∀ {k e} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → Lvl (shownᵇ e) q q* k (CB.φ′ N k)
      cb-end-apart  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (Pd op N) k e → End N k → TR (Pd op N) k′ e′ → Unpinned e′
                    → ¬ Rel.Late R N k → ¬ Rel.Late R N k′ → ¬ k ≡ k′ → ¬ CB.φ′ N k ⊑ CB.φ′ N k′ × ¬ CB.φ′ N k′ ⊑ CB.φ′ N k
      cb-end-put    : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → CB.Put′ N k l → TR (Pd op N) k′ e′ → End N k′
                    → ¬ Rel.Late R N k′ → k ≺ k′ → ¬ l ⊑ CB.φ′ N k′ ⊎ l ≡ CB.φ′ N k′
      cb-end-twin   : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (maps env) ρ N p p* b u u* → ∀ {k e} → TR (Pd op N) k e → End N k
                    → ¬ Rel.Late R N k → Order b u u* k (CB.φ′ N k)
      cb-end-mark   : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (Pd op N) y e → End N y → ¬ Rel.Late R N y → y ⊑ u → CB.φ′ N y ⊑ u*
                    → Linked u u* → Twin u u* w w* → Fair (maps env) ρ N w w* true u u*
      cb-end-below  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k e′ l ls l* ls*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Rel.Late R N y → ¬ End N y
                    → TR (Pd op N) k e′ → End N k → ¬ Rel.Late R N k → ¬ k ≡ y
                    → ∀ zs zs* → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (reEmit (Rel.φ R N y) ⊕ˡ (l* ∷ ls*)) true (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
      cb-below-end  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (Pd op N) y e → End N y → ¬ Rel.Late R N y
                    → Parts (maps env) ρ R′ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
      cb-end-fair   : ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (maps env) ρ N p p* true w w* → ∀ {k e} → TR (Pd op N) k e → End N k
                    → ¬ Rel.Late R N k → ∀ zs zs* → Fair (maps env) ρ N w w* true (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
      -- a boundary pair of the lanes' flatMap's is fair under the scan's end
      cb-end-bd     : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → X N z z* → ∀ {y e l ls l* ls*} → TR (Pd op N) y e → End N y → ¬ Rel.Late R N y → ¬ z ⊑ y
                    → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
      -- a pair seen as another part's from every subscription cuts every
      -- hot alike, fair as the scan's rows are
      cb-watch-x    : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → FairAll (maps env) ρ (lw env) (lw* env) N z z* → X′ N z z*

    byEnd : ∀ {ℓ} N k (Q : Pos → Set ℓ) → (End N k → Q (CB.φ′ N k))
          → (endAt (Pd op N) k ≡ false → Q (reEmit (Rel.φ R N k))) → Q (CB.φ′ N k)
    byEnd N k Q t e = go (endAt (Pd op N) k) refl
      where
        go : ∀ c → endAt (Pd op N) k ≡ c → Q (CB.φ′ N k)
        go true  eq = t eq
        go false eq = subst Q (sym (CB.φ′-re eq)) (e eq)

    nend : ∀ {N k} → endAt (Pd op N) k ≡ false → ¬ End N k
    nend eq en = f≢t (trans (sym eq) en)
      where
        f≢t : false ≡ true → ⊥
        f≢t ()

    -- A position under another's continuation, first label read off.
    head-of : ∀ y a w t b rest → ((y ⊕ (a ∷ w)) ⊕ˡ t) ⊑ (y ⊕ˡ (b ∷ rest)) → a ≡ b
    head-of y a w t b rest (zs , eq) = sym (∷-injectiveˡ (⊕-cancelˡ y (b ∷ rest) ((a ∷ w) ++ t ++ zs) e))
      where
        e : y ⊕ (b ∷ rest) ≡ y ⊕ ((a ∷ w) ++ t ++ zs)
        e = trans (⊕-ˡ y (b ∷ rest)) (trans eq (trans (cong (_⊕ zs) (sym (⊕-ˡ (y ⊕ (a ∷ w)) t)))
              (trans (⊕-assoc (y ⊕ (a ∷ w)) t zs) (⊕-assoc y (a ∷ w) (t ++ zs)))))

    -- A put apart from a row's image, and off the scan's read of it, stays
    -- apart re-emitted or marked.
    put-far : ∀ {l′ y} t → ¬ l′ ⊑ y → ¬ (y ⊕ [ sub (rB 1) ]) ⊑ l′ → ¬ (l′ ⊕ˡ t) ⊑ (y ⊕ˡ rs)
    put-far {l′} {y} t nl nu h with ⊑-cmp {l′} {y} {y ⊕ˡ rs} (⊑-trans {l′} {l′ ⊕ˡ t} {y ⊕ˡ rs} (⊑-⊕ˡ l′ t) h) (⊑-⊕ˡ y rs)
    ... | inj₁ u = nl u
    ... | inj₂ ([] , refl) = nl ([] , sym (trans (⊕-identityʳ (y ⊕ [])) (⊕-identityʳ y)))
    ... | inj₂ (a ∷ w , refl) with head-of y a w t (sub (rB 1)) (ix 1 ∷ ix 0 ∷ []) h
    ...   | refl = nu (w , sym (⊕-assoc y [ sub (rB 1) ] w))

    -- Before and apart from a position at or before another: before and
    -- apart from that one too.
    apart-past : ∀ {x c l} → ¬ x ⊑ c → x ≺ c → c ≼ l → x ≺ l × ¬ x ⊑ l
    apart-past {x} {c} {l} nx lt cl = ≺-≼-≺ {x} {c} {l} lt cl ,
      λ { (zs , eq) → cl (subst (_≺ c) (sym (trans eq (⊕-ˡ x zs))) (ord-ext zs [] nx lt)) }

    -- What holds of a floor and of every position holds of their latest.
    max-all : ∀ (Q : Pos → Set) b xs → Q b → All Q xs → Q (L.foldr (λ x y → if x <ᵖ y then y else x) b xs)
    max-all Q b []       qb []         = qb
    max-all Q b (x ∷ xs) qb (qx ∷ qs) = in-if (x <ᵖ L.foldr (λ x y → if x <ᵖ y then y else x) b xs) Q (λ _ → max-all Q b xs qb qs) (λ _ → qx)

    -- The scan's lane branch's first child lies before and apart from
    -- the lanes' flatMap, which lies in the second.
    floor-under : ∀ t → ¬ ((c₂ ⊕ [ ix 0 ]) ⊕ˡ t) ⊑ c₁ × ((c₂ ⊕ [ ix 0 ]) ⊕ˡ t) ≺ c₁
    floor-under t = (λ h → i01 (head-of c₂ (ix 0) [] t (ix 1) [] h))
                  , ord-ext t [] (λ h → i01 (head-of c₂ (ix 0) [] [] (ix 1) [] h)) (subst T (sym (<ᵖ-part c₂ [] [] (<ᵖ-ix 0))) tt)
      where
        i01 : ix 0 ≡ ix 1 → ⊥
        i01 ()

    -- A branch's ends the scan reads: one read after it happens as the
    -- branch's, one before at the read's own end, under the floor.
    read-all : ∀ {l′} i es → c₁ ≼ l′ → All (ReadPast l′ i) es → All (Past l′) (CB.readEnd (rB i) es)
    read-all i []       cl []       = []
    read-all {l′} i (e ∷ es) cl (q ∷ qs) =
      in-if (rB i <ᵖ e) (Past l′) (λ eq → q (subst T (sym eq) tt))
        (λ _ → apart-past (proj₁ (floor-under t)) (proj₂ (floor-under t)) cl) ∷ read-all i es cl qs
      where
        t = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix i ∷ ix 1 ∷ last ∷ []

    -- Each end a table lists, one by one.
    all-ends : ∀ {X : Set} (Q : Pos → Set) (rs : List (Tb.Row X)) → (∀ {c} → (c , end) ∈ rs → Q c) → All Q (Tb.ends rs)
    all-ends Q []                f = []
    all-ends Q ((_ , out _) ∷ rs) f = all-ends Q rs (λ m → f (there m))
    all-ends Q ((_ , skip) ∷ rs)  f = all-ends Q rs (λ m → f (there m))
    all-ends Q ((_ , pin _) ∷ rs) f = all-ends Q rs (λ m → f (there m))
    all-ends Q ((_ , end) ∷ rs)   f = f (here refl) ∷ all-ends Q rs (λ m → f (there m))

    -- The lanes' hot's end is the lanes' flatMap's listing's.
    core-hot-end : ∀ N {c} → (c , end) ∈ Tb.rows (CB.core-hot N) → TR (CoreQ N) c end
    core-hot-end N {c} m = proj₁ G , proj₁ (proj₂ G) , proper⊆ (Tb.ends (Tb.rows (proj₁ G))) (Tb.rows (proj₁ G)) m
      where
        G = listC-ok (3 + N) n (core op) {ρ*c N} (uρ*c N) c₁

    -- A put of the lanes' flatMap's past its end lies off the end's image:
    -- past it, and no listed row lies under another.
    cb-put-off-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′ l′ e″} → TR (Pd op N) k end → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                   → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → ¬ Rel.φ R N k ⊑ l′
    cb-put-off-end N {k} {k′} {e′} {l′} {e″} xe nl x′ pu y lt (zs , eq) with Corr.row→ (Rel.corr R N) xe tt
    ... | inj₂ (() , _)
    ... | inj₁ ((_ , yφ , _) , _) = go zs eq
      where
        before : Rel.φ R N k ≺ l′
        before = RestAt.put-past Rs N xe tt nl x′ (pu , e″ , y) lt
        go : ∀ zs → l′ ≡ Rel.φ R N k ⊕ zs → ⊥
        go []      e = ≺-irrefl {Rel.φ R N k} (subst (Rel.φ R N k ≺_) (trans e (⊕-identityʳ (Rel.φ R N k))) before)
        go (a ∷ w) e = core-flat {op} {N} yφ (subst (λ z → TR (CoreQ N) z e″) e y)

    -- The lanes' end the scan reads is the image of the lanes' flatMap's
    -- one end, before a put past it and off it.
    cb-core-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                       → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → All (ReadPast l′ 1) (Tb.ends (Tb.rows (CB.core-hot N)))
    cb-core-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 1) (Tb.rows (CB.core-hot N)) λ m _ → go (Corr.shown← (Rel.corr R N) (core-hot-end N m) tt)
      where
        xe : TR (Pd op N) k end
        xe = endAt-E (Pd op N) en
        go : ∀ {c} → Σ Pos (λ k₀ → Σ (Ev B) λ e₀ → c ≡ Rel.φ R N k₀ × TR (Pd op N) k₀ e₀ × Unpinned e₀ × ¬ Rel.Late R N k₀ × M e₀ end)
           → Past l′ (c ⊕ [ sub (rB 1) ])
        go (k₀ , e₀ , refl , x₀ , u₀ , _ , m₀)
          with end-uniq (tab-at n (flatMap op f s) uρ (lw env) ad N) (pd-sub {op} {N} (subst (TR (Pd op N) k₀) (end-m u₀ m₀) x₀)) (pd-sub {op} {N} xe)
        ... | refl = ord-ext (sub (rB 1) ∷ []) [] off before
                   , λ h → off (⊑-trans {Rel.φ R N k} {Rel.φ R N k ⊕ [ sub (rB 1) ]} {l′} (⊑-⊕ˡ (Rel.φ R N k) (sub (rB 1) ∷ [])) h)
          where
            before : Rel.φ R N k ≺ l′
            before = RestAt.put-past Rs N xe tt nl x′ (pu , e″ , y) lt
            off : ¬ Rel.φ R N k ⊑ l′
            off = cb-put-off-end N xe nl x′ pu y lt

    T→≡ : ∀ {b} → T b → b ≡ true
    T→≡ {true}  _ = refl
    T→≡ {false} ()

    -- The shared hot's rows are the share's listing's.
    opaque
      unfolding sh-tab
      sh-tr : ∀ N {k e} → (k , e) ∈ Tb.rows (sh-tab N) → TR (listC (3 + N) n shared (ρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ])) k e
      sh-tr N m =
        let G = listC-ok (3 + N) n shared {ρ*s N} (uρ*s N) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ])
        in proj₁ G , proj₁ (proj₂ G) , proper⊆ (Tb.ends (Tb.rows (proj₁ G))) (Tb.rows (proj₁ G)) m

    -- The shared hot ends once, and past the lanes' flatMap's subscription.
    sh-end-uniq : ∀ N {c c′} → (c , end) ∈ Tb.rows (sh-tab N) → (c′ , end) ∈ Tb.rows (sh-tab N) → c ≡ c′
    sh-end-uniq N m m′ = end-uniq (tab-at n shared uρ*s Ds (admits-step Ds ad₄) N) (sh-tr N m) (sh-tr N m′)

    sh-past : ∀ N zs {k e} → (k , e) ∈ Tb.rows (sh-tab N) → ((p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)) ≺ k
    sh-past N zs {k} m = ≺-trans {(p* ⊕ [ ix 0 ]) ⊕ˡ (ix 0 ∷ zs)} {p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]} {k} (part-≺ (p* ⊕ [ ix 0 ]) zs [] refl)
      (world-after (InvAt.world I y) (InvAt.real I y))
      where
        I = tab-at n shared uρ*s Ds (admits-step Ds ad₄) N
        y = sh-tr N m

    -- The shared hot's rows lie in its source's world,
    sh-w : ∀ N {k e} → (k , e) ∈ Tb.rows (sh-tab N) → W (Hots (den Ds N)) (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]) k
    sh-w N m = InvAt.world (tab-at n shared uρ*s Ds (admits-step Ds ad₄) N) (sh-tr N m)

    -- apart from the world of anything subscribed at the lanes' flatMap:
    -- the two descend from sibling children of the share's subscription.
    sh-apart : ∀ N {H k e} → (k , e) ∈ Tb.rows (sh-tab N) → W⁼ H c₁ k → ⊥
    sh-apart N m v with anc-lin (world-anc⁼ v) (world-anc (sh-w N m))
    ... | inj₁ a = Wd.apart (proj₁ (proj₁ ad₄)) (anc-trans (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a) self
    ... | inj₂ a = Wd.apart (proj₁ (proj₁ ad₄)) (up (up self (plain plain-ix refl)) (plain plain-ix refl)) a

    -- The shared hot's listed end is its emission set's.
    sh-hev : ∀ N {es} → (es , end) ∈ Tb.rows (sh-tab N) → HotD.hev shD N es end
    sh-hev N {es} ms = go (proj₁ (sound (HotD.hex shD N c₁ (proj₁ (proj₂ (uρ*c N))))
                                   (rejoin-end c₁ (sh-tab N) ms (sh-past N (ix 0 ∷ ix 1 ∷ []) ms)))) refl
      where
        go : ∀ {r} → ES.Rejoin c₁ (HotD.hev shD N) r end → r ≡ es ⊕ [ sub c₁ ] → HotD.hev shD N es end
        go (ES.ended y _) eq = subst (λ z → HotD.hev shD N z end) (⊕-injˡ _ es eq) y
        go (ES.late _ _)  eq with ⊕-injʳ c₁ es eq
        ... | ()

    -- The lanes read only the hots in scope of the flatMap.
    Ux : ∀ {X} → X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ) → Set
    Ux (here _)                 = ⊥
    Ux (there (here _))         = ⊥
    Ux (there (there (here _))) = ⊥
    Ux (there (there (there _))) = ⊤

    ux : ∀ N {X} (i : X ∈ (IE B ∷ IE A ∷ ⊤ ∷ Δ)) → Ux i → InvD (Hots (den (lw* env) N)) (lookup (den Dc N) i)
    ux N (there (there (there j))) _ = proj₁ (den-ok (lw* env) N j)

    -- A ROW OF THE LANES' FLATMAP UNDER THE OUTER'S END is its reading of
    -- it: only `each` reads the shared hot, and the lanes' worlds join
    -- only hots the share's subscription admits, none under its rows.
    cb-row-under : ∀ N {l e es} → TR (CoreQ N) l e → (es , end) ∈ Tb.rows (sh-tab N) → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
    cb-row-under N {es = es} y ms h =
      core-under-at (Hots (den Dc N)) c₁ es (admits-at Dc ad₁ N) (sh-apart N ms) (3 + N) n {o = core op} valuesOf refl
        (den Dc N) (HotD.hev shD N) refl
        {H′ = Hots (den (lw* env) N)} (HotD.hlaw shD N) (sh-hev N ms) (sh-past N (ix 0 ∷ ix 1 ∷ last ∷ []) ms)
        (proj₁ (den-ok Dc N (there (here refl)))) (λ hh → inj₂ (inj₂ (inj₂ hh)))
        (λ hh le → proj₂ (proj₁ ad₄) (N , inj₂ hh) (shrink (w-mono (λ x → N , x) (sh-w N ms))) (⊑-inside le))
        Ux (λ a → lane-r {n} {U = Ux} (λ k c → laneSrc ρι⁴ (f a) k c) (λ k c → lsrc-reads n ρι⁴ (f a) Ux (λ _ → tt) k c)) (ux N)
        (tr-in (3 + N) n (core op) {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ y) h

    -- A rejoined end of the shared hot read before its rows is its end
    -- one `sub` down.
    sh-read : ∀ N {s c} → (∀ {k e} → (k , e) ∈ Tb.rows (sh-tab N) → s ≺ k) → ES.enter (ES.hot (HotD.hev shD N)) s c end
            → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × c ≡ es ⊕ [ sub s ]
    sh-read N {s} sp r with rejoin-inv s (sh-tab N) (complete (HotD.hex shD N s (proj₁ (proj₂ (uρ*c N)))) r)
    ... | inj₂ (h , mh , nlt , _ , _) = ⊥-elim (nlt (sp mh))
    ... | inj₁ (h , e₀ , mh , _ , eq , ee) with unpin-end {e₀ = e₀} ee
    ... | refl = h , mh , eq

    -- The outer's end, read by the lanes' flatMap, lies at or before the
    -- flatMap's end's image: the flatMap ends past `each`'s end, which
    -- lies one `sub` below the shared hot's.
    cb-share-end-read : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k
                      → ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R N k
    cb-share-end-read N {k} x en nl {es} ms with Corr.row→ (Rel.corr R N) (endAt-E (Pd op N) en) tt
    ... | inj₂ (() , _)
    ... | inj₁ ((e′ , yφ , mφ) , _)
      = fin (each-ended-at c₁ (3 + N) n {o = core op} valuesOf refl (den Dc N) (HotD.hev shD N) refl
             (tr-in (3 + N) n (core op) {ρ*c N} (den-ex Dc N) (uρ*c N) c₁ (subst (TR (CoreQ N) (Rel.φ R N k)) (proj₁ mφ tt) yφ)))
      where
        fin : ES.Ended (ES.enter (ES.hot (HotD.hev shD N)) c₁) (Rel.φ R N k) → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R N k
        fin (c₀′ , t₀ , c₀′φ) with sh-read N (sh-past N (ix 0 ∷ ix 1 ∷ [])) t₀
        ... | (h , mh , refl) with sh-end-uniq N mh ms
        ... | refl = c₀′φ

    -- A put of the lanes' flatMap's past its end lies off the outer's
    -- end: one under it is the flatMap's reading of the end, which lies at
    -- or before the flatMap's end.
    cb-put-off-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                     → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → ¬ es ⊑ l′
    cb-put-off-outer N {k} {e″ = e″} x en nl x′ pu y lt ms h =
      cb-share-end-read N x en nl ms (subst (Rel.φ R N k ≺_) (cb-row-under N y ms h)
        (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt))

    -- The closer's listing's rows are the closer's.
    opaque
      unfolding cl-tab
      cl-tr : ∀ N {k e} → (k , e) ∈ Tb.rows (cl-tab N) → TR (listC (3 + N) n closer (ρ*h N) (c₃ ⊕ [ ix 1 ])) k e
      cl-tr N m =
        let G = listC-ok (3 + N) n closer {ρ*h N} (uρ*h N) (c₃ ⊕ [ ix 1 ])
        in proj₁ G , proj₁ (proj₂ G) , proper⊆ (Tb.ends (Tb.rows (proj₁ G))) (Tb.rows (proj₁ G)) m

    -- The closer's first lane, `each` over the shared hot, ends one `sub`
    -- below the hot's end.
    cl-first : ∀ N {c} → ES.After (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (closing {A = A} {B = B} x)) (ES.hot (HotD.hev shD N))) (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) c end
             → Σ Pos λ z → (z , end) ∈ Tb.rows (sh-tab N) × z ⊑ c
    cl-first N aft with sh-read N (sh-past N (ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) (EachTail.each-at-end closing (HotD.hev shD N) (HotD.hlaw shD N) (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) (proj₁ aft))
    ... | (h , mh , eq) = h , mh , ([ sub (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ] , eq)

    module CR (N : ℕ) = EvReads (capprox-reads (3 + N) n)

    -- The closer's end lies under the outer's: it ends reading it.
    cb-close-under : ∀ N {ec} → (ec , end) ∈ Tb.rows (cl-tab N) → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × es ⊑ ec
    cb-close-under N m =
      ConcatUnder.concat-under {B = IE B} _ (c₃ ⊕ [ ix 1 ]) (λ z → (z , end) ∈ Tb.rows (sh-tab N))
        (λ aft → cl-first N (after-is (listed-cut (3 + N) n (mergeᶠ nothing) closing (here refl) (den Dh N)) aft))
        (λ mz → sh-past N (ix 1 ∷ ix 1 ∷ []) mz , sh-past N (ix 1 ∷ last ∷ []) mz)
        (λ {s} aft → [ last ] , of-end s 0 _ (proj₁ (proj₁ (after-is (CR.of-is N _ (den Dh N)) aft))))
        (proj₁ (row-is (CR.pair-is N _ _ _ (den Dh N)) (tr-in (3 + N) n closer {ρ*h N} (den-ex Dh N) (uρ*h N) (c₃ ⊕ [ ix 1 ]) (cl-tr N m))))

    -- The scan's read of a hot's row lies before, and apart from, the
    -- lanes' flatMap's read of it: the scan reads in its lane branch's
    -- first child, the flatMap in its second.
    read-before : ∀ es → ¬ (es ⊕ [ sub (rB 0) ]) ⊑ (es ⊕ [ sub c₁ ]) × (es ⊕ [ sub (rB 0) ]) ≺ (es ⊕ [ sub c₁ ])
    read-before es = (λ h → ≺-irrefl {c₁} (subst (_≺ c₁) (sub-inj (head-of es (sub (rB 0)) [] [] (sub c₁) [] h)) r0))
                   , subst T (sym (<ᵖ-part es [] [] (T→≡ r0))) tt
      where
        r0 : rB 0 ≺ c₁
        r0 = proj₂ (floor-under (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []))
        sub-inj : ∀ {a b} → sub a ≡ sub b → a ≡ b
        sub-inj refl = refl

    -- The outer's end the scan reads lies before the lanes' flatMap's read
    -- of it, so before, and apart from, a put past the flatMap's end.
    cb-share-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                        → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → All (ReadPast l′ 0) (Tb.ends (Tb.rows (sh-tab N)))
    cb-share-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 0) (Tb.rows (sh-tab N)) λ {es} m _ →
        apart-past (proj₁ (read-before es)) (proj₂ (read-before es))
          (≺→≼ {es ⊕ [ sub c₁ ]} {l′} (≼-≺-≺ {es ⊕ [ sub c₁ ]} {Rel.φ R N k} {l′} (cb-share-end-read N x en nl m)
            (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt)))

    -- Under a position before, and apart from, another: before and apart
    -- from it too.
    under-past : ∀ {x l z} → ¬ x ⊑ l → x ≺ l → x ⊑ z → z ≺ l × ¬ z ⊑ l
    under-past {x} {l} nx lt (zs , refl) = subst (_≺ l) (sym (⊕-ˡ x zs)) (ord-ext zs [] nx lt)
                                         , λ h → nx (⊑-trans {x} {x ⊕ zs} {l} (zs , refl) h)

    -- The closer's end the scan reads lies under the outer's end, which
    -- lies before, and off, a put past the lanes' flatMap's end.
    cb-close-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                        → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → All (ReadPast l′ 2) (Tb.ends (Tb.rows (cl-tab N)))
    cb-close-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 2) (Tb.rows (cl-tab N)) λ {ec} m _ → go ec (cb-close-under N m)
      where
        go : ∀ ec → Σ Pos (λ es → (es , end) ∈ Tb.rows (sh-tab N) × es ⊑ ec) → Past l′ (ec ⊕ [ sub (rB 2) ])
        go ec (es , ms , ue) = under-past (cb-put-off-outer N x en nl x′ pu y lt ms) esl
          (⊑-trans {es} {ec} {ec ⊕ [ sub (rB 2) ]} ue ([ sub (rB 2) ] , refl))
          where
            esl : es ≺ l′
            esl = ≺-trans {es} {Rel.φ R N k} {l′}
              (≺-≼-≺ {es} {es ⊕ [ sub c₁ ]} {Rel.φ R N k} (≺-ext es []) (cb-share-end-read N x en nl ms))
              (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt)

    -- Every branch's end the scan reads lies before, and apart from, a
    -- put of the lanes' flatMap's past its end.
    cb-ends-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                   → Rel.Put R N k′ l′ → TR (CoreQ N) l′ e″ → k ≺ k′ → All (Past l′) (CB.aEnds N)
    cb-ends-before N x en nl x′ pu y lt =
      ++⁺ (read-all 0 _ cl (cb-share-end-before N x en nl x′ pu y lt))
        (++⁺ (read-all 1 _ cl (cb-core-end-before N x en nl x′ pu y lt)) (read-all 2 _ cl (cb-close-end-before N x en nl x′ pu y lt)))
      where
        cl = Rel.after* R y

    -- A later put lies past the scan's end's image: the lanes' flatMap's
    -- put lies past every branch's end the scan reads.
    cb-end-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                → CB.Put′ N k′ l → TR (CB.Q′ N) l e″ → k ≺ k′ → CB.φ′ N k ≺ l
    cb-end-past N {k} {l = l} x en nl x′ (l′ , pu , eqs) y lt = go eqs
      where
        t = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ []
        y′ = cb-row← N pu eqs y
        cl : c₁ ≼ l′
        cl = Rel.after* R y′
        top : CB.aEnd N ≺ l′ × ¬ CB.aEnd N ⊑ l′
        top = max-all (λ z → z ≺ l′ × ¬ z ⊑ l′) (cA ⊕ [ last ]) (CB.aEnds N)
                (apart-past (proj₁ (floor-under t)) (proj₂ (floor-under t)) cl)
                (cb-ends-before N x en nl x′ pu y′ lt)
        φe : CB.φ′ N k ≡ CB.aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
        φe = cong (λ b → if b then CB.aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else reEmit (Rel.φ R N k)) en
        go : l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ] → CB.φ′ N k ≺ l
        go (inj₁ eq) = subst₂ _≺_ (sym φe) (sym eq) (ord-ext (ix 1 ∷ ix 0 ∷ last ∷ []) rs (proj₂ top) (proj₁ top))
        go (inj₂ eq) = subst₂ _≺_ (sym φe) (sym eq) (ord-ext (ix 1 ∷ ix 0 ∷ last ∷ []) (ix 0 ∷ []) (proj₂ top) (proj₁ top))

    -- The lanes' flatMap's images lie past the flatMap's subscription.
    qφ : ∀ {N q* k e} ⦃ _ : OkAt Sp N ⦄ → q* ≺ p* → TR (Pd op N) k e → Unpinned e → ¬ Rel.Late R N k → q* ≺ Rel.φ R N k
    qφ {N} {q* = q*} {k} lt x u nl =
      ≺-≼-≺ {q*} {p*} {Rel.φ R N k} lt (≼-trans {p*} {c₁} {Rel.φ R N k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])) (Rel.after-φ R x u nl))

    -- The lanes' flatMap's pairs are the scan's, re-emitted.
    partsTo : ∀ {N w w*} {K : Pos → Set} ⦃ _ : OkAt Sp N ⦄
            → (∀ {k e} zs zs* → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → K k → Fair (maps env) ρ N w w* true (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*))
            → Parts (maps env) ρ R N w w* K → Parts (maps env) ρ R′ N w w* K
    partsTo {N} {w} {w*} ec (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (Pd op N) k e → Unpinned e → ¬ Rel.Late R N k → _ → Fair (maps env) ρ N w w* true (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
        f₁′ {k} zs zs* x u nl kk = byEnd N k (λ v → Fair (maps env) ρ N w w* true (k ⊕ˡ zs) (v ⊕ˡ zs*)) (λ en → ec zs zs* x en nl kk)
          (λ _ → subst (Fair (maps env) ρ N w w* true (k ⊕ˡ zs)) (⊕ˡ-++ (Rel.φ R N k) rs zs*) (f₁ zs (rs ++ zs*) x u nl kk))

        f₂′ : ∀ {k e l} zs zs* → TR (Pd op N) k e → CB.Put′ N k l → _ → Fair (maps env) ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ {k} zs zs* x (l′ , pu , inj₁ refl) kk = subst (Fair (maps env) ρ N w w* false (k ⊕ˡ zs)) (⊕ˡ-++ l′ rs zs*) (f₂ zs (rs ++ zs*) x pu kk)
        f₂′ {k} zs zs* x (l′ , pu , inj₂ refl) kk = subst (Fair (maps env) ρ N w w* false (k ⊕ˡ zs)) (⊕ˡ-++ l′ (ix 0 ∷ []) zs*) (f₂ zs (ix 0 ∷ zs*) x pu kk)

    xTo : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → X N z z* → X′ N z z*
    xTo {N} {z} {z*} xr@(ec , (c₁′ , c₂′ , c₃′)) = ec , ((λ {y} {e} {l} {ls} {l*} {ls*} → c₁″ {y} {e} {l} {ls} {l*} {ls*}) , c₂′ , c₃′)
      where
        c₁″ : ∀ {y e l ls l* ls*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Rel.Late R N y → ¬ z ⊑ y → LaneFree ρ N (y ⊕ˡ (l ∷ ls)) z
            → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) true z z*
        c₁″ {y} {e} {l} {ls} {l*} {ls*} x sh nl nz lf = byEnd N y (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) true z z*)
          (λ en → cb-end-bd N xr {y} {e} {l} {ls} {l*} {ls*} x en nl nz lf)
          (λ _ → subst (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) v true z z*) (⊕ˡ-++ (Rel.φ R N y) rs (l* ∷ ls*)) (c₁′ {y} {e} {l} {ls} {sub (rB 1)} {ix 1 ∷ ix 0 ∷ l* ∷ ls*} x sh nl nz lf))

    -- THE SCAN'S BOUNDARIES CUT ALIKE: the lanes' flatMap's pairs as they
    -- are, a watched hot's as every subscription sees it.
    module IW (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (CB.φ′ N) (OwnPut (TR (Pd op N)) (CB.Put′ N)) (CB.cb-bd N) (CB.cb-bd* N)

    mv : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g*} → CB.Mid N b* g* → CB.IC.Between N b b* → IW.Between N b b*
    mv N m btw r = (λ lt → proj₁ (CB.cb-moved N r m) (proj₁ (btw r) lt)) , (λ lt → proj₂ (btw r) (proj₂ (CB.cb-moved N r m) lt))

    mvq : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* q q*} → CB.Mid N b* (held q*) → CB.IC.Between N q q* → IW.Between N q q*
    mvq N m btw r = (λ lt → proj₁ (CB.cb-moved-q N r m) (proj₁ (btw r) lt)) , (λ lt → proj₂ (btw r) (proj₂ (CB.cb-moved-q N r m) lt))

    module IRX (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)

    tagTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g*} → CB.Mid N b* g* → IRX.TagToX N (X N) g g* → IW.TagToX N (X′ N) g g*
    tagTo N m IRX.plain-free = IW.plain-free
    tagTo N m (IRX.both-held btw x) = IW.both-held (mvq N m btw) (xTo x)

    tagFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g* g′} → CB.Mid N b* g* → IRX.TagFromX N (X N) g g* → g′ ≡ g* ⊎ g′ ≡ free → IW.TagFromX N (X′ N) g g′
    tagFrom N m _                     (inj₂ refl) = IW.elab-free
    tagFrom N m IRX.elab-free         (inj₁ refl) = IW.elab-free
    tagFrom N m (IRX.both-held btw x) (inj₁ refl) = IW.both-held (mvq N m btw) (xTo x)

    hangTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g*} → CB.Mid N b* g* → HangTo (FairAll (maps env) ρ (lw env) (lw* env) N) g g* → IW.TagToX N (X′ N) g g*
    hangTo N m plain-free     = IW.plain-free
    hangTo N m (both-held fa) = IW.both-held (mvq N m (CB.fair-btw (CB.fairC fa))) (cb-watch-x N fa)

    hangFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g*} → CB.Mid N b* g* → HangFrom (FairAll (maps env) ρ (lw env) (lw* env) N) g g* → IW.TagFromX N (X′ N) g g*
    hangFrom N m elab-free      = IW.elab-free
    hangFrom N m (both-held fa) = IW.both-held (mvq N m (CB.fair-btw (CB.fairC fa))) (cb-watch-x N fa)

    bcorrX : ∀ N ⦃ _ : OkAt Sp N ⦄ → IW.BCorrX N (X′ N)
    bcorrX N = record { to = to′ ; from = from′ }
      where
        C = RestAt.bcorr-env Rs N

        to′ : ∀ {b g} → CB.cb-bd N b g → Σ Pos λ b* → Σ Tag λ g* → CB.cb-bd* N b* g* × IW.Between N b b* × IW.PutAfter N b b* × X′ N b b* × IW.TagToX N (X′ N) g g*
        to′ (FlatW.ownB x) = let (b* , g* , y , btw , pa , xr , tg) = IRX.BCorrX.to C x in
          b* , g* , CB.cb-keeps N (FlatW.ownB x) y btw , mv N (inj₁ y) btw , CB.cb-putw← N (inj₁ y) pa , xTo xr , tagTo N (inj₁ y) tg
        to′ {b} {g} (FlatW.watchB e ne) = env-elim (dbd (lw env)) go e
          where
            go : ∀ {X : Set} (i : X ∈ _) → _ → Σ Pos λ b* → Σ Tag λ g* → CB.cb-bd* N b* g* × IW.Between N b b* × IW.PutAfter N b b* × X′ N b b* × IW.TagToX N (X′ N) g g*
            go i x =
              let (b* , g* , y , fa , tg) = hangs→ env i N x
                  w = CB.cb-in N (env-in ιβ* i y) (CB.fairC fa) (CB.hang-to tg) ne
                  m = inj₂ (w , env-in ιβ* i y) in
              b* , g* , w , mv N m (CB.fair-btw (CB.fairC fa)) , CB.cb-putw← N m (CB.fair-pa (CB.fairC fa)) , cb-watch-x N fa , hangTo N m tg

        from′ : ∀ {b* g′} → CB.cb-bd* N b* g′ → Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.PutBefore N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
        from′ {b*} {g′} y = case CB.cb-only N y of [ own , watched ]′
          where
           Res = Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.PutBefore N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
           own : (Σ Tag λ g₀ → Rel.Bd* R N b* g₀ × (g′ ≡ g₀ ⊎ g′ ≡ free)) → Res
           own o = let (g₀ , y₀ , eq) = o ; (b , g , x , btw , pb , xr , tf) = IRX.BCorrX.from C y₀ in
            b , g , FlatW.ownB x , mv N (inj₁ y₀) btw , CB.cb-putw N (inj₁ y₀) pb , xTo xr , tagFrom N (inj₁ y₀) tf eq
           watched : EnvB ιβ* N b* g′ → Res
           watched e = env-elim ιβ* go e
            where
             go : ∀ {X : Set} (i : X ∈ _) → ιβ* i N b* g′ → Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.PutBefore N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
             go i y′ = let (b , g , x , fa , tg) = hangs← env i N y′ in
              b , g , FlatW.watchB (env-in _ i x) (CB.cb-unended N (env-in _ i x) y e (CB.fairC fa) (CB.hang-from tg)) , mv N (inj₂ (y , e)) (CB.fair-btw (CB.fairC fa))
              , CB.cb-putw N (inj₂ (y , e)) (CB.fair-pb (CB.fairC fa)) , cb-watch-x N fa , hangFrom N (inj₂ (y , e)) tg

    rest : RestAt (maps env) ρ p p* R′
    rest = record
      { linked = λ N {k} x u nl → byEnd N k (Linked k) (λ en → cb-end-linked N x en nl) (λ _ → linked-r* (RestAt.linked Rs N x u nl) rs)
      ; cuts = λ N {k} x sh → byEnd N k (AlignedAt (maps env) ρ N k) (λ en → cb-end-cuts N x en) (λ _ → alignedAt-r* {Ψ = maps env} {ρ = ρ} {N = N} {q = k} (RestAt.cuts Rs N x sh) rs)
      ; seen = λ N {q} {q*} al′ ct qp → let A = RestAt.seen Rs N al′ ct qp in
          alike (λ {k} {e} x u nl → byEnd N k (Lvl (shownᵇ e) q q* k) (λ en → cb-end-seen N al′ ct qp x en nl)
                    (λ _ → lvl-sub* (cut A x u nl) (qφ {N} {q*} {k} {e} (proj₁ ct qp) x u nl) rs))
                (λ {k} {e} {l} x pp → seenPut N al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; bcorr-env = bcorrX
      ; apart = λ N {k} {k′} x x′ u u′ nl nl′ ne →
          byEnd N k (λ v → ¬ v ⊑ CB.φ′ N k′) (λ en → proj₁ (cb-end-apart N x en x′ u′ nl nl′ ne))
            (λ ek → byEnd N k′ (λ v′ → ¬ reEmit (Rel.φ R N k) ⊑ v′)
              (λ en′ → subst (λ v → ¬ v ⊑ CB.φ′ N k′) (CB.φ′-re ek) (proj₂ (cb-end-apart N x′ en′ x u nl′ nl (λ eq → ne (sym eq)))))
              (λ _ → apart-ext rs rs (RestAt.apart Rs N x x′ u u′ nl nl′ ne) (RestAt.apart Rs N x′ x u′ u nl′ nl (λ eq → ne (sym eq)))))
      ; put-apart = λ N {k} {e} {l} {k′} x pt x′ u′ nl′ lt →
          byEnd N k′ (λ v → ¬ l ⊑ v ⊎ l ≡ v) (λ en → cb-end-put N x pt x′ en nl′ lt) (λ _ → putApart N x pt x′ u′ nl′ lt)
      ; put-past = putPast
      ; twin = λ N {b} {u₀} {u*} F {k} x u nl → byEnd N k (Order b u₀ u* k) (λ en → cb-end-twin N F x en nl)
          (λ _ → ord-down {b} {u₀} {u*} {k} {Rel.φ R N k} [] rs (RestAt.twin Rs N F x u nl))
      ; put-ahead = λ N F x pt → putAhead N F x pt
      ; pin-fair = λ N F x (l′ , pu , eqs) y lt → RestAt.pin-fair Rs N F x pu (cb-row← N pu eqs y) lt
      ; fair-below = λ N {y} {e} {l} {ls} {l*} {ls*} x sh nl →
          byEnd N y (λ v → Parts (maps env) ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (λ en → cb-below-end N {y} {e} {l} {ls} {l*} {ls*} x en nl)
            (λ ey → partsTo (λ zs zs* x′ en′ nl′ kk → cb-end-below N {y} {e} {_} {_} {l} {ls} {l*} {ls*} x sh nl (nend ey) x′ en′ nl′ kk zs zs*)
              (subst (λ v → Parts (maps env) ρ R N (y ⊕ˡ (l ∷ ls)) v (λ k → ¬ k ≡ y)) (⊕ˡ-++ (Rel.φ R N y) rs (l* ∷ ls*))
                (RestAt.fair-below Rs N {y} {e} {l} {ls} {sub (rB 1)} {ix 1 ∷ ix 0 ∷ l* ∷ ls*} x sh nl)))
      ; fair-apart = λ N F → partsTo (λ zs zs* x en nl _ → cb-end-fair N F x en nl zs zs*) (RestAt.fair-apart Rs N F)
      ; fair-mark = λ N x sh nl yu φu L T → fairMark N x sh nl yu φu L T }
      where
        seenPut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p
                → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l × Σ _ (TR (CB.Q′ N) l) → Placed q q* k l
        seenPut N {q} {q*} al′ ct qp x ((l′ , pu , eqs) , e′ , y) = place eqs
          where
            y′ = cb-row← N pu eqs y
            pl = cut-put (RestAt.seen Rs N al′ ct qp) x (pu , e′ , y′)
            ql : q* ≺ l′
            ql = ≺-≼-≺ {q*} {p*} {l′} (proj₁ ct qp) (≼-trans {p*} {c₁} {l′} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])) (Rel.after* R y′))
            place : ∀ {l} → l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ] → Placed q q* _ l
            place (inj₁ refl) = pl-sub* pl ql rs
            place (inj₂ refl) = pl-sub* pl ql (ix 0 ∷ [])

        putApart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → CB.Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′
                 → ¬ Rel.Late R N k′ → k ≺ k′ → ¬ l ⊑ reEmit (Rel.φ R N k′) ⊎ l ≡ reEmit (Rel.φ R N k′)
        putApart N {k′ = k′} x (l′ , pu , eqs) x′ u′ nl′ lt = go eqs (RestAt.put-apart Rs N x pu x′ u′ nl′ lt)
          where
            nu = cb-put-under N x pu x′ u′ nl′
            go : ∀ {l} → l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ] → ¬ l′ ⊑ Rel.φ R N k′ ⊎ l′ ≡ Rel.φ R N k′
               → ¬ l ⊑ reEmit (Rel.φ R N k′) ⊎ l ≡ reEmit (Rel.φ R N k′)
            go (inj₁ refl) (inj₂ refl) = inj₂ refl
            go (inj₂ refl) (inj₂ refl) = inj₁ (λ h → ix≢sub (head-of (Rel.φ R N k′) (ix 0) [] [] (sub (rB 1)) (ix 1 ∷ ix 0 ∷ []) h))
              where
                ix≢sub : ¬ ix 0 ≡ sub (rB 1)
                ix≢sub ()
            go (inj₁ refl) (inj₁ na) = inj₁ (put-far rs na nu)
            go (inj₂ refl) (inj₁ na) = inj₁ (put-far (ix 0 ∷ []) na nu)

        -- a put past a re-emitted row's image as the lanes' flatMap's put
        -- past the row's, re-emitted or marked
        putPast : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
        putPast N {k} {l = l} x sh nl x′ ((l′ , pu , eqs) , e″ , y) lt =
          byEnd N k (_≺ l) (λ en → cb-end-past N x en nl x′ (l′ , pu , eqs) y lt) (λ _ → go eqs)
          where
            y′ = cb-row← N pu eqs y
            pl : Rel.φ R N k ≺ l′
            pl = RestAt.put-past Rs N x sh nl x′ (pu , e″ , y′) lt
            na : ¬ Rel.φ R N k ⊑ l′
            na = flat-ap R (proj₂ (img-row R N x sh)) y′ pl
            go : l ≡ reEmit l′ ⊎ l ≡ l′ ⊕ [ ix 0 ] → reEmit (Rel.φ R N k) ≺ l
            go (inj₁ eq) = subst (reEmit (Rel.φ R N k) ≺_) (sym eq) (ord-ext rs rs na pl)
            go (inj₂ eq) = subst (reEmit (Rel.φ R N k) ≺_) (sym eq) (ord-ext rs (ix 0 ∷ []) na pl)

        putAhead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l → Ahead k l u u*
        putAhead N F x (l′ , pu , inj₁ refl) = ahead-up rs (RestAt.put-ahead Rs N F x pu)
        putAhead N F x (l′ , pu , inj₂ refl) = ahead-up (ix 0 ∷ []) (RestAt.put-ahead Rs N F x pu)

        fairMark : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (Pd op N) y e → T (shownᵇ e) → ¬ Rel.Late R N y → y ⊑ u → CB.φ′ N y ⊑ u*
                 → Linked u u* → Twin u u* w w* → Fair (maps env) ρ N w w* true u u*
        fairMark N {y} {_} {u} {u*} {w} {w*} x sh nl yu φu L tw = go (endAt (Pd op N) y) refl
          where
            go : ∀ c → endAt (Pd op N) y ≡ c → Fair (maps env) ρ N w w* true u u*
            go true  en = cb-end-mark N x en nl yu φu L tw
            go false ey = RestAt.fair-mark Rs N x sh nl yu
              (⊑-trans {Rel.φ R N y} {reEmit (Rel.φ R N y)} {u*} (⊑-⊕ˡ (Rel.φ R N y) rs) (subst (_⊑ u*) (CB.φ′-re ey) φu)) L tw

    layer : Layer (maps env) ρ Sp (Pd op) (λ N → listC (3 + N) n (inner op) (ρ*c N) c₂) p p* c₂
    layer = record { rel = R′ ; rest = rest }

  ----------------------------------------------------------------------
  -- THE CLOSER (`CloseRest`) keeps the combined run's map, puts and late
  -- rows; only its elaborated table and hangs differ, the combined run's
  -- rows where they were, its hangs those a plain one partners.
  module CloseRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CZ = CloseTab op Os Ls Lc al lk
    R = CZ.R
    Rs = Layer.rest (CombRest.layer op Os Ls Lc al lk)
    R′ = CZ.rel′

    postulate
      -- a put landing on a row of the closer's body lands on the
      -- combined run's row there, alike
      cz-row← : ∀ N {k l e′} → Rel.Put R N k l → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′ → TR (listC (3 + N) n (inner op) (ρ*c N) c₂) l e′

    -- The combined run's pairs cut alike, read against the closer's hangs.
    X : ℕ → Pos → Pos → Set₁
    X N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (Rel.φ R N) (Rel.Late R N) z z*

    module I  (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (Rel.Bd R N) (Rel.Bd* R N)
    module Iz (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N)) (Rel.Bd R N) (CZ.cz-bd* N)

    tagTo : ∀ {N g g*} → I.TagToX N (X N) g g* → Iz.TagToX N (X N) g g*
    tagTo (I.plain-free)      = Iz.plain-free
    tagTo (I.both-held btw x) = Iz.both-held btw x

    tagFrom : ∀ {N g g* g′} → I.TagFromX N (X N) g g* → g′ ≡ g* ⊎ g′ ≡ free → Iz.TagFromX N (X N) g g′
    tagFrom _                   (inj₂ refl) = Iz.elab-free
    tagFrom I.elab-free         (inj₁ refl) = Iz.elab-free
    tagFrom (I.both-held btw x) (inj₁ refl) = Iz.both-held btw x

    -- The combined run's correspondence, its elaborated hangs the
    -- closer's: those a plain one partners, and only those, save freed.
    corrX : ∀ N ⦃ _ : OkAt Sp N ⦄ → I.BCorrX N (X N) → Iz.BCorrX N (X N)
    corrX N C = record { to = to′ ; from = from′ }
      where
        to′ : ∀ {b g} → Rel.Bd R N b g → Σ Pos λ b* → Σ Tag λ g* → CZ.cz-bd* N b* g* × Iz.Between N b b* × Iz.PutAfter N b b* × X N b b* × Iz.TagToX N (X N) g g*
        to′ bd = let (b* , g* , bd* , btw , pa , x , tg) = I.BCorrX.to C bd in b* , g* , CZ.cz-keeps N bd bd* btw , btw , pa , x , tagTo tg

        from′ : ∀ {b* g′} → CZ.cz-bd* N b* g′ → Σ Pos λ b → Σ Tag λ g → Rel.Bd R N b g × Iz.Between N b b* × Iz.PutBefore N b b* × X N b b* × Iz.TagFromX N (X N) g g′
        from′ {b*} {g′} bdz = let (g* , bd* , eq) = CZ.cz-only N bdz in let (b , g , bd , btw , pb , x , tf) = I.BCorrX.from C bd* in b , g , bd , btw , pb , x , tagFrom tf eq

    rest : RestAt (maps env) ρ p p* R′
    rest = record
      { linked = RestAt.linked Rs
      ; cuts = RestAt.cuts Rs
      ; seen = λ N ⦃ ok ⦄ al′ ct qp → let A = RestAt.seen Rs N ⦃ ok ⦄ al′ ct qp in
          alike (Alike.cut A) (λ x (pu , e′ , y) → Alike.cut-put A x (pu , e′ , cz-row← N pu y)) (λ {k} {e} {v} {ys} → Alike.lane A {k} {e} {v} {ys})
      ; bcorr-env = λ N ⦃ ok ⦄ → corrX N ⦃ ok ⦄ (RestAt.bcorr-env Rs N ⦃ ok ⦄)
      ; apart = RestAt.apart Rs
      ; put-apart = RestAt.put-apart Rs
      ; put-past = λ N ⦃ ok ⦄ x sh nl x′ (pu , e′ , y) lt → RestAt.put-past Rs N ⦃ ok ⦄ x sh nl x′ (pu , e′ , cz-row← N pu y) lt
      ; twin = RestAt.twin Rs
      ; put-ahead = RestAt.put-ahead Rs
      ; pin-fair = λ N ⦃ ok ⦄ F x pu y lt → RestAt.pin-fair Rs N ⦃ ok ⦄ F x pu (cz-row← N pu y) lt
      ; fair-below = RestAt.fair-below Rs
      ; fair-apart = RestAt.fair-apart Rs
      ; fair-mark = RestAt.fair-mark Rs }

    layer : Layer (maps env) ρ Sp (Pd op) (λ N → listC (3 + N) n (body op) (ρ*h N) c₃) p p* c₃
    layer = record { rel = R′ ; rest = rest }

  ----------------------------------------------------------------------
  -- THE SHARE (`ShareRest`) shows the closer's rows where they are and
  -- returns the source's pins, put one label under the source's puts; a
  -- row's facts are the closer's, a source pin's the source's.
  module ShareRest {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module SH = ShareTab op Os Ls Lc al lk
    R = SH.R
    Rs = Layer.rest (CloseRest.layer op Os Ls Lc al lk)
    R′ = SH.rel′
    SR = Out.rest Os
    RO = Out.rel Os

    postulate
      -- a row the elaborated flatMap shows at a put of the closer's is
      -- the closer's there, alike
      sr-row←       : ∀ N {k l e′} → Rel.Put R N k l → TR (SH.Q′ N) l e′ → TR (listC (3 + N) n (body op) (ρ*h N) c₃) l e′
      -- a row the elaborated flatMap shows under a put of the source's
      -- stands for the elaborated source's at the put, a pin the same pin
      sr-src-row←   : ∀ N {k l′ e′} → Rel.Put RO N k l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) e′
                    → Σ _ λ e″ → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ e″ × (∀ {p′} → e′ ≡ pin p′ → e″ ≡ pin p′)
      -- the closer puts nothing at a source pin, which it never shows
      sr-pin-noput  : ∀ N {k l} → k ∈ srcPins N → ¬ Rel.Put R N k l
      -- a source pin's put lies under the share's source connect, apart
      -- from every image of the closer's
      sr-src-apart  : ∀ N ⦃ _ : OkAt Sp N ⦄ {k r l′ k′ e′} → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → TR (P op N) k′ e′ → Unpinned e′
                    → ¬ SH.Late′ N k′ → k ≺ k′ → ¬ (l′ ⊕ [ ix 0 ]) ⊑ Rel.φ R N k′ ⊎ (l′ ⊕ [ ix 0 ]) ≡ Rel.φ R N k′
      -- a source pin's put is seen as another part's from under every
      -- other shown row of the flatMap
      sr-src-below  : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls* k r l′} → TR (P op N) y e → T (shownᵇ e) → ¬ SH.Late′ N y
                    → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → ¬ k ≡ y
                    → ∀ zs zs* → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) false (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)

    -- A source pin's put lies past every earlier shown row's image: the
    -- row one label down is seen from under the pin, and nothing of the
    -- row's lies over the pin.
    sr-pin-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ r l′ e′} → TR (P op N) k e → T (shownᵇ e) → ¬ SH.Late′ N k → TR (Tab n s ρ p N) k′ (pin r)
                → Rel.Put RO N k′ l′ → TR (SH.Q′ N) (l′ ⊕ [ ix 0 ]) e′ → k ≺ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
    sr-pin-past N {k} {e} {k′} {r} {l′} x sh nl xs pu _ lt = dec (⊑? k k′) under apart
      where
        F : ∀ l ls → Ahead k′ (l′ ⊕ [ ix 0 ]) (k ⊕ˡ (l ∷ ls)) (Rel.φ R N k ⊕ˡ (ix 0 ∷ []))
        F l ls = fair-ord (sr-src-below N {k} {e} {l} {ls} {ix 0} {[]} x sh nl xs pu (λ eq → ≺-irrefl {k} (subst (k ≺_) eq lt)) [] [])

        under : k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        under ([] , eq)     = ⊥-elim (≺-irrefl {k} (subst (k ≺_) (trans eq (⊕-identityʳ k)) lt))
        under (l ∷ ls , eq) = ⊥-elim (proj₂ (proj₂ (proj₂ (F l ls))) ([] , trans eq (trans (⊕-ˡ k (l ∷ ls)) (sym (⊕-identityʳ (k ⊕ˡ (l ∷ ls)))))))

        apart : ¬ k ⊑ k′ → Rel.φ R N k ≺ (l′ ⊕ [ ix 0 ])
        apart nk = ≺-trans {Rel.φ R N k} {Rel.φ R N k ⊕ [ ix 0 ]} {l′ ⊕ [ ix 0 ]} (≺-ext (Rel.φ R N k) [])
          (proj₁ (ahead-back (F (ix 0) []) (ord-ext (ix 0 ∷ []) [] nk lt)))

    srcZs : List Label
    srcZs = ix 1 ∷ last ∷ sub (p* ⊕ˡ (ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ [])) ∷ ix 1 ∷ []

    fair-src : ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (maps env) ρ N p p* b u u* → Fair (maps env) ρ N p sp* b u u*
    fair-src N = fair-dn {Ψ = maps env} {ρ = ρ} {N = N} {p = p} {p* = p*} [] srcZs (λ ())

    sh-un : ∀ {X : Set} {e : Ev X} → T (shownᵇ e) → Unpinned e
    sh-un {e = out _} _ = tt
    sh-un {e = end}   _ = tt

    nl-pd : ∀ {N k e} → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → ¬ Rel.Late R N k
    nl-pd = SH.nl-pd

    -- A row the closer puts at is the closer's.
    rowPd : ∀ {N k e l} → TR (P op N) k e → Rel.Put R N k l → TR (Pd op N) k e
    rowPd {N} {e = out _} x _  = pd-keep {op} {N} x tt
    rowPd {N} {e = skip}  x _  = pd-keep {op} {N} x tt
    rowPd {N} {e = end}   x _  = pd-keep {op} {N} x tt
    rowPd {N} {k} {pin r} x pu =
      dec (any? (k ≟ᵖ_) (srcPins N)) (λ m → ⊥-elim (sr-pin-noput N m pu)) (λ nm → unpin-pin← (srcPins N) (P op N) x nm)

    -- The closer's pairs are the share's, a source pin's put the source's.
    partsTo : ∀ {N w w*} {K : Pos → Set}
            → (∀ {k r l′} zs zs* → TR (Tab n s ρ p N) k (pin r) → Rel.Put RO N k l′ → K k → Fair (maps env) ρ N w w* false (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*))
            → Parts (maps env) ρ R N w w* K → Parts (maps env) ρ R′ N w w* K
    partsTo {N} {w} {w*} sc (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (P op N) k e → Unpinned e → ¬ SH.Late′ N k → _ → Fair (maps env) ρ N w w* true (k ⊕ˡ zs) (Rel.φ R N k ⊕ˡ zs*)
        f₁′ zs zs* x u nl kk = f₁ zs zs* (pd-keep {op} {N} x u) u (nl-pd {N} x u nl) kk

        f₂′ : ∀ {k e l} zs zs* → TR (P op N) k e → SH.Put′ N k l → _ → Fair (maps env) ρ N w w* false (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ zs zs* x (inj₁ pu) kk = f₂ zs zs* (rowPd {N} x pu) pu kk
        f₂′ zs zs* x (inj₂ ((r , xs) , l′ , pu , refl)) kk = sc zs zs* xs pu kk

    rest : RestAt (maps env) ρ p p* R′
    rest = record
      { linked = λ N x u nl → RestAt.linked Rs N (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)
      ; cuts = λ N x sh → RestAt.cuts Rs N (pd-keep {op} {N} x (sh-un sh)) sh
      ; seen = λ N {q} {q*} al′ ct qp → let A = RestAt.seen Rs N al′ ct qp in
          alike (λ x u nl → cut A (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)) (λ x pp → seenPut N al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; bcorr-env = SH.sr-bcorr-env
      ; apart = λ N x x′ u u′ nl nl′ ne → RestAt.apart Rs N (pd-keep {op} {N} x u) (pd-keep {op} {N} x′ u′) u u′ (nl-pd {N} x u nl) (nl-pd {N} x′ u′ nl′) ne
      ; put-apart = λ N x pt x′ u′ nl′ lt → putApart N x pt x′ u′ nl′ lt
      ; put-past = putPast
      ; twin = λ N F x u nl → RestAt.twin Rs N F (pd-keep {op} {N} x u) u (nl-pd {N} x u nl)
      ; put-ahead = λ N F x pt → putAhead N F x pt
      ; pin-fair = λ N F x pt y lt → pinFair N F x pt y lt
      ; fair-below = λ N {y} {e} {l} {ls} {l*} {ls*} x sh nl →
          partsTo (λ zs zs* xs pu kk → sr-src-below N {y} {e} {l} {ls} {l*} {ls*} x sh nl xs pu kk zs zs*)
            (RestAt.fair-below Rs N {y} {e} {l} {ls} {l*} {ls*} (pd-keep {op} {N} x (sh-un sh)) sh (nl-pd {N} x (sh-un sh) nl))
      ; fair-apart = λ N F → partsTo (λ zs zs* xs pu _ → proj₂ (RestAt.fair-apart SR N (fair-src N F)) zs (ix 0 ∷ zs*) xs pu tt) (RestAt.fair-apart Rs N F)
      ; fair-mark = λ N x sh nl yu φu L T → RestAt.fair-mark Rs N (pd-keep {op} {N} x (sh-un sh)) sh (nl-pd {N} x (sh-un sh) nl) yu φu L T }
      where
        -- a body's put as the closer places it, a source pin's as the
        -- source does
        putPast : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
        putPast N x sh nl x′ (inj₁ pu , e′ , y) lt =
          RestAt.put-past Rs N (pd-keep {op} {N} x (sh-un sh)) sh (nl-pd {N} x (sh-un sh) nl) (rowPd {N} x′ pu) (pu , e′ , sr-row← N pu y) lt
        putPast N x sh nl x′ (inj₂ ((r , xs) , l′ , pu , refl) , e′ , y) lt = sr-pin-past N x sh nl xs pu y lt

        seenPut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl true q q* p p* → q ≺ p
                → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l × Σ _ (TR (SH.Q′ N) l) → Placed q q* k l
        seenPut N al′ ct qp x (inj₁ pu , e′ , y) = cut-put (RestAt.seen Rs N al′ ct qp) (rowPd {N} x pu) (pu , e′ , sr-row← N pu y)
        seenPut N {q} {q*} al′ ct qp x (inj₂ ((r , xs) , l′ , pu , refl) , e′ , y) =
          pl-sub* (cut-put (RestAt.seen SR N al′ cs qp) xs (pu , proj₁ y′ , proj₁ (proj₂ y′))) (≺-≼-≺ {q*} {sp*} {l′} qs* (Rel.after* RO (proj₁ (proj₂ y′)))) (ix 0 ∷ [])
          where
            y′ = sr-src-row← N pu y
            qp* : q* ≺ p*
            qp* = proj₁ ct qp
            qs* : q* ≺ sp*
            qs* = ≺-≼-≺ {q*} {p*} {sp*} qp* (≼-ˡ p* srcZs)
            cs : Lvl true q q* p sp*
            cs = lvl-sub* ct qp* srcZs

        putApart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P op N) k e → SH.Put′ N k l → TR (P op N) k′ e′ → Unpinned e′
                 → ¬ SH.Late′ N k′ → k ≺ k′ → ¬ l ⊑ Rel.φ R N k′ ⊎ l ≡ Rel.φ R N k′
        putApart N x (inj₁ pu) x′ u′ nl′ lt = RestAt.put-apart Rs N (rowPd {N} x pu) pu (pd-keep {op} {N} x′ u′) u′ (nl-pd {N} x′ u′ nl′) lt
        putApart N x (inj₂ ((r , xs) , l′ , pu , refl)) x′ u′ nl′ lt = sr-src-apart N xs pu x′ u′ nl′ lt

        putAhead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k e l} → TR (P op N) k e → SH.Put′ N k l → Ahead k l u u*
        putAhead N F x (inj₁ pu) = RestAt.put-ahead Rs N F (rowPd {N} x pu) pu
        putAhead N F x (inj₂ ((r , xs) , l′ , pu , refl)) = ahead-up (ix 0 ∷ []) (RestAt.put-ahead SR N (fair-src N F) xs pu)

        pinFair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* true u u* → ∀ {k r l p′} → TR (P op N) k (pin r) → SH.Put′ N k l
                → TR (SH.Q′ N) l (pin p′) → u* ≺ p′ → u ≺ r
        pinFair N F x (inj₁ pu) y lt = RestAt.pin-fair Rs N F (rowPd {N} x pu) pu (sr-row← N pu y) lt
        pinFair N {u} F x (inj₂ ((r′ , xs) , l′ , pu , refl)) y lt =
          subst (u ≺_) (sym (pin-r (Rel.func R′ x (src-show op xs)))) (RestAt.pin-fair SR N (fair-src N F) xs pu (let (e″ , r , eq) = sr-src-row← N pu y in subst (TR (Tab* n (wk ρι) s ρ*s sp* N) l′) (eq refl) r) lt)
          where
            pin-r : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
            pin-r refl = refl

    layer : Layer (maps env) ρ Sp (P op) (Tab* n ρι (flatMap op f s) ρ* p*) p p* p*
    layer = record { rel = R′ ; rest = rest }

  ----------------------------------------------------------------------
  -- THE FLATMAP'S LAYER: the lanes' flatMap's order facts carried out
  -- through the combined scan, the closer and the share.
  flatmap-layer : ∀ op {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                → Layer (maps env) ρ Sp (P op) (Tab* n ρι (flatMap op f s) ρ* p*) p p* p*
  flatmap-layer op Os Ls Lc al lk =
    ShareRest.layer op Os Ls Lc al lk

flat-rel : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
         → Full n s → (Ff : ∀ a → Full n (f a)) → (∀ a → Coh n (f a) (Ff a)) → Full n (flatMap op f s)
flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk =
  out (Layer.rel Lf) (Layer.rest Lf) (fbd-same (G.core-pin op Os Ls Lc al lk)) same-bd
  where open FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* env p p* ad ad* al lk
        Lf = LayerRest.flatmap-layer n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk


-- A flatMap's map is its lanes' flatMap's, re-emitted by the combined
-- scan: coherent where the lanes' flatMap is.
flat-coh : ∀ {Γ A B} n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
           (Fs : Full n s) (Ff : ∀ a → Full n (f a)) (Ffc : ∀ a → Coh n (f a) (Ff a))
         → Coh n s Fs → Coh n (flatMap op f s) (flat-rel n op f s Fs Ff Ffc)
flat-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
  same φe nle pte
  where R  = Out.rel (flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E p p* a a* al lk)
        R′ = Out.rel (flat-rel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)
        module X  = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E  p p* a  a*  al  lk
        module X′ = FlatRel n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
        cc : Same (FlatRel.Rc n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E p p* a a* al lk) (FlatRel.Rc n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′) N y
        cc = core-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
        sc : Same (Out.rel (FlatRel.Os n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (FlatRel.Os n op f s Fs Ff Ffc ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′)) N y
        sc = src-coh n op f s Fs Ff Ffc cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y
        φe : Rel.φ R N y ≡ Rel.φ R′ N y
        φe = if-≡ {b = X.F.endAt (X.F.Pd op N) y} {b′ = X.F.endAt (X′.F.Pd op N) y} refl (λ _ → refl) (λ _ → cong X.G.reEmit (φ≡ cc))
        nle : ¬ Rel.Late R N y → ¬ Rel.Late R′ N y
        nle nl (r , lt) = nl→ cc (λ lt₀ → nl (r , lt₀)) lt
        pte : ∀ {l} → Rel.Put R N y l → Rel.Put R′ N y l
        pte (inj₁ (l′ , pu , e)) = inj₁ (l′ , put→ cc pu , e)
        pte (inj₂ (rt , l′ , pu , e)) = inj₂ (rt , l′ , put→ sc pu , e)

