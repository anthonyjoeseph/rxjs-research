{-# OPTIONS --safe --guardedness #-}

-- THE COMBINED SCAN'S ORDER FACTS (`CombRest.comb-order`): the lanes'
-- flatMap's carried through the scan and its connect.
module simultaneous.CombRest where

open import Data.Bool using (true; false; T; if_then_else_)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
import Data.List as L
open import Data.Nat using (ℕ; _+_)
open import Data.Maybe using (Maybe)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Function using (module Equivalence)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (cascade; Pos; ix; sub; last; root; _⊕_; _≟ᵖ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; <ᵖ-ix)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; skip; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊕-identityʳ)
import denotation.Laws.Worlds as Wd
open import denotation.Laws.Reads using (row-is; capprox-reads) renaming (module Reads to EvReads)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-trans; ≺-trans; ≺-irrefl; ≺-ext)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (fromT)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableCorr using (Side; OkAt; Rel; Corr)
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.Horizon using (Tag; held)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; _∪²_; PW; pw-∪; pw-sub)
open import simultaneous.Hung using (hung-shown)
open import simultaneous.SrcSeen using (SrcShown; Carried; fewer)
open import simultaneous.HorizonTree using (EnvB; module FlatW)
open import simultaneous.TreeBounded using (env-elim; env-in)
open import simultaneous.TablePos using (Tab; Tab*; wk; ⊕ˡ-++; asRow; asPut; asRoot; inst-ˡ; Ren; alike; cut; cut-put; Linked;
  linked-r*; Lvl; Order; _⊕ˡ_; ⊑-⊕ˡ; ⊕-ˡ; apart-ext; ord-ext; ord-down; Placed; hang)
open import simultaneous.TableDen using (tab-at; Maps; Admits; Aligned; AlignedAt; alignedAt-r*; dbd)
open import simultaneous.TableFair using (Prior; hangs; EnvCut; BdFair; bdFair; Seated; seat-dn; Hung; LinkedOn; Fair; Parts; wcut; watch; beyond; seat-of; lv-of)
open import simultaneous.PosDown using (as-ext; Aside; before-lane; lvl-sub*; pl-sub*; past-dn)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableEnv using (Out; RestAt; World; EnvTo; EnvFrom; out; EnvR; maps; lw; lw*; flat-ap; img-row; PutPast; HangTo;
  HangFrom; plain-free; elab-free; both-held; hangs→; hangs←)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ; module TabRows; in-if)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.CombTab using (module Combs)
open import simultaneous.CombHangs using (module CombHangs)
open TabRows using (endAt; endAt-E; outAt)
open import simultaneous.CombCorr using (readEnd)
open import simultaneous.CombEnd using (module CombEnd; head-of)
open import simultaneous.CombImage using (module Path)
open import simultaneous.LayerHots using (module LayerHots)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; laneˢ; laneSrc)

-- A LAYER: a record with its order facts, paired where they share one
-- name, so a consumer meets the layer's tables and never its record.
record Layer {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) (Sp : ℕ → Set) (Pt : ℕ → Maybe (Tb.Listed A)) (Qt : ℕ → Maybe (Tb.Listed (IE A)))
             (H H* : ℕ → Pos → Tag → Set) (p p* c : Pos) : Set₁ where
  field
    rel  : Rel Sp Pt Qt H H* p c
    rest : RestAt Ψ ρ p p* rel

module CombRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (jbd; jbd*; Pd; P; Src; Lanes; LanesCoh; srcPins; pd-keep; src-show; sp*; ρ*s; uρ*s; shared; Ds; ad₄; shD; Dh; uρ*h; Dc; core; inner; body; ρ*c; ρ*h; c₁; c₂; c₃; sh-tab; cl-tab; uρ*c; pd-sub; core-side; ρι⁴; ad₁)
  open Combs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (module CombTab)
  open CombEnd n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (srcZs)
  open LayerHots n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (CoreQ; sh-tr; cl-tr; sh-end-uniq; sh-past; cb-row-under; sh-read; core-end; core-off; cl-end-to)

  ----------------------------------------------------------------------
  -- THE COMBINED SCAN re-emits each value of the lanes' flatMap under its
  -- own row and marks every other one label down, so every fact about a
  -- row but the end carries down that path; the end's image is the scan's own end, past the last
  -- of its branches' ends.
  module Of {Sp} (op : FlatOp) (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    module CB = CombTab op Os Ls Lc al lk
    module E = CombEnd.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
    R = CB.R
    Rs = CB.Rs
    R′ = CB.rel′

    open CB using (cA; rB)
    open CombHangs n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op using (ιβ*)
    open E using (End; hd; tl; byEnd; off-row)

    -- Before and apart from a position.
    Past : Pos → Pos → Set
    Past l′ z = z ≺ l′ × ¬ z ⊑ l′

    -- A branch's end, read by the scan at `rB i` after it happens, lies
    -- before and apart from a position.
    ReadPast : Pos → ℕ → Pos → Set
    ReadPast l′ i e = T (rB i <ᵖ e) → Past l′ (e ⊕ [ sub (rB i) ])

    X X′ : ℕ → Pos → Pos → Set₁
    X  N z z* = (EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (Rel.φ R N) (Rel.Late R N) z z*) × E.Sees N z z*
    X′ N z z* = EnvCut (maps env) ρ N z z* × BdFair (maps env) ρ N p p* (TR (Pd op N)) (CB.φ′ N) (Rel.Late R N) z z*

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
    read-all : ∀ {l′} i es → c₁ ≼ l′ → All (ReadPast l′ i) es → All (Past l′) (readEnd (rB i) es)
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

    -- A put of the lanes' flatMap's past its end lies off the end's image:
    -- past it, and no listed row lies under another.
    cb-put-off-end : ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′ l′ e″} → TR (Pd op N) k end → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                   → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → ¬ Rel.φ R N k ⊑ l′
    cb-put-off-end N {k} {k′} {e′} {l′} {e″} xe nl x′ pu y lt (zs , eq) with Corr.row→ (Rel.corr R N) xe tt
    ... | inj₂ (() , _)
    ... | inj₁ ((_ , yφ , _) , _) = go zs eq
      where
        before : Rel.φ R N k ≺ l′
        before = RestAt.put-past Rs N xe tt nl x′ (pu , e″ , y) lt
        go : ∀ zs → l′ ≡ Rel.φ R N k ⊕ zs → ⊥
        go []      e = ≺-irrefl {Rel.φ R N k} (subst (Rel.φ R N k ≺_) (trans e (⊕-identityʳ (Rel.φ R N k))) before)
        go (a ∷ w) e = Side.flat (core-side op) {N} yφ (subst (λ z → TR (CoreQ op N) z e″) e y)

    -- The lanes' end the scan reads is the image of the lanes' flatMap's
    -- one end, before a put past it and off it.
    cb-core-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                       → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → All (ReadPast l′ 1) (Tb.ends (Tb.rows (CB.core-hot N)))
    cb-core-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 1) (Tb.rows (CB.core-hot N)) λ m _ → go (Corr.shown← (Rel.corr R N) (CB.Last.S.Fa.row N m) tt)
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

    -- The outer's end, read by the lanes' flatMap, lies at or before the
    -- flatMap's end's image: the flatMap ends past `each`'s end, which
    -- lies one `sub` below the shared hot's.
    cb-share-end-read : ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → End N k → ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R N k
    cb-share-end-read N {k} en {es} ms = at (core-end op N (CB.img-end (endAt-E (Pd op N) en)))
      where
        at : (Σ Pos λ es₀ → (es₀ , end) ∈ Tb.rows (sh-tab N) × (es₀ ⊕ [ sub c₁ ]) ≼ Rel.φ R N k) → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R N k
        at (_ , mh , le) = subst (λ v → (v ⊕ [ sub c₁ ]) ≼ Rel.φ R N k) (sh-end-uniq N mh ms) le

    -- A put of the lanes' flatMap's past its end lies off the outer's
    -- end: one under it is the flatMap's reading of the end, which lies at
    -- or before the flatMap's end.
    cb-put-off-outer : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                     → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → ∀ {es} → (es , end) ∈ Tb.rows (sh-tab N) → ¬ es ⊑ l′
    cb-put-off-outer N {k} {e″ = e″} x en nl x′ pu y lt ms h =
      cb-share-end-read N en ms (subst (Rel.φ R N k ≺_) (cb-row-under op N y ms h)
        (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt))

    -- The closer's end lies under the outer's: it ends reading it.
    cb-close-under : ∀ N {ec} → (ec , end) ∈ Tb.rows (cl-tab N) → Σ Pos λ es → (es , end) ∈ Tb.rows (sh-tab N) × es ⊑ ec
    cb-close-under N m with cl-end-to N m
    ... | (es , ms , refl) = es , ms , ⊑-⊕ˡ es (sub (c₃ ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) ∷ ix 1 ∷ last ∷ [])

    -- The scan's read of a hot's row lies before, and apart from, the
    -- lanes' flatMap's read of it: the scan reads in its lane branch's
    -- first child, the flatMap in its second.
    read-before : ∀ es → ¬ (es ⊕ [ sub (rB 0) ]) ⊑ (es ⊕ [ sub c₁ ]) × (es ⊕ [ sub (rB 0) ]) ≺ (es ⊕ [ sub c₁ ])
    read-before es = (λ h → ≺-irrefl {c₁} (subst (_≺ c₁) (sub-inj (head-of es (sub (rB 0)) [] [] (sub c₁) [] h)) r0))
                   , subst T (sym (<ᵖ-part es [] [] (fromT r0))) tt
      where
        r0 : rB 0 ≺ c₁
        r0 = proj₂ (floor-under (ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []))
        sub-inj : ∀ {a b} → sub a ≡ sub b → a ≡ b
        sub-inj refl = refl

    -- The outer's end the scan reads lies before the lanes' flatMap's read
    -- of it, so before, and apart from, a put past the flatMap's end.
    cb-share-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                        → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → All (ReadPast l′ 0) (Tb.ends (Tb.rows (sh-tab N)))
    cb-share-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 0) (Tb.rows (sh-tab N)) λ {es} m _ →
        apart-past (proj₁ (read-before es)) (proj₂ (read-before es))
          (≺→≼ {es ⊕ [ sub c₁ ]} {l′} (≼-≺-≺ {es ⊕ [ sub c₁ ]} {Rel.φ R N k} {l′} (cb-share-end-read N en m)
            (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt)))

    -- Under a position before, and apart from, another: before and apart
    -- from it too.
    under-past : ∀ {x l z} → ¬ x ⊑ l → x ≺ l → x ⊑ z → z ≺ l × ¬ z ⊑ l
    under-past {x} {l} nx lt (zs , refl) = subst (_≺ l) (sym (⊕-ˡ x zs)) (ord-ext zs [] nx lt)
                                         , λ h → nx (⊑-trans {x} {x ⊕ zs} {l} (zs , refl) h)

    -- The closer's end the scan reads lies under the outer's end, which
    -- lies before, and off, a put past the lanes' flatMap's end.
    cb-close-end-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                        → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → All (ReadPast l′ 2) (Tb.ends (Tb.rows (cl-tab N)))
    cb-close-end-before N {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 2) (Tb.rows (cl-tab N)) λ {ec} m _ → go ec (cb-close-under N m)
      where
        go : ∀ ec → Σ Pos (λ es → (es , end) ∈ Tb.rows (sh-tab N) × es ⊑ ec) → Past l′ (ec ⊕ [ sub (rB 2) ])
        go ec (es , ms , ue) = under-past (cb-put-off-outer N x en nl x′ pu y lt ms) esl
          (⊑-trans {es} {ec} {ec ⊕ [ sub (rB 2) ]} ue ([ sub (rB 2) ] , refl))
          where
            esl : es ≺ l′
            esl = ≺-trans {es} {Rel.φ R N k} {l′}
              (≺-≼-≺ {es} {es ⊕ [ sub c₁ ]} {Rel.φ R N k} (≺-ext es []) (cb-share-end-read N en ms))
              (RestAt.put-past Rs N (endAt-E (Pd op N) en) tt nl x′ (pu , e″ , y) lt)

    -- Every branch's end the scan reads lies before, and apart from, a
    -- put of the lanes' flatMap's past its end.
    cb-ends-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l′ e″} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                   → Rel.Put R N k′ l′ → TR (CoreQ op N) l′ e″ → k ≺ k′ → All (Past l′) (CB.Last.lasts N)
    cb-ends-before N x en nl x′ pu y lt =
      ++⁺ (read-all 0 _ cl (cb-share-end-before N x en nl x′ pu y lt))
        (++⁺ (read-all 1 _ cl (cb-core-end-before N x en nl x′ pu y lt)) (read-all 2 _ cl (cb-close-end-before N x en nl x′ pu y lt)))
      where
        cl = Rel.after* R y

    -- A later put lies past the scan's end's image: the lanes' flatMap's
    -- put lies past every branch's end the scan reads.
    cb-end-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l} → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → TR (Pd op N) k′ e′
                → CB.Put′ N k′ l → k ≺ k′ → CB.φ′ N k ≺ l
    cb-end-past N {k} x en nl x′ (l′ , pu , refl , _ , y′) lt =
      subst (_≺ (l′ ⊕ [ ix 0 ])) (sym φe) (ord-ext (ix 1 ∷ ix 0 ∷ last ∷ []) (ix 0 ∷ []) (proj₂ top) (proj₁ top))
      where
        t = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ []
        cl : c₁ ≼ l′
        cl = Rel.after* R y′
        top : CB.aEnd N ≺ l′ × ¬ CB.aEnd N ⊑ l′
        top = max-all (λ z → z ≺ l′ × ¬ z ⊑ l′) (cA ⊕ [ last ]) (CB.Last.lasts N)
                (apart-past (proj₁ (floor-under t)) (proj₂ (floor-under t)) cl)
                (cb-ends-before N x en nl x′ pu y′ lt)
        φe : CB.φ′ N k ≡ CB.aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
        φe = cong (λ b → if b then CB.aEnd N ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R N k ⊕ˡ CB.tail N k) en

    -- The lanes' flatMap's images lie past the flatMap's subscription.
    qφ : ∀ {N q* k e} ⦃ _ : OkAt Sp N ⦄ → q* ≺ p* → TR (Pd op N) k e → Unpinned e → ¬ Rel.Late R N k → q* ≺ Rel.φ R N k
    qφ {N} {q* = q*} {k} lt x u nl =
      ≺-≼-≺ {q*} {p*} {Rel.φ R N k} lt (≼-trans {p*} {c₁} {Rel.φ R N k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])) (Rel.after-φ R x u nl))

    -- The lanes' flatMap's pairs are the scan's, re-emitted.
    partsTo : ∀ {N w w*} {K : Pos → Set} ⦃ _ : OkAt Sp N ⦄
            → (∀ {k e} zs zs* → TR (Pd op N) k e → End N k → ¬ Rel.Late R N k → K k → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*))
            → Parts (maps env) ρ R N w w* K → Parts (maps env) ρ R′ N w w* K
    partsTo {N} {w} {w*} ec (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (Pd op N) k e → Unpinned e → ¬ Rel.Late R N k → _ → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (CB.φ′ N k ⊕ˡ zs*)
        f₁′ {k} zs zs* x u nl kk = byEnd N k (λ v → Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (λ en → ec zs zs* x en nl kk)
          (λ _ → subst (Fair (maps env) ρ N w w* asRow (k ⊕ˡ zs)) (⊕ˡ-++ (Rel.φ R N k) (CB.tail N k) zs*) (f₁ zs (CB.tail N k ++ zs*) x u nl kk))

        f₂′ : ∀ {k e l} zs zs* → TR (Pd op N) k e → CB.Put′ N k l → _ → Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ {k} zs zs* x (l′ , pu , refl , _) kk = subst (Fair (maps env) ρ N w w* asPut (k ⊕ˡ zs)) (⊕ˡ-++ l′ (ix 0 ∷ []) zs*) (f₂ zs (ix 0 ∷ zs*) x pu kk)

    xTo : ∀ {N z z*} ⦃ _ : OkAt Sp N ⦄ → X N z z* → X′ N z z*
    xTo {N} {z} {z*} ((ec , bf) , sees) = ec , bdFair below′ (BdFair.ords bf) (BdFair.apart bf)
      where
        below′ : ∀ {y} → Own (TR (Pd op N)) (Rel.Late R N) y → ∀ l ls l* ls* → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot z z*
        below′ {y} o@(_ , x , _ , nl) l ls l* ls* = byEnd N y (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot z z*)
          (λ en → E.end-bd N bf sees x en l ls l* ls*)
          (λ _ → subst (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) v asRoot z z*) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*))
                   (BdFair.below bf o l ls (hd N y) (tl N y ++ l* ∷ ls*)))

    -- What subscribes under a row's image is seated.
    ownSeat : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ l ls l* ls*
            → Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*))
    ownSeat N {y} x un nl l ls l* ls* =
        byEnd N y (λ v → Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (λ en → E.end-seat N x en l ls l* ls*)
          (λ _ → subst (Seated (maps env) ρ N (y ⊕ˡ (l ∷ ls))) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*)) (RestAt.own-seat Rs N x un nl l ls (hd N y) (tl N y ++ l* ∷ ls*)))

    -- A HOT'S HANG CUTS THE SCAN'S ROWS AS IT CUTS EVERY SUBSCRIPTION: the
    -- rows are seated, and what they subscribe sees the hot's hangs.
    cb-watch-x : ∀ N ⦃ _ : OkAt Sp N ⦄ {X₀ : Set} (i : X₀ ∈ _) {z z*} → hang (maps env i N) z z* → X′ N z z*
    cb-watch-x N i h = wcut (seat-of lk N) i h , bdFair
      (λ (_ , x , un , nl) l ls l* ls* → watch (ownSeat N x un nl l ls l* ls*) i h) (λ F H → H i h) (λ G → hangs (beyond G) i h)

    -- The source's pins, as shown past the core, which a hot's hangs cut as
    -- they do the source's own.
    Shown : ℕ → Pos → Pos → Set
    Shown N = SrcShown (TR (Tab n s ρ p N)) (TR (Tab* n (wk ρι) s ρ*s sp* N)) (Rel.Put (Out.rel Os) N)

    shown-hung : ∀ N ⦃ _ : OkAt Sp N ⦄ {k l} → Shown N k l → Hung (maps env) N asPut k l
    shown-hung N = hung-shown env N (seat-dn [] srcZs (seat-of lk N)) (Out.rest Os) ad (λ x → Wd.inW (Wd.InvAt.world (tab-at n s uρ (lw env) ad N) x))

    -- The scan's puts are the lanes' flatMap's re-emitted, its source's
    -- pins as they were.
    putw : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g*} → CB.Mid N b* g* → CB.IC.Placed N b b* → PW (Shown N) b b* → PW (OwnPut (TR (Pd op N)) (CB.Put′ N) ∪² Shown N) b b*
    putw N {b* = b*} m (pb , pa) = pw-∪ (CB.cb-putw N m (⊑-refl b*) pb , CB.cb-putw← N pa)

    putwq : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* q q*} → CB.Mid N b* (held q*) → CB.IC.Placed N q q* → PW (Shown N) q q* → PW (OwnPut (TR (Pd op N)) (CB.Put′ N) ∪² Shown N) q q*
    putwq N m (pb , pa) = pw-∪ (CB.cb-putw N m (CB.mid-under N m) pb , CB.cb-putw← N pa)

    -- A watched hang cuts the source's pins as it does what hangs.
    shown-pw : ∀ N ⦃ _ : OkAt Sp N ⦄ {X₀ : Set} (i : X₀ ∈ _) {b b*} → hang (maps env i N) b b* → PW (Shown N) b b*
    shown-pw N i fa = (λ sp → Equivalence.to (shown-hung N sp i fa)) , (λ sp → Equivalence.from (shown-hung N sp i fa))

    -- THE SCAN'S BOUNDARIES CUT ALIKE: the lanes' flatMap's pairs as they
    -- are, a watched hot's as every subscription sees it.
    module IW (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (CB.φ′ N) (OwnPut (TR (Pd op N)) (CB.Put′ N) ∪² Shown N) (CB.cb-bd N) (CB.cb-bd* N)

    mv : ∀ N ⦃ _ : OkAt Sp N ⦄ {b b* g*} → CB.Mid N b* g* → CB.IC.Between N b b* → IW.Between N b b*
    mv N m btw r = (λ lt → proj₁ (CB.cb-moved N r m) (proj₁ (btw r) lt)) , (λ lt → proj₂ (btw r) (proj₂ (CB.cb-moved N r m) lt))

    mvq : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* q q*} → CB.Mid N b* (held q*) → CB.IC.Between N q q* → IW.Between N q q*
    mvq N m btw r = (λ lt → proj₁ (CB.cb-moved-q N r m) (proj₁ (btw r) lt)) , (λ lt → proj₂ (btw r) (proj₂ (CB.cb-moved-q N r m) lt))

    module IRX (N : ℕ) = Inter (Own (TR (Pd op N)) (Rel.Late R N)) (Rel.φ R N) (OwnPut (TR (Pd op N)) (Rel.Put R N) ∪² Shown N) (jbd op N) (jbd* op N)

    tagTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g*} → CB.Mid N b* g* → IRX.TagToX N (X N) g g* → IW.TagToX N (X′ N) g g*
    tagTo N m IRX.plain-free = IW.plain-free
    tagTo N m (IRX.both-held btw pw x) = IW.both-held (mvq N m btw) (putwq N m (pw-sub inj₁ pw) (pw-sub inj₂ pw)) (xTo x)

    tagFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {b* g g*} → CB.Mid N b* g* → IRX.TagFromX N (X N) g g* → IW.TagFromX N (X′ N) g g*
    tagFrom N m IRX.elab-free         = IW.elab-free
    tagFrom N m (IRX.both-held btw pw x) = IW.both-held (mvq N m btw) (putwq N m (pw-sub inj₁ pw) (pw-sub inj₂ pw)) (xTo x)

    hangTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {X₀ : Set} (i : X₀ ∈ _) {b* g g*} → CB.Mid N b* g* → HangTo (hang (maps env i N)) g g* → IW.TagToX N (X′ N) g g*
    hangTo N i m plain-free     = IW.plain-free
    hangTo N i m (both-held fa) = IW.both-held (mvq N m (CB.fair-btw (CB.fairC i fa))) (putwq N m (CB.hang-pw i fa) (shown-pw N i fa)) (cb-watch-x N i fa)

    hangFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {X₀ : Set} (i : X₀ ∈ _) {b* g g*} → CB.Mid N b* g* → HangFrom (hang (maps env i N)) g g* → IW.TagFromX N (X′ N) g g*
    hangFrom N i m elab-free      = IW.elab-free
    hangFrom N i m (both-held fa) = IW.both-held (mvq N m (CB.fair-btw (CB.fairC i fa))) (putwq N m (CB.hang-pw i fa) (shown-pw N i fa)) (cb-watch-x N i fa)

    bcorrX : ∀ N ⦃ _ : OkAt Sp N ⦄ → Carried (maps env) ρ p p* R′ (Out.rel Os) N
    bcorrX N = record { to = to′ ; from = from′ }
      where
        C = E.bcorr N

        to′ : ∀ {b g} → CB.cb-bd N b g → Σ Pos λ b* → Σ Tag λ g* → CB.cb-bd* N b* g* × IW.Between N b b* × IW.Placed N b b* × X′ N b b* × IW.TagToX N (X′ N) g g*
        to′ (FlatW.ownB x) = let (b* , g* , y , btw , pa , xr , tg) = IRX.BCorrX.to C x in
          b* , g* , CB.cb-keeps N (inj₁ y) , mv N (inj₁ y) btw , putw N (inj₁ y) (pw-sub inj₁ pa) (pw-sub inj₂ pa) , xTo xr , tagTo N (inj₁ y) tg
        to′ {b} {g} (FlatW.watchB e ne) = env-elim (dbd (lw env)) go e
          where
            go : ∀ {X : Set} (i : X ∈ _) → _ → Σ Pos λ b* → Σ Tag λ g* → CB.cb-bd* N b* g* × IW.Between N b b* × IW.Placed N b b* × X′ N b b* × IW.TagToX N (X′ N) g g*
            go i x =
              let (b* , g* , y , fa , tg) = hangs→ env i N (lv-of lk N) x
                  w = CB.cb-in N (env-in ιβ* i y) (CB.fairC i fa) (CB.hang-to i tg) ne
                  m = inj₂ (w , env-in ιβ* i y) in
              b* , g* , w , mv N m (CB.fair-btw (CB.fairC i fa)) , putw N m (CB.hang-pw i fa) (shown-pw N i fa) , cb-watch-x N i fa , hangTo N i m tg

        from′ : ∀ {b* g′} → CB.cb-bd* N b* g′ → Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.Placed N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
        from′ {b*} {g′} y = mid (CB.cb-only N y)
          where
           Res = Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.Placed N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
           own : jbd* op N b* g′ → Res
           own y₀ = let (b , g , x , btw , pb , xr , tf) = IRX.BCorrX.from C y₀ in
            b , g , FlatW.ownB x , mv N (inj₁ y₀) btw , putw N (inj₁ y₀) (pw-sub inj₁ pb) (pw-sub inj₂ pb) , xTo xr , tagFrom N (inj₁ y₀) tf
           watched : EnvB ιβ* N b* g′ → Res
           watched e = env-elim ιβ* go e
            where
             go : ∀ {X : Set} (i : X ∈ _) → ιβ* i N b* g′ → Σ Pos λ b → Σ Tag λ g → CB.cb-bd N b g × IW.Between N b b* × IW.Placed N b b* × X′ N b b* × IW.TagFromX N (X′ N) g g′
             go i y′ = let (b , g , x , fa , tg) = hangs← env i N (lv-of lk N) y′ in
              b , g , FlatW.watchB (env-in _ i x) (CB.cb-unended N (env-in _ i x) y e (CB.fairC i fa) (CB.hang-from i tg)) , mv N (inj₂ (y , e)) (CB.fair-btw (CB.fairC i fa))
              , putw N (inj₂ (y , e)) (CB.hang-pw i fa) (shown-pw N i fa) , cb-watch-x N i fa , hangFrom N i (inj₂ (y , e)) tg

           mid : CB.Mid N b* g′ → Res
           mid (inj₁ y₀)      = own y₀
           mid (inj₂ (_ , e)) = watched e

    comb-order : RestAt (maps env) ρ p p* R′
    comb-order = record
      { linked = λ N {k} x u nl → byEnd N k (Linked k) (λ en → E.end-linked N x en) (λ _ → linked-r* (RestAt.linked Rs N x u nl) (CB.tail N k))
      ; cuts = λ N {k} x sh → byEnd N k (AlignedAt (maps env) ρ N k) (λ en → E.end-cuts N x en) (λ _ → alignedAt-r* {Ψ = maps env} {ρ = ρ} {N = N} {q = k} (RestAt.cuts Rs N x sh) (CB.tail N k))
      ; seen = λ N {q} {q*} al′ ct qp → let A = RestAt.seen Rs N al′ ct qp in
          alike (λ {k} {e} x u nl → byEnd N k (Lvl q q* k) (λ en → E.end-seen N al′ ct qp x en)
                    (λ _ → lvl-sub* (cut A x u nl) (qφ {N} {q*} {k} {e} (proj₁ ct qp) x u nl) (CB.tail N k)))
                (λ {k} {e} {l} x pp → seenPut N al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; bcorr-env = λ N ⦃ ok ⦄ → fewer (bcorrX N ⦃ ok ⦄)
      ; apart = λ N {k} {k′} x x′ u u′ nl nl′ ne →
          byEnd N k (λ v → ¬ v ⊑ CB.φ′ N k′)
            (λ en → byEnd N k′ (λ v′ → ¬ CB.φ′ N k ⊑ v′) (λ en′ → ⊥-elim (ne (E.end-one N x en x′ en′)))
              (λ _ → proj₁ (E.end-apart N x en x′ u′ nl′ ne (CB.tail N k′))))
            (λ _ → byEnd N k′ (λ v′ → ¬ (Rel.φ R N k ⊕ˡ CB.tail N k) ⊑ v′)
              (λ en′ → proj₂ (E.end-apart N x′ en′ x u nl (λ eq → ne (sym eq)) (CB.tail N k)))
              (λ _ → apart-ext (CB.tail N k) (CB.tail N k′) (RestAt.apart Rs N x x′ u u′ nl nl′ ne) (RestAt.apart Rs N x′ x u′ u nl′ nl (λ eq → ne (sym eq)))))
      ; put-apart = λ N {k} {e} {l} {k′} x pt x′ u′ nl′ lt →
          byEnd N k′ (λ v → ¬ l ⊑ v ⊎ l ≡ v) (λ en → inj₁ (E.end-put N x pt x′ en lt)) (λ _ → putApart N x pt x′ u′ nl′ lt)
      ; put-past = putPast
      ; twin = λ N {b} {u₀} {u*} F {k} x u nl → byEnd N k (Order b u₀ u* k) (λ en → E.end-twin N F x en)
          (λ _ → ord-down {b} {u₀} {u*} {k} {Rel.φ R N k} [] (CB.tail N k) (RestAt.twin Rs N F x u nl))
      ; put-ahead = λ N F x pt → putAhead N F x pt
      ; put-twin = λ N {k} {e} {l} {k′} x nw pt x′ un nl → byEnd N k′ (Aside k l k′) (λ en → E.end-put-twin N x nw pt x′ en) (λ _ → putTwin N x nw pt x′ un nl)
      ; put-to = λ N ec F x pt lt → putTo N ec F x pt lt
      ; put-from = λ N wd ec F x pt lt → putFrom N wd ec F x pt lt
      ; pin-fair = pinFair
      ; pin-own = pinOwn
      ; fair-below = λ N {y} x un nl l ls l* ls* →
          byEnd N y (λ v → Parts (maps env) ρ R′ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (λ en → partsTo (λ _ _ x′ en′ _ kk → ⊥-elim (kk (E.end-one N x′ en′ x en))) (E.below-end N x en l ls l* ls*))
            (λ ey → partsTo (λ zs zs* x′ en′ nl′ kk → subst (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) v asRow _ _) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*)) (E.end-below N x un nl x′ en′ kk l ls (hd N y) (tl N y ++ l* ∷ ls*) zs zs*))
              (subst (λ v → Parts (maps env) ρ R N (y ⊕ˡ (l ∷ ls)) v (λ k → ¬ k ≡ y)) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*))
                (RestAt.fair-below Rs N x un nl l ls (hd N y) (tl N y ++ l* ∷ ls*))))
      ; fair-apart = λ N G → partsTo (λ zs zs* x en nl _ → E.end-fair N G x en zs zs*) (RestAt.fair-apart Rs N G)
      ; own-seat = ownSeat
      ; put-roots = putRoots }
      where
        seenPut : ∀ N ⦃ _ : OkAt Sp N ⦄ {q q*} → AlignedAt (maps env) ρ N q q* → Lvl q q* p p* → q ≺ p
                → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l × Σ _ (TR (CB.Q′ N) l) → Placed q q* k l
        seenPut N {q} {q*} al′ ct qp x ((l′ , pu , refl , e″ , y) , _) = pl-sub* (cut-put (RestAt.seen Rs N al′ ct qp) x (pu , e″ , y)) ql (ix 0 ∷ [])
          where
            ql : q* ≺ l′
            ql = ≺-≼-≺ {q*} {p*} {l′} (proj₁ ct qp) (≼-trans {p*} {c₁} {l′} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])) (Rel.after* R y))

        -- a mark against another row's image: off it where the lanes' put
        -- is, no two of whose rows lie one under the other, and on a mark
        -- where it lands on the row
        mark-on : ∀ y b → ¬ (y ⊕ [ ix 0 ]) ⊑ (y ⊕ˡ Path.tl (rB 1) b) ⊎ (y ⊕ [ ix 0 ]) ≡ (y ⊕ˡ Path.tl (rB 1) b)
        mark-on y false = inj₂ refl
        mark-on y true  = inj₁ (λ h → ix≢sub (head-of y (ix 0) [] [] (sub (rB 1)) (ix 1 ∷ ix 0 ∷ []) h))
          where
            ix≢sub : ¬ ix 0 ≡ sub (rB 1)
            ix≢sub ()

        putApart : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → CB.Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′
                 → ¬ Rel.Late R N k′ → k ≺ k′ → ¬ l ⊑ (Rel.φ R N k′ ⊕ˡ CB.tail N k′) ⊎ l ≡ (Rel.φ R N k′ ⊕ˡ CB.tail N k′)
        putApart N {k′ = k′} x (l′ , pu , refl , e″ , y) x′ u′ nl′ lt = go (RestAt.put-apart Rs N x pu x′ u′ nl′ lt)
          where
            go : ¬ l′ ⊑ Rel.φ R N k′ ⊎ l′ ≡ Rel.φ R N k′
               → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ R N k′ ⊕ˡ CB.tail N k′) ⊎ (l′ ⊕ [ ix 0 ]) ≡ (Rel.φ R N k′ ⊕ˡ CB.tail N k′)
            go (inj₂ refl) = mark-on (Rel.φ R N k′) (outAt (Pd op N) k′)
            go (inj₁ na)   = inj₁ (apart-ext (ix 0 ∷ []) (CB.tail N k′) na (off-row N x′ u′ nl′ y na))

        -- a put past a row's image as the lanes' flatMap's put past the
        -- row's
        putPast : ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast R′ N
        putPast N {k} x sh nl x′ (pt@(l′ , pu , refl , e″ , y) , _) lt =
          byEnd N k (_≺ (l′ ⊕ [ ix 0 ])) (λ en → cb-end-past N x en nl x′ pt lt) (λ _ → ord-ext (CB.tail N k) (ix 0 ∷ []) (flat-ap R (proj₂ (img-row R N x sh)) y pl) pl)
          where
            pl : Rel.φ R N k ≺ l′
            pl = RestAt.put-past Rs N x sh nl x′ (pu , e″ , y) lt

        putAhead : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l → Aside k l u u*
        putAhead N {u} {u*} F {k} x (l′ , pu , refl , _) = as-ext {k} {l′} {u} {u*} [] (ix 0 ∷ []) [] [] (RestAt.put-ahead Rs N F x pu)

        putTwin : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (Pd op N) k e → ¬ Own (TR (Pd op N)) (Rel.Late R N) k → CB.Put′ N k l → TR (Pd op N) k′ e′ → Unpinned e′
                → ¬ Rel.Late R N k′ → Aside k l k′ (Rel.φ R N k′ ⊕ˡ CB.tail N k′)
        putTwin N {k} {k′ = k′} x nw (l′ , pu , refl , _) x′ un nl = as-ext {k} {l′} {k′} {Rel.φ R N k′} [] (ix 0 ∷ []) [] (CB.tail N k′) (RestAt.put-twin Rs N x nw pu x′ un nl)

        putTo : ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z* → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l
              → k ≺ z → l ≺ z* × ¬ l ⊑ z*
        putTo N ec F x (l′ , pu , refl , _) lt = past-dn {l′} (ix 0 ∷ []) (RestAt.put-to Rs N ec F x pu lt)

        putFrom : ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ N p z → X) → EnvFrom X (maps env) ρ N z z* → Fair (maps env) ρ N p p* asRoot z z*
                → ∀ {k e l} → TR (Pd op N) k e → CB.Put′ N k l → l ≺ z* → Prior k z ⊎ X
        putFrom N {z* = z*} wd ec F x (l′ , pu , refl , _) lt = RestAt.put-from Rs N wd ec F x pu (≺-trans {l′} {l′ ⊕ [ ix 0 ]} {z*} (≺-ext l′ []) lt)

        -- past the scan's image, past the lanes' flatMap's
        img-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e p′} → TR (Pd op N) y e → ¬ Rel.Late R N y → CB.φ′ N y ≺ p′ → Rel.φ R N y ≺ p′
        img-past N {y} {p′ = p′} x nl = byEnd N y (λ v → v ≺ p′ → Rel.φ R N y ≺ p′)
          (λ en lt → ≺-trans {Rel.φ R N y} {CB.φ′ N y} {p′} (E.end-after N x en) lt)
          (λ _ → ≼-≺-≺ {Rel.φ R N y} {Rel.φ R N y ⊕ˡ CB.tail N y} {p′} (≼-ˡ (Rel.φ R N y) (CB.tail N y)))

        pinFair : ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (maps env) ρ N p p* asRow u u* → ∀ {k r l p′} → TR (Pd op N) k (pin r) → CB.Put′ N k l → TR (CB.Q′ N) l (pin p′)
                → u* ≺ p′ → u ≺ r
        pinFair N F x (l′ , pu , refl , _ , y) z lt = RestAt.pin-fair Rs N F x pu (CB.Last.pin-at N y z) lt

        pinOwn : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (Pd op N) y e → Unpinned e → ¬ Rel.Late R N y → ∀ {k r l p′} → TR (Pd op N) k (pin r) → CB.Put′ N k l
               → TR (CB.Q′ N) l (pin p′) → CB.φ′ N y ≺ p′ → y ≺ r
        pinOwn N xy un nl x (l′ , pu , refl , _ , yl) z lt = RestAt.pin-own Rs N xy un nl x pu (CB.Last.pin-at N yl z) (img-past N xy nl lt)

        putRoots : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (Pd op N) y e → Unpinned e → ¬ Rel.Late R N y → TR (Pd op N) y e′ → CB.Put′ N y m
                 → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c
                 → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*
        putRoots N {y} {m = m} x un nl x′ pt@(l′ , pu , refl , _) l ls l* ls* {r = r₀} {r*} i i* =
          byEnd N y (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot r₀ r*) (λ en → ⊥-elim (E.end-noput N x en (proj₁ (proj₂ pt))))
            (λ _ → subst (λ v → Fair (maps env) ρ N (y ⊕ˡ (l ∷ ls)) v asRoot r₀ r*) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*))
              (RestAt.put-roots Rs N x un nl x′ pu l ls (hd N y) (tl N y ++ l* ∷ ls*) i (trans (sym (inst-ˡ l′ (ix 0 ∷ []))) i*)))

    layer : Layer (maps env) ρ Sp (Pd op) (λ N → listC (3 + N) n (inner op) (ρ*c N) c₂) CB.cb-bd CB.cb-bd* p p* c₂
    layer = record { rel = R′ ; rest = comb-order }
