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
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap)
open import denotation.Position using (cascade; Pos; ix; sub; last; root; _⊕_; _≟ᵖ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part; <ᵖ-ix)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.EmissionSet using (Ev; Unpinned; pin; out; skip; end; _≺_; _≼_)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊕-identityʳ)
import denotation.Laws.Worlds as Wd
open import denotation.Laws.Reads using (row-is; capprox-reads) renaming (module Reads to EvReads)
import denotation.EmissionSet as ES
open import denotation.Laws.Modulus using (≺-≼-≺; ≼-≺-≺; ≺→≼; ≼-trans; ≺-trans; ≺-irrefl; ≺-ext)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Table)
open import quickcheck.Tabled.Exact.Base using (fromT)
open import simultaneous.TableCorr using (Side; Rel; Corr)
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.OwnRows using (Own)
open import simultaneous.TablePos using (⊕ˡ-++; asRow; asPut; asRoot; inst-ˡ; Ren; alike; cut; cut-put; Linked; linked-r*; Lvl; Order; _⊕ˡ_; ⊑-⊕ˡ; ⊕-ˡ; apart-ext; ord-ext; ord-down; Placed)
open import simultaneous.TableDen using (tab-at; Maps; Admits; Aligned; aligned-r*)
open import simultaneous.TableFair using (Seated; LinkedOn; Fair; Parts)
open import simultaneous.PosDown using (as-ext; Aside; before-lane; lvl-sub*; pl-sub*)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableEnv using (RestAt; out; EnvR; maps; lw; lw*; flat-ap; img-row; PutPast)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ; module TabRows; in-if)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.CombTab using (module Combs)
open TabRows using (endAt; endAt-E; outAt)
open import simultaneous.CombCorr using (readEnd)
open import simultaneous.CombEnd using (module CombEnd; head-of)
open import simultaneous.CombImage using (module Path)
open import simultaneous.LayerHots using (module LayerHots)
open import simultaneous.Budget using (Run; Tab)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; laneˢ; laneSrc)

-- A LAYER: a record with its order facts, paired where they share one
-- name, so a consumer meets the layer's tables and never its record.
record Layer {Γ A} (Ψ : Maps Γ) (ρ : All Table Γ) (Pt : Table A) (Qt : Table (IE A))
             (V V* : Pos → Set) (p p* c : Pos) : Set₁ where
  field
    rel  : Rel Pt Qt V V* p c
    rest : RestAt Ψ ρ p p* rel

module CombRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* using (Pd; P; Src; Lanes; srcPins; pd-keep; src-show; sp*; ρ*s; shared; Ds; ad₄; shD; Dh; Dc; core; inner; body; ρ*c; ρ*h; c₁; c₂; c₃; sh-tab; cl-tab; pd-sub; core-side; ρι⁴; ad₁)
  open Combs n f s ρ ρι ρ* env p p* ad ad* using (module CombTab)
  open CombEnd n f s ρ ρι ρ* env p p* ad ad* using (srcZs)
  open LayerHots n f s ρ ρι ρ* env p p* ad ad* using (CoreQ; sh-tr; cl-tr; sh-end-uniq; sh-past; cb-row-under; sh-read; core-end; core-off; cl-end-to)

  ----------------------------------------------------------------------
  -- THE COMBINED SCAN re-emits each value of the lanes' flatMap under its
  -- own row and marks every other one label down, so every fact about a
  -- row but the end carries down that path; the end's image is the scan's own end, past the last
  -- of its branches' ends.
  module Of (op : FlatOp) (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    module CB = CombTab op Os Ls al lk
    module E = CombEnd.Of n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk
    R = CB.R
    Rs = CB.Rs
    R′ = CB.rel′

    open CB using (cA; rB)
    open E using (End; hd; tl; byEnd; off-row)

    -- Before and apart from a position.
    Past : Pos → Pos → Set
    Past l′ z = z ≺ l′ × ¬ z ⊑ l′

    -- A branch's end, read by the scan at `rB i` after it happens, lies
    -- before and apart from a position.
    ReadPast : Pos → ℕ → Pos → Set
    ReadPast l′ i e = T (rB i <ᵖ e) → Past l′ (e ⊕ [ sub (rB i) ])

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
    cb-put-off-end : ∀ {k k′ e′ l′ e″} → TR (Pd op) k end → ¬ Rel.Late R k → TR (Pd op) k′ e′
                   → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → ¬ Rel.φ R k ⊑ l′
    cb-put-off-end {k} {k′} {e′} {l′} {e″} xe nl x′ pu y lt (zs , eq) with Corr.row→ (Rel.corr R) xe tt
    ... | inj₂ (() , _)
    ... | inj₁ ((_ , yφ , _) , _) = go zs eq
      where
        before : Rel.φ R k ≺ l′
        before = RestAt.put-past Rs xe tt nl x′ (pu , e″ , y) lt
        go : ∀ zs → l′ ≡ Rel.φ R k ⊕ zs → ⊥
        go []      e = ≺-irrefl {Rel.φ R k} (subst (Rel.φ R k ≺_) (trans e (⊕-identityʳ (Rel.φ R k))) before)
        go (a ∷ w) e = Side.flat (core-side op) yφ (subst (λ z → TR (CoreQ op) z e″) e y)

    -- The lanes' end the scan reads is the image of the lanes' flatMap's
    -- one end, before a put past it and off it.
    cb-core-end-before : ∀ {k e k′ e′ l′ e″} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                       → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → All (ReadPast l′ 1) (Tb.ends CB.core-hot)
    cb-core-end-before {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 1) CB.core-hot λ m _ → go (Corr.shown← (Rel.corr R) (CB.Last.S.Fa.row m) tt)
      where
        xe : TR (Pd op) k end
        xe = endAt-E (Pd op) en
        go : ∀ {c} → Σ Pos (λ k₀ → Σ (Ev B) λ e₀ → c ≡ Rel.φ R k₀ × TR (Pd op) k₀ e₀ × Unpinned e₀ × ¬ Rel.Late R k₀ × M e₀ end)
           → Past l′ (c ⊕ [ sub (rB 1) ])
        go (k₀ , e₀ , refl , x₀ , u₀ , _ , m₀)
          with end-uniq (tab-at n (flatMap op f s) (lw env) ad) (pd-sub {op} (subst (TR (Pd op) k₀) (end-m u₀ m₀) x₀)) (pd-sub {op} xe)
        ... | refl = ord-ext (sub (rB 1) ∷ []) [] off before
                   , λ h → off (⊑-trans {Rel.φ R k} {Rel.φ R k ⊕ [ sub (rB 1) ]} {l′} (⊑-⊕ˡ (Rel.φ R k) (sub (rB 1) ∷ [])) h)
          where
            before : Rel.φ R k ≺ l′
            before = RestAt.put-past Rs xe tt nl x′ (pu , e″ , y) lt
            off : ¬ Rel.φ R k ⊑ l′
            off = cb-put-off-end xe nl x′ pu y lt

    -- The outer's end, read by the lanes' flatMap, lies at or before the
    -- flatMap's end's image: the flatMap ends past `each`'s end, which
    -- lies one `sub` below the shared hot's.
    cb-share-end-read : ∀ {k} → End k → ∀ {es} → (es , end) ∈ sh-tab → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R k
    cb-share-end-read {k} en {es} ms = at (core-end op (CB.img-end (endAt-E (Pd op) en)))
      where
        at : (Σ Pos λ es₀ → (es₀ , end) ∈ sh-tab × (es₀ ⊕ [ sub c₁ ]) ≼ Rel.φ R k) → (es ⊕ [ sub c₁ ]) ≼ Rel.φ R k
        at (_ , mh , le) = subst (λ v → (v ⊕ [ sub c₁ ]) ≼ Rel.φ R k) (sh-end-uniq mh ms) le

    -- A put of the lanes' flatMap's past its end lies off the outer's
    -- end: one under it is the flatMap's reading of the end, which lies at
    -- or before the flatMap's end.
    cb-put-off-outer : ∀ {k e k′ e′ l′ e″} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                     → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → ∀ {es} → (es , end) ∈ sh-tab → ¬ es ⊑ l′
    cb-put-off-outer {k} {e″ = e″} x en nl x′ pu y lt ms h =
      cb-share-end-read en ms (subst (Rel.φ R k ≺_) (cb-row-under op y ms h)
        (RestAt.put-past Rs (endAt-E (Pd op) en) tt nl x′ (pu , e″ , y) lt))

    -- The closer's end lies under the outer's: it ends reading it.
    cb-close-under : ∀ {ec} → (ec , end) ∈ cl-tab → Σ Pos λ es → (es , end) ∈ sh-tab × es ⊑ ec
    cb-close-under m with cl-end-to m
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
    cb-share-end-before : ∀ {k e k′ e′ l′ e″} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                        → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → All (ReadPast l′ 0) (Tb.ends sh-tab)
    cb-share-end-before {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 0) sh-tab λ {es} m _ →
        apart-past (proj₁ (read-before es)) (proj₂ (read-before es))
          (≺→≼ {es ⊕ [ sub c₁ ]} {l′} (≼-≺-≺ {es ⊕ [ sub c₁ ]} {Rel.φ R k} {l′} (cb-share-end-read en m)
            (RestAt.put-past Rs (endAt-E (Pd op) en) tt nl x′ (pu , e″ , y) lt)))

    -- Under a position before, and apart from, another: before and apart
    -- from it too.
    under-past : ∀ {x l z} → ¬ x ⊑ l → x ≺ l → x ⊑ z → z ≺ l × ¬ z ⊑ l
    under-past {x} {l} nx lt (zs , refl) = subst (_≺ l) (sym (⊕-ˡ x zs)) (ord-ext zs [] nx lt)
                                         , λ h → nx (⊑-trans {x} {x ⊕ zs} {l} (zs , refl) h)

    -- The closer's end the scan reads lies under the outer's end, which
    -- lies before, and off, a put past the lanes' flatMap's end.
    cb-close-end-before : ∀ {k e k′ e′ l′ e″} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                        → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → All (ReadPast l′ 2) (Tb.ends cl-tab)
    cb-close-end-before {k} {k′ = k′} {e′} {l′} {e″} x en nl x′ pu y lt =
      all-ends (ReadPast l′ 2) cl-tab λ {ec} m _ → go ec (cb-close-under m)
      where
        go : ∀ ec → Σ Pos (λ es → (es , end) ∈ sh-tab × es ⊑ ec) → Past l′ (ec ⊕ [ sub (rB 2) ])
        go ec (es , ms , ue) = under-past (cb-put-off-outer x en nl x′ pu y lt ms) esl
          (⊑-trans {es} {ec} {ec ⊕ [ sub (rB 2) ]} ue ([ sub (rB 2) ] , refl))
          where
            esl : es ≺ l′
            esl = ≺-trans {es} {Rel.φ R k} {l′}
              (≺-≼-≺ {es} {es ⊕ [ sub c₁ ]} {Rel.φ R k} (≺-ext es []) (cb-share-end-read en ms))
              (RestAt.put-past Rs (endAt-E (Pd op) en) tt nl x′ (pu , e″ , y) lt)

    -- Every branch's end the scan reads lies before, and apart from, a
    -- put of the lanes' flatMap's past its end.
    cb-ends-before : ∀ {k e k′ e′ l′ e″} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                   → Rel.Put R k′ l′ → TR (CoreQ op) l′ e″ → k ≺ k′ → All (Past l′) CB.Last.lasts
    cb-ends-before x en nl x′ pu y lt =
      ++⁺ (read-all 0 _ cl (cb-share-end-before x en nl x′ pu y lt))
        (++⁺ (read-all 1 _ cl (cb-core-end-before x en nl x′ pu y lt)) (read-all 2 _ cl (cb-close-end-before x en nl x′ pu y lt)))
      where
        cl = Rel.after* R y

    -- A later put lies past the scan's end's image: the lanes' flatMap's
    -- put lies past every branch's end the scan reads.
    cb-end-past : ∀ {k e k′ e′ l} → TR (Pd op) k e → End k → ¬ Rel.Late R k → TR (Pd op) k′ e′
                → CB.Put′ k′ l → k ≺ k′ → CB.φ′ k ≺ l
    cb-end-past {k} x en nl x′ (l′ , pu , refl , _ , y′) lt =
      subst (_≺ (l′ ⊕ [ ix 0 ])) (sym φe) (ord-ext (ix 1 ∷ ix 0 ∷ last ∷ []) (ix 0 ∷ []) (proj₂ top) (proj₁ top))
      where
        t = ix 1 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ []
        cl : c₁ ≼ l′
        cl = Rel.after* R y′
        top : CB.aEnd ≺ l′ × ¬ CB.aEnd ⊑ l′
        top = max-all (λ z → z ≺ l′ × ¬ z ⊑ l′) (cA ⊕ [ last ]) CB.Last.lasts
                (apart-past (proj₁ (floor-under t)) (proj₂ (floor-under t)) cl)
                (cb-ends-before x en nl x′ pu y′ lt)
        φe : CB.φ′ k ≡ CB.aEnd ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ [])
        φe = cong (λ b → if b then CB.aEnd ⊕ˡ (ix 1 ∷ ix 0 ∷ last ∷ []) else Rel.φ R k ⊕ˡ CB.tail k) en

    -- The lanes' flatMap's images lie past the flatMap's subscription.
    qφ : ∀ {q* k e} → q* ≺ p* → TR (Pd op) k e → Unpinned e → ¬ Rel.Late R k → q* ≺ Rel.φ R k
    qφ {q* = q*} {k} lt x u nl =
      ≺-≼-≺ {q*} {p*} {Rel.φ R k} lt (≼-trans {p*} {c₁} {Rel.φ R k} (≼-ˡ p* (ix 0 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])) (Rel.after-φ R x u nl))

    -- The lanes' flatMap's pairs are the scan's, re-emitted.
    partsTo : ∀ {w w*} {K : Pos → Set}
            → (∀ {k e} zs zs* → TR (Pd op) k e → End k → ¬ Rel.Late R k → K k → Fair (maps env) ρ w w* asRow (k ⊕ˡ zs) (CB.φ′ k ⊕ˡ zs*))
            → Parts (maps env) ρ R w w* K → Parts (maps env) ρ R′ w w* K
    partsTo {w} {w*} ec (f₁ , f₂) = f₁′ , f₂′
      where
        f₁′ : ∀ {k e} zs zs* → TR (Pd op) k e → Unpinned e → ¬ Rel.Late R k → _ → Fair (maps env) ρ w w* asRow (k ⊕ˡ zs) (CB.φ′ k ⊕ˡ zs*)
        f₁′ {k} zs zs* x u nl kk = byEnd k (λ v → Fair (maps env) ρ w w* asRow (k ⊕ˡ zs) (v ⊕ˡ zs*)) (λ en → ec zs zs* x en nl kk)
          (λ _ → subst (Fair (maps env) ρ w w* asRow (k ⊕ˡ zs)) (⊕ˡ-++ (Rel.φ R k) (CB.tail k) zs*) (f₁ zs (CB.tail k ++ zs*) x u nl kk))

        f₂′ : ∀ {k e l} zs zs* → TR (Pd op) k e → CB.Put′ k l → _ → Fair (maps env) ρ w w* asPut (k ⊕ˡ zs) (l ⊕ˡ zs*)
        f₂′ {k} zs zs* x (l′ , pu , refl , _) kk = subst (Fair (maps env) ρ w w* asPut (k ⊕ˡ zs)) (⊕ˡ-++ l′ (ix 0 ∷ []) zs*) (f₂ zs (ix 0 ∷ zs*) x pu kk)

    -- What subscribes under a row's image is seated.
    ownSeat : ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Rel.Late R y → ∀ l ls l* ls*
            → Seated (maps env) ρ (y ⊕ˡ (l ∷ ls)) (CB.φ′ y ⊕ˡ (l* ∷ ls*))
    ownSeat {y} x un nl l ls l* ls* =
        byEnd y (λ v → Seated (maps env) ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*))) (λ en → E.end-seat x en l ls l* ls*)
          (λ _ → subst (Seated (maps env) ρ (y ⊕ˡ (l ∷ ls))) (⊕ˡ-++ (Rel.φ R y) (CB.tail y) (l* ∷ ls*)) (RestAt.own-seat Rs x un nl l ls (hd y) (tl y ++ l* ∷ ls*)))

    comb-order : RestAt (maps env) ρ p p* R′
    comb-order = record
      { linked = λ {k} x u nl → byEnd k (Linked k) (λ en → E.end-linked x en) (λ _ → linked-r* (RestAt.linked Rs x u nl) (CB.tail k))
      ; cuts = λ {k} x sh → byEnd k (Aligned (maps env) ρ k) (λ en → E.end-cuts x en) (λ _ → aligned-r* {Ψ = maps env} {ρ = ρ} {q = k} (RestAt.cuts Rs x sh) (CB.tail k))
      ; seen = λ {q} {q*} al′ ct qp → let A = RestAt.seen Rs al′ ct qp in
          alike (λ {k} {e} x u nl → byEnd k (Lvl q q* k) (λ en → E.end-seen al′ ct qp x en)
                    (λ _ → lvl-sub* (cut A x u nl) (qφ {q*} {k} {e} (proj₁ ct qp) x u nl) (CB.tail k)))
                (λ {k} {e} {l} x pp → seenPut al′ ct qp x pp)
                (λ {k} {_} {v} {ys} x eq → ⊥-elim (before-lane {p = p} {k = k} {v = v} {ys = ys} qp (Rel.after R′ x) eq))
      ; apart = λ {k} {k′} x x′ u u′ nl nl′ ne →
          byEnd k (λ v → ¬ v ⊑ CB.φ′ k′)
            (λ en → byEnd k′ (λ v′ → ¬ CB.φ′ k ⊑ v′) (λ en′ → ⊥-elim (ne (E.end-one x en x′ en′)))
              (λ _ → proj₁ (E.end-apart x en x′ u′ nl′ ne (CB.tail k′))))
            (λ _ → byEnd k′ (λ v′ → ¬ (Rel.φ R k ⊕ˡ CB.tail k) ⊑ v′)
              (λ en′ → proj₂ (E.end-apart x′ en′ x u nl (λ eq → ne (sym eq)) (CB.tail k)))
              (λ _ → apart-ext (CB.tail k) (CB.tail k′) (RestAt.apart Rs x x′ u u′ nl nl′ ne) (RestAt.apart Rs x′ x u′ u nl′ nl (λ eq → ne (sym eq)))))
      ; put-apart = λ {k} {e} {l} {k′} x pt x′ u′ nl′ lt →
          byEnd k′ (λ v → ¬ l ⊑ v ⊎ l ≡ v) (λ en → inj₁ (E.end-put x pt x′ en lt)) (λ _ → putApart x pt x′ u′ nl′ lt)
      ; put-past = putPast
      ; twin = λ {b} {u₀} {u*} F {k} x u nl → byEnd k (Order b u₀ u* k) (λ en → E.end-twin F x en)
          (λ _ → ord-down {b} {u₀} {u*} {k} {Rel.φ R k} [] (CB.tail k) (RestAt.twin Rs F x u nl))
      ; put-ahead = λ F x pt → putAhead F x pt
      ; put-twin = λ {k} {e} {l} {k′} x nw pt x′ un nl → byEnd k′ (Aside k l k′) (λ en → E.end-put-twin x nw pt x′ en) (λ _ → putTwin x nw pt x′ un nl)
      ; pin-fair = pinFair
      ; pin-own = pinOwn
      ; fair-below = λ {y} x un nl l ls l* ls* →
          byEnd y (λ v → Parts (maps env) ρ R′ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)) (λ en → partsTo (λ _ _ x′ en′ _ kk → ⊥-elim (kk (E.end-one x′ en′ x en))) (E.below-end x en l ls l* ls*))
            (λ ey → partsTo (λ zs zs* x′ en′ nl′ kk → subst (λ v → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) v asRow _ _) (⊕ˡ-++ (Rel.φ R y) (CB.tail y) (l* ∷ ls*)) (E.end-below x un nl x′ en′ kk l ls (hd y) (tl y ++ l* ∷ ls*) zs zs*))
              (subst (λ v → Parts (maps env) ρ R (y ⊕ˡ (l ∷ ls)) v (λ k → ¬ k ≡ y)) (⊕ˡ-++ (Rel.φ R y) (CB.tail y) (l* ∷ ls*))
                (RestAt.fair-below Rs x un nl l ls (hd y) (tl y ++ l* ∷ ls*))))
      ; fair-apart = λ G → partsTo (λ zs zs* x en nl _ → E.end-fair G x en zs zs*) (RestAt.fair-apart Rs G)
      ; own-seat = ownSeat
      ; put-roots = putRoots }
      where
        seenPut : ∀ {q q*} → Aligned (maps env) ρ q q* → Lvl q q* p p* → q ≺ p
                → ∀ {k e l} → TR (Pd op) k e → CB.Put′ k l × Σ _ (TR CB.Q′ l) → Placed q q* k l
        seenPut {q} {q*} al′ ct qp x ((l′ , pu , refl , e″ , y) , _) = pl-sub* (cut-put (RestAt.seen Rs al′ ct qp) x (pu , e″ , y)) ql (ix 0 ∷ [])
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

        putApart : ∀ {k e l k′ e′} → TR (Pd op) k e → CB.Put′ k l → TR (Pd op) k′ e′ → Unpinned e′
                 → ¬ Rel.Late R k′ → k ≺ k′ → ¬ l ⊑ (Rel.φ R k′ ⊕ˡ CB.tail k′) ⊎ l ≡ (Rel.φ R k′ ⊕ˡ CB.tail k′)
        putApart {k′ = k′} x (l′ , pu , refl , e″ , y) x′ u′ nl′ lt = go (RestAt.put-apart Rs x pu x′ u′ nl′ lt)
          where
            go : ¬ l′ ⊑ Rel.φ R k′ ⊎ l′ ≡ Rel.φ R k′
               → ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ R k′ ⊕ˡ CB.tail k′) ⊎ (l′ ⊕ [ ix 0 ]) ≡ (Rel.φ R k′ ⊕ˡ CB.tail k′)
            go (inj₂ refl) = mark-on (Rel.φ R k′) (outAt (Pd op) k′)
            go (inj₁ na)   = inj₁ (apart-ext (ix 0 ∷ []) (CB.tail k′) na (off-row x′ u′ nl′ y na))

        -- a put past a row's image as the lanes' flatMap's put past the
        -- row's
        putPast : PutPast R′
        putPast {k} x sh nl x′ (pt@(l′ , pu , refl , e″ , y) , _) lt =
          byEnd k (_≺ (l′ ⊕ [ ix 0 ])) (λ en → cb-end-past x en nl x′ pt lt) (λ _ → ord-ext (CB.tail k) (ix 0 ∷ []) (flat-ap R (proj₂ (img-row R x sh)) y pl) pl)
          where
            pl : Rel.φ R k ≺ l′
            pl = RestAt.put-past Rs x sh nl x′ (pu , e″ , y) lt

        putAhead : ∀ {u u*} → Fair (maps env) ρ p p* asRow u u* → ∀ {k e l} → TR (Pd op) k e → CB.Put′ k l → Aside k l u u*
        putAhead {u} {u*} F {k} x (l′ , pu , refl , _) = as-ext {k} {l′} {u} {u*} [] (ix 0 ∷ []) [] [] (RestAt.put-ahead Rs F x pu)

        putTwin : ∀ {k e l k′ e′} → TR (Pd op) k e → ¬ Own (TR (Pd op)) (Rel.Late R) k → CB.Put′ k l → TR (Pd op) k′ e′ → Unpinned e′
                → ¬ Rel.Late R k′ → Aside k l k′ (Rel.φ R k′ ⊕ˡ CB.tail k′)
        putTwin {k} {k′ = k′} x nw (l′ , pu , refl , _) x′ un nl = as-ext {k} {l′} {k′} {Rel.φ R k′} [] (ix 0 ∷ []) [] (CB.tail k′) (RestAt.put-twin Rs x nw pu x′ un nl)

        -- past the scan's image, past the lanes' flatMap's
        img-past : ∀ {y e p′} → TR (Pd op) y e → ¬ Rel.Late R y → CB.φ′ y ≺ p′ → Rel.φ R y ≺ p′
        img-past {y} {p′ = p′} x nl = byEnd y (λ v → v ≺ p′ → Rel.φ R y ≺ p′)
          (λ en lt → ≺-trans {Rel.φ R y} {CB.φ′ y} {p′} (E.end-after x en) lt)
          (λ _ → ≼-≺-≺ {Rel.φ R y} {Rel.φ R y ⊕ˡ CB.tail y} {p′} (≼-ˡ (Rel.φ R y) (CB.tail y)))

        pinFair : ∀ {u u*} → Fair (maps env) ρ p p* asRow u u* → ∀ {k r l p′} → TR (Pd op) k (pin r) → CB.Put′ k l → TR CB.Q′ l (pin p′)
                → u* ≺ p′ → u ≺ r
        pinFair F x (l′ , pu , refl , _ , y) z lt = RestAt.pin-fair Rs F x pu (CB.Last.pin-at y z) lt

        pinOwn : ∀ {y e} → TR (Pd op) y e → Unpinned e → ¬ Rel.Late R y → ∀ {k r l p′} → TR (Pd op) k (pin r) → CB.Put′ k l
               → TR CB.Q′ l (pin p′) → CB.φ′ y ≺ p′ → y ≺ r
        pinOwn xy un nl x (l′ , pu , refl , _ , yl) z lt = RestAt.pin-own Rs xy un nl x pu (CB.Last.pin-at yl z) (img-past xy nl lt)

        putRoots : ∀ {y e e′ m} → TR (Pd op) y e → Unpinned e → ¬ Rel.Late R y → TR (Pd op) y e′ → CB.Put′ y m
                 → ∀ l ls l* ls* → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c
                 → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) (CB.φ′ y ⊕ˡ (l* ∷ ls*)) asRoot r r*
        putRoots {y} {m = m} x un nl x′ pt@(l′ , pu , refl , _) l ls l* ls* {r = r₀} {r*} i i* =
          byEnd y (λ v → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asRoot r₀ r*) (λ en → ⊥-elim (E.end-noput x en (proj₁ (proj₂ pt))))
            (λ _ → subst (λ v → Fair (maps env) ρ (y ⊕ˡ (l ∷ ls)) v asRoot r₀ r*) (⊕ˡ-++ (Rel.φ R y) (CB.tail y) (l* ∷ ls*))
              (RestAt.put-roots Rs x un nl x′ pu l ls (hd y) (tl y ++ l* ∷ ls*) i (trans (sym (inst-ˡ l′ (ix 0 ∷ []))) i*)))

    layer : Layer (maps env) ρ (Pd op) (Tab n (inner op) ρ*c c₂) (Run n (flatMap op f s) ρ p) (Run n (inner op) ρ*c c₂) p p* c₂
    layer = record { rel = R′ ; rest = comb-order }
