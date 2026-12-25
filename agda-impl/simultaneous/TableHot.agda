{-# OPTIONS --guardedness #-}

-- THE CONNECT'S HOT: the source listed under the connect's second label,
-- its two hots listed off it, the map a body reads them by, and a
-- reader's record of each.
--
-- The plain reader rejoins each hot row past its subscription one label
-- down (`Tb.rejoin`), a pin as a skip.  The elaborated reader reads the
-- annotated hot (`annotate`): each emit of the elaborated source is a
-- value of the annotated hot one label under the annotation's reader
-- (`reader*`), rejoined one label under the reader's subscription, and
-- emitted at `emitAt` of that row by `each₂`; a skip stays a skip.  So a
-- row's image is its hot row's source image carried through both labels
-- and, if the elaborated source emits there, to its emit (`imgAt`).
--
-- A hot pin's skip, and a skip of a source row late for the source, is
-- late for the reader: it has no image, only the source's late
-- placement carried the same way.
module simultaneous.TableHot where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import Function using (Equivalence; mk⇔)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; inside; ix; sub; last; cascade; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.Laws.BoundedInv using (end-uniq)
open import Data.Bool.Properties using (T-≡)
open import denotation.EmissionSet using (Ev; out; skip; end; Unpinned; pin; _≺_; _≼_; Rejoin; enter)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext; ≺-≼-≺; ≼-≺-≺; ≺-trans; ≺-irrefl; ≼-refl; ≺-absurd; ≼-or-≻; ≼-split)
open import denotation.Laws.Count using (child)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-inside; inside-⊑; ⊑-≼; here; ⊑-snoc; ⊕-identityʳ; ⊕-assoc; ⊕-injʳ)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; ends; rows)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (proper-exact)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (listC-ok; listC-exact; UncutEnv; connected-is)
open import simultaneous.TableCorr using (Rel; Stable; stable-sub; OkAt; across-of; steady-of; Same; same; φ≡; nl→; lt→; put→; Corr; keys; in-keys; nl-ev)
open import simultaneous.TableKit using (Rows; TR; Got)
open import simultaneous.ListTR using (tr-at)
open import simultaneous.Horizon using (Tag; held; not-T; T-not; module Cuts; module RejoinB; bounded-≃; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonConn using (Mark)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut; Btw; PB; PA)
open import denotation.Up using (up; up-⊕)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TablePos using (≺-ˡ; asRow; asRoot; Ren; HotMap; hotMap; π; Tab; Tab*; got-ok; pin-ok; after-ok;
  pin-after-ok; _⊕ˡ_; ⊑-⊕ˡ; Linked; Lvl; cut; Alike; shownᵇ; cut-put; Order; Ahead; Twin;
  Placed; alike; alike-l; alike-r*; lane-snoc; inst-ˡ; ord-ext; twin-ext; lt-up; ord-back; ⊕-ˡ;
  ψ; ⊑-cmp; apart-ext)
open import simultaneous.TableDen using (Aligned; AlignedAt; Maps; HotD; hbd; hev; den; Admits; HotsAll; den-ex; den-cons; dbd; tab-func; tab-flat; tab-at; admits-ix; admits-step; row-free)
open import simultaneous.TableFair using (EnvCut; lv-of; LinkedOn; BdFair; Fair; Good; Parts; Seated)
open import simultaneous.TableEnv using (Heard; relMap; Rest; Out; out; SameBd; same-bd; HotR; EnvR; maps; lw; lw*; unended; EnvTo; EnvFrom; World; PutPast; rel-twin; rel-pre; RestAt; flat-ap)
open import simultaneous.TreeBounded using (listHot; tree-bounded; admits-body; listHot-u)
open import simultaneous.HorizonTree using (bd; bdP; _∷ᵇ_; BdEnv)
open import simultaneous.ElabUndone using (env-ext; EnvU)
open import simultaneous.TableFlat using (if-≡; in-if; module TabRows)
open import simultaneous.TableRows using (proper⊆; RjRow; rejoin-inv; unpin)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.LaneEnd using (corr-end)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)
open JoinBd using (outerB; laneB; laneH)
open ConnBd using (bodyB; burstB; echoB; keptB)

-- An annotation hangs where its source does: its body reads the
-- source's hot, then a list.
annotate-bd : ∀ n {Γ A} (s : Obs Timeline Γ (IE A)) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g}
            → bd n (annotate s) ρ uρ β p N b g → Σ Tag λ g₀ → bd n s ρ uρ β (p ⊕ [ ix 1 ]) N b g₀
annotate-bd n s ρ uρ β p (bodyB (outerB ()))
annotate-bd n s ρ uρ β p (bodyB (laneB {a = true} _ _ (_ , _ , _ , y) _))      = _ , y
annotate-bd n s ρ uρ β p (bodyB (laneB {a = false} _ _ (_ , _ , _ , ()) _))
annotate-bd n s ρ uρ β p (bodyB (laneH {a = true} _ _ (_ , _ , _ , y) _))      = _ , y
annotate-bd n s ρ uρ β p (bodyB (laneH {a = false} _ _ (_ , _ , _ , ()) _))
annotate-bd n s ρ uρ β p (burstB x _)  = _ , x
annotate-bd n s ρ uρ β p (echoB x _ _) = _ , x
annotate-bd n s ρ uρ β p (keptB x _ _) = _ , x

-- OUT OF ITS BURST AN ANNOTATED BOUNDARY KEEPS ITS SOURCE'S TAG: the
-- burst lies under the annotation.
annotate-tag : ∀ n {Γ A} (s : Obs Timeline Γ (IE A)) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g}
             → (x : bd n (annotate s) ρ uρ β p N b g) → T (not (inside p b)) → g ≡ proj₁ (annotate-bd n s ρ uρ β p x)
annotate-tag n s ρ uρ β p (bodyB (outerB ())) _
annotate-tag n s ρ uρ β p (bodyB (laneB {a = true} _ _ (_ , _ , _ , y) _)) _ = refl
annotate-tag n s ρ uρ β p (bodyB (laneB {a = false} _ _ (_ , _ , _ , ()) _)) _
annotate-tag n s ρ uρ β p (bodyB (laneH {a = true} _ _ (_ , _ , _ , y) _)) _ = refl
annotate-tag n s ρ uρ β p (bodyB (laneH {a = false} _ _ (_ , _ , _ , ()) _)) _
annotate-tag n s ρ uρ β p {b = b} (burstB x ins) nin =
  ⊥-elim (T-not nin (⊑-inside {p} {b} (⊑-trans {p} {p ⊕ [ ix 1 ]} {b} (⊑-snoc⁺ p) (inside-⊑ (p ⊕ [ ix 1 ]) b ins))))
annotate-tag n s ρ uρ β p (echoB x _ _) _ = refl
annotate-tag n s ρ uρ β p (keptB x _ _) _ = refl

-- A SOURCE BOUNDARY IS ANNOTATED: in the burst, held by the annotation;
-- past it, kept with its tag wherever the annotation keeps it.
annotate-to : ∀ n {Γ A} (s : Obs Timeline Γ (IE A)) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g₀}
            → bd n s ρ uρ β (p ⊕ [ ix 1 ]) N b g₀ → (T (not (inside (p ⊕ [ ix 1 ]) b)) → bd n (annotate s) ρ uρ β p N b g₀)
            → Σ Tag λ g → bd n (annotate s) ρ uρ β p N b g × (T (not (inside p b)) → g ≡ g₀)
annotate-to n s ρ uρ β p {b = b} x keep with T? (inside (p ⊕ [ ix 1 ]) b)
... | yes ins = held p , burstB x ins
              , λ nin → ⊥-elim (T-not nin (⊑-inside {p} {b} (⊑-trans {p} {p ⊕ [ ix 1 ]} {b} (⊑-snoc⁺ p) (inside-⊑ (p ⊕ [ ix 1 ]) b ins))))
... | no nin  = _ , keep (not-T nin) , λ _ → refl

-- The annotated hot rows: the elaborated source's own, rejoined under the
-- reader that the annotation's concat subscribes first.
reader* : Pos → Pos
reader* p* = p* ⊕ˡ (ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])

-- The labels from a source row's image to its annotated row: under the
-- annotation's reader, and for the source's end, past the annotation's
-- `of` to its own end.
endZs : Bool → List Label
endZs true  = ix 1 ∷ last ∷ []
endZs false = []

annZs : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Pos → List Label
annZs t p* k = sub (reader* p*) ∷ endZs (endAt t k)

-- No end at a row none ends at.
end-false : ∀ {X : Set} (t : Maybe (Tb.Listed X)) {k} → (TR t k end → ⊥) → endAt t k ≡ false
end-false t {k} ne = go (endAt t k) refl
  where
    go : ∀ b → endAt t k ≡ b → b ≡ false
    go false _  = refl
    go true  eq = ⊥-elim (ne (endAt-E t eq))

-- A HANG OF A CONNECT'S SOURCE AND ITS IMAGE'S: the source's partners,
-- as its record pairs them, cutting its rows and its puts both ways, each
-- a mark of what the hot hangs at.
record SrcHang {Γ A} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) {Sp} {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {p p*}
               (R : Rel Sp P Q p p*) (B : ℕ → Pos → Tag → Set) (N : ℕ) (z z* : Pos) : Set₁ where
  field
    ok     : OkAt Sp N
    cuts   : EnvCut Ψ ρ N z z*
    fair   : BdFair Ψ ρ N p p* (TR (P N)) (Rel.φ R N) (Rel.Late R N) z z*
    btw    : Btw (Own (TR (P N)) (Rel.Late R N)) (Rel.φ R N) z z*
    before : PB (OwnPut (TR (P N)) (Rel.Put R N)) z z*
    after  : PA (OwnPut (TR (P N)) (Rel.Put R N)) z z*
    marked : Mark (B N) z
    -- No elaborated row lies over the image.
    off*    : ∀ {l e} → TR (Q N) l e → ¬ l ⊑ z*

-- THE CONNECT'S SCOPE: the source subscribed under the connect's second
-- label, its two hots listed off it, and the maps a body reads them by.
-- The elaborated source is annotated, one label deeper.
module ConnEnv {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) where

  -- The two sources' tables, listed in full.
  σ : ℕ → Tb.Listed A
  σ N = proj₁ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))

  σ* : ℕ → Tb.Listed (AIE A)
  σ* N = proj₁ (listC-ok (3 + N) n (annotate (elab ρι s)) (uρ* N) (p* ⊕ [ ix 1 ]))

  ρ′ : ℕ → All Tb.Listed (A ∷ Γ)
  ρ′ N = hotOf (σ N) ∷ ρ N

  ρ*′ : ℕ → All Tb.Listed (AIE A ∷ Δ)
  ρ*′ N = hotOf (σ* N) ∷ ρ* N

  uρ′ : ∀ N → UncutEnv (ρ′ N)
  uρ′ N = proj₂ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , uρ N

  uρ*′ : ∀ N → UncutEnv (ρ*′ N)
  uρ*′ N = proj₂ (proj₂ (listC-ok (3 + N) n (annotate (elab ρι s)) (uρ* N) (p* ⊕ [ ix 1 ]))) , uρ* N

  -- What the new hot hangs at.
  HB : ℕ → Pos → Tag → Set
  HB = bdP n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])

  Src : (ℕ → Set) → Set₁
  Src Sp = Out n s ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- The two hots, each listed off its lawful source, opaque: a type
  -- naming them unfolded exhausts the heap.
  opaque
    hD : HotD (lw env) (λ N → hotOf (σ N))
    hD = listHot true n s uρ (lw env) p a

    hD* : HotD (lw* env) (λ N → hotOf (σ* N))
    hD* = listHot false n (annotate (elab ρι s)) uρ* (lw* env) p* a*

  D′ = den-cons hD
  D*′ = den-cons hD*

  opaque
    unfolding hD hD*
    -- The hot hangs at its source's tree's boundaries.
    hD-bd : hbd hD ≡ bdP n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])
    hD-bd = refl

    hD*-bd : hbd hD* ≡ bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])
    hD*-bd = refl

    -- The hot's rows are its source's.
    hD-row : ∀ N {h e} → hev hD N h e → enter (capprox (3 + N) n s (den (lw env) N)) (p ⊕ [ ix 1 ]) h e
    hD-row N = proj₁

    hD*-row : ∀ N {h e} → hev hD* N h e → enter (capprox (3 + N) n (annotate (elab ρι s)) (den (lw* env) N)) (p* ⊕ [ ix 1 ]) h e
    hD*-row N = proj₁

    -- The scope's boundaries: the source's tree's, then the old.
    D′-bd : (λ {X} → dbd D′ {X}) ≡ (λ {X} → (bdP n s ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ]) ∷ᵇ dbd (lw env)) {X})
    D′-bd = refl

    D*′-bd : (λ {X} → dbd D*′ {X}) ≡ (λ {X} → (bd n (annotate (elab ρι s)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ]) ∷ᵇ dbd (lw* env)) {X})
    D*′-bd = refl

    -- The body admissible where the connect is.
    body-ad : Admits D′ (p ⊕ [ ix 0 ])
    body-ad = admits-body true n s uρ (lw env) p a

    body-ad* : Admits D*′ (p* ⊕ [ ix 0 ])
    body-ad* = admits-body false n (annotate (elab ρι s)) uρ* (lw* env) p* a*

    -- No elaborated hot in scope ends a lane.
    unended′ : ∀ N → EnvU (ext ρι) (den D*′ N)
    unended′ N = env-ext (listHot-u n s uρ* (lw* env) p* a* (unended env) N) (unended env N)

  -- The source's hot maps each row to its annotated row, the end to the
  -- annotation's end; each late placement to its annotated one, one on
  -- the elaborated end to the annotation's end too; its late rows are the
  -- source's.  Only a pin or a late row is placed so.
  srcMap : ∀ {Sp} → Src Sp → ℕ → HotMap
  srcMap {Sp} Rs N = hotMap (λ k → Rel.φ (Out.rel Rs) N k ⊕ˡ annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* k)
                       (λ k l′ → Σ Pos λ l → π (relMap (Out.rel Rs) N) k l × (∀ {e} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → Unpinned e → Rel.Late (Out.rel Rs) N k)
                                            × l′ ≡ l ⊕ˡ annZs (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) N) p* l)
                       (Rel.Late (Out.rel Rs) N) (OkAt Sp N) (SrcHang (maps env) ρ (Out.rel Rs) HB N)

  Ψ′ : ∀ {Sp} → Src Sp → Maps (A ∷ Γ)
  Ψ′ Rs (here refl) = srcMap Rs
  Ψ′ Rs (there j)   = maps env j

  -- A row other than the end: imaged under the annotation's reader.
  ψ-val : ∀ {Sp} (Rs : Src Sp) N {k e} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e → ¬ e ≡ end
        → ψ (srcMap Rs N) k ≡ Rel.φ (Out.rel Rs) N k ⊕ [ sub (reader* p*) ]
  ψ-val Rs N {k} x ne =
    cong (λ c → Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (end-false (Tab n s ρ (p ⊕ [ ix 1 ]) N) (λ y → ne (Rel.func (Out.rel Rs) x y)))

  -- The end: imaged at the annotation's end.
  ψ-end : ∀ {Sp} (Rs : Src Sp) N {k} → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k end
        → ψ (srcMap Rs N) k ≡ Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ ix 1 ∷ last ∷ [])
  ψ-end Rs N {k} x = cong (λ c → Rel.φ (Out.rel Rs) N k ⊕ˡ (sub (reader* p*) ∷ endZs c)) (endAt-I (Tab n s ρ (p ⊕ [ ix 1 ]) N) x)

  -- A source row is a row of the source's table.
  src-row : ∀ N {k e} → Rows (hotOf (σ N)) k e → TR (Tab n s ρ (p ⊕ [ ix 1 ]) N) k e
  src-row N x = σ N , proj₁ (proj₂ (listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]))) , proper⊆ (ends (rows (σ N))) (rows (σ N)) x

  -- A source hot row is a hot row of its cut, which no admissible
  -- subscription's world holds.
  opaque
   unfolding hD
   hot-row : ∀ N {h e} → Rows (hotOf (σ N)) h e → HotsAll D′ h
   hot-row N {h} {e} m =
     let ok = listC-ok (3 + N) n s (uρ N) (p ⊕ [ ix 1 ]) in
     N , inj₁ (e , Exact.sound (proper-exact (listC-exact (3 + N) n s (den-ex (lw env) N) (p ⊕ [ ix 1 ]) (proj₁ (proj₂ ok))) (proj₂ (proj₂ ok))) m)

  -- The new hot, read by a body subscribed in this scope.
  HotS : ∀ {Sp} → Src Sp → Set₁
  HotS Rs = HotR (here refl) ρ′ (ext ρι) ρ*′ (Ψ′ Rs) D′ D*′

-- The first of some positions, or a default.
headOr : Pos → List Pos → Pos
headOr d []      = d
headOr d (c ∷ _) = c

private
  false≢true : ¬ (false ≡ true)
  false≢true ()

-- A rejoined row read through a reader's image: its end on the
-- elaborated reader's end or a default, any other row on its hot row's.
reader-cases : ∀ {X : Set} q (L : Tb.Listed X) (G : Pos → Set) (b : Bool) d (cs : List Pos) (img : Pos → Pos) {k e}
             → RjRow q L k e → (e ≡ end → b ≡ true) → G d → (∀ {c} → c ∈ cs → G c)
             → (∀ {h e₀} → Rows L h e₀ → q ≺ h → k ≡ h ⊕ [ sub q ] → b ≡ false → ¬ e₀ ≡ end → G (img h))
             → G (if b then headOr d cs else img (up k))
reader-cases q L G true  d []       img _ _ gd gc _ = gd
reader-cases q L G true  d (c ∷ cs) img _ _ gd gc _ = gc (here refl)
reader-cases q L G false d cs img (inj₁ (h , e₀ , m , qh , kk , ee)) eb _ _ gi =
  subst (λ z → G (img z)) (sym (trans (cong up kk) (up-⊕ h (sub q)))) (gi m qh kk refl (λ e0 → false≢true (eb (trans ee (cong unpin e0)))))
reader-cases q L G false d cs img (inj₂ (_ , _ , _ , _ , ee)) eb _ _ _ = ⊥-elim (false≢true (eb ee))

-- A READER OF THE CONNECT'S HOT, subscribed at `q` and `q*`: its rows
-- and its elaborated rows, and the map between them.
module ReaderTab {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) n′ (q q* : Pos) where
  open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a*

  -- The two readers' tables.
  P : ℕ → Maybe (Tb.Listed A)
  P = Tab n′ (connected (here refl)) ρ′ q

  Q : ℕ → Maybe (Tb.Listed (IE A))
  Q = Tab* n′ (ext ρι) (connected (here refl)) ρ*′ q*

  -- The source's record and its two tables.
  R₀ : Rel Sp₀ (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  R₀ = Out.rel Rs

  S : ℕ → Maybe (Tb.Listed A)
  S = Tab n s ρ (p ⊕ [ ix 1 ])

  S* : ℕ → Maybe (Tb.Listed (IE A))
  S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- An elaborated source row's place: under the annotation's reader,
  -- under the reader's subscription, and at its emit if it emits.
  under : Pos → Pos
  under l = l ⊕ [ sub (reader* p*) ] ⊕ [ sub q* ]

  imgAt : ℕ → Pos → Pos
  imgAt N l = if outAt (S* N) l then emitAt (under l) else under l

  -- The reader's end on the elaborated reader's end; any other row on
  -- its hot row's source image, carried under the readers.
  φᵣ : ℕ → Pos → Pos
  φᵣ N y = if endAt (P N) y then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up y))

  -- A row's late placements: its source row's, carried the same way;
  -- the reader's end is placed nowhere.
  Putᵣ : ℕ → Pos → Pos → Set
  Putᵣ N y l = (Σ _ λ e → TR (P N) y e)
             × Σ Pos λ l₀ → Rel.Put R₀ N (up y) l₀ × (Σ _ λ e′ → TR (S* N) l₀ e′) × l ≡ imgAt N l₀ × endAt (P N) y ≡ false
             × (∀ {e} → TR (S N) (up y) e → Unpinned e → Rel.Late R₀ N (up y))

  -- A row is late where its source row is a pin or late.
  Lateᵣ : ℕ → Pos → Set
  Lateᵣ N y = endAt (P N) y ≡ false × ((Σ Pos λ r → TR (S N) (up y) (pin r)) ⊎ Rel.Late R₀ N (up y))

  bkᵣ : ℕ → Pos → List Pos
  bkᵣ N _ = keys (P N)

  rd-in-bk : ∀ {N k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → k ∈ bkᵣ N (φᵣ N k)
  rd-in-bk x _ _ = in-keys x

  rd-pb-few : ∀ N l → Σ (List Pos) λ ks → ∀ {k} → Putᵣ N k l → k ∈ ks
  rd-pb-few N l = keys (P N) , λ pt → in-keys (proj₂ (proj₁ pt))

  -- One event at a position, none under another: each table is listed
  -- off its lawful emission set.
  module Gen (ad : Admits D′ q) (ad* : Admits D*′ q*) where
    rd-func : ∀ {N y e e′} → TR (P N) y e → TR (P N) y e′ → e ≡ e′
    rd-func = tab-func n′ (connected (here refl)) uρ′ D′ ad

    rd-func* : ∀ {N y e e′} → TR (Q N) y e → TR (Q N) y e′ → e ≡ e′
    rd-func* = tab-func n′ (elab (ext ρι) (connected (here refl))) uρ*′ D*′ ad*

    rd-flat : ∀ {N y e l ys e′} → TR (P N) y e → TR (P N) (y ⊕ (l ∷ ys)) e′ → ⊥
    rd-flat = tab-flat n′ (connected (here refl)) uρ′ D′ ad

    rd-flat* : ∀ {N y e l ys e′} → TR (Q N) y e → TR (Q N) (y ⊕ (l ∷ ys)) e′ → ⊥
    rd-flat* = tab-flat n′ (elab (ext ρι) (connected (here refl))) uρ*′ D*′ ad*

  rd-got : ∀ N → Got (P N)
  rd-got N = got-ok (3 + N) n′ (connected (here refl)) {ρ′ N} (uρ′ N) q

  rd-got* : ∀ N → Got (Q N)
  rd-got* N = got-ok (3 + N) n′ (elab (ext ρι) (connected (here refl))) {ρ*′ N} (uρ*′ N) q*

  rd-pin-in : ∀ {N l r} → TR (P N) l (pin r) → T (inside r l)
  rd-pin-in {N} = pin-ok (3 + N) n′ (connected (here refl)) {ρ′ N} q

  rd-pin-in* : ∀ {N l r} → TR (Q N) l (pin r) → T (inside r l)
  rd-pin-in* {N} = pin-ok (3 + N) n′ (elab (ext ρι) (connected (here refl))) {ρ*′ N} q*

  rd-after : ∀ {N k e} → TR (P N) k e → q ≼ k
  rd-after {N} = after-ok (3 + N) n′ (connected (here refl)) {ρ′ N} q

  rd-after* : ∀ {N l e} → TR (Q N) l e → q* ≼ l
  rd-after* {N} = after-ok (3 + N) n′ (elab (ext ρι) (connected (here refl))) {ρ*′ N} q*

  rd-pin-after* : ∀ {N l r} → TR (Q N) l (pin r) → q* ≼ r
  rd-pin-after* {N} = pin-after-ok (3 + N) n′ (elab (ext ρι) (connected (here refl))) {ρ*′ N} q*

  -- A reader row, read off its hot.
  rd-row : ∀ {N k e} → TR (P N) k e → RjRow q (hotOf (σ N)) k e
  rd-row {N} x = rejoin-inv q (hotOf (σ N)) (tr-at (connected-is (3 + N) n′ (here refl) q) x)

  -- A reader row off a hot row, not late: that row unpinned and not late
  -- for the source.
  rd-src : ∀ {N k h e₀} → k ≡ h ⊕ [ sub q ] → endAt (P N) k ≡ false → Rows (hotOf (σ N)) h e₀ → ¬ Lateᵣ N k
         → Unpinned e₀ × ¬ Rel.Late R₀ N h
  rd-src {N} {k} {h} {e₀} kk ek m nl = unp e₀ m , λ lt → nl (ek , inj₂ (subst (Rel.Late R₀ N) (sym uk) lt))
    where
      uk : up k ≡ h
      uk = trans (cong up kk) (up-⊕ h (sub q))

      unp : ∀ e → Rows (hotOf (σ N)) h e → Unpinned e
      unp (pin r) m′ = ⊥-elim (nl (ek , inj₁ (r , subst (λ z → TR (S N) z (pin r)) (sym uk) (src-row N m′))))
      unp (out _) _  = tt
      unp skip    _  = tt
      unp end     _  = tt

  -- A source image past the elaborated reader's subscription: carried
  -- under the readers, still past it.
  img-past : ∀ N l → q* ≺ (l ⊕ [ sub (reader* p*) ]) → q* ≼ imgAt N l
  img-past N l lt = in-if (outAt (S* N) l) (q* ≼_)
    (λ _ → ≺→≼ {q*} {emitAt (under l)} (≺-≼-≺ {q*} {under l} {emitAt (under l)} u (⊑-≼ {under l} {emitAt (under l)} (⊑-⊕ˡ (under l) (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])))))
    (λ _ → ≺→≼ {q*} {under l} u)
    where
      u : q* ≺ under l
      u = ≺-≼-≺ {q*} {l ⊕ [ sub (reader* p*) ]} {under l} lt (⊑-≼ {l ⊕ [ sub (reader* p*) ]} {under l} ([ sub q* ] , refl))

  -- The reader's image past its subscription: its end among the
  -- elaborated reader's rows, any other row's off the source's
  -- alignment with its hot row.
  rd-after-φ : ∀ {Sp} → Aligned (Ψ′ Rs) ρ′ Sp q q* → ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → q* ≼ φᵣ N k
  rd-after-φ al {N} {k} {e} x un nl =
    reader-cases q (hotOf (σ N)) (q* ≼_) (endAt (P N) k) (q* ⊕ [ last ]) (endsOf (Q N)) (λ l → imgAt N (Rel.φ R₀ N l)) (rd-row x)
      (λ ee → endAt-I (P N) (subst (TR (P N) k) ee x))
      (≺→≼ {q*} {q* ⊕ [ last ]} (≺-ext q* []))
      (λ c∈ → rd-after* (ends-tr (Q N) c∈))
      (λ {h} m qh kk ek ne → img-past N (Rel.φ R₀ N h)
         (subst (q* ≺_) (ψ-val Rs N (src-row N m) ne) (proj₁ (cut (al (here refl) N) m (proj₁ (rd-src kk ek m nl)) (proj₂ (rd-src kk ek m nl))) qh)))

  -- THE READER'S CORRESPONDENCE.
  postulate
    rd-corr : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ → Corr q q* (φᵣ N) (Putᵣ N) (Lateᵣ N) (Heard (ext ρι) ρ*′ N) (TR (P N)) (TR (Q N))

  -- The elaborated reader's boundaries: its tree's.
  rd-bd* : ℕ → Pos → Tag → Set
  rd-bd* = bd n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ (dbd D*′) q*

  -- THE READER'S HANGS: the reader's table is its hot's rejoined at the
  -- subscription, so the source's boundaries bound it (`RejoinB`), none
  -- led by the reader's late end; the elaborated reader's are its tree's.  Each partner pair cuts every
  -- hot in scope alike, the read hot as the source's own pair cuts it.
  postulate
    rd-rejoin→  : ∀ {N y e} → TR (P N) y e → Rejoin q (TR (S N)) y e
    rd-rejoin←  : ∀ {N y e} → Rejoin q (TR (S N)) y e → TR (P N) y e
    rd-apart    : ∀ {N b g} → Rel.Bd R₀ N b g → ¬ (q ⊕ [ last ]) ⊑ b
    rd-bcorr-env : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ → Inter.BCorrX (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (Rel.Bd R₀ N) (rd-bd* N)
                                      (λ z z* → EnvCut (Ψ′ Rs) ρ′ N z z* × BdFair (Ψ′ Rs) ρ′ N q q* (TR (P N)) (φᵣ N) (Lateᵣ N) z z*)
    rd-stable : Stable Sp₀ (λ N → TR (P N)) (λ N → TR (Q N)) φᵣ Putᵣ Lateᵣ (Rel.Bd R₀) rd-bd*

  rd-bounded* : Admits D*′ q* → Cuts.Bounded (λ N → TR (Q N)) rd-bd*
  rd-bounded* ad* = tree-bounded false n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ D*′ q* ad*

  rd-bcorr : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ → Inter.BCorr (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (Rel.Bd R₀ N) (rd-bd* N)
  rd-bcorr N = Inter.forget _ _ _ _ _ (rd-bcorr-env N)

  rd-bounded : Cuts.Bounded (λ N → TR (P N)) (Rel.Bd R₀)
  rd-bounded = bounded-≃ (λ {N} {y} {e} → rd-rejoin← {N} {y} {e}) (λ {N} {y} {e} → rd-rejoin→ {N} {y} {e})
    (RejoinB.bounded-j q (λ N → TR (S N)) (Rel.Bd R₀) (Cuts.settles _ _ (Rel.bounded R₀)) (λ {N} {b} {g} → rd-apart {N} {b} {g}))

  -- A reader is related where its hot's source is.
  src-ok : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ → OkAt Sp₀ N
  src-ok lk N = lv-of lk N (here refl)

  rel′ : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → Rel Sp P Q q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; Hd = Heard (ext ρι) ρ*′ ; corr = λ N → rd-corr N ⦃ src-ok lk N ⦄ ; bk = bkᵣ ; in-bk = λ x → rd-in-bk x ; pb-few = rd-pb-few
    ; func = Gen.rd-func ad ad* ; func* = Gen.rd-func* ad ad* ; flat = Gen.rd-flat ad ad* ; flat* = Gen.rd-flat* ad ad*
    ; pin-in = rd-pin-in ; pin-in* = rd-pin-in* ; got = rd-got ; got* = rd-got*
    ; after = rd-after ; after* = rd-after* ; after-φ = rd-after-φ al ; pin-after* = rd-pin-after*
    ; Bd = Rel.Bd R₀ ; Bd* = rd-bd* ; bounded = rd-bounded ; bounded* = rd-bounded* ad* ; bcorr = λ N → rd-bcorr N ⦃ src-ok lk N ⦄
    ; across = across-of (λ N → rd-bcorr N ⦃ src-ok lk N ⦄) (stable-sub (src-ok lk) rd-stable) ; steady = steady-of (stable-sub (src-ok lk) rd-stable) }

  -- An image carried under the readers: one label each side, then the
  -- emit's.
  emitZs : Bool → List Label
  emitZs b = if b then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []

  imgZs : ℕ → Pos → List Label
  imgZs N l = sub (reader* p*) ∷ sub q* ∷ emitZs (outAt (S* N) l)

  img-ˡ : ∀ N l → imgAt N l ≡ l ⊕ˡ imgZs N l
  img-ˡ N l = go (outAt (S* N) l)
    where
      go : ∀ b → (if b then emitAt (under l) else under l) ≡ l ⊕ˡ (sub (reader* p*) ∷ sub q* ∷ emitZs b)
      go true  = refl
      go false = refl

  sh-un : ∀ (e₀ : Ev A) → T (shownᵇ (unpin e₀)) → T (shownᵇ e₀)
  sh-un (out _) t = t
  sh-un end     t = t
  sh-un skip    ()
  sh-un (pin _) ()

  sh-unp : ∀ (e₀ : Ev A) → T (shownᵇ e₀) → Unpinned e₀
  sh-unp (out _) _ = tt
  sh-unp end     _ = tt
  sh-unp skip    ()
  sh-unp (pin _) ()

  -- Ordered, timed and apart as another pair: cut alike with it.
  lvl-twin : ∀ {u u* y y*} → Twin u u* y y* → Lvl u u* y y*
  lvl-twin (o , i , a , _ , c , d) =
    Equivalence.to o , Equivalence.from o , mk⇔ (λ e → sym (Equivalence.to i (sym e))) (λ e → sym (Equivalence.from i (sym e))) , a , c , (λ u → ⊥-elim (d u))

  -- A SOURCE ROW IS NO OLDER HOT'S: it lies in the source's world, which
  -- holds no hot row in scope.
  hot-src-fresh : ∀ N {X} (j : X ∈ Γ) {h e k e′} → Rows (hotOf (σ N)) h e → Rows (lookup (ρ N) j) k e′ → ¬ h ≡ k
  hot-src-fresh N j {h} m r eq = row-free n s uρ (lw env) (admits-step (lw env) a) N (src-row N m) j r (subst (h ⊑_) eq (⊑-refl h))

  -- A READER'S SHOWN VALUE ROW CUTS EVERY HOT AS ITS HOT ROW: an old hot
  -- as the source's row does (its `cuts`), one label down each side;
  -- its own hot's rows as the source orders their images against the
  -- row's (`rel-twin`), its hot row itself above it on both sides; and a
  -- put of the source's as the source places it past the row's image
  -- (`put-past`), both elaborated rows, so neither over the other.
  module CutVal N ⦃ ok : OkAt Sp₀ N ⦄ {h₀ e₀} (m₀ : Rows (hotOf (σ N)) h₀ e₀) (sh₀ : T (shownᵇ e₀)) where
    RS = Out.rest Rs
    x₀ = src-row N m₀
    φ₀ = Rel.φ R₀ N h₀
    ψ₀ = φ₀ ⊕ [ sub (reader* p*) ]
    E  = emitZs (outAt (S* N) φ₀)
    u  = h₀ ⊕ [ sub q ]
    u* = φ₀ ⊕ˡ imgZs N φ₀

    un₀ : Unpinned e₀
    un₀ = sh-unp e₀ sh₀

    nl₀ : ¬ Rel.Late R₀ N h₀
    nl₀ = nl-ev (Rel.corr R₀ N) x₀ (λ eq → subst (λ z → T (shownᵇ z)) eq sh₀)

    img₀ : Σ _ λ e₁ → TR (S* N) φ₀ e₁
    img₀ with Corr.row→ (Rel.corr R₀ N) x₀ un₀
    ... | inj₁ ((e₁ , y₁ , _) , _) = e₁ , y₁
    ... | inj₂ (eq , _)            = ⊥-elim (subst (λ z → T (shownᵇ z)) eq sh₀)

    -- an elaborated row under the row's image is the image
    pre* : ∀ {l e′} → TR (S* N) l e′ → φ₀ ⊑ l → l ≡ φ₀
    pre* y ([] , eq)    = trans eq (⊕-identityʳ φ₀)
    pre* y (_ ∷ _ , refl) = ⊥-elim (Rel.flat* R₀ (proj₂ img₀) y)

    self : Lvl u u* h₀ ψ₀
    self = (λ lt → ⊥-elim (lt-up {u} {h₀} lt ([ sub q ] , refl)))
         , (λ lt → ⊥-elim (lt-up {u*} {ψ₀} lt (⊑-⊕ˡ ψ₀ (sub q* ∷ E))))
         , mk⇔ (λ _ → trans (inst-ˡ φ₀ (sub (reader* p*) ∷ [])) (sym (inst-ˡ φ₀ (imgZs N φ₀)))) (λ _ → sym (inst-ˡ h₀ (sub q ∷ [])))
         , lt-up {h₀} {u} (≺-ext h₀ [])
         , lt-up {ψ₀} {u*} (≺-ˡ ψ₀ (sub q*) E)
         , (λ _ → ⊑-snoc⁺ h₀)

    cut′ : ¬ e₀ ≡ end → ∀ {h e} → Rows (hotOf (σ N)) h e → Unpinned e → ¬ Rel.Late R₀ N h → Lvl u u* h (ψ (srcMap Rs N) h)
    cut′ ne₀ {h} m un nl with h ≟ᵖ h₀
    ... | yes refl = subst (Lvl u u* h₀) (sym (ψ-val Rs N x₀ ne₀)) self
    ... | no ne    = lvl-twin (twin-ext (sub q ∷ []) (imgZs N φ₀) [] (annZs (Tab n s ρ (p ⊕ [ ix 1 ]) N) p* h)
                       (rel-twin RS N x₀ (src-row N m) un₀ un nl₀ nl (λ eq → ne (sym eq))))

    nu : ∀ {h e} → Rows (hotOf (σ N)) h e → ¬ u ⊑ h
    nu {h} m le with h ≟ᵖ h₀
    ... | yes refl = lt-up {h₀} {u} (≺-ext h₀ []) le
    ... | no ne    = rel-pre R₀ x₀ (src-row N m) (λ eq → ne (sym eq)) (⊑-trans {h₀} {u} {h} ([ sub q ] , refl) le)

    -- not over its own annotated row, nor over its annotation's end: the
    -- reader's label there is another
    nu₀ : ∀ b → ¬ u* ⊑ (ψ₀ ⊕ˡ endZs b)
    nu₀ false le = lt-up {ψ₀} {u*} (≺-ˡ ψ₀ (sub q*) E) le
    nu₀ true  le = apart-ext {ψ₀ ⊕ [ sub q* ]} {ψ₀ ⊕ [ ix 1 ]} E (last ∷ []) (λ u → nos (⊑-snoc ψ₀ u)) (λ u → noi (⊑-snoc ψ₀ u)) le
      where
        nos : (ψ₀ ⊕ [ sub q* ]) ⊑ ψ₀ ⊎ ψ₀ ⊕ [ sub q* ] ≡ ψ₀ ⊕ [ ix 1 ] → ⊥
        nos (inj₁ u) = lt-up {ψ₀} {ψ₀ ⊕ [ sub q* ]} (≺-ext ψ₀ []) u
        nos (inj₂ e) with ⊕-injʳ ψ₀ ψ₀ e
        ... | ()

        noi : (ψ₀ ⊕ [ ix 1 ]) ⊑ ψ₀ ⊎ ψ₀ ⊕ [ ix 1 ] ≡ ψ₀ ⊕ [ sub q* ] → ⊥
        noi (inj₁ u) = lt-up {ψ₀} {ψ₀ ⊕ [ ix 1 ]} (≺-ext ψ₀ []) u
        noi (inj₂ e) = nos (inj₂ (sym e))

    nu* : ∀ {l e′} → TR (S* N) l e′ → ¬ u* ⊑ (l ⊕ˡ annZs (S* N) p* l)
    nu* {l} y le with ⊑-cmp {φ₀} {l} {l ⊕ˡ annZs (S* N) p* l} (⊑-trans {φ₀} {u*} {l ⊕ˡ annZs (S* N) p* l} (⊑-⊕ˡ φ₀ (imgZs N φ₀)) le) (⊑-⊕ˡ l (annZs (S* N) p* l))
    ... | inj₁ a = nu₀ (endAt (S* N) l) (subst (λ z → u* ⊑ (z ⊕ˡ annZs (S* N) p* l)) (pre* y a) le)
    ... | inj₂ b = nu₀ (endAt (S* N) l) (subst (λ z → u* ⊑ (z ⊕ˡ annZs (S* N) p* l)) (sym (pre′ b)) le)
      where
        pre′ : l ⊑ φ₀ → φ₀ ≡ l
        pre′ ([] , eq)      = trans eq (⊕-identityʳ l)
        pre′ (_ ∷ _ , eq) = ⊥-elim (Rel.flat* R₀ y (subst (λ z → TR (S* N) z (proj₁ img₀)) eq (proj₂ img₀)))

    put′ : ∀ {h e l′} → Rows (hotOf (σ N)) h e → π (srcMap Rs N) h l′ → Placed u u* h l′
    put′ {h} {e} m (l , pp@(pt , _ , y) , hid , refl) =
        (λ lt → let pl = RestAt.put-past RS N x₀ sh₀ nl₀ (src-row N m) pp (≺-trans {h₀} {u} {h} (≺-ext h₀ []) lt) in
                ord-ext (imgZs N φ₀) (annZs (S* N) p* l) (λ le → ≺-irrefl {φ₀} (subst (φ₀ ≺_) (pre* y le) pl)) pl)
      , nu m , nu* y , back
      where
        zs = annZs (S* N) p* l

        -- Placed at or before the row's image, so before its lane.
        low : l ≼ φ₀ → ¬ u* ≺ (l ⊕ˡ zs)
        low le lt with ≼-split {l} {φ₀} le
        ... | inj₁ ll   = ≺-absurd {u*} {l ⊕ˡ zs} lt
              (≺-trans {l ⊕ˡ zs} {φ₀} {u*}
                (ord-ext zs [] (λ u → ≺-irrefl {l} (subst (l ≺_) (sym (pre-l u)) ll)) ll) (≺-ˡ φ₀ (sub (reader* p*)) (sub q* ∷ E)))
          where
            pre-l : l ⊑ φ₀ → l ≡ φ₀
            pre-l ([] , eq)    = sym (trans eq (⊕-identityʳ l))
            pre-l (_ ∷ _ , eq) = ⊥-elim (Rel.flat* R₀ y (subst (λ z → TR (S* N) z (proj₁ img₀)) eq (proj₂ img₀)))
        ... | inj₂ refl = own (endAt (S* N) φ₀) lt
          where
            own : ∀ b → ¬ u* ≺ (ψ₀ ⊕ˡ endZs b)
            own false h = lt-up {u*} {ψ₀} h (⊑-⊕ˡ ψ₀ (sub q* ∷ E))
            own true  h = ≺-absurd {u*} {ψ₀ ⊕ˡ (ix 1 ∷ last ∷ [])} h
              (≺-≼-≺ {ψ₀ ⊕ˡ (ix 1 ∷ last ∷ [])} {ψ₀ ⊕ [ sub q* ]} {u*}
                (subst (_≺ (ψ₀ ⊕ [ sub q* ])) (⊕-ˡ ψ₀ (ix 1 ∷ last ∷ [])) (Equivalence.from T-≡ (<ᵖ-part ψ₀ (last ∷ []) [] refl)))
                (⊑-≼ (⊑-⊕ˡ (ψ₀ ⊕ [ sub q* ]) E)))

        back : u* ≺ (l ⊕ˡ zs) → u ≺ h
        back lt with ≼-or-≻ h h₀
        ... | inj₁ le = ⊥-elim (low (put-low (≼-split {h} {h₀} le)) lt)
          where
            put-low : h ≺ h₀ ⊎ h ≡ h₀ → l ≼ φ₀
            put-low (inj₁ hl)   = before e (src-row N m)
              where
                before : ∀ e′ → TR (S N) h e′ → l ≼ φ₀
                before skip    x = Corr.put-before (Rel.corr R₀ N) x pt x₀ un₀ nl₀ hl
                before (pin _) x = Corr.pin-before (Rel.corr R₀ N) x pt x₀ un₀ nl₀ hl
                before (out _) x = ⊥-elim (nl-ev (Rel.corr R₀ N) x (λ ()) (hid x tt))
                before end     x = ⊥-elim (nl-ev (Rel.corr R₀ N) x (λ ()) (hid x tt))
            put-low (inj₂ refl) = ⊥-elim (nl₀ (hid x₀ un₀))
        ... | inj₂ gt with child (sub q) gt
        ...   | inj₁ over = ⊥-elim (rel-pre R₀ x₀ (src-row N m) (λ eq → ≺-irrefl {h₀} (subst (h₀ ≺_) (sym eq) gt)) over)
        ...   | inj₂ uh   = uh

    -- The reader's value in its own row's lane, its image in the image's.
    lane′ : ¬ e₀ ≡ end → ∀ {h e v ys} → Rows (hotOf (σ N)) h e → u ≡ h ⊕ˡ (sub v ∷ ys)
          → Σ Pos λ v* → Σ (List Label) λ ys* → u* ≡ ψ (srcMap Rs N) h ⊕ˡ (sub v* ∷ ys*)
    lane′ ne₀ {h} {e} {v} {ys} m eq with lane-snoc h₀ (sub q) {h} {v} {ys} eq
    ... | inj₁ (refl , _) = q* , E , cong (_⊕ˡ (sub q* ∷ E)) (sym (ψ-val Rs N x₀ ne₀))
    ... | inj₂ (ys′ , e′) with h ≟ᵖ h₀
    ...   | yes refl = ⊥-elim (≺-irrefl {h₀} (subst (h₀ ≺_) (sym e′) (≺-ˡ h₀ (sub v) ys′)))
    ...   | no ne    = ⊥-elim (rel-pre R₀ (src-row N m) x₀ ne (subst (h ⊑_) (sym e′) (⊑-⊕ˡ h (sub v ∷ ys′))))

    al-val : ¬ e₀ ≡ end → AlignedAt (Ψ′ Rs) ρ′ N u u*
    al-val ne₀ (here refl) = alike (cut′ ne₀) put′ (λ {h} {e} {v} {ys} → lane′ ne₀ {h} {e} {v} {ys})
    al-val _   (there j)   = alike-r* (alike-l (RestAt.cuts RS N x₀ sh₀ j) (sub q) (λ y eq _ → hot-src-fresh N j m₀ y eq)) (imgZs N φ₀)

  -- A reader's shown row not its end: a value off its hot row.
  rd-cut-row : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → RjRow q (hotOf (σ N)) k e
             → endAt (P N) k ≡ false → AlignedAt (Ψ′ Rs) ρ′ N k (imgAt N (Rel.φ R₀ N (up k)))
  rd-cut-row lk N x sh (inj₁ (h₀ , e₀ , m₀ , _ , refl , refl)) ek =
    subst (AlignedAt (Ψ′ Rs) ρ′ N (h₀ ⊕ [ sub q ]))
      (trans (sym (img-ˡ N (Rel.φ R₀ N h₀))) (cong (λ z → imgAt N (Rel.φ R₀ N z)) (sym (up-⊕ h₀ (sub q)))))
      (CutVal.al-val N ⦃ src-ok lk N ⦄ m₀ (sh-un e₀ sh)
        (λ e0 → false≢true (trans (sym ek) (endAt-I (P N) (subst (TR (P N) (h₀ ⊕ [ sub q ])) (cong unpin e0) x)))))
  rd-cut-row lk N {k} x sh (inj₂ (_ , _ , _ , _ , ee)) ek = ⊥-elim (false≢true (trans (sym ek) (endAt-I (P N) (subst (TR (P N) k) ee x))))

  -- The annotation's end below an elaborated source's end: its `of`,
  -- after the source's reader.
  annEnd : Pos → Pos
  annEnd w = (w ⊕ [ sub (reader* p*) ]) ⊕ (ix 1 ∷ last ∷ [])

  -- A subscription before the annotation's end below a row, and not over
  -- it: not over the reader's lane there, its own end before the lane.
  -- Over the lane is over the annotation's end, or is the lane, past
  -- itself.
  sub-off : ∀ l → q* ≺ annEnd l → ¬ q* ⊑ annEnd l → ¬ q* ⊑ under l
  sub-off l lt nq le = no-sub (⊑-snoc x {sub q*} le)
    where
      x = l ⊕ [ sub (reader* p*) ]
      no-sub : q* ⊑ x ⊎ q* ≡ x ⊕ [ sub q* ] → ⊥
      no-sub (inj₁ a)  = nq (⊑-trans {q*} {x} {annEnd l} a (ix 1 ∷ last ∷ [] , refl))
      no-sub (inj₂ eq) = ≺-irrefl {q*} (subst (q* ≺_) (sym eq)
        (≺-trans {q*} {annEnd l} {under l} lt (Equivalence.from T-≡ (<ᵖ-part x (last ∷ []) [] refl))))

  last-under : ∀ l → q* ≺ annEnd l → ¬ q* ⊑ annEnd l → (q* ⊕ [ last ]) ≺ under l
  last-under l lt nq = ord-ext {q*} {under l} [ last ] [] (sub-off l lt nq)
    (≺-trans {q*} {annEnd l} {under l} lt (Equivalence.from T-≡ (<ᵖ-part (l ⊕ [ sub (reader* p*) ]) (last ∷ []) [] refl)))

  -- THE READER'S ORDER FACTS: each row linked to its image; its end
  -- cutting every hot alike with the elaborated reader's; every pair
  -- before the reader cutting its rows alike; and a put past every
  -- earlier shown row's image.
  postulate
    rd-linked : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → Linked k (φᵣ N k)
    rd-cuts-end : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                → ∀ N ⦃ _ : OkAt Sp N ⦄ {k} → TR (P N) k end → AlignedAt (Ψ′ Rs) ρ′ N k (headOr (q* ⊕ [ last ]) (endsOf (Q N)))
    -- the elaborated reader ends in its own subscribe, or one label
    -- under the annotation's end past the subscription, that end under
    -- its source's end: the annotation's concat ends its `of` past the
    -- source's reader
    rd-end-src* : Admits D*′ q* → ∀ N {c} → TR (Q N) c end
                → c ≡ q* ⊕ [ last ]
                ⊎ Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]
    rd-seen   : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl u u* q q* → u ≺ q → Alike (relMap (rel′ ad ad* al lk) N) (TR (P N)) u u*

  out≢end : ∀ {X : Set} {a : X} → out a ≡ end → ⊥
  out≢end ()

  -- An end of the reader's hot: the elaborated source's end at its image,
  -- which is no emit.
  module EndRow N (ok₀ : OkAt Sp₀ N) {h} (m : Rows (hotOf (σ N)) h end) where
    φh : Pos
    φh = Rel.φ R₀ N h

    x : Pos
    x = φh ⊕ [ sub (reader* p*) ]

    nl₀ : ¬ Rel.Late R₀ N h
    nl₀ = nl-ev (Rel.corr R₀ N ⦃ ok₀ ⦄) (src-row N m) (λ ())

    ye : TR (S* N) φh end
    ye = corr-end (Rel.corr R₀ N ⦃ ok₀ ⦄) (src-row N m)

    ad₂ : Admits (lw* env) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    ad₂ = admits-ix (lw* env) 1 (admits-ix (lw* env) 1 a*)

    -- the elaborated source's end, its only one
    at-end : ∀ {w} → TR (S* N) w end → w ≡ φh
    at-end yw = end-uniq (tab-at n (elab ρι s) uρ* (lw* env) ad₂ N) yw ye

    not-out : ∀ b → outAt (S* N) φh ≡ b → b ≡ false
    not-out false _ = refl
    not-out true eq = ⊥-elim (out≢end (tab-func n (elab ρι s) uρ* (lw* env) ad₂ (proj₂ (outAt-E (S* N) eq)) ye))

    -- the source's end cut as the annotation's end
    ann-lvl : ∀ {u u*} → Lvl u u* h (ψ (srcMap Rs N) h) → Lvl u u* h (annEnd φh)
    ann-lvl = subst (Lvl _ _ h) (trans (ψ-end Rs N (src-row N m)) (sym (⊕-ˡ x (ix 1 ∷ last ∷ []))))

    img≡ : imgAt N φh ≡ x ⊕ [ sub q* ]
    img≡ = cong (λ b → if b then emitAt (x ⊕ [ sub q* ]) else x ⊕ [ sub q* ]) (not-out (outAt (S* N) φh) refl)

  -- The first of some ends, each under a bound, the default too.
  heads : ∀ {g} (G : Pos → Set g) cs → G (q* ⊕ [ last ]) → (∀ {c} → c ∈ cs → G c) → G (headOr (q* ⊕ [ last ]) cs)
  heads G []      d _ = d
  heads G (_ ∷ _) _ f = f (here refl)

  -- THE ELABORATED READER ENDS NO LATER THAN ITS SOURCE'S END READ PAST
  -- THE SUBSCRIPTION.  The annotation's end lies under the image a label
  -- before the reader's subscription's, and a reader ending in its own
  -- subscribe lies before the image, which the subscription is not over.
  rd-end-at : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
            → ∀ N ⦃ _ : OkAt Sp N ⦄ {h} → Rows (hotOf (σ N)) h end → q ≺ h → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼ imgAt N (Rel.φ R₀ N h)
  rd-end-at ad ad* al lk N {h} m qh =
    subst (headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼_) (sym img≡)
      (heads (_≼ (x ⊕ [ sub q* ])) (endsOf (Q N)) dflt (λ c∈ → ends′ (ends-tr (Q N) c∈)))
    where
      open EndRow N (src-ok lk N) m

      lv : Lvl q q* h (annEnd φh)
      lv = ann-lvl (cut (al (here refl) N) m tt nl₀)

      dflt : (q* ⊕ [ last ]) ≼ (x ⊕ [ sub q* ])
      dflt = ≺→≼ {q* ⊕ [ last ]} {x ⊕ [ sub q* ]} (last-under φh (proj₁ lv qh) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lv))))))

      before : (annEnd φh ⊕ [ sub q* ]) ≼ (x ⊕ [ sub q* ])
      before = ≺→≼ {annEnd φh ⊕ [ sub q* ]} {x ⊕ [ sub q* ]}
                 (subst (_≺ (x ⊕ [ sub q* ])) (sym (⊕-assoc x (ix 1 ∷ last ∷ []) [ sub q* ]))
                   (Equivalence.from T-≡ (<ᵖ-part x (last ∷ sub q* ∷ []) [] refl)))

      case : ∀ {c} → c ≡ q* ⊕ [ last ] ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → c ≼ (x ⊕ [ sub q* ])
      case (inj₁ eq)                = subst (_≼ (x ⊕ [ sub q* ])) (sym eq) dflt
      case (inj₂ (w , yw , _ , eq)) = subst (_≼ (x ⊕ [ sub q* ])) (sym (trans eq (cong (λ z → annEnd z ⊕ [ sub q* ]) (at-end yw)))) before

      ends′ : ∀ {c} → TR (Q N) c end → c ≼ (x ⊕ [ sub q* ])
      ends′ y = case (rd-end-src* ad* N y)

  -- A SOURCE ENDED BEFORE THE READER: the elaborated reader ends in its
  -- own subscribe, its subscription not before the annotation's end, the
  -- source's end's image.
  rd-late-end : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {h} → Rows (hotOf (σ N)) h end → ¬ q ≺ h → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≼ (q* ⊕ [ last ])
  rd-late-end ad ad* al lk N {h} m nqh =
    heads (_≼ (q* ⊕ [ last ])) (endsOf (Q N)) (≼-refl {q* ⊕ [ last ]}) (λ c∈ → ends′ (ends-tr (Q N) c∈))
    where
      open EndRow N (src-ok lk N) m

      lv : Lvl q q* h (annEnd φh)
      lv = ann-lvl (cut (al (here refl) N) m tt nl₀)

      case : ∀ {c} → c ≡ q* ⊕ [ last ] ⊎ (Σ Pos λ w → TR (S* N) w end × q* ≺ annEnd w × c ≡ annEnd w ⊕ [ sub q* ]) → c ≼ (q* ⊕ [ last ])
      case (inj₁ eq)                 = subst (_≼ (q* ⊕ [ last ])) (sym eq) (≼-refl {q* ⊕ [ last ]})
      case (inj₂ (w , yw , qc , _)) =
        ⊥-elim (nqh (proj₁ (proj₂ lv) (subst (λ z → q* ≺ annEnd z) (at-end yw) qc)))

      ends′ : ∀ {c} → TR (Q N) c end → c ≼ (q* ⊕ [ last ])
      ends′ y = case (rd-end-src* ad* N y)

  -- THE READER AS ANOTHER PART: its rows' and puts' order against a pair
  -- fair to it, and fair to a pair under or apart from it.
  postulate
    rd-img-apart  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′ → ¬ k ≡ k′
                  → ¬ φᵣ N k ⊑ φᵣ N k′
    rd-put-img    : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Putᵣ N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Lateᵣ N k′ → k ≺ k′
                  → ¬ l ⊑ φᵣ N k′ ⊎ l ≡ φᵣ N k′
    rd-twin       : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (Ψ′ Rs) ρ′ N q q* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k
                  → Order b u u* k (φᵣ N k)
    rd-put-ahead  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (Ψ′ Rs) ρ′ N q q* asRow u u* → ∀ {k e l} → ¬ u ⊑ k → TR (P N) k e → Putᵣ N k l → Ahead k l u u*
    rd-put-to     : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {z z*} → EnvTo (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l
                  → k ≺ z → l ≺ z* × ¬ l ⊑ z*
    rd-put-from   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {X z z*} → (World ρ′ N q z → X) → EnvFrom X (Ψ′ Rs) ρ′ N z z* → Fair (Ψ′ Rs) ρ′ N q q* asRoot z z* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l
                  → l ≺ z* → k ≺ z ⊎ X
    rd-fair-below : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls*
                  → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    rd-fair-apart : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Good (Ψ′ Rs) ρ′ N q q* w w* → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N w w* (λ _ → ⊤)
    rd-own-seat   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → ∀ l ls l* ls*
                  → Seated (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*))
    rd-put-roots  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e e′ m} → TR (P N) y e → Unpinned e → ¬ Lateᵣ N y → TR (P N) y e′ → Putᵣ N y m → ∀ l ls l* ls*
                  → ∀ {t c r r*} → instantOf y ≡ cascade t r c → instantOf m ≡ cascade t r* c → Fair (Ψ′ Rs) ρ′ N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) asRoot r r*

  -- A put past a value row before it: its source row's put past the
  -- value's hot row's image, both carried under the readers.
  unpin-end : ∀ (e₀ : Ev A) → unpin e₀ ≡ end → e₀ ≡ end
  unpin-end end     _ = refl
  unpin-end (out _) ()
  unpin-end skip    ()
  unpin-end (pin _) ()

  -- Two hot rows in the reader's order.
  rd-src-lt : ∀ N {h₀ e₀ h′ e′} → Rows (hotOf (σ N)) h₀ e₀ → Rows (hotOf (σ N)) h′ e′ → (h₀ ⊕ [ sub q ]) ≺ (h′ ⊕ [ sub q ]) → h₀ ≺ h′
  rd-src-lt N {h₀} {h′ = h′} m₀ m′ lt =
    ord-back [ sub q ] [ sub q ] (rel-pre R₀ (src-row N m₀) (src-row N m′) ne) (rel-pre R₀ (src-row N m′) (src-row N m₀) (λ eq → ne (sym eq))) lt
    where
      ne : ¬ h₀ ≡ h′
      ne refl = ≺-irrefl {h₀ ⊕ [ sub q ]} lt

  -- A source put past a shown hot row lies past its image, carried
  -- under the readers.
  rd-src-past : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ {h₀ e₀ h′ e′ l₀ e₁} → Rows (hotOf (σ N)) h₀ e₀ → T (shownᵇ e₀)
              → Rows (hotOf (σ N)) h′ e′ → Rel.Put R₀ N h′ l₀ → TR (S* N) l₀ e₁ → h₀ ≺ h′ → imgAt N (Rel.φ R₀ N h₀) ≺ imgAt N l₀
  rd-src-past lk N {l₀ = l₀} {e₁ = e₁} m₀ sh₀ m′ pu y₀ hh =
    subst₂ _≺_ (sym (img-ˡ N C.φ₀)) (sym (img-ˡ N l₀)) (ord-ext (imgZs N C.φ₀) (imgZs N l₀) (flat-ap R₀ (proj₂ C.img₀) y₀ pp) pp)
    where
      module C = CutVal N ⦃ src-ok lk N ⦄ m₀ sh₀
      pp : C.φ₀ ≺ l₀
      pp = RestAt.put-past (Out.rest Rs) N ⦃ src-ok lk N ⦄ C.x₀ sh₀ C.nl₀ (src-row N m′) (pu , e₁ , y₀) hh

  rd-val-past : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e k′ e′ l₀ e₁} → TR (P N) k e → T (shownᵇ e) → RjRow q (hotOf (σ N)) k e
              → endAt (P N) k ≡ false → TR (P N) k′ e′ → RjRow q (hotOf (σ N)) k′ e′ → endAt (P N) k′ ≡ false → Rel.Put R₀ N (up k′) l₀ → TR (S* N) l₀ e₁
              → k ≺ k′ → imgAt N (Rel.φ R₀ N (up k)) ≺ imgAt N l₀
  rd-val-past lk N {k} x sh (inj₂ (_ , _ , _ , _ , ee)) ek _ _ _ _ _ _ = ⊥-elim (false≢true (trans (sym ek) (endAt-I (P N) (subst (TR (P N) k) ee x))))
  rd-val-past lk N {k′ = k′} x sh (inj₁ _) ek x′ (inj₂ (_ , _ , _ , _ , ee)) ef _ _ _ =
    ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (TR (P N) k′) ee x′))))
  rd-val-past lk N {l₀ = l₀} x sh (inj₁ (h₀ , e₀ , m₀ , _ , refl , refl)) ek x′ (inj₁ (h′ , _ , m′ , _ , refl , _)) ef pu y₀ lt =
    subst (_≺ imgAt N l₀) (cong (λ z → imgAt N (Rel.φ R₀ N z)) (sym (up-⊕ h₀ (sub q))))
      (rd-src-past lk N m₀ (sh-un e₀ sh) m′ (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h′ (sub q)) pu) y₀ (rd-src-lt N m₀ m′ lt))

  -- A put past the reader's end: a source pin's past the source's end,
  -- the elaborated reader's end no later than that end's image; or, the
  -- source ended before the reader, past the subscription as its cut.
  rd-end-past : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e′ l₀ e₁} → TR (P N) k′ e′ → RjRow q (hotOf (σ N)) k end → RjRow q (hotOf (σ N)) k′ e′
              → endAt (P N) k′ ≡ false → (∀ {e} → TR (S N) (up k′) e → Unpinned e → Rel.Late R₀ N (up k′)) → Rel.Put R₀ N (up k′) l₀ → TR (S* N) l₀ e₁ → k ≺ k′ → headOr (q* ⊕ [ last ]) (endsOf (Q N)) ≺ imgAt N l₀
  rd-end-past ad ad* al lk N {k′ = k′} x′ _ (inj₂ (_ , _ , _ , _ , ee)) ef _ _ _ _ =
    ⊥-elim (false≢true (trans (sym ef) (endAt-I (P N) (subst (TR (P N) k′) ee x′))))
  rd-end-past ad ad* al lk N {l₀ = l₀} x′ (inj₁ (h₀ , e₀ , m₀ , qh , refl , ee)) (inj₁ (h′ , _ , m′ , _ , refl , _)) _ _ pu y₀ lt =
    ≼-≺-≺ {headOr (q* ⊕ [ last ]) (endsOf (Q N))} {imgAt N (Rel.φ R₀ N h₀)} {imgAt N l₀} (rd-end-at ad ad* al lk N m₁ qh)
      (rd-src-past lk N m₁ tt m′ (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h′ (sub q)) pu) y₀ (rd-src-lt N m₀ m′ lt))
    where
      m₁ : Rows (hotOf (σ N)) h₀ end
      m₁ = subst (Rows (hotOf (σ N)) h₀) (unpin-end e₀ (sym ee)) m₀
  rd-end-past ad ad* al lk N {l₀ = l₀} {e₁} x′ (inj₂ (_ , m , nqh , refl , _)) (inj₁ (h′ , _ , m′ , qh′ , refl , _)) _ hid pu y₀ lt =
    ≼-≺-≺ {headOr (q* ⊕ [ last ]) (endsOf (Q N))} {q* ⊕ [ last ]} {imgAt N l₀} (rd-late-end ad ad* al lk N m nqh)
      (≺-≼-≺ {q* ⊕ [ last ]} {under l₀} {imgAt N l₀} (at (endAt (S* N) l₀) pl)
        (subst (under l₀ ≼_) (sym (img-ˡ N l₀)) (⊑-≼ {under l₀} {under l₀ ⊕ˡ zs} (⊑-⊕ˡ (under l₀) zs))))
    where
      w = l₀ ⊕ [ sub (reader* p*) ]
      zs = emitZs (outAt (S* N) l₀)

      -- the put a row under the annotation's reader, or the source's end,
      -- so the annotation's
      at : ∀ b → Placed q q* h′ (w ⊕ˡ endZs b) → (q* ⊕ [ last ]) ≺ under l₀
      at false (to , _ , nq , _) = ≺-≼-≺ {q* ⊕ [ last ]} {w} {under l₀} (ord-ext (last ∷ []) [] nq (to qh′)) (⊑-≼ (⊑-snoc⁺ w))
      at true  (to , _ , nq , _) = last-under l₀ (subst (q* ≺_) eq (to qh′)) (subst (λ z → ¬ q* ⊑ z) eq nq)
        where eq = sym (⊕-ˡ w (ix 1 ∷ last ∷ []))

      pl : Placed q q* h′ (w ⊕ˡ endZs (endAt (S* N) l₀))
      pl = cut-put (al (here refl) N) m′ (l₀ , (subst (λ z → Rel.Put R₀ N z l₀) (up-⊕ h′ (sub q)) pu , e₁ , y₀) , (λ {e} x un → subst (Rel.Late R₀ N) (up-⊕ h′ (sub q)) (hid (subst (λ z → TR (S N) z e) (sym (up-⊕ h′ (sub q))) x) un)) , refl)

  -- A put past every earlier shown row's image: the reader's end's as
  -- the elaborated reader's end lies before it, a value's as its source.
  rd-put-past : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ → PutPast (rel′ ad ad* al lk) N
  rd-put-past ad ad* al lk N {k} x sh nl x′ ((_ , l₀ , pu , (_ , y₀) , refl , ef , hid) , _) lt = go (endAt (P N) k) refl
    where
      go : ∀ c → endAt (P N) k ≡ c → (if c then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k))) ≺ imgAt N l₀
      go true  ek = rd-end-past ad ad* al lk N x′ (rd-row (endAt-E (P N) ek)) (rd-row x′) ef hid pu y₀ lt
      go false ek = rd-val-past lk N x sh (rd-row x) ek x′ (rd-row x′) ef pu y₀ lt

  -- Each shown row cuts every hot alike with its image: the end as
  -- the elaborated reader's, a value as its hot row.
  rd-cuts : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*)
          → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt (Ψ′ Rs) ρ′ N k (φᵣ N k)
  rd-cuts ad ad* al lk N {k} x sh = go (endAt (P N) k) refl
    where
      go : ∀ c → endAt (P N) k ≡ c → AlignedAt (Ψ′ Rs) ρ′ N k (if c then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k)))
      go true  ek = rd-cuts-end ad ad* al lk N (endAt-E (P N) ek)
      go false ek = rd-cut-row lk N x sh (rd-row x) ek

  -- The reader shows no pin.
  rd-no-pin : ∀ {N k r} → ¬ TR (P N) k (pin r)
  rd-no-pin x with rd-row x
  ... | inj₁ (_ , e₀ , _ , _ , _ , eq) = shows e₀ eq
    where
      shows : ∀ {r} e₀ → ¬ pin r ≡ unpin e₀
      shows (out _) ()
      shows skip    ()
      shows end     ()
      shows (pin _) ()
  ... | inj₂ (_ , _ , _ , _ , ())

  rest′ : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) ρ′ Sp q q*) → Rest (Ψ′ Rs) ρ′ (rel′ ad ad* al lk)
  rest′ ad ad* al lk = record
    { linked = rd-linked ad ad* al lk ; cuts = rd-cuts ad ad* al lk
    ; seen = rd-seen ad ad* al lk ; bcorr-env = λ N → rd-bcorr-env N ⦃ src-ok lk N ⦄
    ; apart = rd-img-apart ad ad* al lk ; put-apart = rd-put-img ad ad* al lk ; put-past = rd-put-past ad ad* al lk ; twin = rd-twin ad ad* al lk
    ; put-ahead = rd-put-ahead ad ad* al lk ; put-to = rd-put-to ad ad* al lk ; put-from = rd-put-from ad ad* al lk ; pin-fair = λ _ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; pin-own = λ _ _ _ _ x _ _ _ → ⊥-elim (rd-no-pin x) ; fair-below = rd-fair-below ad ad* al lk ; fair-apart = rd-fair-apart ad ad* al lk
    ; own-seat = rd-own-seat ad ad* al lk ; put-roots = rd-put-roots ad ad* al lk }

-- THE CONNECT'S HOT: each reader's record, wherever it is subscribed.
opaque
  conn-hot : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
               (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
           → ∀ {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) → ConnEnv.HotS n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
  conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs _ _ n′ q q* ad ad* al lk =
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) (subst (SameBd (Rel.Bd R₀)) (sym hD-bd) (Out.bd-pin Rs)) same-bd (λ h → h)
    where open ReaderTab n s ρ uρ ρι ρ* uρ* env p p* a a* Rs n′ q q*
          open ConnEnv n s ρ uρ ρι ρ* uρ* env p p* a a* using (hD-bd)

-- THE HOT'S MAP IS ITS SOURCE'S: two scopes whose sources map alike and
-- are late alike give their hots one map and late rows, however the
-- scopes and the readers are admitted.
module ConnTwo {Γ A} n (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (E E′ : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw E) p) (a′ : Admits (lw E′) p) (a* : Admits (lw* E) p*) (a*′ : Admits (lw* E′) p*) where
  module C  = ConnEnv n s ρ uρ ρι ρ* uρ* E  p p* a  a*
  module C′ = ConnEnv n s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′

  HotCoh : Set₁
  HotCoh = ∀ {S₀ S₀′} (Rs : C.Src S₀) (Rs′ : C′.Src S₀′) → (∀ N y → Same (Out.rel Rs) (Out.rel Rs′) N y)
         → ∀ u u* n′ q q* (ad : Admits C.D′ q) (ad′ : Admits C′.D′ q) (ad* : Admits C.D*′ q*) (ad*′ : Admits C′.D*′ q*)
             {Sp Sp′} (al : Aligned (C.Ψ′ Rs) C.ρ′ Sp q q*) (al′ : Aligned (C′.Ψ′ Rs′) C′.ρ′ Sp′ q q*)
             (lk : LinkedOn (C.Ψ′ Rs) C.ρ′ Sp q q*) (lk′ : LinkedOn (C′.Ψ′ Rs′) C′.ρ′ Sp′ q q*) N y
         → Same (Out.rel (conn-hot n s ρ uρ ρι ρ* uρ* E p p* a a* Rs u u* n′ q q* ad ad* al lk))
                (Out.rel (conn-hot n s ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ Rs′ u u* n′ q q* ad′ ad*′ al′ lk′)) N y

-- Two scopes whose sources map alike and are late alike: a reader's
-- image is its source row's, carried alike, and it is late where its
-- source row is a pin or late.
opaque
  unfolding conn-hot
  conn-hot-coh : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
                   (E E′ : EnvR ρ ρι ρ*) p p* a a′ a* a*′ → ConnTwo.HotCoh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′
  conn-hot-coh n s ρ uρ ρι ρ* uρ* E E′ p p* a a′ a* a*′ Rs Rs′ hs _ _ n′ q q* ad ad′ ad* ad*′ al al′ lk lk′ N y =
    same (if-≡ {b = endAt (X.P N) y} refl (λ _ → refl) (λ _ → cong (X.imgAt N) (φ≡ (hs N (up y)))))
         (λ { nl (ne , inj₁ pn)  → nl (ne , inj₁ pn)
            ; nl (ne , inj₂ lt′) → nl→ (hs N (up y)) (λ lt → nl (ne , inj₂ lt)) lt′ })
         (λ { (ne , inj₁ pn) → ne , inj₁ pn ; (ne , inj₂ l) → ne , inj₂ (lt→ (hs N (up y)) l) })
         (λ { (r , l₀ , pu , y* , e , ef , hid) → r , l₀ , put→ (hs N (up y)) pu , y* , e , ef , (λ x un → lt→ (hs N (up y)) (hid x un)) })
    where
      module X = ReaderTab n s ρ uρ ρι ρ* uρ* E p p* a a* Rs n′ q q*
