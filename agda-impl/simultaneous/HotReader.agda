{-# OPTIONS --safe --guardedness #-}

-- A READER OF THE CONNECT'S HOT, subscribed at `q` and `q*`: its rows and
-- its elaborated rows, the map between them, and what the map says of one
-- row or two.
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
module simultaneous.HotReader where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Nat using (_+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.EmissionSet using (Ev; out; skip; end; Unpinned; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (⊑-≼; here)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (connected-is)
open import simultaneous.TableCorr using (Rel; nl-ev)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (tr-at)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (Ren; Tab*; after-ok; _⊕ˡ_; ⊑-⊕ˡ; Lvl; cut; shownᵇ; ⊕-ˡ; ψ; Run*)
open import simultaneous.TableHot using (reader*; annZs; module ConnEnv)
open import simultaneous.TableDen using (Aligned; Admits; tab-func; tab-at; admits-ix)
open import simultaneous.TableEnv using (Out; out; EnvR; lw; lw*)
open import simultaneous.TableFlat using (in-if; module TabRows)
open import simultaneous.TableRows using (RjRow; rejoin-inv; unpin)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.LaneEnd using (corr-end)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; outAt; outAt-E)

-- The first of some positions, or a default.
headOr : Pos → List Pos → Pos
headOr d []      = d
headOr d (c ∷ _) = c

false≢true : ¬ (false ≡ true)
false≢true ()

-- A rejoined row read through a reader's image: its end on the
-- elaborated reader's end or a default, any other row on its hot row's.
reader-cases : ∀ {X : Set} q (L : Table X) (G : Pos → Set) (b : Bool) d (cs : List Pos) (img : Pos → Pos) {k e}
             → RjRow q L k e → (e ≡ end → b ≡ true) → G d → (∀ {c} → c ∈ cs → G c)
             → (∀ {h e₀} → TR L h e₀ → q ≺ h → k ≡ h ⊕ [ sub q ] → b ≡ false → ¬ e₀ ≡ end → G (img h))
             → G (if b then headOr d cs else img (up k))
reader-cases q L G true  d []       img _ _ gd gc _ = gd
reader-cases q L G true  d (c ∷ cs) img _ _ gd gc _ = gc (here refl)
reader-cases q L G false d cs img (inj₁ (h , e₀ , m , qh , kk , ee)) eb _ _ gi =
  subst (λ z → G (img z)) (sym (trans (cong up kk) (up-⊕ h (sub q)))) (gi m qh kk refl (λ e0 → false≢true (eb (trans ee (cong unpin e0)))))
reader-cases q L G false d cs img (inj₂ (_ , _ , _ , _ , ee)) eb _ _ _ = ⊥-elim (false≢true (eb ee))

-- A READER OF THE CONNECT'S HOT, subscribed at `q` and `q*`: its rows
-- and its elaborated rows, and the map between them.
module ReaderTab {Γ A} n (s : Obs Timeline Γ A)
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
  (Rs : ConnEnv.Src n s ρ ρι ρ* env p p* a a*) n′ (q q* : Pos) where
  open ConnEnv n s ρ ρι ρ* env p p* a a*

  -- The two readers' tables.
  P : Table A
  P = Tab n′ (connected (here refl)) ρ′ q

  Q : Table (IE A)
  Q = Tab* n′ (ext ρι) (connected (here refl)) ρ*′ q*

  -- The source's record and its two tables.
  R₀ : Rel (Tab n s ρ (p ⊕ [ ix 1 ])) (Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]))
           (Run n s ρ (p ⊕ [ ix 1 ])) (Run* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
  R₀ = Out.rel Rs

  S : Table A
  S = Tab n s ρ (p ⊕ [ ix 1 ])

  S* : Table (IE A)
  S* = Tab* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])

  -- An elaborated source row's place: under the annotation's reader,
  -- under the reader's subscription, and at its emit if it emits.
  under : Pos → Pos
  under l = l ⊕ [ sub (reader* p*) ] ⊕ [ sub q* ]

  imgAt : Pos → Pos
  imgAt l = if outAt S* l then emitAt (under l) else under l

  -- The reader's end on the elaborated reader's end; any other row on
  -- its hot row's source image, carried under the readers.
  φᵣ : Pos → Pos
  φᵣ y = if endAt P y then headOr (q* ⊕ [ last ]) (endsOf Q) else imgAt (Rel.φ R₀ (up y))

  -- A source row's put, carried under the readers where the annotation
  -- puts it: past the annotation's end where it is the elaborated
  -- source's end.
  putAt : Pos → Pos
  putAt l = (l ⊕ˡ annZs S* p* l) ⊕ˡ (sub q* ∷ (if outAt S* l then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []))

  -- A row's late placements: its source row's, carried so; the reader's
  -- end is placed nowhere.
  Putᵣ : Pos → Pos → Set
  Putᵣ y l = (Σ _ λ e → TR P y e)
             × Σ Pos λ l₀ → Rel.Put R₀ (up y) l₀ × (Σ _ λ e′ → TR S* l₀ e′) × l ≡ putAt l₀ × endAt P y ≡ false
             × (∀ {e} → TR S (up y) e → Unpinned e → Rel.Late R₀ (up y))

  -- A row is late where its source row is a pin or late.
  Lateᵣ : Pos → Set
  Lateᵣ y = endAt P y ≡ false × ((Σ Pos λ r → TR S (up y) (pin r)) ⊎ Rel.Late R₀ (up y))

  -- One event at a position, none under another: each table is listed
  -- off its lawful emission set.
  module Gen (ad : Admits D′ q) (ad* : Admits D*′ q*) where
    rd-func : ∀ {y e e′} → TR P y e → TR P y e′ → e ≡ e′
    rd-func = tab-func n′ (connected (here refl)) D′ ad

  rd-after : ∀ {k e} → TR P k e → q ≼ k
  rd-after = after-ok (3 + leaves n′) (defers n′) (connected (here refl)) q

  rd-after* : ∀ {l e} → TR Q l e → q* ≼ l
  rd-after* = after-ok (3 + leaves n′) (defers n′) (elab (ext ρι) (connected (here refl))) q*

  -- A reader row, read off its hot.
  rd-row : ∀ {k e} → TR P k e → RjRow q (proper σ) k e
  rd-row x = rejoin-inv q (proper σ) (tr-at (connected-is (3 + leaves n′) (defers n′) (here refl) q) x)

  -- A reader row off a hot row, not late: that row unpinned and not late
  -- for the source.
  rd-src : ∀ {k h e₀} → k ≡ h ⊕ [ sub q ] → endAt P k ≡ false → TR (proper σ) h e₀ → ¬ Lateᵣ k
         → Unpinned e₀ × ¬ Rel.Late R₀ h
  rd-src {k} {h} {e₀} kk ek m nl = unp e₀ m , λ lt → nl (ek , inj₂ (subst (Rel.Late R₀) (sym uk) lt))
    where
      uk : up k ≡ h
      uk = trans (cong up kk) (up-⊕ h (sub q))

      unp : ∀ e → TR (proper σ) h e → Unpinned e
      unp (pin r) m′ = ⊥-elim (nl (ek , inj₁ (r , subst (λ z → TR S z (pin r)) (sym uk) (src-row m′))))
      unp (out _) _  = tt
      unp skip    _  = tt
      unp end     _  = tt

  -- A source image past the elaborated reader's subscription: carried
  -- under the readers, still past it.
  img-past : ∀ l → q* ≺ (l ⊕ [ sub (reader* p*) ]) → q* ≼ imgAt l
  img-past l lt = in-if (outAt S* l) (q* ≼_)
    (λ _ → ≺→≼ {q*} {emitAt (under l)} (≺-≼-≺ {q*} {under l} {emitAt (under l)} u (⊑-≼ {under l} {emitAt (under l)} (⊑-⊕ˡ (under l) (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [])))))
    (λ _ → ≺→≼ {q*} {under l} u)
    where
      u : q* ≺ under l
      u = ≺-≼-≺ {q*} {l ⊕ [ sub (reader* p*) ]} {under l} lt (⊑-≼ {l ⊕ [ sub (reader* p*) ]} {under l} ([ sub q* ] , refl))

  -- The reader's image past its subscription: its end among the
  -- elaborated reader's rows, any other row's off the source's
  -- alignment with its hot row.
  rd-after-φ : Aligned (Ψ′ Rs) ρ′ q q* → ∀ {k e} → TR P k e → Unpinned e → ¬ Lateᵣ k → q* ≼ φᵣ k
  rd-after-φ al {k} {e} x un nl =
    reader-cases q (proper σ) (q* ≼_) (endAt P k) (q* ⊕ [ last ]) (endsOf Q) (λ l → imgAt (Rel.φ R₀ l)) (rd-row x)
      (λ ee → endAt-I P (subst (TR P k) ee x))
      (≺→≼ {q*} {q* ⊕ [ last ]} (≺-ext q* []))
      (λ c∈ → rd-after* (ends-tr Q c∈))
      (λ {h} m qh kk ek ne → img-past (Rel.φ R₀ h)
         (subst (q* ≺_) (ψ-val Rs (src-row m) ne) (proj₁ (cut (al (here refl)) m (proj₁ (rd-src kk ek m nl)) (proj₂ (rd-src kk ek m nl))) qh)))

  -- An image carried under the readers: one label each side, then the
  -- emit's.
  emitZs : Bool → List Label
  emitZs b = if b then ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ [] else []

  imgZs : Pos → List Label
  imgZs l = sub (reader* p*) ∷ sub q* ∷ emitZs (outAt S* l)

  img-ˡ : ∀ l → imgAt l ≡ l ⊕ˡ imgZs l
  img-ˡ l = go (outAt S* l)
    where
      go : ∀ b → (if b then emitAt (under l) else under l) ≡ l ⊕ˡ (sub (reader* p*) ∷ sub q* ∷ emitZs b)
      go true  = refl
      go false = refl

  sh-un : ∀ (e₀ : Ev A) → T (shownᵇ (unpin e₀)) → T (shownᵇ e₀)
  sh-un (out _) t = t
  sh-un end     t = t
  sh-un skip    ()
  sh-un (pin _) ()

  -- The annotation's end below an elaborated source's end: its `of`,
  -- after the source's reader.
  annEnd : Pos → Pos
  annEnd w = (w ⊕ [ sub (reader* p*) ]) ⊕ (ix 1 ∷ last ∷ [])

  out≢end : ∀ {X : Set} {a : X} → out a ≡ end → ⊥
  out≢end ()

  -- An end of the reader's hot: the elaborated source's end at its image,
  -- which is no emit.
  module EndRow {h} (m : TR (proper σ) h end) where
    φh : Pos
    φh = Rel.φ R₀ h

    x : Pos
    x = φh ⊕ [ sub (reader* p*) ]

    nl₀ : ¬ Rel.Late R₀ h
    nl₀ = nl-ev (Rel.corr R₀) (src-row m) (λ ())

    ye : TR S* φh end
    ye = corr-end (Rel.corr R₀) (src-row m)

    ad₂ : Admits (lw* env) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    ad₂ = admits-ix (lw* env) 1 (admits-ix (lw* env) 1 a*)

    -- the elaborated source's end, its only one
    at-end : ∀ {w} → TR S* w end → w ≡ φh
    at-end yw = end-uniq (tab-at n (elab ρι s) (lw* env) ad₂) yw ye

    not-out : ∀ b → outAt S* φh ≡ b → b ≡ false
    not-out false _ = refl
    not-out true eq = ⊥-elim (out≢end (tab-func n (elab ρι s) (lw* env) ad₂ (proj₂ (outAt-E S* eq)) ye))

    -- the source's end cut as the annotation's end
    ann-lvl : ∀ {u u*} → Lvl u u* h (ψ (srcMap Rs) h) → Lvl u u* h (annEnd φh)
    ann-lvl = subst (Lvl _ _ h) (trans (ψ-end Rs (src-row m)) (sym (⊕-ˡ x (ix 1 ∷ last ∷ []))))

    img≡ : imgAt φh ≡ x ⊕ [ sub q* ]
    img≡ = cong (λ b → if b then emitAt (x ⊕ [ sub q* ]) else x ⊕ [ sub q* ]) (not-out (outAt S* φh) refl)

  unpin-end : ∀ (e₀ : Ev A) → unpin e₀ ≡ end → e₀ ≡ end
  unpin-end end     _ = refl
  unpin-end (out _) ()
  unpin-end skip    ()
  unpin-end (pin _) ()

  -- The reader shows no pin.
  rd-no-pin : ∀ {k r} → ¬ TR P k (pin r)
  rd-no-pin x with rd-row x
  ... | inj₁ (_ , e₀ , _ , _ , _ , eq) = shows e₀ eq
    where
      shows : ∀ {r} e₀ → ¬ pin r ≡ unpin e₀
      shows (out _) ()
      shows skip    ()
      shows end     ()
      shows (pin _) ()
  ... | inj₂ (_ , _ , _ , _ , ())
