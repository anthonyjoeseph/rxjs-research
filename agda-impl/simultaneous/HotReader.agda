{-# OPTIONS --guardedness #-}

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
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (tt)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)
open import Function using (Equivalence; mk⇔)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; Label; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh; <ᵖ-part)
open import denotation.Laws.BoundedInv using (end-uniq)
open import Data.Bool.Properties using (T-≡)
open import denotation.EmissionSet using (Ev; out; skip; end; Unpinned; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext; ≺-≼-≺; ≺-trans; ≺-irrefl; ≺-absurd; ≼-or-≻; ≼-split)
open import denotation.Laws.Count using (child)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-≼; here; ⊑-snoc; ⊕-identityʳ; ⊕-injʳ)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (UncutEnv; connected-is)
open import simultaneous.TableCorr using (Rel; OkAt; Corr; keys; in-keys; nl-ev)
open import simultaneous.TableKit using (Rows; TR; Got)
open import simultaneous.ListTR using (tr-at)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TablePos using (≺-ˡ; Ren; π; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; _⊕ˡ_; ⊑-⊕ˡ; Lvl; cut; shownᵇ;
  Twin; Placed; alike; alike-l; alike-r*; lane-snoc; inst-ˡ; ord-ext; twin-ext; lt-up;
  ord-back; ⊕-ˡ; ψ; ⊑-cmp; apart-ext)
open import simultaneous.TableHot using (reader*; endZs; annZs; module ConnEnv)
open import simultaneous.TableDen using (Aligned; AlignedAt; Admits; tab-func; tab-flat; tab-at; admits-ix; admits-step; row-free)
open import simultaneous.TableFair using (lv-of; LinkedOn)
open import simultaneous.TableEnv using (Out; out; EnvR; lw; lw*; rel-twin; rel-pre; RestAt; flat-ap)
open import simultaneous.TableFlat using (in-if; module TabRows)
open import simultaneous.TableRows using (RjRow; rejoin-inv; unpin)
open import simultaneous.LaneEndSched using (emitAt)
open import simultaneous.LaneEnd using (corr-end)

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

  -- A reader is related where its hot's source is.
  src-ok : ∀ {Sp} → LinkedOn (Ψ′ Rs) ρ′ Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ → OkAt Sp₀ N
  src-ok lk N = lv-of lk N (here refl)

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
