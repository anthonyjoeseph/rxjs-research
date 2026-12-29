{-# OPTIONS --safe --guardedness #-}

-- A CONNECT IN SCOPE REPORTING A ROUTE HELD IDLES IN THAT ROUTE'S
-- INSTANT: the tracker's report is its binder's annotated row, the routes
-- its source held through a row met, and that source idles at the scan's
-- next row, every source row between shown by the same tracker.

module simultaneous.TrackHeld where

open import simultaneous.HeldHot using (em)
open import Relation.Nullary.Decidable using (decidable-stable)
open import denotation.Laws.Instants using (Finite)
open import simultaneous.CutEnv using (few; full; fin-sub; fin-ev)
open import simultaneous.HeldMap using (module MapRun)
open import Relation.Binary.PropositionalEquality using (subst₂)
open import simultaneous.FlatCtx using (FlatCtx)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
import Relation.Nullary as Nl

open import Tree using (Obs; map; merge; of; connected)
open import denotation.Position using (Pos; Path; root; _≟ᵖ_; ix; sub; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Proper; module Op; hot; enter; DenEnv; Ev; out; end; _≺_; _≼_)
open import denotation.Read using (Visible; After; cursor)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-≼-≺; ≺-trans; ≼-or-≻; ≼-≺-≺)
open import denotation.Laws.Worlds using (Hots; Lawful; InvAt; ⊑-≼; ⊕-assoc; W⁼)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; cnt; nameOf; nm)
open import simultaneous.CutEnv using (inv-ev; ev; ev-reads)
open import simultaneous.EvalRows using (module EvalRows)
open import denotation.Laws.Reads using (module Reads; row-is)
open import simultaneous.DenRows using (merge-out; hot-out)
open import simultaneous.CombSent using (sent-track; tf-true; tf-false)
open import simultaneous.HeldBase using (Ann; Bound; EnvHeld)
open import simultaneous.HeldRead using (Rl; ann-row; ann-just; ann-none; AnnEv)
open import simultaneous.HeldBase using (Src)
open import simultaneous.LiveRuns using (run-below; pre-noend)
open import simultaneous.HeldJoin using (cnt-++)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.SrcLaws using (module SrcLaws)
open import simultaneous.OpenRoute using (settle; idle-row)
open import simultaneous.Layers using (cursor-snoc; cursor-in; run-has; run-row; to≺; from≺)
open import denotation.Read using () renaming (_∷_ to _∷ᴿ_)
open import simultaneous.HeldSrc using (between-inst)
open import simultaneous.HeldTake using (name-ext)
open import simultaneous.Readings using (instantOf)
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import simultaneous.HeldBack using (ann-under; ann-fin; ann-proper)
open import simultaneous.HeldRead using (ann-end)
open import simultaneous.HeldFirst using (ann-hot)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.DropShows using (Zd; zd-inst; zd-after; module Drp)
open import denotation.Laws.Worlds using (PinBy; _⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-inside; conv; step; inW; plain-ix; ⊕-identityʳ) renaming (here to w-here)
open import denotation.Laws.Modulus using (≼-antisym; ≼-split)
open import denotation.Events using (<ᵖ-apart)
open import simultaneous.ScanLive using (LastIn)
open import simultaneous.TrackShows using (pos; Jt; map-ev; module Two; module Trk)
open import denotation.Laws.Worlds using (ok-step)
open import denotation.Laws.Modulus using (≺→≼)
open import Tree using (mergeᶠ)
open import Data.Bool using (T)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; Input; trackers; drops; watch; concatˢ; each; annotate; going; fed) renaming (past to routes-past)

-- A TRACKER'S ROW names its binder and the row it read: one `sub` below
-- that row, the routes held past it, read where the trackers read that
-- binder and before that row.
Rep : ∀ {Δ} Γ (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X)) → ℕ → Pos → Pos → ℕ × Routes → Set₁
Rep Γ ρ T i s q x = Σ Set λ X → Σ (X ∈ Γ) λ j → Σ Pos λ c → Σ (AIE X) λ a → Σ Pos λ w
                  → T j c (out a) × x ≡ (pos j + i , routes-past a) × q ≡ c ⊕ [ sub w ] × w ≡ Jt j s × w ≺ c

-- A MERGE OF TWO'S ROW: the first's lane, below its subscription, or the
-- second's.
two-rows : ∀ m {Δ B} (a b : Obs Timeline Δ B) (env : DenEnv Δ) s {q x} → enter (ev m (merge a b) env) s q (out x)
         → (enter (ev m a env) ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) q (out x) × ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ≺ q)
         ⊎ enter (ev m b env) ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) q (out x)
two-rows m a b env s r with merge-out (λ c → ev m (if c then a else b) env) (Op.of (true ∷ false ∷ [])) s
                              (row-is (Reads.pair-is (ev-reads m) (mergeᶠ nothing) (λ c → if c then a else b) (true ∷ false ∷ []) env) r)
... | _ , true  , oq , l , lt with tf-true oq
...   | refl = inj₁ (l , lt)
two-rows m a b env s r | _ , false , oq , l , _ with tf-false oq
...   | refl = inj₂ l

trackers-rep : ∀ m {Δ} Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
             → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j)))
             → ∀ {s q x} → enter (ev m (trackers Γ i ρ) env) s q (out x) → Rep Γ ρ T i s q x
trackers-rep m []      i ρ env T hs r = ⊥-elim (EvalRows.empty-r (ev m) (ev-reads m) env r)
trackers-rep m (X ∷ Γ) i ρ env T hs {s} r with two-rows m (map (λ a → i , routes-past a) (connected (ρ (here refl)))) (trackers Γ (suc i) (λ j → ρ (there j))) env s r
... | inj₁ (l , _) with EvalRows.map-r (ev m) (ev-reads m) (λ a → i , routes-past a) (connected (ρ (here refl))) env ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) l
...   | a , l′ , refl with hot-out (row-is (hs (here refl)) (EvalRows.cd-r (ev m) (ev-reads m) (ρ (here refl)) env ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) l′))
...     | c , tc , zc , refl = X , here refl , c , a , _ , proj₁ tc , refl , refl , refl , zc
trackers-rep m (X ∷ Γ) i ρ env T hs {s} r | inj₂ l = shift (trackers-rep m Γ (suc i) (λ j → ρ (there j)) env (λ j → T (there j)) (λ j → hs (there j)) l)
  where
    shift : ∀ {q x} → Rep Γ (λ j → ρ (there j)) (λ j → T (there j)) (suc i) ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) q x → Rep (X ∷ Γ) ρ T i s q x
    shift (Y , j , c , a , w , tc , refl , eq , sp , wc) = Y , there j , c , a , w , tc , cong (_, routes-past a) (+-suc (pos j) i) , eq , sp , wc

-- ONE BINDER'S DROP: silent until it is done, then no route.
dropped : ∀ {Δ X} → ℕ → AIE X ∈ Δ → Obs Timeline Δ (ℕ × Routes)
dropped i j = concatˢ (each (λ _ → []) (connected j)) (of ((i , (root , 0)) ∷ []))

dropped-out : ∀ m {Δ X} i (j : AIE X ∈ Δ) (env : DenEnv Δ) {s q x} → enter (ev m (dropped i j) env) s q (out x) → proj₂ (proj₂ x) ≡ 0
dropped-out m i j env {s} r with EvalRows.cat-r (ev m) (ev-reads m) (λ b → if b then each (λ _ → []) (connected j) else of ((i , (root , 0)) ∷ [])) env s r
... | inj₁ l with EvalRows.merge-r (ev m) (ev-reads m) (λ _ → of []) (connected j) env ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) l
...   | _ , _ , _ , l′ , _ with EvalRows.of-r (ev m) (ev-reads m) [] env l′
...     | ()
dropped-out m i j env {s} r | inj₂ (_ , l) with EvalRows.of-r (ev m) (ev-reads m) ((i , (root , 0)) ∷ []) env l
... | here refl = refl

-- A DROP'S ROW HOLDS NO ROUTE.
drops-out : ∀ m {Δ} Γ i (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ)
          → ∀ {s q x} → enter (ev m (drops Γ i ρ) env) s q (out x) → proj₂ (proj₂ x) ≡ 0
drops-out m []      i ρ env r = ⊥-elim (EvalRows.empty-r (ev m) (ev-reads m) env r)
drops-out m (X ∷ Γ) i ρ env {s} r with two-rows m (dropped i (ρ (here refl))) (drops Γ (suc i) (λ j → ρ (there j))) env s r
... | inj₂ l       = drops-out m Γ (suc i) (λ j → ρ (there j)) env l
... | inj₁ (l , _) = dropped-out m i (ρ (here refl)) env l

-- A WATCH'S ROW: a tracker's, read where the watch reads its trackers, or
-- a drop.
watch-rep : ∀ m {Δ} Γ (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ) (T : ∀ {X} → X ∈ Γ → EmissionSet (AIE X))
          → (∀ {X} (j : X ∈ Γ) → lookup env (ρ (∈-map⁺ AIE j)) ≡ hot (Proper (T j)))
          → ∀ {s q x} → enter (ev m (watch Γ ρ) env) s q (out x) → Rep Γ ρ T 0 ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) q x
                                                                  ⊎ enter (ev m (drops Γ 0 ρ) env) ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) q (out x)
watch-rep m Γ ρ env T hs {s} r with two-rows m (trackers Γ 0 ρ) (drops Γ 0 ρ) env s r
... | inj₁ (l , _) = inj₁ (trackers-rep m Γ 0 ρ env T hs l)
... | inj₂ l       = inj₂ l

-- The watch, as a merge, under every approximant as under the meaning.
watch-ev : ∀ m {Δ} Γ (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ)
         → ev m (watch Γ ρ) env ≡ Op.flatMap (mergeᶠ nothing) (λ b → ev m (if b then trackers Γ 0 ρ else drops Γ 0 ρ) env) (Op.of (true ∷ false ∷ []))
watch-ev m Γ ρ env = Reads.pair-is (ev-reads m) (mergeᶠ nothing) (λ b → if b then trackers Γ 0 ρ else drops Γ 0 ρ) (true ∷ false ∷ []) env

-- A binder's position in the merges lies under where they start.
jt-⊑ : ∀ {X : Set} {Γ : List Set} (j : X ∈ Γ) s → s ⊑ Jt j s
jt-⊑ (here _)  s = ⊑-trans {s} (⊑-snoc⁺ s) (⊑-snoc⁺ (s ⊕ [ ix 0 ]))
jt-⊑ (there j) s = ⊑-trans {s} (⊑-trans {s} (⊑-snoc⁺ s) (⊑-snoc⁺ (s ⊕ [ ix 1 ]))) (jt-⊑ j ((s ⊕ [ ix 1 ]) ⊕ [ ix 1 ]))

-- A row below a source row is in its instant.
inst-rl : ∀ {y′ y} → Rl y′ y → instantOf y′ ≡ instantOf y
inst-rl {y = y} (zs , refl) = inst-⊕ y zs

module CombTrack (Φ : FlatCtx) where
  open FlatCtx Φ using (m; Γ; Δ; A; B; ρ; env; eh; ok; ok₃; M; P; R; c; env′; real; src; tk)
  open CombSrc Φ using (I-M; module OE; toM; g₃; fTW)

  -- Where the scan's source reads its watch, and the watch its trackers.
  T₀ Tt : Pos
  T₀ = (P ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  Tt = (T₀ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

  -- A tracker's row in the scan's source.
  Tr : ℕ → Routes → Ev (Maybe (Input B))
  Tr i r = out (just (inj₂ (i , r)))

  -- The watch's binders, as the scan's source binds them.
  ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
  ρ′ i = there (there (there (there (ρ i))))

  -- A binder's annotation, as the watch reads it.
  IAn : ∀ {X} (j′ : X ∈ Γ) → InvAt (Hots (Bound.env (EnvHeld.bound eh j′))) (Bound.at (EnvHeld.bound eh j′) ⊕ [ ix 1 ]) (Ann (EnvHeld.bound eh j′))
  IAn j′ = inv-ev (Bound.m b′) (annotate (Bound.src b′)) (Bound.env b′) (Bound.good b′) (Bound.at b′ ⊕ [ ix 1 ]) (ok-step (Bound.at b′) (Bound.ok b′))
    where b′ = EnvHeld.bound eh j′

  LT : ∀ {X} (j′ : X ∈ Γ) → Lawful (Proper (Ann (EnvHeld.bound eh j′)))
  LT j′ = record
    { real   = λ x → InvAt.real (IAn j′) (proj₁ x)
    ; func   = λ x x′ → InvAt.func (IAn j′) (proj₁ x) (proj₁ x′)
    ; flat   = λ x x′ → InvAt.flat (IAn j′) (proj₁ x) (proj₁ x′)
    ; proper = λ c y → proj₂ y (proj₁ c)
    }

  FT : ∀ {X} (j′ : X ∈ Γ) → Finite (Ann (EnvHeld.bound eh j′))
  FT j′ = fin-ev (Bound.m b′) (annotate (Bound.src b′)) (Bound.env b′) (proj₂ (Bound.good b′)) (Bound.at b′ ⊕ [ ix 1 ])
    where b′ = EnvHeld.bound eh j′

  nf-mono : ∀ {r k} → r ≼ k → Nl.¬ OE.TW.Failed k → Nl.¬ OE.TW.Failed r
  nf-mono {r} {k} rk nk (w , b′ , x , nb , wr) = nk (w , b′ , x , nb , ≺-≼-≺ {w} {r} {k} wr rk)

  module MG = Two m (fed tk) env′ g₃ P ok₃

  jt : ℕ × Routes → Maybe (Input B)
  jt x = just (inj₂ x)

  fedT : ev m (fed tk true) env′ ≡ Op.map jt (ev m tk env′)
  fedT = map-ev m jt tk env′

  Wt : Bool → Obs Timeline _ (ℕ × Routes)
  Wt b = if b then trackers Γ 0 ρ′ else drops Γ 0 ρ′

  module MW = Two m Wt env′ g₃ T₀ (MG.okL true)

  -- A ROW OF THE WATCH, before a position no failure of the take
  -- precedes, is a row of the scan.
  lift-out : ∀ {q} → Nl.¬ OE.TW.Failed q → ∀ {Z x} → Z ≼ q → enter (ev m tk env′) T₀ Z (out x) → M Z (out (jt x))
  lift-out nf Zq r = toM (full fTW (OE.TW.pass
    (MG.lift true (subst (λ d → enter d T₀ _ _) (sym fedT) (MapRun.lift jt (ev m tk env′) T₀ r)) tt) tt (nf-mono Zq nf)))

  -- WHAT A TRACKER REPORTS: its binder's annotated row, one `sub` below it,
  -- the routes held past that row.
  record Report (y : Pos) (i : ℕ) (r : Routes) : Set₁ where
    field
      {X}  : Set
      j    : X ∈ Γ
      idx  : pos j ≡ i
      ya   : Pos
      a    : AIE X
      ann  : Ann (EnvHeld.bound eh j) ya (out a)
      held : r ≡ routes-past a
      J    : Pos
      sits : y ≡ ya ⊕ [ sub J ]
      spot : J ≡ Jt j Tt
      jy   : J ≺ ya

  -- Where the drops read their binders.
  Td : Pos
  Td = MW.Oq false ⊕ [ ix 1 ]

  -- WHERE THE DROPS READ A REPORTED BINDER LIES BEFORE ITS ENDS: under
  -- the scan's source, before the reported row, a hot row outside it.
  module ReportPast {y i r} (R : Report y i r) where
    open Report R using (j; ya; ann; spot; jy)

    T₀J : T₀ ⊑ Jt j Tt
    T₀J = ⊑-trans {T₀} (⊑-trans {T₀} (⊑-snoc⁺ T₀) (⊑-snoc⁺ (T₀ ⊕ [ ix 0 ]))) (jt-⊑ j Tt)

    T₀D : ∀ zs → T₀ ⊑ (Jt j Td ⊕ zs)
    T₀D zs = ⊑-trans {T₀} (⊑-trans {T₀} (⊑-trans {T₀} (⊑-snoc⁺ T₀) (⊑-snoc⁺ (T₀ ⊕ [ ix 1 ]))) (jt-⊑ j Td)) (zs , refl)

    jya : Jt j Tt ≺ ya
    jya = subst (_≺ ya) spot jy

    nT₀ : T₀ ⊑ ya → ⊥
    nT₀ h = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (ann-hot eh j ann))))) (step (inW (step w-here plain-ix)) plain-ix) (⊑-inside h)

    before : ∀ zs → (Jt j Td ⊕ zs) ≺ ya
    before zs with ≼-or-≻ ya (Jt j Td ⊕ zs)
    ... | inj₂ zy′ = zy′
    ... | inj₁ yz′ with ≼-split {ya} {Jt j Td ⊕ zs} yz′
    ...   | inj₁ lt = ⊥-elim (nT₀ (conv T₀J (≺→≼ {Jt j Tt} {ya} jya) lt (T₀D zs)))
    ...   | inj₂ eq = ⊥-elim (nT₀ (subst (T₀ ⊑_) (sym eq) (T₀D zs)))

    past : ∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k
    past zs {k} pk = ≺-≼-≺ {Jt j Td ⊕ zs} {ya} {k} (before zs) (proj₂ (ann-proper (EnvHeld.bound eh j) ann tt) (proj₁ pk))

  -- A DROP'S ROW: of a binder whose every row, and anything under it,
  -- lies before it, when the drops read that binder before its end, and
  -- then under that end.
  Dropped : Pos → ℕ → Set₁
  Dropped y i = Σ Set λ X → Σ (X ∈ Γ) λ j → pos j ≡ i
              × ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
                 → ∀ {y′ a} → Proper (Ann (EnvHeld.bound eh j)) y′ (out a) → ∀ zs → (y′ ⊕ zs) ≺ y)
              × ((∀ zs {k} → Proper (Ann (EnvHeld.bound eh j)) k end → (Jt j Td ⊕ zs) ≺ k)
                 → Σ Pos λ w → Σ Pos λ yE → Proper (Ann (EnvHeld.bound eh j)) yE end × y ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ []))
              × ((Σ Pos λ w → Σ Pos λ yE → Proper (Ann (EnvHeld.bound eh j)) yE end × y ≡ yE ⊕ (sub w ∷ ix 1 ∷ ix 0 ∷ []))
                 ⊎ W⁼ (λ _ → ⊥) Td y)

  -- A TRACKER'S REPORT OF ITS BINDER'S END IS FOLLOWED, in the end's
  -- instant, by that binder's drop.
  -- The annotation's end is past its gap row, its first end, and in its
  -- source's end instant; the drop sits one `sub` below it.
  drop-met : ∀ {y i r} (R : Report y i r) → proj₂ (Report.a R) ≡ nothing → ∀ {v} → Nl.¬ OE.TW.Failed v
           → Σ Pos λ z → instantOf z ≡ instantOf y × (v ≼ z ⊎ M z (Tr i (root , 0)) × y ≺ z × z ≺ v)
  drop-met {y} {i} R na {v} nf =
    Zp , zy , at (≼-or-≻ v Zp)
    where
      open Report R using (j; ya; a; ann; J; sits; spot; jy; idx)
      b = EnvHeld.bound eh j
      IA = IAn j

      open ReportPast R using (past)

      ann′ : Ann b ya (out (proj₁ a , nothing))
      ann′ = subst (λ x → Ann b ya (out (proj₁ a , x))) na ann

      E = ann-fin b ann′
      yE = proj₁ E

      aE : Ann b yE end
      aE = proj₁ (proj₂ E)

      ya≺yE : ya ≺ yE
      ya≺yE = proj₂ (proj₂ E)

      no-pin : ∀ {c} → PinBy c (end {A = AIE (Report.X R)}) → ⊥
      no-pin (_ , () , _)

      -- The annotation's end is its first.
      pe : Proper (Ann b) yE end
      pe = aE , λ {c} ce → [ (λ yc → yc) , (λ cy → ⊥-elim (no-pin (InvAt.quiet IA ce aE cy))) ]′ (≼-or-≻ yE c)

      Zp : Pos
      Zp = Zd j Td yE

      -- The gap row and the end both read the source's one end.
      gap-src : Σ Pos λ w → Rl ya w × Src b w end
      gap-src = go (ann-row b ann′)
        where
          go : ∀ {r′} → (Σ (List (Pos × Ev (IE (Report.X R)))) λ pre → Σ Pos λ w → Σ (Ev (IE (Report.X R))) λ e
                           → Met (Src b) (pre ++ [ (w , e) ]) × r′ ≡ cnt pre × Rl ya w × AnnEv nothing e)
             → Σ Pos λ w → Rl ya w × Src b w end
          go (pre , w , _ , srun , _ , rl , ann-none) = w , rl , proj₁ (run-row srun (∈-++⁺ʳ pre (here refl)))

      end-src : Σ Pos λ w → Rl yE w × Src b w end
      end-src = ann-end b aE

      one-end : proj₁ end-src ≡ proj₁ gap-src
      one-end = ≼-antisym {proj₁ end-src} {proj₁ gap-src}
        (SrcLaws.live b (proj₂ (proj₂ end-src)) tt (proj₂ (proj₂ gap-src)))
        (SrcLaws.live b (proj₂ (proj₂ gap-src)) tt (proj₂ (proj₂ end-src)))

      zy : instantOf Zp ≡ instantOf y
      zy = trans (zd-inst j Td yE) (trans (inst-rl (proj₁ (proj₂ end-src))) (trans (cong instantOf one-end)
             (trans (sym (inst-rl (proj₁ (proj₂ gap-src)))) (sym (trans (cong instantOf sits) (inst-⊕ ya [ sub J ]))))))

      -- The end is past the gap row, not below it.
      yE-apart : ∀ ys → yE ≡ ya ⊕ ys → ⊥
      yE-apart []       eq = ≺-irrefl {ya} (subst (ya ≺_) (trans eq (⊕-identityʳ ya)) ya≺yE)
      yE-apart (l ∷ ls) eq = InvAt.flat IA ann (subst (λ z → Ann b z end) eq aE)

      yz : y ≺ Zp
      yz = ≺-trans {y} {yE} {Zp} (subst (_≺ yE) (sym sits) (to≺ (ya ⊕ [ sub J ]) yE (<ᵖ-apart ya yE [ sub J ] (from≺ ya yE ya≺yE) yE-apart)))
             (zd-after j Td yE)

      -- Past the drop, the drop is a row of the scan.
      shown : Zp ≺ v → M Zp (Tr i (root , 0))
      shown zv = subst (λ n → M Zp (Tr n (root , 0))) (trans (+-identityʳ (pos j)) idx)
        (lift-out nf (≺→≼ {Zp} {v} zv) (row-is {p = T₀} {Zp} {out (pos j + 0 , (root , 0))} (sym (watch-ev m Γ ρ′ env′)) (MW.lift false r tt)))
        where
          r = Drp.shown-drp m env′ g₃ Γ 0 ρ′ (λ j′ → Ann (EnvHeld.bound eh j′)) (λ j′ → Bound.is (EnvHeld.bound eh j′)) LT j Td (MW.okL false)
                pe (few (fin-sub (λ x → _ , proj₁ x) (FT j))) past

      -- A signature, not an eliminator: its result type would be a meta.
      at : v ≼ Zp ⊎ Zp ≺ v → v ≼ Zp ⊎ M Zp (Tr i (root , 0)) × y ≺ Zp × Zp ≺ v
      at (inj₁ vz) = inj₁ vz
      at (inj₂ zv) = inj₂ (shown zv , yz , zv)

  -- A tracker's row is its binder's annotated row, re-keyed; a drop's
  -- holds no route, and lies past its binder's rows.
  opaque
    track-row : ∀ {y i r} → M y (Tr i r) → Report y i r ⊎ (proj₂ r ≡ 0 × Dropped y i)
    track-row {y} {i} {r} x with watch-rep m Γ (λ i → there (there (there (there (ρ i))))) env′ (λ j → Ann (EnvHeld.bound eh j))
                               (λ j → Bound.is (EnvHeld.bound eh j)) (sent-track tk env′ m P x)
    ... | inj₂ l with Drp.drop-under m env′ g₃ Γ 0 ρ′ (λ j → Ann (EnvHeld.bound eh j)) (λ j → Bound.is (EnvHeld.bound eh j)) LT _ l
    ...   | X , j , e , u , d , o = inj₂ (drops-out m Γ 0 ρ′ env′ l , X , j , sym (trans e (+-identityʳ (pos j))) , u , d , o)
    track-row {y} {i} {r} x | inj₁ (_ , j , c , a , w , tc , refl , refl , sp , wc) =
      inj₁ (record { j = j ; idx = sym (+-identityʳ (pos j)) ; ya = c ; a = a ; ann = tc ; held = refl ; J = w ; sits = refl ; spot = sp ; jy = wc })

  -- A TRACKER SHOWS ITS BINDER'S ANNOTATED VALUE past where it reads, as
  -- its routes, below that row, before a position no failure of the take
  -- precedes.
  tr-shown : ∀ {X} (j : X ∈ Γ) {Y a} → Proper (Ann (EnvHeld.bound eh j)) Y (out a) → Jt j Tt ≺ Y
           → ∀ {q} → Nl.¬ OE.TW.Failed q → (Y ⊕ [ sub (Jt j Tt) ]) ≺ q → M (Y ⊕ [ sub (Jt j Tt) ]) (Tr (pos j) (routes-past a))
  tr-shown j {Y} {a} py jY {q} nf yq =
    subst (λ n → M Z (Tr n (routes-past a))) (+-identityʳ (pos j))
      (lift-out nf (≺→≼ {Z} {q} yq) (row-is {p = T₀} {Z} (sym (watch-ev m Γ ρ′ env′)) (MW.lift true
        (Trk.shown-trk m env′ g₃ Γ 0 ρ′ (λ j′ → Ann (EnvHeld.bound eh j′)) (λ j′ → Bound.is (EnvHeld.bound eh j′)) FT j Tt (MW.okL true) py jY) tt)))
    where
      Z : Pos
      Z = Y ⊕ [ sub (Jt j Tt) ]

  -- PAST THE ROW REPORTED, THE SAME TRACKER SHOWS EACH SHOWN SOURCE ROW
  -- of its binder that lies before a position of the scan's source no
  -- failure of its take precedes, not above it: the annotation shows the
  -- row below it, and the tracker that annotated row.
  track-shows : ∀ {y i r} (R : Report y i r) {pre w e} → Met (Src (EnvHeld.bound eh (Report.j R))) (pre ++ [ (w , e) ])
              → Rl (Report.ya R) w → ∀ {k eₖ} → Src (EnvHeld.bound eh (Report.j R)) k eₖ → Visible eₖ → w ≺ k
              → ∀ {q} → Nl.¬ OE.TW.Failed q → k ≺ q → (Σ Path (λ ys → q ≡ k ⊕ ys) → ⊥)
              → Nl.¬ Nl.¬ (Σ Path λ zs → Σ Routes λ r′ → M (k ⊕ zs) (Tr i r′))
  track-shows R {pre} {w} {e} srun (zsₐ , ya≡) {k} sk vk wk {q} nf kq nu κ =
    ann-under bj sk vk λ (zs , a , pa) →
      κ (zs ++ [ sub Jj ] , routes-past a ,
         subst₂ (λ z n → M z (Tr n (routes-past a))) (⊕-assoc k zs [ sub Jj ]) (Report.idx R) (tr-shown (Report.j R) pa (jY zs) nf (Yq zs)))
    where
      bj = EnvHeld.bound eh (Report.j R)
      open SrcLaws bj using (past)

      Jj : Pos
      Jj = Jt (Report.j R) Tt

      -- The reported row lies before the source row past it.
      ya-k : (w ⊕ zsₐ) ≺ k
      ya-k = past zsₐ (proj₁ (run-row srun (∈-++⁺ʳ pre (here refl)))) sk wk

      jY : ∀ zs → Jj ≺ (k ⊕ zs)
      jY zs = subst (_≺ (k ⊕ zs)) (Report.spot R)
        (≺-trans {Report.J R} {w ⊕ zsₐ} {k ⊕ zs} (subst (Report.J R ≺_) ya≡ (Report.jy R)) (≺-≼-≺ {w ⊕ zsₐ} {k} {k ⊕ zs} ya-k (⊑-≼ {k} {k ⊕ zs} (zs , refl))))

      Yq : ∀ zs → ((k ⊕ zs) ⊕ [ sub Jj ]) ≺ q
      Yq zs = subst (_≺ q) (sym (⊕-assoc k zs [ sub Jj ]))
        (to≺ (k ⊕ (zs ++ [ sub Jj ])) q (<ᵖ-apart k q (zs ++ [ sub Jj ]) (from≺ k q kq) λ ys eq → nu (ys , eq)))

  -- THE REPORT, WHERE THE SCAN STANDS: the last report of tracker `i` in
  -- the rows `rx₁` met, all before `q`, which no failure of the take
  -- precedes and every visible row past them reaches.
  module At rx₁ {q} (m₁ : Met M rx₁) (bl : ∀ {k e} → (k , e) ∈ rx₁ → k ≺ q) (nf : Nl.¬ OE.TW.Failed q)
            (lq : ∀ {k e} → M k e → Visible e → After (cursor nothing rx₁) k → q ≼ k) {i r} (li : LastIn i r rx₁) where

    xs = proj₁ li
    ys = proj₁ (proj₂ li)
    y  = proj₁ (proj₂ (proj₂ li))

    rx≡ : rx₁ ≡ xs ++ (y , Tr i r) ∷ ys
    rx≡ = proj₁ (proj₂ (proj₂ (proj₂ li)))

    m₁′ : Met M (xs ++ (y , Tr i r) ∷ ys)
    m₁′ = subst (Met M) rx≡ m₁

    y∈ : (y , Tr i r) ∈ rx₁
    y∈ = subst ((y , Tr i r) ∈_) (sym rx≡) (∈-++⁺ʳ xs (here refl))

    -- The tracker's later rows lie past every row met before `q`.
    past-last : ∀ {z e′} → M z e′ → Σ Routes (λ r′ → e′ ≡ Tr i r′) → y ≺ z → After (cursor nothing rx₁) z
    past-last {z} mz (r′ , refl) yz = at (cursor nothing rx₁) refl
      where
        absurd : (z , Tr i r′) ∈ rx₁ → ⊥
        absurd k with ∈-++⁻ xs (subst ((z , Tr i r′) ∈_) rx≡ k)
        ... | inj₁ kx        = ≺-irrefl {y} (≺-trans {y} {z} {y} yz (run-before xs m₁′ kx))
        ... | inj₂ (here refl) = ≺-irrefl {y} yz
        ... | inj₂ (there ky)  = proj₂ (proj₂ (proj₂ (proj₂ li))) ky

        at : ∀ c → cursor nothing rx₁ ≡ c → After c z
        at nothing  _  = tt
        at (just ℓ) ec with ≼-or-≻ z ℓ
        ... | inj₂ ℓz = ℓz
        ... | inj₁ zℓ with cursor-in nothing rx₁ ec
        ...   | inj₁ ()
        ...   | inj₂ (_ , ℓ∈) = ⊥-elim (absurd (run-has (InvAt.func I-M) m₁ mz tt tt zℓ ℓ∈))

    module WithRep (Rp : Report y i r) where

      open Report Rp using (j; ya; a; ann; held; J; sits)

      b = EnvHeld.bound eh j

      -- Where the scan stands lies past the tracker's row.
      yq : y ≺ q
      yq = bl y∈

      -- A REPORT OF A ROW MET: the source idles at `q` past it.
      module Met′ {pre w vᵥ} (srun : Met (Src b) (pre ++ [ (w , out vᵥ) ])) (zs₀ : Path) (ya≡ : ya ≡ w ⊕ zs₀) where
        open SrcLaws b using (past)

        S = pre ++ [ (w , out vᵥ) ]

        ne : ∀ {c} → (c , end) ∈ S → ⊥
        ne i′ with ∈-++⁻ pre i′
        ... | inj₁ ip = pre-noend pre srun ip
        ... | inj₂ (here ())
        ... | inj₂ (there ())

        sw : Src b w (out vᵥ)
        sw = proj₁ (run-row srun (∈-++⁺ʳ pre (here refl)))

        y≡ : y ≡ w ⊕ (zs₀ ++ [ sub J ])
        y≡ = trans sits (trans (cong (_⊕ [ sub J ]) ya≡) (⊕-assoc w zs₀ [ sub J ]))

        -- Past the reported row, below a later source row: past the tracker's row.
        y≺ : ∀ {k eₖ} zs → Src b k eₖ → w ≺ k → y ≺ (k ⊕ zs)
        y≺ {k} zs sk wk = subst (_≺ (k ⊕ zs)) (sym y≡) (≺-≼-≺ {w ⊕ (zs₀ ++ [ sub J ])} {k} {k ⊕ zs} (past (zs₀ ++ [ sub J ]) sw sk wk) (⊑-≼ {k} {k ⊕ zs} (zs , refl)))

        wq : w ≺ q
        wq = ≼-≺-≺ {w} {y} {q} (⊑-≼ {w} {y} (zs₀ ++ [ sub J ] , y≡)) yq

        -- A source row still to come lies past `q`, or `q` lies below it, or
        -- before a row the scan has to come below it.
        goal : proj₂ (cnt S) ≡ 0 ⊎ proj₁ (cnt S) ≡ nameOf q
        goal with proj₂ (cnt S) ℕ≟ 0
        ... | Nl.yes z = inj₁ z
        ... | Nl.no nz = inj₂ (decidable-stable (proj₁ (cnt S) ≟ᵖ nameOf q) λ ng →
          let at : ∀ {z} → q ≼ z → nameOf z ≡ proj₁ (cnt S) → ⊥
              at {z} qz nz′ = ng (sym (settle (Held.named (SrcLaws.HS b)) srun nz {q} {z} (λ {k} i → ≺→≼ {k} {q} (run-below srun aq i)) qz nz′))
          in Held.idle (SrcLaws.HS b) srun ne nz λ (k , _ , sk , vk , ak , nk) →
            [ (λ qk → at {k} qk nk)
            , (λ kq → em {Σ Path λ ys → q ≡ k ⊕ ys} λ
                { (inj₁ (ys , eq)) → ng (trans (sym nk) (sym (trans (cong nameOf eq) (name-ext k ys))))
                ; (inj₂ nu) → let wk = subst (λ c → After c k) (cursor-snoc nothing pre) ak in
                    track-shows Rp srun (zs₀ , ya≡) sk vk wk nf kq nu λ (zs , r′ , mz) →
                      at {k ⊕ zs} (lq mz tt (past-last mz (r′ , refl) (y≺ zs sk wk))) (trans (name-ext k zs) nk) }) ]′ (≼-or-≻ q k))
          where
            aq : After (cursor nothing S) q
            aq = subst (λ c → After c q) (sym (cursor-snoc nothing pre)) wq

      -- A REPORT OF THE SOURCE'S END: the source idles at its end, and the
      -- scan stands in the end's instant, its drop not yet met.
      module End {pre w} (srun : Met (Src b) (pre ++ [ (w , end) ])) (zs₀ : Path) (ya≡ : ya ≡ w ⊕ zs₀) (na : proj₂ a ≡ nothing) where
        src-idle : proj₂ (cnt pre) ≡ 0 ⊎ proj₁ (cnt pre) ≡ nameOf w
        src-idle = idle-row (SrcLaws.HS b) pre srun

        y≡ : y ≡ w ⊕ (zs₀ ++ [ sub J ])
        y≡ = trans sits (trans (cong (_⊕ [ sub J ]) ya≡) (⊕-assoc w zs₀ [ sub J ]))

        fin : ∀ {z} → instantOf z ≡ instantOf y → q ≼ z ⊎ M z (Tr i (root , 0)) × y ≺ z × z ≺ q
            → proj₂ (cnt pre) ≡ 0 ⊎ proj₁ (cnt pre) ≡ nameOf q
        fin {z} zy (inj₁ qz) = [ inj₁ , (λ nw → inj₂ (trans nw (trans (sym (trans (cong nameOf y≡) (name-ext w (zs₀ ++ [ sub J ]))))
                                                       (cong (λ I → nm (I ∙ [])) (between-inst {y} {q} {z} yq qz zy))))) ]′ src-idle
        fin zy (inj₂ (mz , yz , zq)) = ⊥-elim (lq mz tt (past-last mz (_ , refl) yz) zq)

        goal : proj₂ (cnt pre) ≡ 0 ⊎ proj₁ (cnt pre) ≡ nameOf q
        goal = let (_ , zy , c) = drop-met Rp na nf in fin zy c

      -- The annotation's row, taken apart as an argument.
      from-row : ∀ {r′ me} → r ≡ routes-past (r′ , me) → (me ≡ nothing → proj₂ a ≡ nothing)
               → (Σ (List (Pos × Ev (IE (Report.X Rp)))) λ pre → Σ Pos λ w → Σ (Ev (IE (Report.X Rp))) λ e
                    → Met (Src b) (pre ++ [ (w , e) ]) × r′ ≡ cnt pre × Rl ya w × AnnEv me e)
               → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q
      from-row {r′} hl na (pre , w , _ , srun , r′≡ , (zs₀ , ya≡) , ann-none) =
        subst (λ x → proj₂ x ≡ 0 ⊎ proj₁ x ≡ nameOf q) (trans (sym r′≡) (sym hl)) (End.goal srun zs₀ ya≡ (na refl))
      from-row hl _ (pre , w , _ , srun , r′≡ , (zs₀ , ya≡) , ann-just {v′}) =
        subst (λ x → proj₂ x ≡ 0 ⊎ proj₁ x ≡ nameOf q)
              (trans (cnt-++ pre [ (w , out v′) ]) (trans (cong (λ x → count x v′) (sym r′≡)) (sym hl)))
              (Met′.goal srun zs₀ ya≡)

      held-at : ∀ (a′ : AIE (Report.X Rp)) → a ≡ a′ → Ann b ya (out a′) → r ≡ routes-past a′ → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q
      held-at (r′ , me) ea an hl = from-row hl (λ e → trans (cong proj₂ ea) e) (ann-row b an)

      held′ : proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q
      held′ = held-at a refl ann held

    held′ : proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q
    held′ with track-row (proj₁ (run-row m₁ y∈))
    ... | inj₁ Rp = WithRep.held′ Rp
    ... | inj₂ (z , _) = inj₁ z

  track-held : ∀ rx₁ {q} → Met M rx₁ → (∀ {k e} → (k , e) ∈ rx₁ → k ≺ q) → Nl.¬ OE.TW.Failed q
             → (∀ {k e} → M k e → Visible e → After (cursor nothing rx₁) k → q ≼ k) → ∀ {i r} → LastIn i r rx₁
             → proj₂ r ≡ 0 ⊎ proj₁ r ≡ nameOf q
  track-held rx₁ m₁ bl nf lq li = At.held′ rx₁ m₁ bl nf lq li
