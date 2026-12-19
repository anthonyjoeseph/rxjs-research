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
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; inside; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; skip; end; Unpinned; pin; _≺_; _≼_; Rejoin; shown; heard)
open import denotation.Laws.Modulus using (≺→≼; ≺-ext; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼; here)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf; ends; rows)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using (proper-exact)
open import simultaneous.SObs using (lone; ext; module Elaborate)
open import simultaneous.Listing using (listC-ok; listC-exact; UncutEnv)
open import simultaneous.TableCorr using (Rel; Stable; stable-sub; OkAt; across-of; steady-of; Same; same; φ≡; nl→; put→; Corr; keys; in-keys)
open import simultaneous.TableKit using (Rows; TR; Got)
open import simultaneous.Horizon using (Tag; module Cuts; module RejoinB; bounded-≃; module ConnBd)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonCorr using (module Inter; Own; OwnPut)
open import denotation.Up using (up; up-⊕)
open import simultaneous.TableEnv
  using (Ren; HotMap; hotMap; π; relMap; Tab; Tab*; got-ok; pin-ok; after-ok; pin-after-ok; _⊕ˡ_;
  ⊑-⊕ˡ; Linked; LinkedOn; Lvl; cut; Alike; Aligned; AlignedAt; shownᵇ; Maps; Rest; Out; out; SameBd; same-bd; HotD;
  hbd; HotR; EnvR; maps; lw; lw*; unended; den; Admits; HotsAll; den-ex; den-cons; dbd;
  tab-func; tab-flat; EnvCut; BdFair; Fair; Parts; Order; Ahead; Twin)
open import simultaneous.TreeBounded using (listHot; tree-bounded; admits-body; listHot-u)
open import simultaneous.HorizonTree using (bd; bdP; _∷ᵇ_; BdEnv)
open import simultaneous.ElabUndone using (env-ext; EnvU)
open import simultaneous.TableFlat using (if-≡; in-if; module TabRows)
open import simultaneous.TableRows using (proper⊆; RjRow; rejoin-inv)
open import simultaneous.LaneEndSched using (emitAt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; annotate; reader)
open TabRows using (endAt; endsOf; endAt-I; ends-tr; endAt-E; skip≢end; outAt)
open JoinBd using (outerB; laneB; laneH)
open ConnBd using (bodyB; burstB; echoB; keptB)

-- A reader hangs where its hot does: its lanes are lists.
reader-bd : ∀ n {Γ A} (i : AIE A ∈ Γ) (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) (β : BdEnv Γ) p {N b g}
          → bd n (reader (connected i)) ρ uρ β p N b g → β i N b g
reader-bd n i ρ uρ β p (outerB x)                       = x
reader-bd n i ρ uρ β p (laneB _ _ (outerB ()) _)
reader-bd n i ρ uρ β p (laneB _ _ (laneB _ _ () _) _)
reader-bd n i ρ uρ β p (laneH _ _ (outerB ()) _)
reader-bd n i ρ uρ β p (laneH _ _ (laneH _ _ () _) _)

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

-- The annotated hot rows: the elaborated source's own, rejoined under the
-- reader that the annotation's concat subscribes first.
reader* : Pos → Pos
reader* p* = p* ⊕ˡ (ix 1 ∷ ix 0 ∷ ix 0 ∷ ix 1 ∷ [])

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

  -- The source's hot maps each row to its annotated image, each late
  -- placement to its annotated one; its late rows are the source's.
  srcMap : ∀ {Sp} → Src Sp → ℕ → HotMap
  srcMap {Sp} Rs N = hotMap (λ k → Rel.φ (Out.rel Rs) N k ⊕ [ sub (reader* p*) ])
                       (λ k l′ → Σ Pos λ l → π (relMap (Out.rel Rs) N) k l × l′ ≡ l ⊕ [ sub (reader* p*) ])
                       (Rel.Late (Out.rel Rs) N) (OkAt Sp N)

  Ψ′ : ∀ {Sp} → Src Sp → Maps (A ∷ Γ)
  Ψ′ Rs (here refl) = srcMap Rs
  Ψ′ Rs (there j)   = maps env j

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
             → (∀ {h e₀} → Rows L h e₀ → q ≺ h → k ≡ h ⊕ [ sub q ] → b ≡ false → G (img h))
             → G (if b then headOr d cs else img (up k))
reader-cases q L G true  d []       img _ _ gd gc _ = gd
reader-cases q L G true  d (c ∷ cs) img _ _ gd gc _ = gc (here refl)
reader-cases q L G false d cs img (inj₁ (h , e₀ , m , qh , kk , _)) _ _ _ gi =
  subst (λ z → G (img z)) (sym (trans (cong up kk) (up-⊕ h (sub q)))) (gi m qh kk refl)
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

  -- A row's late placements: its source row's, carried the same way.
  Putᵣ : ℕ → Pos → Pos → Set
  Putᵣ N y l = (Σ _ λ e → TR (P N) y e)
             × Σ Pos λ l₀ → Rel.Put R₀ N (up y) l₀ × (Σ _ λ e′ → TR (S* N) l₀ e′) × l ≡ imgAt N l₀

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
  rd-row {N} (_ , refl , r) = rejoin-inv q (hotOf (σ N)) r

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
      (λ {h} m qh kk ek → img-past N (Rel.φ R₀ N h)
         (proj₁ (cut (al (here refl) N) m (proj₁ (rd-src kk ek m nl)) (proj₂ (rd-src kk ek m nl))) qh))

  -- THE READER'S CORRESPONDENCE.
  postulate
    rd-corr : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ → Corr q q* (φᵣ N) (Putᵣ N) (Lateᵣ N) (TR (P N)) (TR (Q N))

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

  -- The elaborated reader hangs where its hot does, the hot where the
  -- annotation's source does, which is the elaborated source.
  rd-bd*-src : ∀ {N b g} → rd-bd* N b g → Σ Tag λ g₀ → Rel.Bd* R₀ N b g₀
  rd-bd*-src {N} {b} {g} x = proj₁ z , SameBd.from (Out.bd-pin* Rs) (proj₂ z)
    where
      z = annotate-bd n (elab ρι s) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])
            (subst (λ (B : BdEnv (AIE A ∷ Δ)) → B (here refl) N b g) D*′-bd (reader-bd n′ (here refl) ρ*′ uρ*′ (dbd D*′) q* x))

  -- An elaborated source row's place lies under the row.
  img-ext : ∀ N l → l ⊑ imgAt N l
  img-ext N l = go (outAt (S* N) l)
    where
      und : l ⊑ under l
      und = ⊑-trans {l} {l ⊕ [ sub (reader* p*) ]} {under l} (⊑-snoc⁺ l) (⊑-snoc⁺ (l ⊕ [ sub (reader* p*) ]))

      go : ∀ c → l ⊑ (if c then emitAt (under l) else under l)
      go true  = ⊑-trans {l} {under l} {emitAt (under l)} und (⊑-⊕ˡ (under l) (ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ []))
      go false = und

  -- A skip the reader puts is no end and no pin's, so a skip its source
  -- shows: its image lies under the source's, over no boundary of the
  -- elaborated source, where the elaborated reader's are.
  rd-put-off* : Admits D′ q → ∀ {N k l b g} ⦃ _ : OkAt Sp₀ N ⦄ → TR (P N) k skip → ¬ Lateᵣ N k → Putᵣ N k l → rd-bd* N b g → ¬ φᵣ N k ⊑ b
  rd-put-off* ad {N} {k} {b = b} x nl pt bd = go (endAt (P N) k) refl
    where
      -- the source's row: a skip it shows, a pin's being late
      from : ∀ {y} → (∀ {r} → ¬ TR (S N) (up y) (pin r)) → Rejoin q (TR (S N)) y skip → TR (S N) (up y) skip
      from np (shown {q = q₀} y′ _ _) = subst (λ z → TR (S N) z skip) (sym (up-⊕ q₀ (sub q))) y′
      from np (heard {q = q₀} y′ _)   = ⊥-elim (np (subst (λ z → TR (S N) z (pin _)) (sym (up-⊕ q₀ (sub q))) y′))

      src : endAt (P N) k ≡ false → TR (S N) (up k) skip
      src eq = from (λ py → nl (eq , inj₁ (_ , py))) (rd-rejoin→ x)

      go : ∀ c → endAt (P N) k ≡ c → ¬ (if c then headOr (q* ⊕ [ last ]) (endsOf (Q N)) else imgAt N (Rel.φ R₀ N (up k))) ⊑ b
      go true  eq _ = skip≢end (tab-func n′ (connected (here refl)) uρ′ D′ ad x (endAt-E (P N) eq))
      go false eq h = Rel.skip-off* R₀ (src eq) (λ lt → nl (eq , inj₂ lt)) (proj₁ (proj₂ (proj₂ pt))) (proj₂ (rd-bd*-src bd))
                        (⊑-trans {Rel.φ R₀ N (up k)} {imgAt N (Rel.φ R₀ N (up k))} {b} (img-ext N (Rel.φ R₀ N (up k))) h)

  rd-bounded* : Admits D*′ q* → Cuts.Bounded (λ N → TR (Q N)) rd-bd*
  rd-bounded* ad* = tree-bounded false n′ (elab (ext ρι) (connected (here refl))) ρ*′ uρ*′ D*′ q* ad*

  rd-bcorr : ∀ N ⦃ _ : OkAt Sp₀ N ⦄ → Inter.BCorr (Own (TR (P N)) (Lateᵣ N)) (φᵣ N) (OwnPut (TR (P N)) (Putᵣ N)) (Rel.Bd R₀ N) (rd-bd* N)
  rd-bcorr N = Inter.forget _ _ _ _ _ (rd-bcorr-env N)

  rd-bounded : Cuts.Bounded (λ N → TR (P N)) (Rel.Bd R₀)
  rd-bounded = bounded-≃ (λ {N} {y} {e} → rd-rejoin← {N} {y} {e}) (λ {N} {y} {e} → rd-rejoin→ {N} {y} {e})
    (RejoinB.bounded-j q (λ N → TR (S N)) (Rel.Bd R₀) (Cuts.settles _ _ (Rel.bounded R₀)) (λ {N} {b} {g} → rd-apart {N} {b} {g}))

  -- A reader is related where its hot's source is.
  src-ok : ∀ {Sp} → LinkedOn (Ψ′ Rs) Sp q q* → ∀ N ⦃ _ : OkAt Sp N ⦄ → OkAt Sp₀ N
  src-ok lk N = proj₂ (lk N) (here refl)

  rel′ : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → LinkedOn (Ψ′ Rs) Sp q q* → Rel Sp P Q q q*
  rel′ ad ad* al lk = record
    { φ = φᵣ ; Put = Putᵣ ; Late = Lateᵣ ; corr = λ N → rd-corr N ⦃ src-ok lk N ⦄ ; bk = bkᵣ ; in-bk = λ x → rd-in-bk x ; pb-few = rd-pb-few
    ; func = Gen.rd-func ad ad* ; func* = Gen.rd-func* ad ad* ; flat = Gen.rd-flat ad ad* ; flat* = Gen.rd-flat* ad ad*
    ; pin-in = rd-pin-in ; pin-in* = rd-pin-in* ; got = rd-got ; got* = rd-got*
    ; after = rd-after ; after* = rd-after* ; after-φ = rd-after-φ al ; pin-after* = rd-pin-after*
    ; Bd = Rel.Bd R₀ ; Bd* = rd-bd* ; bounded = rd-bounded ; bounded* = rd-bounded* ad* ; bcorr = λ N → rd-bcorr N ⦃ src-ok lk N ⦄
    ; across = across-of (λ N → rd-bcorr N ⦃ src-ok lk N ⦄) (stable-sub (src-ok lk) rd-stable) ; steady = steady-of (stable-sub (src-ok lk) rd-stable)
    ; skip-off* = λ {N} {k} {l} {b} {g} ⦃ _ ⦄ → rd-put-off* ad {N} {k} {l} {b} {g} ⦃ src-ok lk N ⦄ }

  -- THE READER'S ORDER FACTS: each row linked to its image; each shown
  -- row cutting every hot alike with it, and the reader's own rows of
  -- every cut; and every pair before the reader cutting its rows alike.
  --
  -- At an old hot (`there`) a row's cuts are its hot row's, the source's
  -- `RestAt.cuts` carried one label down on each side.  At the hot itself
  -- (`here`) they compare the reader's row, read at one cut, with the
  -- source's rows at every cut.
  postulate
    rd-linked : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → Linked k (φᵣ N k)
    rd-cuts   : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e} → TR (P N) k e → T (shownᵇ e) → AlignedAt (Ψ′ Rs) ρ′ N k (φᵣ N k)
    rd-seen   : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) → (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
              → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → AlignedAt (Ψ′ Rs) ρ′ N u u* → Lvl true u u* q q* → u ≺ q → Alike (relMap (rel′ ad ad* al lk) N) (TR (P N)) u u*

  -- THE READER AS ANOTHER PART: its rows' and puts' order against a pair
  -- fair to it, and fair to a pair under or apart from it.
  postulate
    rd-img-apart  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k k′ e e′} → TR (P N) k e → TR (P N) k′ e′ → Unpinned e → Unpinned e′ → ¬ Lateᵣ N k → ¬ Lateᵣ N k′ → ¬ k ≡ k′
                  → ¬ φᵣ N k ⊑ φᵣ N k′
    rd-put-img    : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l k′ e′} → TR (P N) k e → Putᵣ N k l → TR (P N) k′ e′ → Unpinned e′ → ¬ Lateᵣ N k′ → k ≺ k′
                  → ¬ l ⊑ φᵣ N k′ ⊎ l ≡ φᵣ N k′
    rd-twin       : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {b u u*} → Fair (Ψ′ Rs) ρ′ N q q* b u u* → ∀ {k e} → TR (P N) k e → Unpinned e → ¬ Lateᵣ N k → Order b u u* k (φᵣ N k)
    rd-put-ahead  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (Ψ′ Rs) ρ′ N q q* true u u* → ∀ {k e l} → TR (P N) k e → Putᵣ N k l → Ahead k l u u*
    rd-pin-fair   : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {u u*} → Fair (Ψ′ Rs) ρ′ N q q* true u u* → ∀ {k r l p′} → TR (P N) k (pin r) → Putᵣ N k l → TR (Q N) l (pin p′)
                  → u* ≺ p′ → u ≺ r
    rd-fair-below : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e l ls l* ls*} → TR (P N) y e → T (shownᵇ e) → ¬ Lateᵣ N y
                  → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N (y ⊕ˡ (l ∷ ls)) (φᵣ N y ⊕ˡ (l* ∷ ls*)) (λ k → ¬ k ≡ y)
    rd-fair-apart : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {w w*} → Fair (Ψ′ Rs) ρ′ N q q* true w w* → Parts (Ψ′ Rs) ρ′ (rel′ ad ad* al lk) N w w* (λ _ → ⊤)
    rd-fair-mark  : ∀ {Sp} → Admits D′ q → Admits D*′ q* → Aligned (Ψ′ Rs) ρ′ Sp q q* → (lk : LinkedOn (Ψ′ Rs) Sp q q*)
                  → ∀ N ⦃ _ : OkAt Sp N ⦄ {y e u u* w w*} → TR (P N) y e → T (shownᵇ e) → ¬ Lateᵣ N y → y ⊑ u → φᵣ N y ⊑ u*
                  → Linked u u* → Twin u u* w w* → Fair (Ψ′ Rs) ρ′ N w w* true u u*

  rest′ : ∀ {Sp} (ad : Admits D′ q) (ad* : Admits D*′ q*) (al : Aligned (Ψ′ Rs) ρ′ Sp q q*) (lk : LinkedOn (Ψ′ Rs) Sp q q*) → Rest (Ψ′ Rs) ρ′ (rel′ ad ad* al lk)
  rest′ ad ad* al lk = record
    { linked = rd-linked ad ad* al lk ; cuts = rd-cuts ad ad* al lk
    ; seen = rd-seen ad ad* al lk ; bcorr-env = λ N → rd-bcorr-env N ⦃ src-ok lk N ⦄
    ; apart = rd-img-apart ad ad* al lk ; put-apart = rd-put-img ad ad* al lk ; twin = rd-twin ad ad* al lk
    ; put-ahead = rd-put-ahead ad ad* al lk ; pin-fair = rd-pin-fair ad ad* al lk ; fair-below = rd-fair-below ad ad* al lk ; fair-apart = rd-fair-apart ad ad* al lk
    ; fair-mark = rd-fair-mark ad ad* al lk }

-- THE CONNECT'S HOT: each reader's record, wherever it is subscribed.
opaque
  conn-hot : ∀ {Γ A} n (s : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) uρ {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) uρ*
               (env : EnvR ρ ρι ρ*) p p* (a : Admits (lw env) p) (a* : Admits (lw* env) p*)
           → ∀ {Sp₀} (Rs : ConnEnv.Src n s ρ uρ ρι ρ* uρ* env p p* a a* Sp₀) → ConnEnv.HotS n s ρ uρ ρι ρ* uρ* env p p* a a* Rs
  conn-hot n s ρ uρ ρι ρ* uρ* env p p* a a* Rs _ _ n′ q q* ad ad* al lk =
    out (rel′ ad ad* al lk) (rest′ ad ad* al lk) (subst (SameBd (Rel.Bd R₀)) (sym hD-bd) (Out.bd-pin Rs)) same-bd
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
             (lk : LinkedOn (C.Ψ′ Rs) Sp q q*) (lk′ : LinkedOn (C′.Ψ′ Rs′) Sp′ q q*) N y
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
         (λ { (r , l₀ , pu , y* , e) → r , l₀ , put→ (hs N (up y)) pu , y* , e })
    where
      module X = ReaderTab n s ρ uρ ρι ρ* uρ* E p p* a a* Rs n′ q q*
