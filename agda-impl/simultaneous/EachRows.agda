{-# OPTIONS --safe --guardedness #-}

-- AN `each`'S ROWS (`EachOf`), listed at any cut: a value its source
-- shows at `k` gives a marker at `k`'s first child, what it sends under
-- its second, and that lane's end, a skip; every other row of the source
-- stays where it is.  And a hot's rows as a reader past its subscription
-- reads them (`rj-to`, `rj-fr`).
module simultaneous.EachRows where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.List using (List; []; [_]; length; lookup)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Rejoin; shown; heard; ended; late; _≺_; _≼_; module Merge)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl; ≺-≼-≺; ≺-ext; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Listing using (listC; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDen using (DenOf; Admits; tab-at)
open import simultaneous.TableRows using (unpin)
open import simultaneous.ListTR using (laneD; ent; merge-tr)
open import simultaneous.MergeEach using (below-before)
open import simultaneous.OfRows using (OfRow; oi; oe; of-rows)

open Elaborate {C = Timeline} ending using (each)

-- A row of `H`, read by a reader at `s`: one `sub` down, a pin a skip.
Rd : ∀ {X : Set} → EmissionSet X → Pos → EmissionSet X
Rd {X} H s k e = Σ Pos λ l → Σ (Ev X) λ e₀ → H l e₀ × k ≡ l ⊕ [ sub s ] × e ≡ unpin e₀

rj-to : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {k e} → Rejoin s H k e → Rd H s k e
rj-to         sp (shown {e = out _} h _ _) = _ , _ , h , refl , refl
rj-to         sp (shown {e = skip} h _ _)  = _ , _ , h , refl , refl
rj-to         sp (heard h _)    = _ , _ , h , refl , refl
rj-to         sp (ended h _)    = _ , _ , h , refl , refl
rj-to {s = s} sp (late {c} h le) = ⊥-elim (≺-irrefl {s} (≺-≼-≺ {s} {c} {s} (sp h) le))

rj-fr : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {l} e₀ → H l e₀ → Rejoin s H (l ⊕ [ sub s ]) (unpin e₀)
rj-fr sp (out _) h = shown h tt (sp h)
rj-fr sp skip    h = shown h tt (sp h)
rj-fr sp (pin _) h = heard h (sp h)
rj-fr sp end     h = ended h (sp h)

------------------------------------------------------------------------
-- What each value sends, in turn

module EachOf {Γ} {X Y : Set} n (g : X → List Y) (s : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N))
  (D : DenOf ρ) (q : Pos) (ad : Admits D q) (N : ℕ) where

  -- The source.
  O : EmissionSet X
  O = TR (listC (3 + N) n s (ρ N) q)

  data EaRow : Pos → Ev Y → Set where
    e-skip : ∀ {k} → O k skip → EaRow k skip
    e-pin  : ∀ {k r} → O k (pin r) → EaRow k (pin r)
    e-in   : ∀ {k x} → O k (out x) → EaRow (k ⊕ [ ix 0 ]) skip
    e-item : ∀ {k x} → O k (out x) → (i : Fin (length (g x))) → EaRow (k ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (g x) i))
    e-last : ∀ {k x} → O k (out x) → EaRow (k ⊕ [ ix 1 ] ⊕ [ last ]) skip
    e-end  : ∀ {k} → O k end → EaRow k end

  private
    module I = InvAt (tab-at n s uρ D ad N)

    f : X → Obs Timeline Γ Y
    f x = of (g x)

    open Merge (laneD (3 + N) n f (ρ N)) O using (JoinT; Done; val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

    before-end : ∀ {k x c} → O k (out x) → O c end → k ≺ c
    before-end {k} {x} {c} xo xc with ≼-or-≻ c k
    ... | inj₂ lt = lt
    ... | inj₁ le with ≼-split {c} {k} le
    ...   | inj₁ lt with I.quiet xc xo lt
    ...     | (_ , () , _)
    before-end {k} {x} {c} xo xc | inj₁ le | inj₂ refl with I.func xo xc
    ... | ()

    -- A value's lane ends before the source does.
    lane-early : ∀ {k x c} → O k (out x) → O c end → (k ⊕ [ ix 1 ] ⊕ [ last ]) ≺ c
    lane-early xo xc = below-before (tab-at n s uρ D ad N) xo xc (before-end xo xc) (ix 1) last

    ends-by : ∀ {k} → O k end → Done k
    ends-by {k} xc = (k , xc , ≼-refl {k}) , λ {c} {x} xo _ _ _ → c ⊕ [ ix 1 ] ⊕ [ last ] ,
      (ent (3 + N) n (f x) (uρ N) (c ⊕ [ ix 1 ]) (Equivalence.from (of-rows (3 + N) n (g x) (c ⊕ [ ix 1 ])) oe) , ≺-ext (c ⊕ [ ix 1 ]) []) ,
      ≺→≼ {c ⊕ [ ix 1 ] ⊕ [ last ]} {k} (lane-early xo xc)

    no-done : ∀ {k x} → O k (out x) → ¬ Done (k ⊕ [ ix 1 ] ⊕ [ last ])
    no-done {k} xo ((c , xc , le) , _) = ≺-irrefl {k ⊕ [ ix 1 ] ⊕ [ last ]} (≺-≼-≺ {k ⊕ [ ix 1 ] ⊕ [ last ]} {c} {k ⊕ [ ix 1 ] ⊕ [ last ]} (lane-early xo xc) le)

    of→ : ∀ {k x l e} → TR (listC (3 + N) n (f x) (ρ N) (k ⊕ [ ix 1 ])) l e → OfRow (k ⊕ [ ix 1 ]) (g x) l e
    of→ {k} {x} = Equivalence.to (of-rows (3 + N) n (g x) (k ⊕ [ ix 1 ]))

    of← : ∀ {k x l e} → OfRow (k ⊕ [ ix 1 ]) (g x) l e → TR (listC (3 + N) n (f x) (ρ N) (k ⊕ [ ix 1 ])) l e
    of← {k} {x} = Equivalence.from (of-rows (3 + N) n (g x) (k ⊕ [ ix 1 ]))

    to′ : ∀ {k e} → JoinT k e → EaRow k e
    to′ (val x)      = e-in x
    to′ (step x)     = e-skip x
    to′ (opin x)     = e-pin x
    to′ (oend x _)   = e-end x
    to′ (opass x nd) = ⊥-elim (nd (ends-by x))
    to′ (lane {q = k} x _ ((y , _) , _) _ w) with of→ {k} y
    ... | oi i = e-item x i
    ... | oe   = ⊥-elim w
    to′ (lend {q = k} x _ ((y , _) , _) _ _ d) with of→ {k} y
    ... | oe = ⊥-elim (no-done x d)
    to′ (lpass {q = k} x _ ((y , _) , _) _ _ _) with of→ {k} y
    ... | oe = e-last x
    to′ (hand _ _ _ _ ())
    to′ (left {q = k} x _ ((y , _) , _) _ _) with of→ {k} y
    ... | ()
    to′ (run () _)
    to′ (rend () _ _)
    to′ (rpass () _ _)
    to′ (rhand () _)

    fr′ : ∀ {k e} → EaRow k e → JoinT k e
    fr′ (e-skip x)       = step x
    fr′ (e-pin x)        = opin x
    fr′ (e-in x)         = val x
    fr′ (e-item {k} {x} xo i) = lane xo tt (ent (3 + N) n (f x) (uρ N) (k ⊕ [ ix 1 ]) (of← {k} (oi i)) , ≺-ext (k ⊕ [ ix 1 ]) []) (λ ()) tt
    fr′ (e-last {k} {x} xo)   = lpass xo tt (ent (3 + N) n (f x) (uρ N) (k ⊕ [ ix 1 ]) (of← {k} oe) , ≺-ext (k ⊕ [ ix 1 ]) []) (λ ()) (λ ()) (no-done xo)
    fr′ (e-end x)        = oend x (ends-by x)

  ea-to : ∀ {k e} → TR (listC (3 + N) n (each g s) (ρ N) q) k e → EaRow k e
  ea-to x = to′ (Equivalence.to (merge-tr (3 + N) n f s (uρ N) q) x)

  ea-fr : ∀ {k e} → EaRow k e → TR (listC (3 + N) n (each g s) (ρ N) q) k e
  ea-fr r = Equivalence.from (merge-tr (3 + N) n f s (uρ N) q) (fr′ r)
