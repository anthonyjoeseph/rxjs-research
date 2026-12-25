{-# OPTIONS --guardedness #-}

-- THE COMBINED SCAN'S ROWS (`Comb.comb-to`), listed at any cut.  Each
-- value the scan's source shows is folded into the flatMap's state and
-- emits what the step sends: the row itself for a branch's value, a mark
-- or nothing for a mark (`EachOf`).  So a value the source shows at `k`
-- gives a marker at `k`'s first child, what it sends under its second,
-- and that lane's end, a skip; every other row of the source stays where
-- it is.
module simultaneous.CombRows where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_)
open import Data.Maybe using (Maybe; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; mergeᶠ; of; flatMap; scan)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_; _≼_; module Merge; module Scan)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl; ≺-≼-≺; ≺-ext; ≼-or-≻; ≼-split)
open import denotation.Laws.Worlds using (InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; Branch; flat; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (_⊕ˡ_)
open import simultaneous.TableDen using (DenOf; Admits; tab-at)
open import simultaneous.ListTR using (laneD; ent; merge-tr; scan-tr; self-exact; module NthAny; module AccOf)
open import simultaneous.MergeEach using (below-before)
open import simultaneous.OfRows using (OfRow; oi; oe; of-rows)
open import simultaneous.FedRows using (Scope; hb; module Fed)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; Input; Out; react; each; combined)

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

------------------------------------------------------------------------
-- The scan

module Comb {A B Θ} n (op : FlatOp) (tk : Obs Timeline (Scope A B Θ) (ℕ × Routes))
  {ρ : ℕ → All Tb.Listed (Scope A B Θ)} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (q : Pos) (ad : Admits D q) (N : ℕ)
  (stat : ∀ b {k e} → hb (ρ N) b k e → ∀ zs → (q ⊕ˡ zs) ≺ k)
  (one : ∀ b {c c′} → hb (ρ N) b c end → hb (ρ N) b c′ end → c ≡ c′)
  (ord : ∀ b {l c e} → hb (ρ N) b l e → hb (ρ N) b c end → ∀ y → (l ⊕ [ y ]) ≼ (c ⊕ [ y ])) where

  open Fed n tk uρ D q ad N stat one ord public

  private
    z₀ : Out B
    z₀ = flat root 0 0 false false false 0 0 0 0 [] , []

    M : Set
    M = Maybe (Input B)

    ST : EmissionSet (Out B)
    ST = Scan.ScanT (react op) z₀ Src

    module E = EachOf n proj₂ (scan (react op) z₀ takenO) uρ D q ad N

    st-to : ∀ {k e} → E.O k e → ST k e
    st-to = Equivalence.to (scan-tr (3 + N) n (react op) z₀ takenO (uρ N) q)

    st-fr : ∀ {k e} → ST k e → E.O k e
    st-fr = Equivalence.from (scan-tr (3 + N) n (react op) z₀ takenO (uρ N) q)

  -- THE COMBINED SCAN.
  Cb : EmissionSet (IE B)
  Cb = TR (listC (3 + N) n (combined op tk) (ρ N) q)

  data CombRow : Pos → Ev (IE B) → Set where
    c-skip : ∀ {k} → SrcRow k skip → CombRow k skip
    c-in   : ∀ {k v} → SrcRow k (out v) → CombRow (k ⊕ [ ix 0 ]) skip
    c-out  : ∀ {k v} → SrcRow k (out v) → ∀ st (i : Fin (length (proj₂ (react op st v))))
             → CombRow (k ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (proj₂ (react op st v)) i))
    c-last : ∀ {k v} → SrcRow k (out v) → CombRow (k ⊕ [ ix 1 ] ⊕ [ last ]) skip
    c-end  : ∀ {c} → Bend c → CombRow (c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]) end

  private
    acc-src : ∀ {k b} → Scan.Acc (react op) z₀ Src k b → Σ M λ v → Σ (Out B) λ st → Src k (out v) × b ≡ react op st v
    acc-src (Scan.acc₀ {a = v} x _)             = v , z₀ , x , refl
    acc-src (Scan.acc {b = b} {a′ = v} _ x _ _) = v , b , x , refl

    end-src : ∀ {k} → SrcRow k end → Σ Pos λ c → Bend c × k ≡ c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]
    end-src (s-wt _ ())
    end-src (s-br _ {e₀ = out _} _ _ ())
    end-src (s-br _ {e₀ = skip} _ _ ())
    end-src (s-br _ {e₀ = pin _} _ _ ())
    end-src (s-end be) = _ , be , refl

  comb-to : (∀ {k r} → ¬ Wt k (pin r)) → ∀ {k e} → Cb k e → CombRow k e
  comb-to np x = go (E.ea-to x)
    where
      src : ∀ {k e} → Src k e → SrcRow k e
      src y = src-to y (λ w → np w)

      val : ∀ {k b} → E.O k (out b) → Σ M λ v → Σ (Out B) λ st → Src k (out v) × b ≡ react op st v
      val y with st-to y
      ... | Scan.sval a = acc-src a

      pin-no : ∀ {k r} → SrcRow k (pin r) → ⊥
      pin-no (s-wt y _) = np y
      pin-no (s-br _ {e₀ = out _} _ _ ())
      pin-no (s-br _ {e₀ = skip} _ _ ())
      pin-no (s-br _ {e₀ = pin _} _ _ ())
      pin-no (s-br _ {e₀ = end} _ _ ())

      go : ∀ {k e} → E.EaRow k e → CombRow k e
      go (E.e-skip y) with st-to y
      ... | Scan.sstep y′ = c-skip (src y′)
      go (E.e-pin y) with st-to y
      ... | Scan.spin y′ = ⊥-elim (pin-no (src y′))
      go (E.e-in y) with val y
      ... | (v , st , y′ , _) = c-in (src y′)
      go (E.e-item y i) with val y
      ... | (v , st , y′ , refl) = c-out (src y′) st i
      go (E.e-last y) with val y
      ... | (v , st , y′ , _) = c-last (src y′)
      go (E.e-end y) with st-to y
      ... | Scan.send y′ with end-src (src y′)
      ...   | (c , be , refl) = c-end be

  -- What each row of the source sends.
  skip-cb : ∀ {k} → Src k skip → Cb k skip
  skip-cb y = E.ea-fr (E.e-skip (st-fr (Scan.sstep y)))

  end-cb : ∀ {c} → Bend c → Cb (c ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ last ]) end
  end-cb be = E.ea-fr (E.e-end (st-fr (Scan.send (end-fr be))))

  -- A value's fold.
  fold : ∀ {k v} → Src k (out v) → Σ (Out B) λ st → E.O k (out (react op st v))
  fold {k} {v} y with listC-ok (3 + N) n takenO (uρ N) q
  ... | (L , eq , u) with NthAny.nth-any (self-exact eq u) y
  ...   | (i , nt) with AccOf.acc-of (react op) z₀ Src nt
  ...     | (b , a) = b , st-fr (Scan.sval a)

  in-cb : ∀ {k v} → Src k (out v) → Cb (k ⊕ [ ix 0 ]) skip
  in-cb y = E.ea-fr (E.e-in (proj₂ (fold y)))

  last-cb : ∀ {k v} → Src k (out v) → Cb (k ⊕ [ ix 1 ] ⊕ [ last ]) skip
  last-cb y = E.ea-fr (E.e-last (proj₂ (fold y)))

  out-cb : ∀ {k v} → Src k (out v) → Σ (Out B) λ st → ∀ (i : Fin (length (proj₂ (react op st v)))) → Cb (k ⊕ [ ix 1 ] ⊕ [ ix (toℕ i) ]) (out (lookup (proj₂ (react op st v)) i))
  out-cb y with fold y
  ... | (st , y′) = st , λ i → E.ea-fr (E.e-item y′ i)
