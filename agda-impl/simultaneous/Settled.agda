{-# OPTIONS --safe --guardedness #-}

-- ONE CLOSED PROGRAM AND ITS FINITE CUTS: all a proof about a run needs
-- of the infinite case (`Run`).
--
-- What a consumer is handed is a cut's SETTLED PREFIX (`Pre`): its rows
-- before every boundary.  A prefix is finite, its rows are the run's
-- (`back`), it holds every row of the run up to where it reaches (`into`),
-- and a row with few before it is in every late one (`late`).  So a proof
-- picks a prefix, reads its table, and carries the answer back, and no
-- boundary is named: `At` is all it sees of them.
--
-- The boundaries are the program's tree's, and nothing is asked of the
-- program but that it is closed.
module simultaneous.Settled where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _≤_; _⊔_; _+_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤n+m; ≤-trans; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Few; _≺_; _≼_; enter; approx)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Limit using (Eventually; Limit; transfer)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≼-refl; ≺→≼; ≼-≺-≺; AgreeTo-trans; AgreeTo-sym; ≺-irrefl)
open import denotation.Laws.Shows using (k-shows; ∈-stable; few-down)
open import denotation.Laws.ShowsEv using (sk-approx)
open import denotation.Laws.Worlds using (Shows; Ok; Hots)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using ([])
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import simultaneous.Attribution using (Live)
open import simultaneous.Carry using (live-ag)
open import simultaneous.CutLimit using (cut-exact; cuts-reach)
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonTree using (Cut; bdM)
open import simultaneous.Listing using (Listing; listed-ag; listed-exact; listC; listC-ok)
open import simultaneous.RootDeep using (few-clear)
open import simultaneous.TableCorr using (keys; in-keys)
open import simultaneous.TableDen using (Admits; none; dbd)
open import simultaneous.TableKit using (Rows; ag-≃)
open import simultaneous.TreeBounded using (tree-bounded)

------------------------------------------------------------------------
-- Between cuts

-- Before a cut's boundaries, a deeper cut holds its rows, and it the
-- deeper's.
-- The settled prefix at `N` reaches `k`.
record Reaches {X : Set} (c : ℕ → EmissionSet X) (Bd : ℕ → Pos → Tag → Set) (N : ℕ) (k : Pos) : Set where
  constructor reaches
  field clear : Cuts.Clear c Bd N k

module Prefix {X : Set} (c : ℕ → EmissionSet X) (Bd : ℕ → Pos → Tag → Set) where
  At : ℕ → Pos → Set
  At = Reaches c Bd

  -- The rows it holds.
  Pre : ℕ → EmissionSet X
  Pre N k e = At N k × c N k e

  down : ∀ {N k q} → k ≼ q → At N q → At N k
  down {k = k} {q} kq (reaches cl) = reaches λ {b} bd → ≼-≺-≺ {k} {q} {b} kq (cl bd)

module Along {X : Set} {c : ℕ → EmissionSet X} {Bd : ℕ → Pos → Tag → Set} (B : Cuts.Bounded c Bd) where
  open Prefix c Bd

  same : ∀ {N N′ k} → N ≤ N′ → At N k → AgreeTo k (c N) (c N′)
  same {N} {k = k} le (reaches cl) = Cuts.Bounded.fwd B {N} {k} cl le

  deeper : ∀ {N N′ k e} → N ≤ N′ → At N k → c N k e → c N′ k e
  deeper {k = k} le cl = proj₁ (upto (same le cl) (≼-refl {k}))

  shallower : ∀ {N N′ k e} → N ≤ N′ → At N k → c N′ k e → c N k e
  shallower {k = k} le cl = proj₂ (upto (same le cl) (≼-refl {k}))

  live : ∀ {N N′ k} → N ≤ N′ → At N k → Live (c N) k → Live (c N′) k
  live {k = k} le cl = live-ag (same le cl) (≼-refl {k})

------------------------------------------------------------------------
-- The run

module Run (m : Bool) (n : ℕ) {X : Set} (R : Obs Timeline [] X) (p : Pos) (ok : Admits none p) where
  run : EmissionSet X
  run = enter (approx n R []) p

  -- No hot in scope.
  ok₀ : Ok (Hots []) p
  ok₀ = proj₁ (proj₁ ok) , λ ()

  -- A cut at least three rows deep: past the elaboration's own leaves.
  cut : ℕ → EmissionSet X
  cut = Cut n R (λ _ → []) p

  Bd : ℕ → Pos → Tag → Set
  Bd = bdM m n R (λ _ → []) (λ _ → tt) (dbd none) p

  open Prefix cut Bd public

  bounded : Cuts.Bounded cut Bd
  bounded = tree-bounded m n R (λ _ → []) (λ _ → tt) none p ok

  open Along bounded public

  rows : ℕ → List Pos
  rows N = keys (listC (3 + N) n R [] p)

  private
    L : ℕ → Tb.Listed X
    L N = proj₁ (listC-ok (3 + N) n R tt p)

    eq : ∀ N → listC (3 + N) n R [] p ≡ just (L N)
    eq N = proj₁ (proj₂ (listC-ok (3 + N) n R tt p))

    ex : ∀ N → Exact (L N) (enter (capprox (3 + N) n R []) p)
    ex N = cut-exact (3 + N) n R p

    exact : ∀ N → Exact (L N) (cut N)
    exact N = record
      { sound = λ mr → L N , eq N , mr
      ; complete = λ (L′ , q , r) → subst (λ l → Rows l _ _) (just-injective (trans (sym q) (eq N))) r }

  -- THE RUN IS THE LIMIT OF ITS CUTS.
  reach : Limit cut run
  reach fw = let (N₀ , ag) = cuts-reach R p ok₀ n fw in N₀ , λ N le →
    ag-≃ (λ x → x) (λ x → x) (λ x → sound (exact N) (complete (ex N) x)) (λ x → sound (ex N) (complete (exact N) x)) (ag (3 + N) (≤-trans le (m≤n+m N 3)))

  -- WHEREVER FINITELY MANY ROWS PRECEDE, THEY ARE LISTED: a cut's are.
  listing : Listing run
  listing {q} = transfer reach listed-ag λ N _ → listed-exact (exact N) q

  -- And every late enough prefix reaches it.
  settle : ∀ {q} → Few run q → Eventually λ N → At N q
  settle {q} fw@(ks , few) = proj₁ (reach fw) , λ N le → reaches (few-clear m n R p ok ks (≤-trans (n≤1+n _) (≤-trans le (m≤n+m N 3)))
    λ {y} x yq → few (proj₂ (upto (proj₂ (reach fw) N le) (≺→≼ {y} {q} yq)) x) yq)

  -- An approximant shows its hangs (`denotation.Laws.ShowsEv.sk-approx`).
  shows : Shows run
  shows = k-shows (λ k → sk-approx k n R [] (λ ()) p ok₀)

  -- Where every reached row before a position is listed, every row is: it
  -- has few rows before it, not not, and membership is decidable.
  reached-few : ∀ q (ls : List Pos) → (∀ {y e} → run y e → y ≺ q → Few run y → y ∈ ls) → Few run q
  reached-few q ls h = ls , λ {y} x yq → ∈-stable λ ¬in →
    shows {q} (ls , λ x′ fy yv → h x′ yv fy) λ fq → ¬in (h x yq (few-down fq (≺→≼ {y} {q} yq)))

  -- A PREFIX IS THE RUN'S, as far as it reaches: every deeper cut agrees
  -- with it, so every reached row is its own.
  agree : ∀ {N q} → At N q → AgreeTo q run (cut N)
  agree {N} {q} cl = AgreeTo-trans (proj₂ (reach fq) M (m≤m⊔n _ N)) (AgreeTo-sym (same (m≤n⊔m (proj₁ (reach fq)) N) cl))
    where
      fq : Few run q
      fq = reached-few q (rows N) λ {y} {e} x yq fy →
        in-keys (shallower (m≤n⊔m (proj₁ (reach fy)) N) (down (≺→≼ {y} {q} yq) cl)
          (proj₁ (upto (proj₂ (reach fy) _ (m≤m⊔n _ N)) {y} {e} (≼-refl {y})) x))

      M : ℕ
      M = proj₁ (reach fq) ⊔ N

  into : ∀ {N k e} → At N k → run k e → Pre N k e
  into {k = k} cl x = cl , proj₁ (upto (agree cl) (≼-refl {k})) x

  back : ∀ {N k e} → Pre N k e → run k e
  back {k = k} (cl , x) = proj₂ (upto (agree cl) (≼-refl {k})) x

  -- So few rows of the run precede it.
  few : ∀ {N q} → At N q → Few run q
  few {N} cl = rows N , λ {k} x kq → in-keys (proj₁ (upto (agree cl) (≺→≼ {k} kq)) x)

  live-run : ∀ {N k} → At N k → Live run k → Live (cut N) k
  live-run {k = k} cl = live-ag (agree cl) (≼-refl {k})

  live-cut : ∀ {N k} → At N k → Live (cut N) k → Live run k
  live-cut {k = k} cl = live-ag (AgreeTo-sym (agree cl)) (≼-refl {k})

  -- A row with few before it is in every late prefix.
  late : ∀ {k e} → run k e → Few run k → Eventually λ N → Pre N k e
  late x fw = proj₁ (settle fw) , λ N le → into (proj₂ (settle fw) N le) x

  -- A RUN THAT HALTS HAS NO BOUNDARY LEFT: past the count of its rows a
  -- cut would have more than all of them before one.
  halts : (ks : List Pos) → (∀ {k e} → run k e → k ∈ ks) → Eventually λ N → ∀ {b g} → Bd N b g → ⊥
  halts ks every = proj₁ (settle (fw p)) , λ N le {b} bd → ≺-irrefl {b} (Reaches.clear (proj₂ (settle (fw b)) N le) bd)
    where
      fw : ∀ q → Few run q
      fw q = ks , λ x _ → every x
