{-# OPTIONS --safe --guardedness #-}

-- ONE CLOSED PROGRAM AND ITS FINITE CUTS: all a proof about a run needs
-- of the infinite case (`Run`).
--
-- A cut is CLEAR of a position with every boundary past it.  Clear, it
-- holds the run's rows up to there and no others (`agree`), and a cut
-- deep enough is clear of any position with few rows before it
-- (`settle`).  So a proof picks a clear cut, reads its table, and carries
-- the answer back: a property of the rows up to a position that holds on
-- every clear cut holds of the run (`denotation.Laws.Limit.transfer`,
-- over `reach`).
--
-- The boundaries are the program's tree's, and nothing is asked of the
-- program but that it is closed.
module simultaneous.Settled where

open import Data.Bool using (Bool)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _≤_; _⊔_; _+_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤n+m; ≤-trans; n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)

open import Tree using (Obs)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Few; _≺_; _≼_; enter; approx)
open import denotation.Laws.Cut using (capprox)
open import denotation.Laws.Limit using (Eventually; Limit; transfer)
open import denotation.Laws.Modulus using (AgreeTo; upto; ≼-refl; ≺→≼; ≼-≺-≺; AgreeTo-trans; AgreeTo-sym)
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
module Along {X : Set} {c : ℕ → EmissionSet X} {Bd : ℕ → Pos → Tag → Set} (B : Cuts.Bounded c Bd) where
  open Cuts c Bd using (Clear)

  down : ∀ {N k q} → k ≼ q → Clear N q → Clear N k
  down {k = k} {q} kq cl {b} bd = ≼-≺-≺ {k} {q} {b} kq (cl bd)

  deeper : ∀ {N N′ k e} → N ≤ N′ → Clear N k → c N k e → c N′ k e
  deeper {N} {k = k} le cl = proj₁ (upto (Cuts.Bounded.fwd B {N} {k} cl le) (≼-refl {k}))

  shallower : ∀ {N N′ k e} → N ≤ N′ → Clear N k → c N′ k e → c N k e
  shallower {N} {k = k} le cl = proj₂ (upto (Cuts.Bounded.fwd B {N} {k} cl le) (≼-refl {k}))

  live : ∀ {N N′ k} → N ≤ N′ → Clear N k → Live (c N) k → Live (c N′) k
  live {N} {k = k} le cl = live-ag (Cuts.Bounded.fwd B {N} {k} cl le) (≼-refl {k})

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

  open Cuts cut Bd using (Clear)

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

  -- And every deep enough cut is clear, as well as agreeing.
  settle : ∀ {q} → Few run q → Eventually λ N → Clear N q
  settle {q} fw@(ks , few) = proj₁ (reach fw) , λ N le → few-clear m n R p ok ks (≤-trans (n≤1+n _) (≤-trans le (m≤n+m N 3)))
    λ {y} x yq → few (proj₂ (upto (proj₂ (reach fw) N le) (≺→≼ {y} {q} yq)) x) yq

  -- An approximant shows its hangs (`denotation.Laws.ShowsEv.sk-approx`).
  shows : Shows run
  shows = k-shows (λ k → sk-approx k n R [] (λ ()) p ok₀)

  -- Where every reached row before a position is listed, every row is: it
  -- has few rows before it, not not, and membership is decidable.
  reached-few : ∀ q (ls : List Pos) → (∀ {y e} → run y e → y ≺ q → Few run y → y ∈ ls) → Few run q
  reached-few q ls h = ls , λ {y} x yq → ∈-stable λ ¬in →
    shows {q} (ls , λ x′ fy yv → h x′ yv fy) λ fq → ¬in (h x yq (few-down fq (≺→≼ {y} {q} yq)))

  -- Where every reached row is listed, every row is.
  every-listed : (ls : List Pos) → (∀ {y e} → run y e → Few run y → y ∈ ls) → ∀ {y e} → run y e → y ∈ ls
  every-listed ls h {y} x = ∈-stable λ ¬in → shows {y} (ls , λ x′ fy _ → h x′ fy) λ fy → ¬in (h x fy)

  -- A CLEAR CUT IS THE RUN, up to there: every deeper cut agrees with it,
  -- so every reached row is its own.
  agree : ∀ {N q} → Clear N q → AgreeTo q run (cut N)
  agree {N} {q} cl = AgreeTo-trans (proj₂ (reach fq) M (m≤m⊔n _ N)) (AgreeTo-sym (Cuts.Bounded.fwd bounded {N} {q} cl (m≤n⊔m (proj₁ (reach fq)) N)))
    where
      fq : Few run q
      fq = reached-few q (rows N) λ {y} {e} x yq fy →
        in-keys (shallower {N} {proj₁ (reach fy) ⊔ N} {y} (m≤n⊔m (proj₁ (reach fy)) N) (down {N} {y} {q} (≺→≼ {y} {q} yq) cl)
          (proj₁ (upto (proj₂ (reach fy) _ (m≤m⊔n _ N)) {y} {e} (≼-refl {y})) x))

      M : ℕ
      M = proj₁ (reach fq) ⊔ N

  into : ∀ {N k e} → Clear N k → run k e → cut N k e
  into {N} {k} cl = proj₁ (upto (agree {N} {k} cl) (≼-refl {k}))

  back : ∀ {N k e} → Clear N k → cut N k e → run k e
  back {N} {k} cl = proj₂ (upto (agree {N} {k} cl) (≼-refl {k}))

  -- So few rows of the run precede it.
  few : ∀ {N q} → Clear N q → Few run q
  few {N} {q} cl = rows N , λ {k} x kq → in-keys (proj₁ (upto (agree {N} {q} cl) (≺→≼ {k} {q} kq)) x)
