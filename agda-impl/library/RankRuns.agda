{-# OPTIONS --safe --guardedness #-}

-- RUNS OF RANKED ROWS.  A set of rows whose values carry their instants'
-- ranks (`ranked`) is met by the runs that meet the bare one, and two sets
-- of the same rows have the same ranked runs (`ranked-alike`).
module library.RankRuns where

import Data.List as L
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (∷-injective; ∷-injectiveʳ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import denotation.Position using (Pos; root; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; end; pin; _≺_; _≼_; ⟦_⟧)
open import denotation.Read using (Run; []; _∷_; Visible)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl)
open import library.Layers using (run-has; before-last; at; at-func; seen-at; vis-end-at; laneRows)
open import library.InstantRanks using (unrankᴱ; unrank; ranked→; instant-rank; Ranks; rank-of)
import library.InstantRanks as IR
open import library.Stamps using (Met; ranked; Rank; Closes; Settles; Settled; Over; Ends; Before)
open import Data.Product.Properties using (,-injective)
open import Tree using (Obs)
open import adequacy.Complete using (reach)
open import library.CutLimit using (listed)
open import library.EnterFew using (enter-few)
open import library.MetAtEnd using (visible-unpinned)
open import library.Spread using (few-of)
open import Function using (mk⇔; module Equivalence)
open import denotation.Laws.Alike using (_≐_; rows; to; ≐-sym)

------------------------------------------------------------------------
-- Ranked rows

-- Rows alike but for their ranks, of one rank, are one.
unrank-inj : ∀ {A : Set} (e e′ : Ev (ℕ × A)) → unrankᴱ e ≡ unrankᴱ e′ → (∀ {n a m b} → e ≡ out (n , a) → e′ ≡ out (m , b) → n ≡ m) → e ≡ e′
unrank-inj (out (n , a)) (out (m , .a)) refl f = cong (λ k → out (k , a)) (f refl refl)
unrank-inj (out _)       skip           ()   _
unrank-inj (out _)       end            ()   _
unrank-inj (out _)       (pin _)        ()   _
unrank-inj skip          (out _)        ()   _
unrank-inj skip          skip           _    _ = refl
unrank-inj skip          end            ()   _
unrank-inj skip          (pin _)        ()   _
unrank-inj end           (out _)        ()   _
unrank-inj end           skip           ()   _
unrank-inj end           end            _    _ = refl
unrank-inj end           (pin _)        ()   _
unrank-inj (pin _)       (out _)        ()   _
unrank-inj (pin _)       skip           ()   _
unrank-inj (pin _)       end            ()   _
unrank-inj (pin p)       (pin .p)       refl _ = refl

ranked-func : ∀ {A : Set} {t : EmissionSet A} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′) → ∀ {y e e′} → ranked t y e → ranked t y e′ → e ≡ e′
ranked-func {t = t} fu {y} {e} {e′} x x′ = unrank-inj e e′ (fu (ranked→ {t = t} {y} {e} x) (ranked→ {t = t} {y} {e′} x′)) λ { refl refl → instant-rank (proj₂ x) (proj₂ x′) refl }

unrank-snoc : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) ys {k e} → unrank xs ≡ ys ++ [ (k , e) ] → Σ _ λ zs → Σ _ λ e′ → xs ≡ zs ++ [ (k , e′) ] × unrankᴱ e′ ≡ e
unrank-snoc []             []       ()
unrank-snoc []             (_ ∷ _)  ()
unrank-snoc ((q , e) ∷ []) []       refl = [] , e , refl , refl
unrank-snoc (_ ∷ _ ∷ _)    []       ()
unrank-snoc (x ∷ xs)       (y ∷ ys) eq with unrank-snoc xs ys (cong (L.drop 1) eq)
... | zs , e′ , refl , e = x ∷ zs , e′ , refl , e

-- The last row met is past the others.
upto-last : ∀ {A} {t : EmissionSet A} {c} xs {k e y e′} → Run t c (xs ++ [ (k , e) ]) → (y , e′) ∈ xs ++ [ (k , e) ] → y ≼ k
upto-last xs {k} {y = y} run i with ∈-++⁻ xs i
... | inj₁ m           = ≺→≼ {y} {k} (before-last xs run m)
... | inj₂ (here refl) = ≼-refl {k}

-- The last item of a list in order is past the others.
upto-end : ∀ {T : Set} hs {l t : Pos × T} → AllPairs (λ x y → proj₁ x ≺ proj₁ y) (hs ++ [ l ]) → t ∈ hs ++ [ l ] → proj₁ t ≼ proj₁ l
upto-end []       {l} _       (here refl) = ≼-refl {proj₁ l}
upto-end (h ∷ hs) {l} (a ∷ _) (here refl) = ≺→≼ {proj₁ h} {proj₁ l} (All.lookup a (∈-++⁺ʳ hs (here refl)))
upto-end (_ ∷ hs)     (_ ∷ s) (there i)   = upto-end hs s i

------------------------------------------------------------------------
-- The runs in order

In-order : ∀ {T : Set} → List (Pos × T) → Set
In-order = AllPairs (λ x y → proj₁ x ≺ proj₁ y)

------------------------------------------------------------------------
-- What is asked of either run

record Runs {A : Set} (t : EmissionSet A) : Set where
  field
    func    : ∀ {y e e′} → t y e → t y e′ → e ≡ e′
    vis-end : ∀ {q e c} → t q e → Visible e → t c end → q ≼ c
    rank-at : ∀ {q e} → t q e → Visible e → Σ ℕ (Rank t q)
    reaches : ∀ {k e} → t k e → Visible e → Σ _ λ rs → Met t (rs ++ [ (k , e) ])
    ranks   : Ranks t

  -- A run up to a row, ranked.
  reached : ∀ {k e} → t k e → Visible e → Σ _ λ rs → Σ _ λ e′ → Met (ranked t) (rs ++ [ (k , e′) ]) × unrankᴱ e′ ≡ e
  reached x v with reaches x v
  ... | rs , m with proj₁ ranks m
  ...   | rs′ , m′ , eq with unrank-snoc rs′ rs eq
  ...     | zs , e′ , refl , e = zs , e′ , m′ , e

  -- A row at or before one met is met.
  has : ∀ {rs v e k ek} → Met (ranked t) rs → ranked t v e → Visible e → v ≼ k → (k , ek) ∈ rs → (v , e) ∈ rs
  has m x v le i = run-has (ranked-func func) m x v tt le i

------------------------------------------------------------------------
-- What the batcher shows, over what it reads

placedᴸ : ∀ {Y : Set} → Pos → ℕ → ℕ → List Y → List (Pos × Ev (ℕ × Y))
placedᴸ q i n []       = []
placedᴸ q i n (y ∷ ys) = ((q ⊕ [ ix 1 ]) ⊕ [ ix i ] , out (n , y)) ∷ placedᴸ q (suc i) n ys

unrank-++ : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → unrank (xs ++ ys) ≡ unrank xs ++ unrank ys
unrank-++ []             ys = refl
unrank-++ ((q , e) ∷ xs) ys = cong ((q , unrankᴱ e) ∷_) (unrank-++ xs ys)

unrank-lane : ∀ {Y : Set} q i n (ys : List Y) → unrank (placedᴸ q i n ys) ≡ laneRows q i ys
unrank-lane q i n []       = refl
unrank-lane q i n (y ∷ ys) = cong (_ ∷_) (unrank-lane q (suc i) n ys)

lane-from : ∀ {Y : Set} q i (ys : List Y) {k n n′ y} → (k , out (n′ , y)) ∈ placedᴸ q i n ys → Σ ℕ λ i → k ≡ (q ⊕ [ ix 1 ]) ⊕ [ ix i ] × n′ ≡ n
lane-from q i (_ ∷ ys) (here refl) = i , refl , refl
lane-from q i (_ ∷ ys) (there m)   = lane-from q (suc i) ys m

------------------------------------------------------------------------
-- Runs alike but for their ranks

cell : ∀ {A : Set} {q q′ : Pos} (e e′ : Ev (ℕ × A)) → (q , unrankᴱ e) ≡ (q′ , unrankᴱ e′) → (∀ {n a m b} → q ≡ q′ → e ≡ out (n , a) → e′ ≡ out (m , b) → n ≡ m) → (q , e) ≡ (q′ , e′)
cell e e′ eq f with ,-injective eq
... | refl , eq₂ = cong (_ ,_) (unrank-inj e e′ eq₂ (f refl))

rank-prefix : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → Prefix _≡_ (unrank xs) (unrank ys)
            → (∀ {k n m a b} → (k , out (n , a)) ∈ xs → (k , out (m , b)) ∈ ys → n ≡ m) → Prefix _≡_ xs ys
rank-prefix []       ys       _        _ = []
rank-prefix (_ ∷ _)  []       ()       _
rank-prefix ((_ , e) ∷ xs) ((_ , e′) ∷ ys) (eq ∷ p) f = cell e e′ eq (λ { refl refl refl → f (here refl) (here refl) }) ∷ rank-prefix xs ys p (λ i j → f (there i) (there j))

rank-eq : ∀ {A : Set} (xs ys : List (Pos × Ev (ℕ × A))) → unrank xs ≡ unrank ys
        → (∀ {k n m a b} → (k , out (n , a)) ∈ xs → (k , out (m , b)) ∈ ys → n ≡ m) → xs ≡ ys
rank-eq []       []       _  _ = refl
rank-eq []       (_ ∷ _)  () _
rank-eq (_ ∷ _)  []       () _
rank-eq ((_ , e) ∷ xs) ((_ , e′) ∷ ys) eq f = cong₂ _∷_ (cell e e′ (proj₁ (∷-injective eq)) (λ { refl refl refl → f (here refl) (here refl) })) (rank-eq xs ys (∷-injectiveʳ eq) (λ i j → f (there i) (there j)))

unrank-ends : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) → Ends xs → Ends (unrank xs)
unrank-ends (_ ∷ _)  (here refl) = here refl
unrank-ends (_ ∷ xs) (there i)   = there (unrank-ends xs i)

ranked-ends : ∀ {A : Set} (xs : List (Pos × Ev (ℕ × A))) → Ends (unrank xs) → Ends xs
ranked-ends ((_ , out _) ∷ xs) (here ())
ranked-ends ((_ , skip) ∷ xs)  (here ())
ranked-ends ((_ , end) ∷ xs)   (here _) = here refl
ranked-ends ((_ , pin _) ∷ xs) (here ())
ranked-ends (_ ∷ xs)           (there i) = there (ranked-ends xs i)

------------------------------------------------------------------------
-- A closed program, read at the root

ranks-at : ∀ {A} (s : Obs Timeline [] A) → Ranks (at s)
ranks-at s = IR.ranks (λ {q} {e} r v → enter-few (⟦ s ⟧ []ᴬ) root {q} {e} r (visible-unpinned v)) (λ {q} → listed s root (tt , λ ()) {q})

runs-at : ∀ {A} (s : Obs Timeline [] A) → Runs (at s)
runs-at s = record
  { func    = at-func s
  ; vis-end = vis-end-at s
  ; rank-at = λ x v → rank-of (listed s root (tt , λ ()) (few-of (⟦ s ⟧ []ᴬ) root x v))
  ; reaches = λ x v → reach s (simulated s) [] (seen-at s x v) v tt
  ; ranks   = ranks-at s
  }

run-alike : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ∀ {c rs} → Run t c rs → Run t′ c rs
run-alike a [] = []
run-alike a ((((x , first) , ks , few) , v , past , least) ∷ r) =
  (((to a x , λ y → first (to (≐-sym a) y)) , ks , λ y → few (to (≐-sym a) y)) , v , past , λ y → least (to (≐-sym a) y)) ∷ run-alike a r

module _ {A : Set} {t t′ : EmissionSet A} (a : t ≐ t′) where
  private
    go : ∀ {k e} → t k e → t′ k e
    go = to a

    back : ∀ {k e} → t′ k e → t k e
    back = to (≐-sym a)

  rank-alike : ∀ {k n} → Rank t k n → Rank t′ k n
  rank-alike (is , ord , len , in-is) = is , ord , len , mk⇔
    (λ i → across (Equivalence.to in-is i))
    λ { (ne , inj₁ e) → Equivalence.from in-is (ne , inj₁ e) ; (ne , inj₂ (k , e , x , r)) → Equivalence.from in-is (ne , inj₂ (k , e , back x , r)) }

    where
      across : ∀ {k i} → Before t k i → Before t′ k i
      across (ne , inj₁ e)               = ne , inj₁ e
      across (ne , inj₂ (k , e , x , r)) = ne , inj₂ (k , e , go x , r)

  ranked-to : ∀ k e → ranked t k e → ranked t′ k e
  ranked-to _ (out _) (x , r) = go x , rank-alike r
  ranked-to _ (skip)  x       = go x
  ranked-to _ (end)   x       = go x
  ranked-to _ (pin _) x       = go x

  settles-alike : ∀ {B : Set} {f : A → List B} rs ov → Settles f t rs ov → Settles f t′ rs ov
  settles-alike     rs false _ = _
  settles-alike {f = f} rs true  s = settled _ s
    where
      settled : ∀ q → Settled f t q → Settled f t′ q
      settled nothing  _    = _
      settled (just q) left = λ x → left (back x)

  closes-alike : ∀ {B : Set} {f : A → List B} rs ov → Closes f t rs ov → Closes f t′ rs ov
  closes-alike     rs false _ = _
  closes-alike {f = f} rs true  s = settled _ s
    where
      settled : ∀ q → Over f t q → Over f t′ q
      settled nothing  _ = _
      settled (just q) (left , inj₁ (k , e , ((x , first) , ks , few) , r)) = (λ x → left (back x)) , inj₁ (k , e , ((go x , λ y → first (back y)) , ks , λ y → few (back y)) , r)
      settled (just q) (left , inj₂ (ks , spent)) = (λ x → left (back x)) , inj₂ (ks , λ x past → let (i , y , first) = spent (back x) past in i , go y , λ z → first (back z))

ranked-alike : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ranked t ≐ ranked t′
ranked-alike a = rows λ {k} {e} → ranked-to a k e , ranked-to (≐-sym a) k e
