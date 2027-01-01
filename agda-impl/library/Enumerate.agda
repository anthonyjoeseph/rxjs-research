{-# OPTIONS --safe --guardedness #-}

-- A STREAM'S VALUES, NUMBERED.  Each value a run meets is the next one of
-- its stream, read through a function picking values out of events
-- (`run-enum`), and the same for values carried with a rank
-- (`carried-enum`).
module library.Enumerate where

import Data.List as L
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Properties using (length-++; length-map; ++-assoc)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_; _≤_; _+_; z≤n)
open import Data.Nat.Properties using (+-suc; +-identityʳ; ≤-pred; n<1+n; _<?_; ≮⇒≥; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_; _≼_; module Values)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws.Modulus using (≼-split; ≼-antisym; ≼-refl; ≺→≼; ≼-trans; ≼-≺-≺)
open import denotation.Laws.Nth using (module Nths)
open import library.Stamps using (Met; ranked; Rank; outs; carried)
open import library.InstantRanks using (unrank)
open import library.Layers using (run-tail)
open import library.Project using (run-prefix)
open import library.Attribution using (Live; Single; V; vrow)
open Values using (Nth; Next; first; next)
open Equivalence using (to; from)

------------------------------------------------------------------------
-- A stream's values, one row at a time

-- A run's values through `f`, each at its row.
picks : ∀ {X A : Set} → (X → List A) → List (Pos × Ev X) → List (Pos × A)
picks f []                 = []
picks f ((q , out x) ∷ rs) = L.map (q ,_) (f x) ++ picks f rs
picks f ((_ , skip) ∷ rs)  = picks f rs
picks f ((_ , end) ∷ rs)   = picks f rs
picks f ((_ , pin _) ∷ rs) = picks f rs

picks-++ : ∀ {X A : Set} (f : X → List A) xs ys → picks f (xs ++ ys) ≡ picks f xs ++ picks f ys
picks-++ f []                 ys = refl
picks-++ f ((q , out x) ∷ xs) ys = trans (cong (L.map (q ,_) (f x) ++_) (picks-++ f xs ys)) (sym (++-assoc (L.map (q ,_) (f x)) (picks f xs) (picks f ys)))
picks-++ f ((_ , skip) ∷ xs)  ys = picks-++ f xs ys
picks-++ f ((_ , end) ∷ xs)   ys = picks-++ f xs ys
picks-++ f ((_ , pin _) ∷ xs) ys = picks-++ f xs ys

-- The i-th, (i+1)-th, ... values of `t` through `f`, each before every end.
data Enum {X A : Set} (f : X → List A) (t : EmissionSet X) : ℕ → List (Pos × A) → Set where
  []  : ∀ {i} → Enum f t i []
  _∷_ : ∀ {i q a vs} → Nth (V f t) i q a × Live t q → Enum f t (suc i) vs → Enum f t i ((q , a) ∷ vs)

-- The last of them is the (i + its place)-th.
enum-snoc : ∀ {X A : Set} {f : X → List A} {t i} xs {k a} → Enum f t i (xs ++ [ (k , a) ]) → Nth (V f t) (i + length xs) k a × Live t k
enum-snoc {f = f} {t} {i} []       {k} {a} ((n , l) ∷ []) = subst (λ j → Nth (V f t) j k a) (sym (+-identityʳ i)) n , l
enum-snoc {f = f} {t} {i} (_ ∷ xs) {k} {a} (_ ∷ en) with enum-snoc xs en
... | n , l = subst (λ j → Nth (V f t) j k a) (sym (+-suc i (length xs))) n , l

-- Where a reader at `c` stands among the values: `i` of them met, every
-- later one past `c`.
data Prev {X A : Set} (f : X → List A) (t : EmissionSet X) : Maybe Pos → ℕ → Set where
  pre₀ : ∀ {c} → (∀ {k a} → V f t k (out a) → After c k) → Prev f t c 0
  pre  : ∀ {c₀ i q a} → Nth (V f t) i q a → q ≼ c₀ → (∀ {k b} → V f t k (out b) → q ≺ k → c₀ ≺ k) → Prev f t (just c₀) (suc i)

module Enumerate {X A : Set} {f : X → List A} (sv : Single f) {t : EmissionSet X}
                 (func : ∀ {y e e′} → t y e → t y e′ → e ≡ e′) where
  private
    module N = Nths (V f t)

    vrow-row : ∀ {k a} → V f t k (out a) → Σ X λ x → t k (out x)
    vrow-row (vrow r _) = _ , r

    -- A row carrying no value is no value row.
    no-val : ∀ {q e a} → t q e → (∀ {x} → e ≡ out x → f x ≡ []) → V f t q (out a) → ⊥
    no-val r nv (vrow r′ fx) with func r r′
    ... | refl with () ← trans (sym (nv refl)) fx

    -- Past a row carrying no value, a value met no earlier lies strictly after.
    past : ∀ {c q e} → t q e → (∀ {x} → e ≡ out x → f x ≡ []) → (∀ {k e′} → t k e′ → Visible e′ → After c k → q ≼ k)
         → ∀ {k b} → V f t k (out b) → After c k → q ≺ k
    past {q = q} r nv least {k} vk ak with ≼-split {q} {k} (least (proj₂ (vrow-row vk)) tt ak)
    ... | inj₁ lt   = lt
    ... | inj₂ refl = ⊥-elim (no-val r nv vk)

    -- The reader moves past a row carrying no value.
    skip-prev : ∀ {c q e i} → t q e → (∀ {x} → e ≡ out x → f x ≡ []) → After c q
              → (∀ {k e′} → t k e′ → Visible e′ → After c k → q ≼ k) → Prev f t c i → Prev f t (just q) i
    skip-prev {c} {q} r nv aq least (pre₀ all) =
      pre₀ λ {k} vk → past {c = c} {q = q} r nv least {k} vk (all vk)
    skip-prev {q = q} r nv aq least (pre {c₀} {q = q₀} n q₀c₀ later) =
      pre n (≺→≼ {q₀} {q} (≼-≺-≺ {q₀} {c₀} {q} q₀c₀ aq)) λ {k} vk q₀k → past {c = just c₀} {q = q} r nv least {k} vk (later vk q₀k)

    -- The value met next is the next value.
    nth-of : ∀ {c q i a} → V f t q (out a) → After c q → (∀ {k e′} → t k e′ → Visible e′ → After c k → q ≼ k)
           → Prev f t c i → Nth (V f t) i q a
    nth-of vq aq least (pre₀ all) = first vq λ vk → least (proj₂ (vrow-row vk)) tt (all vk)
    nth-of {q = q} vq aq least (pre {c₀} {q = q₀} n q₀c₀ later) =
      next n vq (≼-≺-≺ {q₀} {c₀} {q} q₀c₀ aq) λ vk q₀k → least (proj₂ (vrow-row vk)) tt (later vk q₀k)

  enum-go : ∀ {c rs i} → Run t c rs → Prev f t c i → Enum f t i (picks f rs) × Prev f t (cursor c rs) (i + length (picks f rs))
  enum-go {i = i} [] p = [] , subst (Prev f t _) (sym (+-identityʳ i)) p
  enum-go {rs = (q , out x) ∷ rs} {i} ((((r , live) , _) , _ , aq , least) ∷ run) p with sv x
  ... | inj₁ fx rewrite fx = enum-go run (skip-prev {q = q} r (λ { refl → fx }) aq least p)
  ... | inj₂ (a , fx) rewrite fx with nth-of {q = q} (vrow r fx) aq least p
  ...   | n with enum-go run (pre n (≼-refl {q}) λ _ qk → qk)
  ...     | en , pv = ((n , live) ∷ en) , subst (Prev f t _) (sym (+-suc i (length (picks f rs)))) pv
  enum-go {rs = (q , end) ∷ rs} ((((r , _) , _) , _ , aq , least) ∷ run) p = enum-go run (skip-prev {q = q} r (λ ()) aq least p)
  enum-go {rs = (q , skip) ∷ rs}  ((_ , () , _) ∷ _) _
  enum-go {rs = (q , pin _) ∷ rs} ((_ , () , _) ∷ _) _

  -- A run met lists the first values in order.
  run-enum : ∀ {rs} → Met t rs → Enum f t 0 (picks f rs) × Prev f t (cursor nothing rs) (length (picks f rs))
  run-enum m = enum-go m (pre₀ λ _ → tt)

  private
    nth-down : ∀ {i j k a} → i ≤ j → Nth (V f t) j k a → Σ Pos λ q → Σ A λ b → Nth (V f t) i q b × q ≼ k
    nth-down {k = k} z≤n n@(first _ _) = k , _ , n , ≼-refl {k}
    nth-down {i} {suc j} {k} le n@(next {q = q₀} n₀ _ lt _) with m≤n⇒m<n∨m≡n le
    ... | inj₂ refl = k , _ , n , ≼-refl {k}
    ... | inj₁ lt′ with nth-down (≤-pred lt′) n₀
    ...   | q , b , nq , qp = q , b , nq , ≺→≼ {q} {k} (≼-≺-≺ {q} {q₀} {k} qp lt)

    after-nth : ∀ {c n k b} → Prev f t c n → Nth (V f t) n k b → After c k
    after-nth (pre₀ all)       n₁ = all (N.nth-val n₁)
    after-nth (pre n₀ _ later) n₁ = later (N.nth-val n₁) (N.nth-lt (n<1+n _) n₀ n₁)

  -- Past an ended run, no value is left before its end.
  beyond : ∀ rs {c} → Met t (rs ++ [ (c , end) ]) → ∀ {j k a} → Nth (V f t) j k a → Live t k → j < length (picks f rs)
  beyond rs {c} m {j} {k} n lk with j <? length (picks f rs)
  ... | yes lt = lt
  ... | no ge with nth-down (≮⇒≥ ge) n | proj₂ (run-enum (run-prefix rs m)) | run-tail rs m
  ...   | k₁ , b , n₁ , k₁k | pv | ((((xc , _) , _) , _ , _ , least) ∷ []) with vrow-row (N.nth-val n₁)
  ...     | x , r₁ with ≼-antisym {c} {k₁} (least r₁ tt (after-nth pv n₁)) (≼-trans {k₁} {k} {c} k₁k (lk xc))
  ...       | refl with () ← func xc r₁

------------------------------------------------------------------------
-- A ranked run's values

-- Each carried value indexed, before every end, with its rank.
data SEnum {X A : Set} (f : X → List A) (t : EmissionSet X) : ℕ → List (Pos × ℕ × A) → Set where
  []  : ∀ {i} → SEnum f t i []
  _∷_ : ∀ {i q n a vs} → Nth (V f t) i q a × Live t q × Rank t q n → SEnum f t (suc i) vs → SEnum f t i ((q , n , a) ∷ vs)

carried-enum : ∀ {X A : Set} {f : X → List A} (sv : Single f) {t c rs i} → Run (ranked t) c rs → Enum f t i (picks f (unrank rs))
             → SEnum f t i (carried f rs)
carried-enum sv [] [] = []
carried-enum sv {rs = (q , out (n , x)) ∷ rs} ((((r , _) , _) , _) ∷ run) en with sv x
... | inj₁ fx rewrite fx = carried-enum sv run en
... | inj₂ (a , fx) rewrite fx with en
...   | (nth , live) ∷ en′ = (nth , live , proj₂ r) ∷ carried-enum sv run en′
carried-enum sv {rs = (q , skip) ∷ rs}  (_ ∷ run) en = carried-enum sv run en
carried-enum sv {rs = (q , end) ∷ rs}   (_ ∷ run) en = carried-enum sv run en
carried-enum sv {rs = (q , pin _) ∷ rs} (_ ∷ run) en = carried-enum sv run en

carried-length : ∀ {X A : Set} (f : X → List A) rs → length (carried f rs) ≡ length (picks f (unrank rs))
carried-length f []                       = refl
carried-length f ((q , out (n , x)) ∷ rs) =
  trans (length-++ (L.map (λ b → q , n , b) (f x)))
    (trans (cong₂ _+_ (trans (length-map _ (f x)) (sym (length-map _ (f x)))) (carried-length f rs))
      (sym (length-++ (L.map (q ,_) (f x)))))
carried-length f ((q , skip) ∷ rs)  = carried-length f rs
carried-length f ((q , end) ∷ rs)   = carried-length f rs
carried-length f ((q , pin _) ∷ rs) = carried-length f rs

-- An elaborated run's values and a plain run's, through their readers.
pairs : ∀ {B C : Set} (c : C) (ys : List B) → L.map proj₂ (L.map (c ,_) ys) ≡ ys
pairs c []       = refl
pairs c (y ∷ ys) = cong (y ∷_) (pairs c ys)

outs-picks : ∀ {A : Set} (rs : List (Pos × Ev A)) → outs rs ≡ picks [_] rs
outs-picks []                 = refl
outs-picks ((q , out a) ∷ rs) = cong ((q , a) ∷_) (outs-picks rs)
outs-picks ((q , skip) ∷ rs)  = outs-picks rs
outs-picks ((q , end) ∷ rs)   = outs-picks rs
outs-picks ((q , pin _) ∷ rs) = outs-picks rs
