{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM CUT FINITE: each cold stream kept to its first `N` rows, each
-- unreached `defer`'s spin to its first `N` (`capprox`).
module denotation.Laws.Cut where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; n≤1+n; <-cmp)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (Obs; Later; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Events; Timeline; fixed; fresh; timelineAt; start; <ᵖ-part; ix-<)
open import denotation.EmissionSet
  using (Ev; out; skip; end; pin; EmissionSet; _≺_; Dep; Truncate; Den; coldAt; hot; DenEnv; Spin;
  spin; InE; at-out; at-skip; at-end; on-out; on-skip; Unpinned; module Op)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; reach-via)
open import denotation.Laws.Worlds using (InvAt; InvD; Hots; InvEnv)
open import denotation.Laws.Worlds.Leaves using (ine-pin; empty-inv; of-inv; spin-inv; map-inv; scan-inv; defer-inv)
open import denotation.Laws.ColdInv using (depth; cold-reach; cold-inv)
open import denotation.Laws.TakeInv using (takeWhile-inv)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.Connect using (connect-inv)
open import denotation.Laws
  using (inv-cons)

------------------------------------------------------------------------
-- A set cut at a depth

-- The rows above depth `N`.
Deep : ∀ {A} (t : EmissionSet A) → (∀ {k e} → t k e → ℕ) → ℕ → EmissionSet A
Deep t d N k e = Σ (t k e) λ y → d y < N

------------------------------------------------------------------------
-- The leaves, cut

-- Every invariant field reads rows only to constrain them, so a subset
-- keeps it.
inv-sub : ∀ {A H p} {X Y : EmissionSet A} → (∀ {y e} → X y e → Y y e) → InvAt H p Y → InvAt H p X
inv-sub sub I = record
  { world  = λ x → InvAt.world I (sub x)
  ; real   = λ x → InvAt.real I (sub x)
  ; func   = λ x x′ → InvAt.func I (sub x) (sub x′)
  ; flat   = λ x x′ → InvAt.flat I (sub x) (sub x′)
  ; burst  = λ c y cy → InvAt.burst I (sub c) (sub y) cy
  ; under  = λ x y pl v le → InvAt.under I (sub x) (sub y) pl v le
  ; quiet  = λ c y cy → InvAt.quiet I (sub c) (sub y) cy
  ; pinned = λ x → InvAt.pinned I (sub x)
  }

-- A stream's row at every depth up to a row's.
row-at : ∀ {A} {ev : Events A} {k e} (x : InE ev k e) j → j ≤ depth x
       → Σ Pos λ k′ → Σ (Ev A) λ e′ → Σ (InE ev k′ e′) λ z → depth z ≡ j
row-at at-out      zero    _       = _ , _ , at-out , refl
row-at at-skip     zero    _       = _ , _ , at-skip , refl
row-at at-end      zero    _       = _ , _ , at-end , refl
row-at (on-out x)  zero    _       = _ , _ , at-out , refl
row-at (on-skip x) zero    _       = _ , _ , at-skip , refl
row-at (on-out x)  (suc j) (s≤s le) with row-at x j le
... | k′ , e′ , z , refl = k′ , e′ , on-out z , refl
row-at (on-skip x) (suc j) (s≤s le) with row-at x j le
... | k′ , e′ , z , refl = k′ , e′ , on-skip z , refl

ine-unpinned : ∀ {A} {ev : Events A} {k e} → InE ev k e → Unpinned e
ine-unpinned {e = out _} _ = tt
ine-unpinned {e = skip}  _ = tt
ine-unpinned {e = end}   _ = tt
ine-unpinned {e = pin _} x = ine-pin x

-- A cold stream's first `N` rows; a `fresh`, two steps and an end, whole.
FirstRows : ∀ {A} → ℕ → Timeline A → Pos → EmissionSet A
FirstRows N (fixed m) p = Deep (InE (start p m)) depth N
FirstRows N (fresh f) p = InE (start p (timelineAt (fresh f) p))

-- Each is the stream's own.
first-in : ∀ {A} N (c : Timeline A) {p y e} → FirstRows N c p y e → InE (start p (timelineAt c p)) y e
first-in N (fixed m) (x , _) = x
first-in N (fresh f) x       = x

coldN : ∀ {A} → ℕ → Timeline A → Den A
coldN N c = coldAt (FirstRows N c)

-- A spin's first `N` rows.
spinIx : ∀ {A} {p y} {e : Ev A} → Spin p y e → ℕ
spinIx (spin i) = i

spinN : ∀ {A} → ℕ → Den A
spinN N = coldAt λ p → Deep (Spin p) spinIx N

-- A spin's rows run in order, and only so.
ix-asc : ∀ p {i j} → i < j → (p ⊕ [ ix i ]) ≺ (p ⊕ [ ix j ])
ix-asc p lt = Equivalence.from T-≡ (<ᵖ-part p [] [] (ix-< lt))

ix-back : ∀ p {i j} → (p ⊕ [ ix i ]) ≺ (p ⊕ [ ix j ]) → i < j
ix-back p {i} {j} lt with <-cmp i j
... | tri< a _ _    = a
... | tri≈ _ refl _ = ⊥-elim (≺-irrefl {p ⊕ [ ix i ]} lt)
... | tri> _ _ c    = ⊥-elim (≺-irrefl {p ⊕ [ ix i ]} (≺-trans {p ⊕ [ ix i ]} {p ⊕ [ ix j ]} {p ⊕ [ ix i ]} lt (ix-asc p c)))

coldN-inv : ∀ {A H} N (c : Timeline A) → InvD H (coldN N c)
coldN-inv N (fresh f) = cold-inv (fresh f)
coldN-inv {A} {H} N (fixed m) p ok@(rp , _) = inv-sub (λ { (x , _) → proj₁ x , cold-reach p m rp (proj₁ x) }) (cold-inv {A} {H} (fixed m) p ok)

spinN-inv : ∀ {A H} N → InvD H (spinN {A} N)
spinN-inv {A} {H} N p ok = inv-sub sub (spin-inv {A} {H} p ok)
  where
    sub : ∀ {y e} → Truncate (Deep (Spin p) spinIx N) y e → Truncate (Spin p) y e
    sub ((spin i , lt) , R) = spin i , reach-via {e = skip} {e₀ = skip} back R
      where
        back : ∀ {k e′} → Spin p k e′ → k ≺ (p ⊕ [ ix i ]) → Dep (p ⊕ [ ix i ]) skip k e′ → Σ (Ev A) λ e″ → Deep (Spin p) spinIx N k e″ × Dep (p ⊕ [ ix i ]) skip k e″
        back (spin j) kq _ = skip , (spin j , ≤-trans (ix-back p kq) (≤-trans (n≤1+n i) lt)) , tt

------------------------------------------------------------------------
-- The program, cut

-- `approx n`, its cold streams and spins cut at `N` rows.
cutev : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → DenEnv Γ → Den A
cutev N n       (cold c)          ρ = coldN N c
cutev N n       empty             ρ = Op.empty
cutev N n       (of xs)           ρ = Op.of xs
cutev N n       (map f s)         ρ = Op.map f (cutev N n s ρ)
cutev N n       (scan f z s)      ρ = Op.scan f z (cutev N n s ρ)
cutev N n       (takeWhile i p s) ρ = Op.takeWhile i p (cutev N n s ρ)
cutev N n       (flatMap op f s)  ρ = Op.flatMap op (λ a → cutev N n (f a) ρ) (cutev N n s ρ)
cutev N n       (connect s b)     ρ = Op.connect (cutev N n s ρ) λ h → cutev N n b (h ∷ ρ)
cutev N n       (connected i)     ρ = lookup ρ i
cutev N zero    (defer l)         ρ = spinN N
cutev N (suc n) (defer l)         ρ = Op.defer (cutev N n (Later.force l) ρ)

-- The same, sealed: a type mentions a cut program and never runs it.
opaque
  capprox : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → DenEnv Γ → Den A
  capprox N n o ρ = cutev N n o ρ

-- One former of the cut program, over its parts' denotations.
Step : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → DenEnv Γ → Den A
Step N n       (cold c)          ρ = coldN N c
Step N n       empty             ρ = Op.empty
Step N n       (of xs)           ρ = Op.of xs
Step N n       (map f s)         ρ = Op.map f (capprox N n s ρ)
Step N n       (scan f z s)      ρ = Op.scan f z (capprox N n s ρ)
Step N n       (takeWhile i p s) ρ = Op.takeWhile i p (capprox N n s ρ)
Step N n       (flatMap op f s)  ρ = Op.flatMap op (λ a → capprox N n (f a) ρ) (capprox N n s ρ)
Step N n       (connect s b)     ρ = Op.connect (capprox N n s ρ) λ h → capprox N n b (h ∷ ρ)
Step N n       (connected i)     ρ = lookup ρ i
Step N zero    (defer l)         ρ = spinN N
Step N (suc n) (defer l)         ρ = Op.defer (capprox N n (Later.force l) ρ)

opaque
  unfolding capprox

  -- THE CUT PROGRAM, OPENED ONE FORMER DEEP.  A proof about it reads it
  -- here, and never unfolds it.
  capprox-is : ∀ {Γ A} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → capprox N n o ρ ≡ Step N n o ρ
  capprox-is N n       (cold c)          ρ = refl
  capprox-is N n       empty             ρ = refl
  capprox-is N n       (of xs)           ρ = refl
  capprox-is N n       (map f s)         ρ = refl
  capprox-is N n       (scan f z s)      ρ = refl
  capprox-is N n       (takeWhile i p s) ρ = refl
  capprox-is N n       (flatMap op f s)  ρ = refl
  capprox-is N n       (connect s b)     ρ = refl
  capprox-is N n       (connected i)     ρ = refl
  capprox-is N zero    (defer l)         ρ = refl
  capprox-is N (suc n) (defer l)         ρ = refl

  -- The sealed cut and the open one are one.
  capprox-ev : ∀ {Γ A} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → capprox N n o ρ ≡ cutev N n o ρ
  capprox-ev N n o ρ = refl

  -- A flatMap whose lanes each list a value's values, over a hot.
  listed-cut : ∀ {Γ X Y} K n o (gv : X → List Y) (i : X ∈ Γ) (ρ : DenEnv Γ)
             → capprox K n (flatMap o (λ x → of (gv x)) (connected i)) ρ ≡ Op.flatMap o (λ x → Op.of (gv x)) (lookup ρ i)
  listed-cut K n o gv i ρ = refl

  -- A flatMap over it.
  each-cut : ∀ {Γ X Y Z} K n op (g : Y → Obs Timeline Γ Z) o (gv : X → List Y) (i : X ∈ Γ) (ρ : DenEnv Γ)
           → capprox K n (flatMap op g (flatMap o (λ x → of (gv x)) (connected i))) ρ
           ≡ Op.flatMap op (λ a → capprox K n (g a) ρ) (Op.flatMap o (λ x → Op.of (gv x)) (lookup ρ i))
  each-cut K n op g o gv i ρ = refl

-- THE CUT PROGRAM KEEPS THE INVARIANT, in any world its hots do.
inv-cutev : ∀ {Γ A H} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → InvEnv H ρ → InvD H (cutev N n o ρ)
inv-cutev N n       (cold c)          ρ g = coldN-inv N c
inv-cutev N n       empty             ρ g = empty-inv
inv-cutev N n       (of xs)           ρ g = of-inv xs
inv-cutev N n       (map f s)         ρ g = map-inv f {cutev N n s ρ} (inv-cutev N n s ρ g)
inv-cutev N n       (scan f z s)      ρ g = scan-inv f z {cutev N n s ρ} (inv-cutev N n s ρ g)
inv-cutev N n       (takeWhile i k s) ρ g = takeWhile-inv i k {cutev N n s ρ} (inv-cutev N n s ρ g)
inv-cutev N n       (flatMap op f s)  ρ g = flatMap-inv op (inv-cutev N n s ρ g) λ a → inv-cutev N n (f a) ρ g
inv-cutev N n       (connect s b)     ρ g =
  connect-inv {s = cutev N n s ρ} {F = λ h → cutev N n b (h ∷ ρ)} (inv-cutev N n s ρ g) λ {t} L → inv-cutev N n b (hot t ∷ ρ) (inv-cons L g)
inv-cutev N n       (connected i)     ρ g = g i
inv-cutev N zero    (defer l)         ρ g = spinN-inv N
inv-cutev N (suc n) (defer l)         ρ g = defer-inv (inv-cutev N n (Later.force l) ρ g)

opaque
  unfolding capprox
  inv-cut : ∀ {Γ A H} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → InvEnv H ρ → InvD H (capprox N n o ρ)
  inv-cut = inv-cutev

inv-capprox : ∀ {Γ A} N n (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → InvEnv (Hots ρ) ρ → InvD (Hots ρ) (capprox N n o ρ)
inv-capprox N n o ρ = inv-cut N n o ρ
