{-# OPTIONS --safe --guardedness #-}

-- A FINITE CUT, LISTED EXACTLY.  A program cut at `N` rows a leaf is
-- finite, so its rows are a list (`listC`), exactly those (`listC-exact`).
-- Where a run or a meaning agrees with a cut, its rows are listed too
-- (`simultaneous.Finite`).
module simultaneous.Listing where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_]; length; applyUpTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-applyUpTo⁺; ∈-applyUpTo⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)

open import Tree using (Obs; Later; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
import denotation.Events as Ev
open import denotation.Events using (Events; Timeline; fixed; fresh; timelineAt; start; ofᴱ)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.EmissionSet
  using (out; skip; end; EmissionSet; InE; at-out; at-skip; at-end; on-out; on-skip; enter;
  After; DenEnv; Spin; spin; Den; hot; coldAt; Rejoin)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Cut using (Deep; spinIx; capprox; Step; capprox-is)
open import adequacy.Cursor using (JoinF)
open import quickcheck.Tabled using (Table; mapRows; scanRows; takeRows; mergeRows; switchRows; exhaustRows; connRows; rejoin; proper; lanes; afterL; values; module BoundedL)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete; lanes-from; lanes-to; past-exact)
open import quickcheck.Tabled.Exact
  using (truncate-exact; map-exact; take-exact; merge-exact; conn-exact; rejoin-exact; proper-exact; defer-exact; EnvRel; []; _∷_; env-lookup)
open import quickcheck.Tabled.Exact.Scan using (scan-exact)
open import quickcheck.Tabled.Exact.Switch using (switch-exact)
open import quickcheck.Tabled.Exact.Exhaust using (exhaust-exact)
open import quickcheck.Tabled.Exact.Bounded using (bounded-exact)

------------------------------------------------------------------------
-- The cut leaves, listed

-- A stream's first `N` rows.
walkN : ∀ {A} → ℕ → Events A → Table A
walkN zero    _               = []
walkN (suc n) (Ev.out k a r)  = (k , out a) ∷ walkN n (Ev.Events∞.force r)
walkN (suc n) (Ev.skip k r)   = (k , skip) ∷ walkN n (Ev.Events∞.force r)
walkN (suc n) (Ev.end k)      = (k , end) ∷ []
walkN (suc n) Ev.hush         = []

walkN-exact : ∀ {A} N (ev : Events A) → Exact (walkN N ev) (Deep (InE ev) depth N)
walkN-exact N ev = record { sound = s N ev ; complete = c N ev }
  where
    s : ∀ {A} N (ev : Events A) {q e} → (q , e) ∈ walkN N ev → Deep (InE ev) depth N q e
    s zero    _               ()
    s (suc n) (Ev.out k a r)  (here refl) = at-out , s≤s z≤n
    s (suc n) (Ev.out k a r)  (there m)   = let (x , lt) = s n _ m in on-out x , s≤s lt
    s (suc n) (Ev.skip k r)   (here refl) = at-skip , s≤s z≤n
    s (suc n) (Ev.skip k r)   (there m)   = let (x , lt) = s n _ m in on-skip x , s≤s lt
    s (suc n) (Ev.end k)      (here refl) = at-end , s≤s z≤n
    s (suc n) (Ev.end k)      (there ())
    s (suc n) Ev.hush         ()

    c : ∀ {A} N (ev : Events A) {q e} → Deep (InE ev) depth N q e → (q , e) ∈ walkN N ev
    c zero    _ (_ , ())
    c (suc n) _ (at-out , _)            = here refl
    c (suc n) _ (at-skip , _)           = here refl
    c (suc n) _ (at-end , _)            = here refl
    c (suc n) _ (on-out x , s≤s lt)     = there (c n _ (x , lt))
    c (suc n) _ (on-skip x , s≤s lt)    = there (c n _ (x , lt))

-- A cold's rows, cut as `coldN` cuts it.
coldRows : ∀ {A} → ℕ → Timeline A → Pos → Table A
coldRows N (fixed m) p = walkN N (start p m)
coldRows N (fresh f) p = walkN 3 (start p (timelineAt (fresh f) p))

-- A `fresh` is a value, its burst's close and its end.
fresh-exact : ∀ {A} (f : Pos → A) p → Exact (walkN 3 (start p (timelineAt (fresh f) p))) (InE (start p (timelineAt (fresh f) p)))
fresh-exact f p = record
  { sound    = λ m → proj₁ (sound (walkN-exact 3 (start p (timelineAt (fresh f) p))) m)
  ; complete = λ x → complete (walkN-exact 3 (start p (timelineAt (fresh f) p))) (x , deep x) }
  where
    deep : ∀ {q e} (x : InE (start p (timelineAt (fresh f) p)) q e) → depth x < 3
    deep at-out                    = s≤s z≤n
    deep (on-out at-skip)          = s≤s (s≤s z≤n)
    deep (on-out (on-skip at-end)) = s≤s (s≤s (s≤s z≤n))

-- `of`'s stream is no longer than its values and its end.
private
  of-depth : ∀ {A} p i (xs : List A) {q e} (x : InE (ofᴱ p i xs) q e) → depth x < suc (length xs)
  of-depth p i []       at-end     = s≤s z≤n
  of-depth p i (_ ∷ xs) at-out     = s≤s z≤n
  of-depth p i (_ ∷ xs) (on-out x) = s≤s (of-depth p (suc i) xs x)

of-exact : ∀ {A} p (xs : List A) → Exact (walkN (suc (length xs)) (ofᴱ p 0 xs)) (InE (ofᴱ p 0 xs))
of-exact p xs = record
  { sound    = λ m → proj₁ (sound (walkN-exact (suc (length xs)) (ofᴱ p 0 xs)) m)
  ; complete = λ x → complete (walkN-exact (suc (length xs)) (ofᴱ p 0 xs)) (x , of-depth p 0 xs x) }

-- A spin's first `N` rows.
spinRows : ∀ {A} → ℕ → Pos → Table A
spinRows N p = applyUpTo (λ i → p ⊕ [ ix i ] , skip) N

spin-exact : ∀ {A} N p → Exact {A} (spinRows N p) (Deep (Spin p) spinIx N)
spin-exact N p = record
  { sound    = λ m → let (i , lt , eq) = ∈-applyUpTo⁻ (λ i → p ⊕ [ ix i ] , skip) m in subst (λ r → Deep (Spin p) spinIx N (proj₁ r) (proj₂ r)) (sym eq) (spin i , lt)
  ; complete = λ { (spin i , lt) → ∈-applyUpTo⁺ (λ i → p ⊕ [ ix i ] , skip) lt } }

------------------------------------------------------------------------
-- The cut program, listed

-- A lane's bounded merge, each lane its rows.
module BoundedC {A B : Set} (k : ℕ) (ln : A → Pos → Table B) (o : Table A) = BoundedL (λ l → l) k (afterL ln) o

-- A joiner's listing, from its outer's and its lanes'.
JList : ∀ {A B} → FlatOp → (A → Pos → Table B) → Table A → Table B
JList (mergeᶠ nothing)  ln o = mergeRows o (lanes (afterL ln) (values o))
JList (mergeᶠ (just k)) ln o = BoundedC.boundedRows k ln o (BoundedC.grown k ln o)
JList switchᶠ           ln o = switchRows o (lanes (afterL ln) (values o))
JList exhaustᶠ          ln o = exhaustRows o (lanes (afterL ln) (values o))

-- `EmissionSet.approx`'s clauses, each leaf cut as `capprox` cuts it.
-- Opaque: a type mentions a program's table and never runs it.
opaque
  listC : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → All Table Γ → Pos → Table A
  listC N n       (cold c)          ρ p = coldRows N c p
  listC N n       empty             ρ p = [ p ⊕ [ last ] , end ]
  listC N n       (of xs)           ρ p = walkN (suc (length xs)) (ofᴱ p 0 xs)
  listC N n       (map f s)         ρ p = mapRows f (listC N n s ρ p)
  listC N n       (scan f z s)      ρ p = scanRows f z (listC N n s ρ p)
  listC N n       (takeWhile i q s) ρ p = takeRows i q (listC N n s ρ p)
  listC N n       (flatMap (mergeᶠ nothing) f s)  ρ p = JList (mergeᶠ nothing) (λ a → listC N n (f a) ρ) (listC N n s ρ p)
  listC N n       (flatMap (mergeᶠ (just k)) f s) ρ p = JList (mergeᶠ (just k)) (λ a → listC N n (f a) ρ) (listC N n s ρ p)
  listC N n       (flatMap switchᶠ f s)           ρ p = JList switchᶠ (λ a → listC N n (f a) ρ) (listC N n s ρ p)
  listC N n       (flatMap exhaustᶠ f s)          ρ p = JList exhaustᶠ (λ a → listC N n (f a) ρ) (listC N n s ρ p)
  listC N n       (connect s b)     ρ p = connRows p (listC N n s ρ (p ⊕ [ ix 1 ])) (listC N n b (proper (listC N n s ρ (p ⊕ [ ix 1 ])) ∷ ρ) (p ⊕ [ ix 0 ]))
  listC N zero    (defer l)         ρ p = spinRows N p
  listC N (suc n) (defer l)         ρ p = (p ⊕ [ ix 0 ] , skip) ∷ listC N n (Later.force l) ρ (p ⊕ [ ix 1 ])
  listC N n       (connected i)     ρ p = rejoin p (lookup ρ i)

-- One former of the listing, over its parts' listings.
LStep : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → All Table Γ → Pos → Table A
LStep N n       (cold c)          ρ p = coldRows N c p
LStep N n       empty             ρ p = [ p ⊕ [ last ] , end ]
LStep N n       (of xs)           ρ p = walkN (suc (length xs)) (ofᴱ p 0 xs)
LStep N n       (map f s)         ρ p = mapRows f (listC N n s ρ p)
LStep N n       (scan f z s)      ρ p = scanRows f z (listC N n s ρ p)
LStep N n       (takeWhile i q s) ρ p = takeRows i q (listC N n s ρ p)
LStep N n       (flatMap (mergeᶠ nothing) f s)  ρ p = JList (mergeᶠ nothing) (λ a → listC N n (f a) ρ) (listC N n s ρ p)
LStep N n       (flatMap (mergeᶠ (just k)) f s) ρ p = JList (mergeᶠ (just k)) (λ a → listC N n (f a) ρ) (listC N n s ρ p)
LStep N n       (flatMap switchᶠ f s)           ρ p = JList switchᶠ (λ a → listC N n (f a) ρ) (listC N n s ρ p)
LStep N n       (flatMap exhaustᶠ f s)          ρ p = JList exhaustᶠ (λ a → listC N n (f a) ρ) (listC N n s ρ p)
LStep N n       (connect s b)     ρ p = connRows p (listC N n s ρ (p ⊕ [ ix 1 ])) (listC N n b (proper (listC N n s ρ (p ⊕ [ ix 1 ])) ∷ ρ) (p ⊕ [ ix 0 ]))
LStep N zero    (defer l)         ρ p = spinRows N p
LStep N (suc n) (defer l)         ρ p = (p ⊕ [ ix 0 ] , skip) ∷ listC N n (Later.force l) ρ (p ⊕ [ ix 1 ])
LStep N n       (connected i)     ρ p = rejoin p (lookup ρ i)

-- What each leaf and each operator over one input lists, as an equation: a
-- proof about one reads its table by it, and never opens the listing.
opaque
  unfolding listC

  -- THE LISTING, OPENED ONE FORMER DEEP.  A proof about it reads it here,
  -- and never unfolds it.
  listC-is : ∀ {Γ A} N n (o : Obs Timeline Γ A) (ρ : All Table Γ) p → listC N n o ρ p ≡ LStep N n o ρ p
  listC-is N n       (cold c) ρ p = refl
  listC-is N n       empty ρ p = refl
  listC-is N n       (of xs) ρ p = refl
  listC-is N n       (map f s) ρ p = refl
  listC-is N n       (scan f z s) ρ p = refl
  listC-is N n       (takeWhile i q s) ρ p = refl
  listC-is N n       (flatMap (mergeᶠ nothing) f s) ρ p = refl
  listC-is N n       (flatMap (mergeᶠ (just k)) f s) ρ p = refl
  listC-is N n       (flatMap switchᶠ f s) ρ p = refl
  listC-is N n       (flatMap exhaustᶠ f s) ρ p = refl
  listC-is N n       (connect s b) ρ p = refl
  listC-is N n       (connected i) ρ p = refl
  listC-is N zero    (defer l) ρ p = refl
  listC-is N (suc n) (defer l) ρ p = refl

  cold-is : ∀ {Γ A} N n (c : Timeline A) {ρ : All Table Γ} p → listC N n (cold c) ρ p ≡ coldRows N c p
  cold-is N n c p = refl

  empty-is : ∀ {Γ A} N n {ρ : All Table Γ} p → listC {A = A} N n empty ρ p ≡ [ p ⊕ [ last ] , end ]
  empty-is N n p = refl

  of-is : ∀ {Γ A} N n (xs : List A) {ρ : All Table Γ} p → listC N n (of xs) ρ p ≡ walkN (suc (length xs)) (ofᴱ p 0 xs)
  of-is N n xs p = refl

  map-is : ∀ {Γ A B} N n (f : A → B) (s : Obs Timeline Γ A) {ρ : All Table Γ} p → listC N n (map f s) ρ p ≡ mapRows f (listC N n s ρ p)
  map-is N n f s p = refl

  scan-is : ∀ {Γ A B} N n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) {ρ : All Table Γ} p
          → listC N n (scan f z s) ρ p ≡ scanRows f z (listC N n s ρ p)
  scan-is N n f z s p = refl

  take-is : ∀ {Γ A} N n i (q : A → Bool) (s : Obs Timeline Γ A) {ρ : All Table Γ} p
          → listC N n (takeWhile i q s) ρ p ≡ takeRows i q (listC N n s ρ p)
  take-is N n i q s p = refl

  connected-is : ∀ {Γ A} N n (i : A ∈ Γ) {ρ : All Table Γ} p → listC N n (connected i) ρ p ≡ rejoin p (lookup ρ i)
  connected-is N n i p = refl

-- THE LISTINGS AT EVERY CUT, OPENED ONE FORMER DEEP TOGETHER, as a
-- record of cuts is indexed by them.
opaque
  unfolding listC

  listC-at : ∀ {Γ A} (h : ℕ → ℕ) n (o : Obs Timeline Γ A) (ρ : ℕ → All Table Γ) p → (λ N → listC (h N) n o (ρ N) p) ≡ (λ N → LStep (h N) n o (ρ N) p)
  listC-at h n       (cold c)          ρ p = refl
  listC-at h n       empty             ρ p = refl
  listC-at h n       (of xs)           ρ p = refl
  listC-at h n       (map f s)         ρ p = refl
  listC-at h n       (scan f z s)      ρ p = refl
  listC-at h n       (takeWhile i q s) ρ p = refl
  listC-at h n       (flatMap (mergeᶠ nothing) f s)  ρ p = refl
  listC-at h n       (flatMap (mergeᶠ (just k)) f s) ρ p = refl
  listC-at h n       (flatMap switchᶠ f s)  ρ p = refl
  listC-at h n       (flatMap exhaustᶠ f s) ρ p = refl
  listC-at h n       (connect s b)     ρ p = refl
  listC-at h n       (connected i)     ρ p = refl
  listC-at h zero    (defer l)         ρ p = refl
  listC-at h (suc n) (defer l)         ρ p = refl

-- Two lists from each value, from two lanes of their own.
two : ∀ {Γ B C} → (B → List C) → (B → List C) → Obs Timeline Γ B → Obs Timeline Γ C
two u v = flatMap (mergeᶠ nothing) λ x → flatMap (mergeᶠ nothing) (λ b → of (if b then u x else v x)) (of (true ∷ false ∷ []))

-- A HOT'S READERS LIST ONLY THEIR HOT, whatever else is in scope: read
-- plainly, scanned, and read elaborated.
module _ {Γ : List Set} {X Y : Set} (h : ℕ → ℕ) n (i : X ∈ Γ) (t : ℕ → Table Y) (ρ : ℕ → All Table Γ) where
  opaque
    unfolding listC

    connected-wk : ∀ p → (λ N → listC (h N) n (connected (there i)) (t N ∷ ρ N) p) ≡ (λ N → listC (h N) n (connected i) (ρ N) p)
    connected-wk p = refl

    -- Two lists read off each scanned value, the elaborated reader's shape.
    read-wk : ∀ {B C} (u v : B → List C) (f : B → X → B) z p
            → (λ N → listC (h N) n (two u v (scan f z (connected (there i)))) (t N ∷ ρ N) p) ≡ (λ N → listC (h N) n (two u v (scan f z (connected i))) (ρ N) p)
    read-wk u v f z p = refl

-- What a reading shows before it is truncated to what it reaches.
Raw : ∀ {A} → Den A → Pos → EmissionSet A
Raw (hot t)    p = Rejoin p t
Raw (coldAt f) p = f p

-- Not a hot's reader: the cut program's own operator.
Own : ∀ {Γ A} → Obs Timeline Γ A → Set
Own (connected i) = ⊥
Own _             = ⊤

-- A joiner's lanes, each exactly its lane, and one of every value.
lane-from : ∀ {A B : Set} (F : A → Den B) (ln : A → Pos → Table B) → (∀ a s → Exact (ln a s) (enter (F a) s))
          → ∀ {vs q a l} → (q , a , l) ∈ lanes (afterL ln) vs → (q , a) ∈ vs × Exact l (After (F a) (q ⊕ [ ix 1 ]))
lane-from F ln el {vs} {q} {a} m with lanes-from {ln = afterL ln} {vs = vs} m
... | vm , refl = vm , past-exact (el a (q ⊕ [ ix 1 ])) (q ⊕ [ ix 1 ])

lane-to : ∀ {A B : Set} (ln : A → Pos → Table B) {vs q a} → (q , a) ∈ vs → Σ (Table B) λ l → (q , a , l) ∈ lanes (afterL ln) vs
lane-to ln m = _ , lanes-to {ln = afterL ln} m

-- A JOINER'S ROWS BEFORE TRUNCATION ARE ITS LISTING'S, whatever its lanes
-- are, where the outer's and each lane's are theirs.
join-exact : ∀ {A B} op (F : A → Den B) (ln : A → Pos → Table B) {O : EmissionSet A} {o} → Exact o O
           → (∀ a s → Exact (ln a s) (enter (F a) s)) → Exact (JList op ln o) (JoinF op F O)
join-exact (mergeᶠ (just k)) F ln {o = o} eo el = bounded-exact (λ l → l) k F _ (afterL ln) o eo λ { {a = a} {s = s} _ _ refl → past-exact (el a s) s }
join-exact (mergeᶠ nothing)  F ln {o = o} eo el = merge-exact F o _ eo (lane-from F ln el) (lane-to ln)
join-exact switchᶠ           F ln {o = o} eo el = switch-exact F o _ eo (lane-from F ln el) (lane-to ln)
join-exact exhaustᶠ          F ln {o = o} eo el = exhaust-exact F o _ eo (lane-from F ln el) (lane-to ln)

opaque

  mutual
    -- AN OPERATOR'S ROWS BEFORE TRUNCATION ARE ITS LISTING'S: each is read
    -- off its operands' listings.
    raw-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) → Own o → {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p → Exact (LStep N n o ρL p) (Raw (Step N n o ρD) p)
    raw-exact N n (cold (fixed m)) _ ρ p = walkN-exact N _
    raw-exact N n (cold (fresh f)) _ ρ p = fresh-exact f p
    raw-exact N n empty    _ ρ p = record { sound = λ { (here refl) → at-end ; (there ()) } ; complete = λ { at-end → here refl } }
    raw-exact N n (of xs)  _ ρ p = of-exact p xs
    raw-exact N n (map f s) _ ρ p = map-exact f (listC-exact N n s ρ p)
    raw-exact N n (scan f z s) _ ρ p = scan-exact f z _ (listC-exact N n s ρ p)
    raw-exact N n (takeWhile i q s) _ ρ p = take-exact i q _ (listC-exact N n s ρ p)
    raw-exact N n (flatMap (mergeᶠ nothing)  f s) _ {ρL} {ρD} ρ p = join-exact (mergeᶠ nothing)  (λ a → capprox N n (f a) ρD) (λ a → listC N n (f a) ρL) (listC-exact N n s ρ p) (λ a s′ → listC-exact N n (f a) ρ s′)
    raw-exact N n (flatMap (mergeᶠ (just k)) f s) _ {ρL} {ρD} ρ p = join-exact (mergeᶠ (just k)) (λ a → capprox N n (f a) ρD) (λ a → listC N n (f a) ρL) (listC-exact N n s ρ p) (λ a s′ → listC-exact N n (f a) ρ s′)
    raw-exact N n (flatMap switchᶠ           f s) _ {ρL} {ρD} ρ p = join-exact switchᶠ           (λ a → capprox N n (f a) ρD) (λ a → listC N n (f a) ρL) (listC-exact N n s ρ p) (λ a s′ → listC-exact N n (f a) ρ s′)
    raw-exact N n (flatMap exhaustᶠ          f s) _ {ρL} {ρD} ρ p = join-exact exhaustᶠ          (λ a → capprox N n (f a) ρD) (λ a → listC N n (f a) ρL) (listC-exact N n s ρ p) (λ a s′ → listC-exact N n (f a) ρ s′)
    raw-exact N n (connect s b) _ {ρL} {ρD} ρ p =
      conn-exact (capprox N n s ρD) (λ h → capprox N n b (h ∷ ρD)) p _ _ σx
        (listC-exact N n b ((λ p′ → truncate-exact (rejoin-exact (proper-exact σx) p′)) ∷ ρ) (p ⊕ [ ix 0 ]))
      where
        σx : Exact (listC N n s ρL (p ⊕ [ ix 1 ])) (enter (capprox N n s ρD) (p ⊕ [ ix 1 ]))
        σx = listC-exact N n s ρ (p ⊕ [ ix 1 ])
    raw-exact N n (connected i) () ρ p
    raw-exact N zero    (defer l) _ ρ p = spin-exact N p
    raw-exact N (suc n) (defer l) _ ρ p = defer-exact (listC-exact N n (Later.force l) ρ (p ⊕ [ ix 1 ]))

    -- WHAT `listC` LISTS IS EXACTLY THE CUT PROGRAM'S ROWS.
    listC-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p → Exact (listC N n o ρL p) (enter (capprox N n o ρD) p)
    listC-exact N n o {ρL} {ρD} ρ p =
      subst₂ (λ l d → Exact l (enter d p)) (sym (listC-is N n o ρL p)) (sym (capprox-is N n o ρD)) (step-exact N n o ρ p)

    step-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) {ρL : All Table Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p → Exact (LStep N n o ρL p) (enter (Step N n o ρD) p)
    step-exact N n       (cold c)                      ρ p = truncate-exact (raw-exact N n (cold c) tt ρ p)
    step-exact N n       empty                         ρ p = truncate-exact (raw-exact N n empty tt ρ p)
    step-exact N n       (of xs)                       ρ p = truncate-exact (raw-exact N n (of xs) tt ρ p)
    step-exact N n       (map f s)                     ρ p = truncate-exact (raw-exact N n (map f s) tt ρ p)
    step-exact N n       (scan f z s)                  ρ p = truncate-exact (raw-exact N n (scan f z s) tt ρ p)
    step-exact N n       (takeWhile i q s)             ρ p = truncate-exact (raw-exact N n (takeWhile i q s) tt ρ p)
    step-exact N n       (flatMap (mergeᶠ nothing) f s) ρ p = truncate-exact (raw-exact N n (flatMap (mergeᶠ nothing) f s) tt ρ p)
    step-exact N n       (flatMap (mergeᶠ (just k)) f s) ρ p = truncate-exact (raw-exact N n (flatMap (mergeᶠ (just k)) f s) tt ρ p)
    step-exact N n       (flatMap switchᶠ f s)         ρ p = truncate-exact (raw-exact N n (flatMap switchᶠ f s) tt ρ p)
    step-exact N n       (flatMap exhaustᶠ f s)        ρ p = truncate-exact (raw-exact N n (flatMap exhaustᶠ f s) tt ρ p)
    step-exact N n       (connect s b)                 ρ p = truncate-exact (raw-exact N n (connect s b) tt ρ p)
    step-exact N zero    (defer l)                     ρ p = truncate-exact (raw-exact N zero (defer l) tt ρ p)
    step-exact N (suc n) (defer l)                     ρ p = truncate-exact (raw-exact N (suc n) (defer l) tt ρ p)
    step-exact N n       (connected i)                 ρ p = env-lookup ρ i p

-- A row a reading shows before truncation, listed, it shows.
in-raw : ∀ {A} (d : Den A) p {l : Table A} → Exact l (Raw d p) → ∀ {q e} → Raw d p q e → enter d p q e
in-raw (hot t)    p ex x = sound (truncate-exact ex) (complete ex x)
in-raw (coldAt f) p ex x = sound (truncate-exact ex) (complete ex x)
