{-# OPTIONS --safe --guardedness #-}

-- A READING'S ROWS BEFORE A POSITION, LISTED EXACTLY, wherever finitely
-- many precede (`listed`).  The rows are a cut program's: with `m`
-- positions covering what lies before `q`, the program is within `m` of
-- its `m`-th approximant (`denotation.Laws.from`), and that of the same
-- approximant cut at `m + 2` rows (`denotation.Laws.Cut.cut-ne`), so all
-- three have the same rows up to `q`.  The cut program is finite, and its
-- listing (`listC`, the oracle's `listT` with the cut leaves) is never
-- cut short, so holds exactly its rows.
module simultaneous.Listing where

open import Data.Bool using (Bool; true; false; _∨_; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_]; length; applyUpTo; filter) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-applyUpTo⁺; ∈-applyUpTo⁻; ∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup) renaming (map to all-map)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (T?)

open import Tree using (Obs; Later; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
import denotation.Events as Ev
open import denotation.Events using (Events; Timeline; timelineAt; start; ofᴱ)
open import denotation.Position using (Pos; _<ᵖ_; ix; last; root; _⊕_)
open import denotation.EmissionSet
  using (out; skip; end; EmissionSet; _≺_; Few; InE; at-out; at-skip; at-end; on-out; on-skip; enter;
  After; DenEnv; ⟦_⟧; approx; Spin; spin; Den; hot; coldAt; Rejoin)
open import denotation.Laws.Modulus using (AgreeTo; ≺→≼; ≼-refl; upto)
open import denotation.Laws.Count using (Cnt; AgC; ag-cnt; AgC-sym)
open import denotation.Laws.Worlds using (⊑-refl)
open import denotation.Laws.Truth using (few-ag)
open import denotation.Laws.Truthful using (reached)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Cut using (Deep; spinIx; capprox; Step; capprox-is; cut-ne)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled
  using (Row; _⊣_; rows; short; bind; mapM; mapRows; scanRows; takeRows; mergeRows; switchRows; exhaustRows; connRows;
  rejoin; hotOf; lanes; afterL; past; values; anyᵇ; module BoundedL)
open import quickcheck.Tabled.Exact.Base using (Exact; Exactly; sound; complete; bind⁻; lanes-from; lanes-to; afterL-exact)
open import quickcheck.Tabled.Exact
  using (truncate-exact; map-exact; take-exact; merge-exact; conn-exact; rejoin-exact; proper-exact; defer-exact; EnvRel; []; _∷_; env-lookup)
open import quickcheck.Tabled.Exact.Scan using (scan-exact)
open import quickcheck.Tabled.Exact.Switch using (switch-exact)
open import quickcheck.Tabled.Exact.Exhaust using (exhaust-exact)
open import quickcheck.Tabled.Exact.Bounded using (bounded-exact)

------------------------------------------------------------------------
-- Listed rows

-- The rows before `q`, every one and nothing else.
Listed : ∀ {A} → EmissionSet A → Pos → Set
Listed t q = Σ (List Pos) λ ks → (∀ {k e} → t k e → k ≺ q → k ∈ ks) × (∀ {k} → k ∈ ks → k ≺ q × Σ _ (t k))

-- Wherever finitely many rows precede, they are listed.
Listing : ∀ {A} → EmissionSet A → Set
Listing t = ∀ {q} → Few t q → Listed t q

------------------------------------------------------------------------
-- The cut leaves, listed

-- A stream's first `N` rows.
walkN : ∀ {A} → ℕ → Events A → List (Row A)
walkN zero    _               = []
walkN (suc n) (Ev.out k a r)  = (k , out a) ∷ walkN n (Ev.Events∞.force r)
walkN (suc n) (Ev.skip k r)   = (k , skip) ∷ walkN n (Ev.Events∞.force r)
walkN (suc n) (Ev.end k)      = (k , end) ∷ []
walkN (suc n) Ev.hush         = []

walkN-exact : ∀ {A} N (ev : Events A) → Exact (walkN N ev ⊣ false) (Deep (InE ev) depth N)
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

-- `of`'s stream is no longer than its values and its end.
private
  of-depth : ∀ {A} p i (xs : List A) {q e} (x : InE (ofᴱ p i xs) q e) → depth x < suc (length xs)
  of-depth p i []       at-end     = s≤s z≤n
  of-depth p i (_ ∷ xs) at-out     = s≤s z≤n
  of-depth p i (_ ∷ xs) (on-out x) = s≤s (of-depth p (suc i) xs x)

of-exact : ∀ {A} p (xs : List A) → Exact (walkN (suc (length xs)) (ofᴱ p 0 xs) ⊣ false) (InE (ofᴱ p 0 xs))
of-exact p xs = record
  { sound    = λ m → proj₁ (sound (walkN-exact (suc (length xs)) (ofᴱ p 0 xs)) m)
  ; complete = λ x → complete (walkN-exact (suc (length xs)) (ofᴱ p 0 xs)) (x , of-depth p 0 xs x) }

-- A spin's first `N` rows.
spinRows : ∀ {A} → ℕ → Pos → List (Row A)
spinRows N p = applyUpTo (λ i → p ⊕ [ ix i ] , skip) N

spin-exact : ∀ {A} N p → Exact {A} (spinRows N p ⊣ false) (Deep (Spin p) spinIx N)
spin-exact N p = record
  { sound    = λ m → let (i , lt , eq) = ∈-applyUpTo⁻ (λ i → p ⊕ [ ix i ] , skip) m in subst (λ r → Deep (Spin p) spinIx N (proj₁ r) (proj₂ r)) (sym eq) (spin i , lt)
  ; complete = λ { (spin i , lt) → ∈-applyUpTo⁺ (λ i → p ⊕ [ ix i ] , skip) lt } }

------------------------------------------------------------------------
-- The cut program, listed

-- `quickcheck.Tabled.listT`, each leaf cut as `capprox` cuts it.  Opaque:
-- a type mentions a program's table and never runs it.
opaque
  listC : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → All Tb.Listed Γ → Pos → Maybe (Tb.Listed A)
  listC N n       (cold c)          ρ p = just (walkN N (start p (timelineAt c p)) ⊣ false)
  listC N n       empty             ρ p = just ([ p ⊕ [ last ] , end ] ⊣ false)
  listC N n       (of xs)           ρ p = just (walkN (suc (length xs)) (ofᴱ p 0 xs) ⊣ false)
  listC N n       (map f s)         ρ p = bind (listC N n s ρ p) λ l → just (mapRows f l)
  listC N n       (scan f z s)      ρ p = bind (listC N n s ρ p) λ l → just (scanRows f z l)
  listC N n       (takeWhile i q s) ρ p = bind (listC N n s ρ p) λ l → just (takeRows i q l)
  listC N n       (flatMap (mergeᶠ nothing) f s) ρ p =
    bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (mergeRows o ls)
  listC N n       (flatMap (mergeᶠ (just k)) f s) ρ p =
    bind (listC N n s ρ p) λ o → BoundedL.listB k (afterL (λ a → listC N n (f a) ρ)) o
  listC N n       (flatMap switchᶠ f s) ρ p =
    bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (switchRows o ls)
  listC N n       (flatMap exhaustᶠ f s) ρ p =
    bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (exhaustRows o ls)
  listC N n       (connect s b)     ρ p =
    bind (listC N n s ρ (p ⊕ [ ix 1 ])) λ σ →
    bind (listC N n b (hotOf σ ∷ ρ) (p ⊕ [ ix 0 ])) λ β →
    just (connRows p σ β)
  listC N zero    (defer l)         ρ p = just (spinRows N p ⊣ false)
  listC N (suc n) (defer l)         ρ p =
    bind (listC N n (Later.force l) ρ (p ⊕ [ ix 1 ])) λ b → just (((p ⊕ [ ix 0 ] , skip) ∷ rows b) ⊣ short b)
  listC N n       (connected i)     ρ p = just (rejoin p (lookup ρ i))

-- One former of the listing, over its parts' listings.
LStep : ∀ {Γ A} → ℕ → ℕ → Obs Timeline Γ A → All Tb.Listed Γ → Pos → Maybe (Tb.Listed A)
LStep N n       (cold c)          ρ p = just (walkN N (start p (timelineAt c p)) ⊣ false)
LStep N n       empty             ρ p = just ([ p ⊕ [ last ] , end ] ⊣ false)
LStep N n       (of xs)           ρ p = just (walkN (suc (length xs)) (ofᴱ p 0 xs) ⊣ false)
LStep N n       (map f s)         ρ p = bind (listC N n s ρ p) λ l → just (mapRows f l)
LStep N n       (scan f z s)      ρ p = bind (listC N n s ρ p) λ l → just (scanRows f z l)
LStep N n       (takeWhile i q s) ρ p = bind (listC N n s ρ p) λ l → just (takeRows i q l)
LStep N n       (flatMap (mergeᶠ nothing) f s) ρ p =
  bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (mergeRows o ls)
LStep N n       (flatMap (mergeᶠ (just k)) f s) ρ p =
  bind (listC N n s ρ p) λ o → BoundedL.listB k (afterL (λ a → listC N n (f a) ρ)) o
LStep N n       (flatMap switchᶠ f s) ρ p =
  bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (switchRows o ls)
LStep N n       (flatMap exhaustᶠ f s) ρ p =
  bind (listC N n s ρ p) λ o → bind (lanes (afterL (λ a → listC N n (f a) ρ)) (values (rows o))) λ ls → just (exhaustRows o ls)
LStep N n       (connect s b)     ρ p =
  bind (listC N n s ρ (p ⊕ [ ix 1 ])) λ σ →
  bind (listC N n b (hotOf σ ∷ ρ) (p ⊕ [ ix 0 ])) λ β →
  just (connRows p σ β)
LStep N zero    (defer l)         ρ p = just (spinRows N p ⊣ false)
LStep N (suc n) (defer l)         ρ p =
  bind (listC N n (Later.force l) ρ (p ⊕ [ ix 1 ])) λ b → just (((p ⊕ [ ix 0 ] , skip) ∷ rows b) ⊣ short b)
LStep N n       (connected i)     ρ p = just (rejoin p (lookup ρ i))

-- What each leaf and each operator over one input lists, as an equation: a
-- proof about one reads its table by it, and never opens the listing.
opaque
  unfolding listC

  -- THE LISTING, OPENED ONE FORMER DEEP.  A proof about it reads it here,
  -- and never unfolds it.
  listC-is : ∀ {Γ A} N n (o : Obs Timeline Γ A) (ρ : All Tb.Listed Γ) p → listC N n o ρ p ≡ LStep N n o ρ p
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

  cold-is : ∀ {Γ A} N n (c : Timeline A) {ρ : All Tb.Listed Γ} p → listC N n (cold c) ρ p ≡ just (walkN N (start p (timelineAt c p)) ⊣ false)
  cold-is N n c p = refl

  empty-is : ∀ {Γ A} N n {ρ : All Tb.Listed Γ} p → listC {A = A} N n empty ρ p ≡ just ([ p ⊕ [ last ] , end ] ⊣ false)
  empty-is N n p = refl

  of-is : ∀ {Γ A} N n (xs : List A) {ρ : All Tb.Listed Γ} p → listC N n (of xs) ρ p ≡ just (walkN (suc (length xs)) (ofᴱ p 0 xs) ⊣ false)
  of-is N n xs p = refl

  map-is : ∀ {Γ A B} N n (f : A → B) (s : Obs Timeline Γ A) {ρ : All Tb.Listed Γ} p → listC N n (map f s) ρ p ≡ bind (listC N n s ρ p) λ l → just (mapRows f l)
  map-is N n f s p = refl

  scan-is : ∀ {Γ A B} N n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) {ρ : All Tb.Listed Γ} p
          → listC N n (scan f z s) ρ p ≡ bind (listC N n s ρ p) λ l → just (scanRows f z l)
  scan-is N n f z s p = refl

  take-is : ∀ {Γ A} N n i (q : A → Bool) (s : Obs Timeline Γ A) {ρ : All Tb.Listed Γ} p
          → listC N n (takeWhile i q s) ρ p ≡ bind (listC N n s ρ p) λ l → just (takeRows i q l)
  take-is N n i q s p = refl

  spin-is : ∀ {Γ A} N (l : Later Timeline Γ A) {ρ : All Tb.Listed Γ} p → listC N zero (defer l) ρ p ≡ just (spinRows N p ⊣ false)
  spin-is N l p = refl

  connected-is : ∀ {Γ A} N n (i : A ∈ Γ) {ρ : All Tb.Listed Γ} p → listC N n (connected i) ρ p ≡ just (rejoin p (lookup ρ i))
  connected-is N n i p = refl

-- THE LISTINGS AT EVERY CUT, OPENED ONE FORMER DEEP TOGETHER, as a
-- record of cuts is indexed by them.
opaque
  unfolding listC

  listC-at : ∀ {Γ A} (h : ℕ → ℕ) n (o : Obs Timeline Γ A) (ρ : ℕ → All Tb.Listed Γ) p → (λ N → listC (h N) n o (ρ N) p) ≡ (λ N → LStep (h N) n o (ρ N) p)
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
module _ {Γ : List Set} {X Y : Set} (h : ℕ → ℕ) n (i : X ∈ Γ) (t : ℕ → Tb.Listed Y) (ρ : ℕ → All Tb.Listed Γ) where
  opaque
    unfolding listC

    connected-wk : ∀ p → (λ N → listC (h N) n (connected (there i)) (t N ∷ ρ N) p) ≡ (λ N → listC (h N) n (connected i) (ρ N) p)
    connected-wk p = refl

    scanned-wk : ∀ {B} (f : B → X → B) z p → (λ N → listC (h N) n (scan f z (connected (there i))) (t N ∷ ρ N) p) ≡ (λ N → listC (h N) n (scan f z (connected i)) (ρ N) p)
    scanned-wk f z p = refl

    of-wk : ∀ {B : Set} → (λ (xs : List B) q N → listC (h N) n (of xs) (t N ∷ ρ N) q) ≡ (λ xs q N → listC (h N) n (of xs) (ρ N) q)
    of-wk = refl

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

opaque

  mutual
    -- AN OPERATOR'S ROWS BEFORE TRUNCATION ARE ITS LISTING'S: each is read
    -- off its operands' listings.
    raw-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) → Own o → {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p {l} → LStep N n o ρL p ≡ just l → Exactly l (Raw (Step N n o ρD) p)
    raw-exact N n (cold c) _ ρ p refl = λ _ → walkN-exact N _
    raw-exact N n empty    _ ρ p refl = λ _ → record { sound = λ { (here refl) → at-end ; (there ()) } ; complete = λ { at-end → here refl } }
    raw-exact N n (of xs)  _ ρ p refl = λ _ → of-exact p xs
    raw-exact N n (map f s) _ {ρL} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (l₀ , e₀ , refl) = map-exact f (listC-exact N n s ρ p e₀)
    raw-exact N n (scan f z s) _ {ρL} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (l₀ , e₀ , refl) = scan-exact f z l₀ (listC-exact N n s ρ p e₀)
    raw-exact N n (takeWhile i q s) _ {ρL} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (l₀ , e₀ , refl) = take-exact i q l₀ (listC-exact N n s ρ p e₀)
    raw-exact N n (flatMap (mergeᶠ nothing) f s) _ {ρL} {ρD} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (o , eo , e₁) with bind⁻ {m = lanes (afterL (λ a → listC N n (f a) ρL)) (values (rows o))} e₁
    ... | (ls , els , refl) = merge-exact (λ a → capprox N n (f a) ρD) o ls (listC-exact N n s ρ p eo)
      (lanes-from {ln = afterL (λ a → listC N n (f a) ρL)} {D = λ a → After (capprox N n (f a) ρD)}
        (afterL-exact {ln = λ a → listC N n (f a) ρL} {D = λ a → enter (capprox N n (f a) ρD)} (λ {a} {s′} el → listC-exact N n (f a) ρ s′ el)) els)
      (lanes-to {ln = afterL (λ a → listC N n (f a) ρL)} els)
    raw-exact N n (flatMap (mergeᶠ (just k)) f s) _ {ρL} {ρD} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (o , eo , e₁) =
      bounded-exact k (λ a → capprox N n (f a) ρD) _ (afterL (λ a → listC N n (f a) ρL)) o (listC-exact N n s ρ p eo)
        (afterL-exact {ln = λ a → listC N n (f a) ρL} {D = λ a → enter (capprox N n (f a) ρD)} (λ {a} {s′} el → listC-exact N n (f a) ρ s′ el)) e₁
    raw-exact N n (flatMap switchᶠ f s) _ {ρL} {ρD} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (o , eo , e₁) with bind⁻ {m = lanes (afterL (λ a → listC N n (f a) ρL)) (values (rows o))} e₁
    ... | (ls , els , refl) = switch-exact (λ a → capprox N n (f a) ρD) o ls (listC-exact N n s ρ p eo)
      (lanes-from {ln = afterL (λ a → listC N n (f a) ρL)} {D = λ a → After (capprox N n (f a) ρD)}
        (afterL-exact {ln = λ a → listC N n (f a) ρL} {D = λ a → enter (capprox N n (f a) ρD)} (λ {a} {s′} el → listC-exact N n (f a) ρ s′ el)) els)
      (lanes-to {ln = afterL (λ a → listC N n (f a) ρL)} els)
    raw-exact N n (flatMap exhaustᶠ f s) _ {ρL} {ρD} ρ p e with bind⁻ {m = listC N n s ρL p} e
    ... | (o , eo , e₁) with bind⁻ {m = lanes (afterL (λ a → listC N n (f a) ρL)) (values (rows o))} e₁
    ... | (ls , els , refl) = exhaust-exact (λ a → capprox N n (f a) ρD) o ls (listC-exact N n s ρ p eo)
      (lanes-from {ln = afterL (λ a → listC N n (f a) ρL)} {D = λ a → After (capprox N n (f a) ρD)}
        (afterL-exact {ln = λ a → listC N n (f a) ρL} {D = λ a → enter (capprox N n (f a) ρD)} (λ {a} {s′} el → listC-exact N n (f a) ρ s′ el)) els)
      (lanes-to {ln = afterL (λ a → listC N n (f a) ρL)} els)
    raw-exact N n (connect s b) _ {ρL} {ρD} ρ p e with bind⁻ {m = listC N n s ρL (p ⊕ [ ix 1 ])} e
    ... | (σl , eσ , e₁) with bind⁻ {m = listC N n b (hotOf σl ∷ ρL) (p ⊕ [ ix 0 ])} e₁
    ... | (βl , eβ , refl) =
      conn-exact (capprox N n s ρD) (λ h → capprox N n b (h ∷ ρD)) p σl βl σx
        (listC-exact N n b ((λ p′ → truncate-exact (rejoin-exact (proper-exact σx) p′)) ∷ ρ) (p ⊕ [ ix 0 ]) eβ)
      where
        σx : Exactly σl (enter (capprox N n s ρD) (p ⊕ [ ix 1 ]))
        σx = listC-exact N n s ρ (p ⊕ [ ix 1 ]) eσ
    raw-exact N n (connected i) () ρ p e
    raw-exact N zero    (defer l) _ ρ p refl = λ _ → spin-exact N p
    raw-exact N (suc n) (defer l) _ {ρL} ρ p e with bind⁻ {m = listC N n (Later.force l) ρL (p ⊕ [ ix 1 ])} e
    ... | (b , eb , refl) = defer-exact (listC-exact N n (Later.force l) ρ (p ⊕ [ ix 1 ]) eb)

    -- WHAT `listC` LISTS UNCUT IS EXACTLY THE CUT PROGRAM'S ROWS.
    listC-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p {l} → listC N n o ρL p ≡ just l → Exactly l (enter (capprox N n o ρD) p)
    listC-exact N n o {ρL} {ρD} ρ p e = subst (λ d → Exactly _ (enter d p)) (sym (capprox-is N n o ρD))
      (step-exact N n o ρ p (trans (sym (listC-is N n o ρL p)) e))

    step-exact : ∀ {Γ A} N n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD
      → ∀ p {l} → LStep N n o ρL p ≡ just l → Exactly l (enter (Step N n o ρD) p)
    step-exact N n       (cold c)          ρ p e = truncate-exact (raw-exact N n (cold c) tt ρ p e)
    step-exact N n       empty             ρ p e = truncate-exact (raw-exact N n empty tt ρ p e)
    step-exact N n       (of xs)           ρ p e = truncate-exact (raw-exact N n (of xs) tt ρ p e)
    step-exact N n       (map f s)         ρ p e = truncate-exact (raw-exact N n (map f s) tt ρ p e)
    step-exact N n       (scan f z s)      ρ p e = truncate-exact (raw-exact N n (scan f z s) tt ρ p e)
    step-exact N n       (takeWhile i q s) ρ p e = truncate-exact (raw-exact N n (takeWhile i q s) tt ρ p e)
    step-exact N n       (flatMap (mergeᶠ nothing) f s)  ρ p e = truncate-exact (raw-exact N n (flatMap (mergeᶠ nothing) f s) tt ρ p e)
    step-exact N n       (flatMap (mergeᶠ (just k)) f s) ρ p e = truncate-exact (raw-exact N n (flatMap (mergeᶠ (just k)) f s) tt ρ p e)
    step-exact N n       (flatMap switchᶠ f s)           ρ p e = truncate-exact (raw-exact N n (flatMap switchᶠ f s) tt ρ p e)
    step-exact N n       (flatMap exhaustᶠ f s)          ρ p e = truncate-exact (raw-exact N n (flatMap exhaustᶠ f s) tt ρ p e)
    step-exact N n       (connect s b)     ρ p e = truncate-exact (raw-exact N n (connect s b) tt ρ p e)
    step-exact N n       (connected i)     ρ p refl = env-lookup ρ i p
    step-exact N zero    (defer l)         ρ p e = truncate-exact (raw-exact N zero (defer l) tt ρ p e)
    step-exact N (suc n) (defer l)         ρ p e = truncate-exact (raw-exact N (suc n) (defer l) tt ρ p e)

-- A row a reading shows before truncation, listed in full, it shows.
in-raw : ∀ {A} (d : Den A) p {l : Tb.Listed A} → Exactly l (Raw d p) → short l ≡ false → ∀ {q e} → Raw d p q e → enter d p q e
in-raw (hot t)    p ex u x = sound (truncate-exact ex u) (complete (ex u) x)
in-raw (coldAt f) p ex u x = sound (truncate-exact ex u) (complete (ex u) x)

------------------------------------------------------------------------
-- The cut program's listing is never cut short

-- Listed in full.
Uncut : ∀ {A} → Tb.Listed A → Set
Uncut l = short l ≡ false

UncutEnv : ∀ {Γ} → All Tb.Listed Γ → Set
UncutEnv []      = ⊤
UncutEnv (l ∷ ρ) = Uncut l × UncutEnv ρ

private
  -- `m` is `just` something with `P`.
  Gets : ∀ {X : Set} → (X → Set) → Maybe X → Set
  Gets {X} P m = Σ X λ x → m ≡ just x × P x

  bind-gets : ∀ {X Y : Set} {P : X → Set} {Q : Y → Set} {m : Maybe X} {k : X → Maybe Y}
            → Gets P m → (∀ x → P x → Gets Q (k x)) → Gets Q (bind m k)
  bind-gets (x , refl , px) h = h x px

  mapM-gets : ∀ {X Y : Set} {P : Y → Set} {f : X → Maybe Y} (xs : List X) → (∀ x → Gets P (f x)) → Gets (All P) (mapM f xs)
  mapM-gets []       h = [] , refl , []
  mapM-gets (x ∷ xs) h = bind-gets (h x) λ y py → bind-gets (mapM-gets xs h) λ ys pys → y ∷ ys , refl , py ∷ pys

  uncut-lookup : ∀ {Γ A} {ρ : All Tb.Listed Γ} → UncutEnv ρ → (i : A ∈ Γ) → Uncut (lookup ρ i)
  uncut-lookup {ρ = l ∷ ρ} (u , _)  (here refl) = u
  uncut-lookup {ρ = l ∷ ρ} (_ , us) (there i)   = uncut-lookup us i

  or-false : ∀ {a b} → a ≡ false → b ≡ false → a ∨ b ≡ false
  or-false refl refl = refl

  none : ∀ {X : Set} {p : X → Bool} {xs} → All (λ x → p x ≡ false) xs → anyᵇ p xs ≡ false
  none []       = refl
  none (px ∷ a) rewrite px = none a

  module Lanes {A B : Set} (ln : A → Pos → Maybe (Tb.Listed B)) (ok : ∀ a s → Gets Uncut (ln a s)) where
    after-ok : ∀ a s → Gets Uncut (afterL ln a s)
    after-ok a s = bind-gets (ok a s) λ l ul → past s l , refl , ul

    lanes-ok : ∀ vs → Gets (All λ x → Uncut (proj₂ (proj₂ x))) (lanes (afterL ln) vs)
    lanes-ok vs = mapM-gets vs λ qa → bind-gets (after-ok (proj₂ qa) (proj₁ qa ⊕ [ ix 1 ])) λ l ul → _ , refl , ul

    module _ (k : ℕ) (o : Tb.Listed A) where
      open BoundedL k (afterL ln) o using (vals; starts; laneAt; entry; levels; boundedRows; listB)

      EntryOk : ℕ × Pos × A × List (Pos × Tb.Listed B) → Set
      EntryOk g = All (λ sl → Uncut (proj₂ sl)) (proj₂ (proj₂ (proj₂ g)))

      entry-ok : ∀ i ess qa → Gets (λ e → All (λ sl → Uncut (proj₂ sl)) (proj₂ (proj₂ e))) (entry i ess qa)
      entry-ok i ess qa =
        bind-gets {m = mapM (laneAt (proj₂ qa)) (starts i (proj₁ qa) ess)}
          (mapM-gets (starts i (proj₁ qa) ess) λ s → bind-gets (after-ok (proj₂ qa) s) λ l ul → (s , l) , refl , ul)
          λ ss ass → (proj₁ qa , proj₂ qa , ss) , refl , ass

      levels-ok : ∀ K i ess vs → Gets (All EntryOk) (levels K i ess vs)
      levels-ok zero    i ess vs = [] , refl , []
      levels-ok (suc K) i ess vs =
        bind-gets (mapM-gets vs (entry-ok i ess)) λ gs ags →
        bind-gets (levels-ok K (suc i) _ _) λ rest arest → _ , refl , AllP.++⁺ (AllP.map⁺ ags) arest

      bounded-ok : Uncut o → Gets Uncut listB
      bounded-ok uo = bind-gets (levels-ok (length vals) 0 [] (Tb.Order.nths vals 0)) λ gs ags →
        boundedRows gs , refl , or-false uo (none (all-map none ags))

-- THE CUT PROGRAM IS LISTED IN FULL: every leaf is finite.
opaque
  unfolding listC

  listC-ok : ∀ {Γ A} N n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} → UncutEnv ρL → ∀ p → Gets Uncut (listC N n o ρL p)
  listC-ok N n       (cold c)          u p = _ , refl , refl
  listC-ok N n       empty             u p = _ , refl , refl
  listC-ok N n       (of xs)           u p = _ , refl , refl
  listC-ok N n       (map f s)         u p = bind-gets (listC-ok N n s u p) λ l ul → _ , refl , ul
  listC-ok N n       (scan f z s)      u p = bind-gets (listC-ok N n s u p) λ l ul → _ , refl , ul
  listC-ok N n       (takeWhile i q s) u p = bind-gets (listC-ok N n s u p) λ l ul → _ , refl , ul
  listC-ok N n       (flatMap (mergeᶠ nothing) f s) {ρL} u p =
    bind-gets (listC-ok N n s u p) λ o uo → bind-gets (L.lanes-ok (values (rows o))) λ ls uls → _ , refl , or-false uo (none uls)
    where module L = Lanes (λ a → listC N n (f a) ρL) (λ a → listC-ok N n (f a) u)
  listC-ok N n       (flatMap (mergeᶠ (just k)) f s) {ρL} u p =
    bind-gets (listC-ok N n s u p) λ o uo → L.bounded-ok k o uo
    where module L = Lanes (λ a → listC N n (f a) ρL) (λ a → listC-ok N n (f a) u)
  listC-ok N n       (flatMap switchᶠ f s) {ρL} u p =
    bind-gets (listC-ok N n s u p) λ o uo → bind-gets (L.lanes-ok (values (rows o))) λ ls uls → _ , refl , or-false uo (none uls)
    where module L = Lanes (λ a → listC N n (f a) ρL) (λ a → listC-ok N n (f a) u)
  listC-ok N n       (flatMap exhaustᶠ f s) {ρL} u p =
    bind-gets (listC-ok N n s u p) λ o uo → bind-gets (L.lanes-ok (values (rows o))) λ ls uls → _ , refl , or-false uo (none uls)
    where module L = Lanes (λ a → listC N n (f a) ρL) (λ a → listC-ok N n (f a) u)
  listC-ok N n       (connect s b)     u p =
    bind-gets (listC-ok N n s u (p ⊕ [ ix 1 ])) λ σ uσ → bind-gets (listC-ok N n b (uσ , u) (p ⊕ [ ix 0 ])) λ β uβ → _ , refl , or-false uσ uβ
  listC-ok N n       (connected i)     u p = _ , refl , uncut-lookup u i
  listC-ok N zero    (defer l)         u p = _ , refl , refl
  listC-ok N (suc n) (defer l)         u p = bind-gets (listC-ok N n (Later.force l) u (p ⊕ [ ix 1 ])) λ b ub → _ , refl , ub

------------------------------------------------------------------------
-- A reading's rows, listed

-- An exact table lists its rows before any position.
listed-exact : ∀ {A} {L : Tb.Listed A} {t : EmissionSet A} → Exact L t → ∀ q → Listed t q
listed-exact {L = L} {t} ex q = ks , cover , back
  where
    ks : List Pos
    ks = filter (λ k → T? (k <ᵖ q)) (mapL proj₁ (rows L))

    cover : ∀ {k e} → t k e → k ≺ q → k ∈ ks
    cover x kq = ∈-filter⁺ (λ k → T? (k <ᵖ q)) (∈-map⁺ proj₁ (complete ex x)) kq

    back : ∀ {k} → k ∈ ks → k ≺ q × Σ _ (t k)
    back mk with ∈-filter⁻ (λ k → T? (k <ᵖ q)) {xs = mapL proj₁ (rows L)} mk
    ... | mk′ , kq with ∈-map⁻ proj₁ mk′
    ...   | (k , e) , mr , refl = kq , e , sound ex mr

-- Listed rows carry across an agreement up to the cut.
listed-ag : ∀ {A} {t t′ : EmissionSet A} {q} → AgreeTo q t t′ → Listed t′ q → Listed t q
listed-ag {q = q} ag (ks , cover , back) =
  ks , (λ {k} x kq → cover (proj₁ (upto ag {k} (≺→≼ {k} {q} kq)) x) kq)
     , λ {k} mk → proj₁ (back mk) , proj₁ (proj₂ (back mk)) , proj₂ (upto ag {k} (≺→≼ {k} {q} (proj₁ (back mk)))) (proj₂ (proj₂ (back mk)))

-- WHEREVER FINITELY MANY ROWS PRECEDE, THEY ARE LISTED: at an
-- approximant, those of its cut program, before the cut; in the meaning,
-- those of the approximant that reaches it there.
-- Sealed: consumers read its type, never its body.
opaque
  listedₙ : ∀ {A} n (o : Obs Timeline [] A) → Listing (enter (approx n o []) root)
  listedₙ {A} n o {q} (ks , few) = listed-ag agq (listed-exact ex q)
    where
      m : ℕ
      m = length ks
      N : ℕ
      N = suc (suc m)
      t : EmissionSet A
      t = enter (approx n o []) root
      c : EmissionSet A
      c = enter (capprox N n o []) root

      ag : AgC m t c
      ag = AgC-sym (cut-ne {m = m} {N} ≤-refl n o [] (λ ()) root (tt , λ ()))

      cnt : Cnt m t q
      cnt = ks , ≤-refl , λ x lt → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (few x lt))

      agq : AgreeTo q t c
      agq = ag-cnt ag q (inj₁ cnt)

      lc : Gets Uncut (listC N n o [] root)
      lc = listC-ok N n o tt root
      L : Tb.Listed A
      L = proj₁ lc

      ex : Exact L c
      ex = listC-exact N n o [] root (proj₁ (proj₂ lc)) (proj₂ (proj₂ lc))

  listed : ∀ {A} (o : Obs Timeline [] A) → Listing (enter (⟦ o ⟧ []) root)
  listed o {q} F with reached o [] (λ ()) root (tt , λ ()) F
  ... | N , ag = listed-ag (ag N ≤-refl) (listedₙ N o (few-ag (ag N ≤-refl) (≼-refl {q}) F))
