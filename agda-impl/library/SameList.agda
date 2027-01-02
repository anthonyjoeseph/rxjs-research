{-# OPTIONS --safe --guardedness #-}

-- RISING LISTS WITH THE SAME MEMBERS ARE ONE LIST; and what follows for a
-- run: the last row met is the latest, nothing is met after an end, and
-- a source's first values are its run's (`Firsts`).
module library.SameList where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷ʳ-injective)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as Pairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; _<_; _+_)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; n<1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; _≺_; _≼_; Few; Ended; enter; ⟦_⟧;
  module Joining; module Bounded; module Values) renaming (After to Past)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Layers using (at-func; run-after; run-past-end; before-last; run-det; prefix-end)
open import library.Stamps using (Met; outs; Ends)
open import library.Programs using (steady; events; Unbatched; plain)
open import library.Reading using (Read; []; keep)
open import library.Runs using (timed)
open import library.Shifted using (Moved; delayed)

------------------------------------------------------------------------
-- Rising lists

Rising : ∀ {X : Set} → List (Pos × X) → Set
Rising = AllPairs (λ x y → proj₁ x ≺ proj₁ y)

-- Rising lists with the same members are one list.
same-list : ∀ {X : Set} {xs ys : List (Pos × X)} → Rising xs → Rising ys
          → (∀ {z} → z ∈ xs → z ∈ ys) → (∀ {z} → z ∈ ys → z ∈ xs) → xs ≡ ys
same-list []       []       _  _  = refl
same-list []       (_ ∷ _)  _  g  = ⊥-elim (none (g (here refl)))
  where
    none : ∀ {X : Set} {z : X} → z ∈ [] → ⊥
    none ()
same-list (_ ∷ _)  []       h  _  = ⊥-elim (none (h (here refl)))
  where
    none : ∀ {X : Set} {z : X} → z ∈ [] → ⊥
    none ()
same-list {X} {x ∷ xs} {y ∷ ys} (px ∷ rx) (py ∷ ry) h g = heads (h (here refl)) (g (here refl))
  where
    at : ∀ (p : Pos) {zs} {z : Pos × X} → All (λ y → p ≺ proj₁ y) zs → z ∈ zs → p ≺ proj₁ z
    at p (lt ∷ _) (here refl) = lt
    at p (_ ∷ ps) (there i)   = at p ps i

    past : ∀ (x : Pos × X) {z ws} → proj₁ x ≺ proj₁ z → z ∈ x ∷ ws → z ∈ ws
    past x lt (here refl) = ⊥-elim (≺-irrefl {proj₁ x} lt)
    past x lt (there i)   = i

    tails : x ≡ y → x ∷ xs ≡ y ∷ ys
    tails refl = cong (x ∷_) (same-list rx ry (λ i → past x (at (proj₁ x) px i) (h (there i))) (λ i → past x (at (proj₁ x) py i) (g (there i))))

    heads : x ∈ y ∷ ys → y ∈ x ∷ xs → x ∷ xs ≡ y ∷ ys
    heads (here eq) _         = tails eq
    heads (there i) (here eq) = tails (sym eq)
    heads (there i) (there j) = ⊥-elim (≺-absurd {proj₁ x} {proj₁ y} (at (proj₁ x) px j) (at (proj₁ y) py i))

out-in : ∀ {X : Set} rs {k} {b : X} → (k , b) ∈ outs rs → (k , out b) ∈ rs
out-in ((_ , out _) ∷ rs) (here refl) = here refl
out-in ((_ , out _) ∷ rs) (there i)   = there (out-in rs i)
out-in ((_ , skip) ∷ rs)  i           = there (out-in rs i)
out-in ((_ , pin _) ∷ rs) i           = there (out-in rs i)
out-in ((_ , end) ∷ rs)   i           = there (out-in rs i)

in-outs : ∀ {X : Set} {rs k} {b : X} → (k , out b) ∈ rs → (k , b) ∈ outs rs
in-outs                      (here refl) = here refl
in-outs {rs = (_ , out _) ∷ _} (there i) = there (in-outs i)
in-outs {rs = (_ , skip) ∷ _}  (there i) = in-outs i
in-outs {rs = (_ , pin _) ∷ _} (there i) = in-outs i
in-outs {rs = (_ , end) ∷ _}   (there i) = in-outs i

rising : ∀ {X : Set} {t : EmissionSet X} {c rs} → Run t c rs → Rising (outs rs)
rising []                                     = []
rising (_∷_ {e = out _} {rs = rs} _ run)      = tabulate (λ i → run-after run (out-in rs i)) ∷ rising run
rising (_∷_ {e = skip} _ run)                 = rising run
rising (_∷_ {e = pin _} _ run)                = rising run
rising (_∷_ {e = end} _ run)                  = rising run

-- The last row met is the latest.
at-most : ∀ {X : Set} {t : EmissionSet X} {c} xs {k e y e′} → Run t c (xs ++ [ (k , e) ]) → (y , e′) ∈ xs ++ [ (k , e) ] → y ≼ k
at-most xs {k} {y = y} run i with ∈-++⁻ xs i
... | inj₁ j           = ≺→≼ {y} {k} (before-last xs run j)
... | inj₂ (here refl) = ≼-refl {k}

ends-snoc : ∀ {X : Set} rs {k} → Ends {A = X} (rs ++ [ (k , end) ])
ends-snoc []       = here refl
ends-snoc (_ ∷ rs) = there (ends-snoc rs)

-- Nothing is met after an end.
end-last : ∀ {X : Set} {t : EmissionSet X} {c} xs {k b} → Run t c (xs ++ [ (k , out b) ]) → ¬ Ends (xs ++ [ (k , out b) ])
end-last []       _                                 (here ())
end-last []       _                                 (there ())
end-last (_ ∷ xs) (((((x , _) , _) , _) ∷ run)) (here refl) with xs | run-past-end x run
... | []    | ()
... | _ ∷ _ | ()
end-last (_ ∷ xs) (_ ∷ run) (there i) = end-last xs run i

------------------------------------------------------------------------
-- A source's first values

module _ {A : Set} (o : EmissionSet A) where
  open Values o using (Nth; first; next)
  open Nths o using (nth-inj)

  data Firsts : ℕ → List (Pos × A) → Set where
    []  : Firsts 0 []
    _▹_ : ∀ {i vs q a} → Firsts i vs → Nth i q a → Firsts (suc i) (vs ∷ʳ (q , a))

  private
    -- A reader at `c` has met just the first `i`.
    Upto : Maybe Pos → ℕ → Set
    Upto c zero    = ∀ {k b} → o k (out b) → After c k
    Upto c (suc i) = Σ Pos λ q → Σ A λ a → Nth i q a × (∀ {k} → After c k → q ≺ k) × (∀ {k b} → o k (out b) → q ≺ k → After c k)

    nth : ∀ {c q a} i → Upto c i → o q (out a) → After c q → (∀ {k e} → o k e → Visible e → After c k → q ≼ k) → Nth i q a
    nth zero    u                      x aft lst = first x (λ y → lst y tt (u y))
    nth (suc i) (_ , _ , N , ov , nx) x aft lst = next N x (ov aft) (λ y lt → lst y tt (nx y lt))

  count : ∀ {c i vs rx} → Upto c i → Firsts i vs → Run o c rx → Σ ℕ λ m → Firsts m (vs ++ outs rx)
  count {i = i} {vs} u fs [] = i , subst (Firsts i) (sym (++-identityʳ vs)) fs
  count {i = i} {vs} u fs (_∷_ {q = q} {e = out a} {rs} (((x , _) , _) , _ , aft , lst) run) =
    let N = nth i u x aft lst ; (m , gs) = count {i = suc i} (q , a , N , (λ lt → lt) , (λ _ lt → lt)) (fs ▹ N) run in
    m , subst (Firsts m) (++-assoc vs [ (q , a) ] (outs rs)) gs
  count {i = i} {vs} u fs (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = i , subst (Firsts i) (sym (++-identityʳ vs)) fs
  count u fs (_∷_ {e = skip} (_ , () , _) _)
  count u fs (_∷_ {e = pin _} (_ , () , _) _)

  firsts : ∀ {rx} → Met o rx → Σ ℕ λ m → Firsts m (outs rx)
  firsts = count {i = 0} {vs = []} (λ {_} {_} _ → tt) []

  firsts-has : ∀ {m vs q a} → Firsts m vs → (q , a) ∈ vs → Σ ℕ λ j → j < m × Nth j q a
  firsts-has (_▹_ {vs = vs} fs N) i with ∈-++⁻ vs i
  ... | inj₂ (here refl) = _ , n<1+n _ , N
  ... | inj₁ j           = let (n , lt , M) = firsts-has fs j in n , m<n⇒m<1+n lt , M

  firsts-at : ∀ {m vs j} → Firsts m vs → j < m → Σ Pos λ q → Σ A λ a → Nth j q a
  firsts-at (fs ▹ N) lt with m<1+n⇒m<n∨m≡n lt
  ... | inj₁ lt′  = firsts-at fs lt′
  ... | inj₂ refl = _ , _ , N

  -- The last of them.
  firsts-last : ∀ {m us vs q a i} → Firsts m us → us ≡ vs ∷ʳ (q , a) → Nth i q a → Firsts i vs
  firsts-last {vs = []}    []       ()
  firsts-last {vs = _ ∷ _} []       ()
  firsts-last {vs = vs} (_▹_ {vs = ws} fs N) eq M with ∷ʳ-injective ws vs eq
  ... | refl , refl with nth-inj N M
  ...   | refl = fs

------------------------------------------------------------------------
-- What a program shows in all, and when

-- The same, `u` later.
later : ∀ {X : Set} → ℕ → List (ℕ × X) → List (ℕ × X)
later u = L.map (λ r → u + proj₁ r , proj₂ r)

-- The program completes at tick `d`, having shown exactly these.
Over : ∀ {A} → Unbatched steady [] A → List (ℕ × A) → ℕ → Set
Over s vs d = Σ _ λ rs → Σ Pos λ c → Met (events s) (rs ++ [ (c , end) ]) × timed (rs ++ [ (c , end) ]) ≡ vs × tick c ≡ d

-- A row a run ends with is met once.
one-run : ∀ {X} (s : Unbatched steady [] X) xs ys {c c′} → Met (events s) (xs ++ [ (c , end) ]) → Met (events s) (ys ++ [ (c′ , end) ]) → xs ++ [ (c , end) ] ≡ ys ++ [ (c′ , end) ]
one-run s xs ys m m′ with run-det (λ x _ x′ _ → at-func (plain s) x x′) m m′
... | inj₁ p = prefix-end m′ p (ends-snoc xs)
... | inj₂ p = sym (prefix-end m p (ends-snoc ys))

over-fun : ∀ {X} (s : Unbatched steady [] X) {vs ws d e} → Over s vs d → Over s ws e → vs ≡ ws × d ≡ e
over-fun s (xs , c , m , refl , refl) (ys , c′ , m′ , refl , refl) = eq , cong tick (cong proj₁ (proj₂ (∷ʳ-injective xs ys (one-run s xs ys m m′))))
  where eq = cong timed (one-run s xs ys m m′)

same-timed : ∀ {X : Set} {u} {M : Pos → Pos → Set} → (∀ {k k′} → M k k′ → tick k′ ≡ u + tick k)
           → ∀ {rs rs′ : List (Pos × Ev X)} → Read just M rs rs′ → timed rs′ ≡ later u (timed rs)
same-timed on []                          = refl
same-timed on (keep {e = out _} m refl r) = cong₂ _∷_ (cong (_, _) (on m)) (same-timed on r)
same-timed on (keep {e = skip} _ refl r)  = same-timed on r
same-timed on (keep {e = pin _} _ refl r) = same-timed on r
same-timed on (keep {e = end} _ refl r)   = same-timed on r

moved-tick : ∀ {b k k′} → Moved root b k k′ → tick k′ ≡ tick b + tick k
moved-tick {b} m = let (u , a , c) = delayed m in trans c (cong (tick b +_) (sym a))

at : ∀ {X : Set} → List (Pos × X) → List (ℕ × X)
at = L.map (λ r → tick (proj₁ r) , proj₂ r)
