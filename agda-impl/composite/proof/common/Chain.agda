{-# OPTIONS --safe --guardedness #-}

-- A `concatMap`, READ BACK INTO ITS PARTS.  Lanes run one at a time: the
-- next starts past the end of the last, so its rows lie past all of
-- theirs.  What a subscriber was shown is therefore what some of the
-- source's first values' programs show, each to its end, and then so much
-- of one more.
--
-- Both sides are lists of rows rising in position with the same members,
-- so they are one list; no run is stepped.
module composite.proof.common.Chain where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; ∷ʳ-injective)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate; lookup)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as Pairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _+_; _⊔_; _<?_; z≤n; s≤s)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; n<1+n; ≤-trans; ≤-reflexive; ≤-antisym; <-≤-trans; ≮⇒≥; m≤n⇒m⊔n≡n; m≥n⇒m⊔n≡m; ⊔-lub; m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; ix; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; _≺_; _≼_; Few; Ended; enter; ⟦_⟧;
  module Joining; module Bounded; module Values) renaming (After to Past)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.BoundedInv using (module BoundedI; end-uniq)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-irrefl; ≺-absurd; ≺-trans; ≼-trans; ≺-≼-≺; ≼-≺-≺; ≺-ext)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (InvAt; InvD; Ok; world-after)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.common.Layers using (at-func; seen-at; pinby-vis; run-row; run-has; run-after; run-past-end; before-last;
  snoc-view; run-det; prefix-end)
open import composite.proof.common.Ticks using (tick-≺)
open import library.Stamps using (Met; outs; outs-++; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (val-end; reached; few-visible)
open import composite.implementation.Operators using (concatMap)
open import composite.proof.merge.Pair using (tick-≼)
open import composite.proof.common.Reading using (at-root; closed; closed-at; read-off; Read; []; keep; drop; module Total; module Elsewhere)
open import composite.proof.Runs using (timed)
open import composite.proof.common.Shifted using (Moved; delayed; under; module Image)
open import composite.proof.common.Transfer using (module Shift)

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
Over : ∀ {A} → Unbatched [] A → List (ℕ × A) → ℕ → Set
Over s vs d = Σ _ λ rs → Σ Pos λ c → Met (events s) (rs ++ [ (c , end) ]) × timed (rs ++ [ (c , end) ]) ≡ vs × tick c ≡ d

-- A row a run ends with is met once.
one-run : ∀ {X} (s : Unbatched [] X) xs ys {c c′} → Met (events s) (xs ++ [ (c , end) ]) → Met (events s) (ys ++ [ (c′ , end) ]) → xs ++ [ (c , end) ] ≡ ys ++ [ (c′ , end) ]
one-run s xs ys m m′ with run-det (λ x _ x′ _ → at-func (plain s) x x′) m m′
... | inj₁ p = prefix-end m′ p (ends-snoc xs)
... | inj₂ p = sym (prefix-end m p (ends-snoc ys))

over-fun : ∀ {X} (s : Unbatched [] X) {vs ws d e} → Over s vs d → Over s ws e → vs ≡ ws × d ≡ e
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

------------------------------------------------------------------------
-- The parts

module Chain {A B : Set} (f : A → Unbatched [] B) (s : Unbatched [] A) where

  -- These values' programs, each run to its end: a value at its tick,
  -- its program from there, or from where the last completed, if later.
  -- The first may start at `u`, and all have completed by `w`.
  data Parts : ℕ → List (ℕ × A) → List (ℕ × B) → ℕ → Set where
    []  : ∀ {u} → Parts u [] [] u
    _∷_ : ∀ {u w t a as vs bs d} → Over (f a) vs d → Parts ((u ⊔ t) + d) as bs w → Parts u ((t , a) ∷ as) (later (u ⊔ t) vs ++ bs) w

  -- What a run of the whole is made of.
  data Reads (rs : List (Pos × Ev B)) : Set where
    none   : rs ≡ [] → Reads rs
    within : ∀ {rx as t a bs u r} → ¬ Ends rs → Met (events s) rx → timed rx ≡ as ∷ʳ (t , a) → Parts 0 as bs u → Met (events (f a)) r
           → timed rs ≡ bs ++ later (u ⊔ t) (timed r) → Reads rs
    whole  : ∀ {as bs u e ys k} → rs ≡ ys ++ [ (k , end) ] → Over s as e → Parts 0 as bs u → timed rs ≡ bs → tick k ≡ u ⊔ e → Reads rs

  parts-snoc : ∀ {u as bs w t a vs d} → Parts u as bs w → Over (f a) vs d → Parts u (as ∷ʳ (t , a)) (bs ++ later (w ⊔ t) vs) ((w ⊔ t) + d)
  parts-snoc {u} {t = t} {vs = vs} [] h = subst (λ z → Parts _ _ z _) (++-identityʳ (later (u ⊔ t) vs)) (h ∷ [])
  parts-snoc (_∷_ {u} {t = t} {vs = vs} {bs} p ps) h = subst (λ z → Parts _ _ z _) (sym (++-assoc (later (u ⊔ t) vs) bs _)) (p ∷ parts-snoc ps h)

  parts-fun : ∀ {u as bs w bs′ w′} → Parts u as bs w → Parts u as bs′ w′ → bs ≡ bs′ × w ≡ w′
  parts-fun [] [] = refl , refl
  parts-fun (_∷_ {a = a} p ps) (q ∷ qs) with over-fun (f a) p q
  ... | refl , refl with parts-fun ps qs
  ...   | refl , refl = refl , refl

  F : A → Den B
  F a = ⟦ plain (f a) ⟧ []

  o : EmissionSet A
  o = events s

  io : InvAt (λ _ → ⊥) root o
  io = inv-⟦⟧ (plain s) [] (λ ()) root at-root

  fi : ∀ a → InvD (λ _ → ⊥) (F a)
  fi a = inv-⟦⟧ (plain (f a)) [] (λ ())

  open Bounded 1 F o using (Kth; Starts; room; freed; queued; Sched; Sub; Lane; JoinT; Done)
  open Values o using (Nth)
  open Nths o using (nth-val; nth-fun; nth-inj)
  open BoundedI at-root 1 F fi io using (kth-down; kth-lane; ending; sub-fun; lane-end; okS; LI)

  -- A row of lane `j`.
  LaneAt : ℕ → Pos → Ev B → Set
  LaneAt j k e = Σ Pos λ q → Σ A λ a → Σ Pos λ s₁ → Sub j q s₁ a × Past (F a) s₁ k e

  ------------------------------------------------------------------------
  -- Each lane past the last

  too-many : ∀ {P} m → Kth P (Sched m) m → ⊥
  too-many zero    ()
  too-many (suc m) (inj₁ (_ , K)) = too-many m K
  too-many (suc m) (inj₂ K)       = too-many m (kth-down (Sched m) K)

  every : ∀ {P} m → Kth P (Sched (suc m)) m → ∀ {j} → j < suc m → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × P c
  every m       K              lt with m<1+n⇒m<n∨m≡n lt
  every zero    (inj₁ h)       lt | inj₂ refl = h
  every zero    (inj₂ ())      lt | inj₂ refl
  every zero    _              lt | inj₁ ()
  every (suc m) (inj₂ K)       lt | _         = ⊥-elim (too-many (suc m) K)
  every (suc m) (inj₁ (h , K)) lt | inj₂ refl = h
  every (suc m) (inj₁ (h , K)) lt | inj₁ lt′  = every m K lt′

  ended-before : ∀ {i q s₁ a} → Sub i q s₁ a → ∀ {j} → j < i → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × c ≺ s₁
  ended-before {zero}      _                              ()
  ended-before {suc m}     (_ , room (s≤s ()))
  ended-before {suc m} {q} (_ , freed _ K)                lt =
    let (c , e , cq) = every m K lt in c , e , ≺-trans {c} {q} {q ⊕ [ ix 1 ]} cq (≺-ext q [])
  ended-before {suc m}     (_ , queued {c₁} _ _ _ K _)    lt =
    let (c , e , cc) = every m K lt in c , e , ≼-≺-≺ {c} {c₁} {c₁ ⊕ [ ix 1 ]} cc (≺-ext c₁ [])

  by-end : ∀ {i q s₁ a k e c} → Sub i q s₁ a → Past (F a) s₁ k e → Visible e → Past (F a) s₁ c end → k ≼ c
  by-end sb (y , _) vi (z , _) lt = pinby-vis vi (InvAt.quiet (LI sb) z y lt)

  before : ∀ {i j q s₁ a k e} → LaneAt j k e → Visible e → j < i → Sub i q s₁ a → k ≺ s₁
  before {s₁ = s₁} {k = k} (q′ , a′ , s′ , sb′ , y) vi lt sb = go (ended-before sb lt)
    where
      go : (Σ Pos λ c → Bounded.Ends 1 F o _ (Sched _) c × c ≺ s₁) → k ≺ s₁
      go (c , (_ , _ , _ , N , St , z) , cs) = as (sub-fun sb′ (N , St)) z
        where
          as : ∀ {q″ a″ s″} → q′ ≡ q″ × a′ ≡ a″ × s′ ≡ s″ → Past (F a″) s″ c end → k ≺ s₁
          as (refl , refl , refl) z = ≼-≺-≺ {k} {c} {s₁} (by-end sb′ y vi z) cs

  LaneEnd : ℕ → Pos → Set
  LaneEnd j c = Bounded.Ends 1 F o j (Sched j) c

  lane-end₁ : ∀ {i q s₁ a c c′} → Sub i q s₁ a → LaneEnd i c → Past (F a) s₁ c′ end → c ≡ c′
  lane-end₁ {q = q} {s₁} {a} {c} {c′} sb (_ , _ , _ , N , St , z) z′ = as (sub-fun sb (N , St)) z
    where
      as : ∀ {q″ a″ s″} → q ≡ q″ × a ≡ a″ × s₁ ≡ s″ → Past (F a″) s″ c end → c ≡ c′
      as (refl , refl , refl) z = lane-end sb z z′

  after-seat : ∀ {i q s₁ a c} → Sub i q s₁ a → LaneEnd i c → s₁ ≺ c
  after-seat {q = q} {s₁} {a} {c} sb (_ , _ , _ , N , St , z) = as (sub-fun sb (N , St)) z
    where
      as : ∀ {q″ a″ s″} → q ≡ q″ × a ≡ a″ × s₁ ≡ s″ → Past (F a″) s″ c end → s₁ ≺ c
      as (refl , refl , refl) z = proj₂ z

  ends-fun : ∀ {j c c′} → LaneEnd j c → LaneEnd j c′ → c ≡ c′
  ends-fun h (_ , _ , _ , N , St , z) = lane-end₁ (N , St) h z

  ------------------------------------------------------------------------
  -- A lane, run up to one of its rows

  record Segment (a : A) (s₁ k : Pos) (e : Ev B) : Set where
    field
      own₀ lane₀ : List (Pos × Ev B)
      k₀         : Pos
      from-root  : Moved root s₁ k₀ k
      own        : Met (events (f a)) (own₀ ++ [ (k₀ , e) ])
      lane       : Met (enter (F a) s₁) (lane₀ ++ [ (k , e) ])
      same       : timed (lane₀ ++ [ (k , e) ]) ≡ later (tick s₁) (timed (own₀ ++ [ (k₀ , e) ]))
      when       : tick k ≡ tick s₁ + tick k₀

  last-read : ∀ {s₁ k k₀ e} rx {rs} → Moved root s₁ k₀ k → Read just (Moved root s₁) (rx ++ [ (k₀ , e) ]) rs
            → Σ (List (Pos × Ev B)) λ ys → rs ≡ ys ++ [ (k , e) ]
  last-read {s₁} []       m (keep m′ refl []) =
    [] , cong (λ z → [ (z , _) ]) (trans (sym (Image.image-of root s₁ m′)) (Image.image-of root s₁ m))
  last-read []       m (drop () _)
  last-read (_ ∷ rx) m (keep _ _ r) = let (ys , eq) = last-read rx m r in _ ∷ ys , cong (_ ∷_) eq
  last-read (_ ∷ rx) m (drop () _)

  segment : ∀ {a s₁ k e} → Ok (λ _ → ⊥) s₁ → enter (F a) s₁ k e → Visible e → Segment a s₁ k e
  segment {a} {s₁} {k} {e} ok y vi = go (Elsewhere.from-there (f a) at-root ok y vi)
    where
      module T = Total (λ x v → Elsewhere.to-there (f a) at-root ok x v) (λ x v → Elsewhere.from-there (f a) at-root ok x v) (Shift.cmp (under root s₁))

      go : (Σ Pos λ k₀ → Moved root s₁ k₀ k × events (f a) k₀ e) → Segment a s₁ k e
      go (k₀ , mk , x) = over (reach (plain (f a)) (simulated (plain (f a))) [] (seen-at (plain (f a)) x vi) vi tt)
        where
          over : (Σ (List (Pos × Ev B)) λ rx → Met (events (f a)) (rx ++ [ (k₀ , e) ])) → Segment a s₁ k e
          over (rx , m) = read (read-off (closed (f a)) (closed-at (f a) ok) T.there-on m)
            where
              read : (Σ _ λ rs → Met (enter (F a) s₁) rs × Read just (Moved root s₁) (rx ++ [ (k₀ , e) ]) rs) → Segment a s₁ k e
              read (rs , m′ , r) = seal (last-read rx mk r) m′ r
                where
                  seal : ∀ {rs} → (Σ (List (Pos × Ev B)) λ ys → rs ≡ ys ++ [ (k , e) ]) → Met (enter (F a) s₁) rs
                       → Read just (Moved root s₁) (rx ++ [ (k₀ , e) ]) rs → Segment a s₁ k e
                  seal (ys , refl) m′ r = record { own₀ = rx ; lane₀ = ys ; k₀ = k₀ ; from-root = mk ; own = m ; lane = m′ ; same = same-timed moved-tick r ; when = moved-tick mk }

  ------------------------------------------------------------------------
  -- The first lanes, whole

  record Through (i : ℕ) (vs : List (Pos × A)) : Set where
    field
      rows  : List (Pos × B)
      clock : ℕ
      parts : Parts 0 (at vs) (at rows) clock
      by    : ∀ {j c} → j < i → LaneEnd j c → tick c ≤ clock
      is    : clock ≡ 0 ⊎ Σ ℕ λ j → Σ Pos λ c → j < i × LaneEnd j c × tick c ≡ clock
      rises : Rising rows
      sound : ∀ {k b} → (k , b) ∈ rows → Σ ℕ λ j → j < i × LaneAt j k (out b)
      all   : ∀ {j k b} → j < i → LaneAt j k (out b) → (k , b) ∈ rows

  -- A lane starts once its value has come and the lanes before are over.
  seat-tick : ∀ {i vs q s₁ a} (T : Through i vs) → Sub i q s₁ a → tick s₁ ≡ Through.clock T ⊔ tick q
  seat-tick {zero} {q = q} T (_ , room _) = trans (effect-tick q [ ix 1 ]) (idle (Through.is T))
    where
      idle : Through.clock T ≡ 0 ⊎ (Σ ℕ λ j → Σ Pos λ c → j < 0 × LaneEnd j c × tick c ≡ Through.clock T) → tick q ≡ Through.clock T ⊔ tick q
      idle (inj₁ eq) = sym (cong (_⊔ tick q) eq)
      idle (inj₂ (_ , _ , () , _))
  seat-tick {suc m} T (_ , room (s≤s ()))
  seat-tick {zero}  T (_ , freed () _)
  seat-tick {zero}  T (_ , queued () _ _ _ _)
  seat-tick {suc m} {q = q} T (_ , freed _ K) = trans (effect-tick q [ ix 1 ]) (sym (m≤n⇒m⊔n≡n (early (Through.is T))))
    where
      early : Through.clock T ≡ 0 ⊎ (Σ ℕ λ j → Σ Pos λ c → j < suc m × LaneEnd j c × tick c ≡ Through.clock T) → Through.clock T ≤ tick q
      early (inj₁ eq)                       = ≤-trans (≤-reflexive eq) z≤n
      early (inj₂ (j , c , lt , e , at-c)) = go (every m K lt)
        where
          go : (Σ Pos λ c′ → LaneEnd j c′ × c′ ≺ q) → Through.clock T ≤ tick q
          go (c′ , e′ , c′q) = ≤-trans (≤-reflexive (trans (sym at-c) (cong tick (ends-fun e e′)))) (tick-≺ {c′} {q} c′q)
  seat-tick {suc m} {q = q} T (_ , queued {c₁} _ qc kc K _) =
    trans (effect-tick c₁ [ ix 1 ]) (trans (≤-antisym here-at (early (Through.is T))) (sym (m≥n⇒m⊔n≡m (≤-trans (tick-≺ {q} {c₁} qc) here-at))))
    where
      at-end : BoundedI.Ending at-root 1 F fi io (_≡ c₁) (suc m) → tick c₁ ≤ Through.clock T
      at-end (ending lt e refl) = Through.by T lt e

      here-at : tick c₁ ≤ Through.clock T
      here-at = at-end (kth-lane (suc m) {zero} kc)

      early : Through.clock T ≡ 0 ⊎ (Σ ℕ λ j → Σ Pos λ c → j < suc m × LaneEnd j c × tick c ≡ Through.clock T) → Through.clock T ≤ tick c₁
      early (inj₁ eq)                       = ≤-trans (≤-reflexive eq) z≤n
      early (inj₂ (j , c , lt , e , at-c)) = go (every m K lt)
        where
          go : (Σ Pos λ c′ → LaneEnd j c′ × c′ ≼ c₁) → Through.clock T ≤ tick c₁
          go (c′ , e′ , c′c₁) = ≤-trans (≤-reflexive (trans (sym at-c) (cong tick (ends-fun e e′)))) (tick-≼ {c′} {c₁} c′c₁)

  -- Rows of the first lanes, and none missing below any of them.
  record Region (rows : List (Pos × B)) : Set where
    field
      rises : Rising rows
      sound : ∀ {k b} → (k , b) ∈ rows → Σ ℕ λ j → LaneAt j k (out b)
      below : ∀ {j k b k′ b′} → LaneAt j k (out b) → (k′ , b′) ∈ rows → k ≼ k′ → (k , b) ∈ rows

  through-region : ∀ {i vs} (T : Through i vs) → Region (Through.rows T)
  through-region {i} T = record { rises = Through.rises T ; sound = λ m → let (j , _ , l) = Through.sound T m in j , l ; below = λ {j} l m le → lower l (Through.sound T m) le (j <? i) }
    where
      lower : ∀ {j k b k′ b′} → LaneAt j k (out b) → (Σ ℕ λ j′ → j′ < i × LaneAt j′ k′ (out b′)) → k ≼ k′ → Dec (j < i) → (k , b) ∈ Through.rows T
      lower l _ _ (yes lt) = Through.all T lt l
      lower {j} {k} {k′ = k′} (_ , _ , s′ , sb′ , z) (_ , lt , l′) le (no ge) =
        ⊥-elim (le (≺-trans {k′} {s′} {k} (before l′ tt (<-≤-trans lt (≮⇒≥ ge)) sb′) (proj₂ z)))

  -- One lane more, as far as it was run.
  module More {i vs q s₁ a k e} (T : Through i vs) (sb : Sub i q s₁ a) (y : Past (F a) s₁ k e) (vi : Visible e) where
    private module T = Through T
    open Segment (segment (okS sb) (proj₁ y) vi) public

    mine : List (Pos × B)
    mine = outs (lane₀ ++ [ (k , e) ])

    from-lane : ∀ {k′ b} → (k′ , b) ∈ mine → Past (F a) s₁ k′ (out b)
    from-lane m = let z = proj₁ (run-row lane (out-in (lane₀ ++ [ (k , e) ]) m)) in z , world-after (InvAt.world (LI sb) z) (InvAt.real (LI sb) z)

    rises : Rising (T.rows ++ mine)
    rises = Pairs.++⁺ T.rises (rising lane) (tabulate λ m → tabulate λ m′ → split m (T.sound m) (from-lane m′))
      where
        split : ∀ {x z b′} → x ∈ T.rows → (Σ ℕ λ j → j < i × LaneAt j (proj₁ x) (out (proj₂ x))) → Past (F a) s₁ z (out b′) → proj₁ x ≺ z
        split {x} {z} _ (_ , lt , l) (_ , sz) = ≺-trans {proj₁ x} {s₁} {z} (before l tt lt sb) sz

    sound : ∀ {k′ b} → (k′ , b) ∈ T.rows ++ mine → Σ ℕ λ j → j < suc i × LaneAt j k′ (out b)
    sound {k′} {b} m = side (∈-++⁻ T.rows m)
      where
        side : (k′ , b) ∈ T.rows ⊎ (k′ , b) ∈ mine → Σ ℕ λ j → j < suc i × LaneAt j k′ (out b)
        side (inj₁ l) = let (j , lt , x) = T.sound l in j , m<n⇒m<1+n lt , x
        side (inj₂ r) = i , n<1+n i , q , a , s₁ , sb , from-lane r

    all : ∀ {j k′ b} → j < suc i → LaneAt j k′ (out b) → (j ≡ i → k′ ≼ k) → (k′ , b) ∈ T.rows ++ mine
    all {j} {k′} {b} lt l le = side (m<1+n⇒m<n∨m≡n lt) l le
      where
        side : j < i ⊎ j ≡ i → LaneAt j k′ (out b) → (j ≡ i → k′ ≼ k) → (k′ , b) ∈ T.rows ++ mine
        side (inj₁ lt′)  l                     le = ∈-++⁺ˡ (T.all lt′ l)
        side (inj₂ refl) (_ , _ , _ , sb′ , z) le = ∈-++⁺ʳ T.rows (as (sub-fun sb′ sb) z)
          where
            as : ∀ {q′ a′ s′} → q′ ≡ q × a′ ≡ a × s′ ≡ s₁ → Past (F a′) s′ k′ (out b) → (k′ , b) ∈ mine
            as (refl , refl , refl) (x , _) = in-outs (run-has (InvAt.func (LI sb)) lane x tt tt (le refl) (∈-++⁺ʳ lane₀ (here refl)))

    -- None past where it was run to.
    upto : ∀ {k′ b} → (k′ , b) ∈ T.rows ++ mine → k′ ≼ k
    upto {k′} {b} m = side (∈-++⁻ T.rows m)
      where
        side : (k′ , b) ∈ T.rows ⊎ (k′ , b) ∈ mine → k′ ≼ k
        side (inj₁ l) = let (_ , lt , x) = T.sound l in ≺→≼ {k′} {k} (≺-trans {k′} {s₁} {k} (before x tt lt sb) (proj₂ y))
        side (inj₂ r) = at-most lane₀ lane (out-in (lane₀ ++ [ (k , e) ]) r)

    seated : tick s₁ ≡ T.clock ⊔ tick q
    seated = seat-tick T sb

    shown : at (T.rows ++ mine) ≡ at T.rows ++ later (T.clock ⊔ tick q) (timed (own₀ ++ [ (k₀ , e) ]))
    shown = trans (map-++ _ T.rows mine) (cong (at T.rows ++_) (trans same (cong (λ u → later u (timed (own₀ ++ [ (k₀ , e) ]))) seated)))

    region : Region (T.rows ++ mine)
    region = record { rises = rises ; sound = λ m → let (j , _ , l) = sound m in j , l ; below = λ {j} l m le → lower l (upto m) le (j <? suc i) }
      where
        lower : ∀ {j k₁ b k₂} → LaneAt j k₁ (out b) → k₂ ≼ k → k₁ ≼ k₂ → Dec (j < suc i) → (k₁ , b) ∈ T.rows ++ mine
        lower {k₁ = k₁} {k₂ = k₂} l le′ le (yes lt) = all lt l (λ _ → ≼-trans {k₁} {k₂} {k} le le′)
        lower {k₁ = k₁} {k₂ = k₂} (_ , _ , s′ , sb′ , z) le′ le (no ge) =
          ⊥-elim (≼-trans {k₁} {k₂} {k} le le′ (≺-trans {k} {s′} {k₁} (before (_ , _ , _ , sb , y) vi (≮⇒≥ ge) sb′) (proj₂ z)))

  -- One lane more, run to its end.
  module Whole {i vs q s₁ a c} (T : Through i vs) (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end) where
    private
      module T = Through T
      module M = More T sb z tt

    ends-at : tick c ≡ (T.clock ⊔ tick q) + tick M.k₀
    ends-at = trans M.when (cong (_+ tick M.k₀) M.seated)

    parts : Parts 0 (at (vs ∷ʳ (q , a))) (at (T.rows ++ M.mine)) (tick c)
    parts = as (map-++ _ vs [ (q , a) ]) M.shown ends-at
      where
        as : ∀ {xs ys w} → xs ≡ at vs ∷ʳ (tick q , a) → ys ≡ at T.rows ++ later (T.clock ⊔ tick q) (timed (M.own₀ ++ [ (M.k₀ , end) ])) → w ≡ (T.clock ⊔ tick q) + tick M.k₀
           → Parts 0 xs ys w
        as refl refl refl = parts-snoc T.parts (M.own₀ , M.k₀ , M.own , refl , refl)

    by : ∀ {j c′} → j < suc i → LaneEnd j c′ → tick c′ ≤ tick c
    by {j} {c′} lt e = side (m<1+n⇒m<n∨m≡n lt) e
      where
        side : j < i ⊎ j ≡ i → LaneEnd j c′ → tick c′ ≤ tick c
        side (inj₁ lt′) e  = earlier (ended-before sb lt′)
          where
            earlier : (Σ Pos λ c″ → LaneEnd j c″ × c″ ≺ s₁) → tick c′ ≤ tick c
            earlier (c″ , e″ , c″s) = ≤-trans (≤-reflexive (cong tick (ends-fun e e″))) (tick-≺ {c″} {c} (≺-trans {c″} {s₁} {c} c″s (proj₂ z)))
        side (inj₂ refl) e = ≤-reflexive (cong tick (lane-end₁ sb e z))

    last-row : ∀ {j k b} → j ≡ i → LaneAt j k (out b) → k ≼ c
    last-row {k = k} refl (_ , _ , _ , sb′ , y) = eqs (sub-fun sb′ sb) y
      where
        eqs : ∀ {q′ a′ s′ b} → q′ ≡ q × a′ ≡ a × s′ ≡ s₁ → Past (F a′) s′ k (out b) → k ≼ c
        eqs (refl , refl , refl) y = by-end sb y tt z

    through-snoc : Through (suc i) (vs ∷ʳ (q , a))
    through-snoc = record
      { rows  = T.rows ++ M.mine
      ; clock = tick c
      ; parts = parts
      ; by    = by
      ; is    = inj₂ (i , c , n<1+n i , (q , a , s₁ , proj₁ sb , proj₂ sb , z) , refl)
      ; rises = M.rises
      ; sound = M.sound
      ; all   = λ lt l → M.all lt l (λ eq → last-row eq l) }

  first-lanes : ∀ {i vs} → Firsts o i vs → (∀ {j} → j < i → Σ Pos (LaneEnd j)) → Through i vs
  first-lanes []       _ = record { rows = [] ; clock = 0 ; parts = [] ; by = λ () ; is = inj₁ refl ; rises = [] ; sound = λ () ; all = λ () }
  first-lanes (_▹_ {i} {vs} {q} {a} fs N) h = go (h (n<1+n i))
    where
      go : Σ Pos (LaneEnd i) → Through (suc i) (vs ∷ʳ (q , a))
      go (c , q′ , a′ , s₁ , N′ , St , z) = as (nth-fun N N′) N′ St z
        where
          as : ∀ {q′ a′ s₁} → q ≡ q′ → Nth i q′ a′ → Starts i q′ (Sched i) s₁ → Past (F a′) s₁ c end → Through (suc i) (vs ∷ʳ (q , a))
          as refl N′ St z = as₂ (out-inj (InvAt.func io (nth-val N) (nth-val N′))) N′ St z
            where
              as₂ : ∀ {a′ s₁} → a ≡ a′ → Nth i q a′ → Starts i q (Sched i) s₁ → Past (F a′) s₁ c end → Through (suc i) (vs ∷ʳ (q , a))
              as₂ refl N′ St z = Whole.through-snoc (first-lanes fs (λ lt → h (m<n⇒m<1+n lt))) (N′ , St) z

  -- A completed run of the source has met every value.
  few-values : ∀ {n rx e₀ j q a} → Met o (rx ++ [ (e₀ , end) ]) → Firsts o n (outs (rx ++ [ (e₀ , end) ])) → Nth j q a → j < n
  few-values {n} {rx} {e₀} {j} {q} {a} m fs N = to (firsts-has o fs (in-outs (run-has (at-func (plain s)) m (nth-val N) tt tt
      (≺→≼ {q} {e₀} (val-end io (nth-val N) (proj₁ (run-row m (∈-++⁺ʳ rx (here refl)))))) (∈-++⁺ʳ rx (here refl)))))
    where
      to : (Σ ℕ λ j′ → j′ < n × Nth j′ q a) → j < n
      to (j′ , lt , N′) = subst (_< n) (nth-inj N′ N) lt

  ------------------------------------------------------------------------
  -- The whole's rows

  K : EmissionSet B
  K = events (concatMap f s)

  to-row : ∀ {j k b} → LaneAt j k (out b) → JoinT k (out b)
  to-row {j} (_ , a , s₁ , sb , y) = Joining.lane (nth-val (proj₁ sb)) (j , a , proj₁ sb) (j , s₁ , sb , y) (λ ()) tt

  of-row : ∀ {k b} → JoinT k (out b) → Σ ℕ λ j → LaneAt j k (out b)
  of-row (Joining.lane {q = q} {a} _ _ (j , s₁ , sb , y) _ _) = j , q , a , s₁ , sb , y
  of-row (Joining.run () _)

  all-done : ∀ {c} → JoinT c end → Done c
  all-done (Joining.oend _ d)          = d
  all-done (Joining.lend _ _ _ _ _ d)  = d
  all-done (Joining.lane _ _ _ _ ())
  all-done (Joining.run _ ())
  all-done (Joining.rend () _ _)

  -- A value short of a row met is met.
  meets : ∀ xs {k e k′ b} → Met K (xs ++ [ (k , e) ]) → K k e → Visible e → JoinT k′ (out b) → k′ ≼ k → (k′ , b) ∈ outs (xs ++ [ (k , e) ])
  meets xs run x vi y le =
    in-outs (run-has (at-func (plain (concatMap f s))) run (reached (few-visible x vi) le y) tt tt le (∈-++⁺ʳ xs (here refl)))

  -- A run to the last row of a region is all of it.
  module _ {rows zs k b} (R : Region rows) (eq : rows ≡ zs ∷ʳ (k , b)) where
    private
      top : (k , b) ∈ rows
      top = subst ((k , b) ∈_) (sym eq) (∈-++⁺ʳ zs (here refl))

      most : ∀ {k′ b′} → (k′ , b′) ∈ rows → k′ ≼ k
      most {k′} i = side (∈-++⁻ zs (subst (_ ∈_) eq i))
        where
          lower : ∀ zs {x} → Rising (zs ∷ʳ (k , b)) → x ∈ zs → proj₁ x ≺ k
          lower (_ ∷ zs) (px ∷ _) (here refl) = lookup px (∈-++⁺ʳ zs (here refl))
          lower (_ ∷ zs) (_ ∷ rz) (there i)   = lower zs rz i

          side : (k′ , _) ∈ zs ⊎ (k′ , _) ∈ [ (k , b) ] → k′ ≼ k
          side (inj₁ j)           = ≺→≼ {k′} {k} (lower zs (subst Rising eq (Region.rises R)) j)
          side (inj₂ (here refl)) = ≼-refl {k}

    region-run : ∀ {ys} → Met K (ys ++ [ (k , out b) ]) → outs (ys ++ [ (k , out b) ]) ≡ rows
    region-run {ys} run = same-list (rising run) (Region.rises R) there-on (λ m → meets ys run x tt (to-row (proj₂ (Region.sound R m))) (most m))
      where
        x : K k (out b)
        x = proj₁ (run-row run (∈-++⁺ʳ ys (here refl)))

        there-on : ∀ {z} → z ∈ outs (ys ++ [ (k , out b) ]) → z ∈ rows
        there-on {k′ , b′} m = Region.below R (proj₂ (of-row (proj₁ (proj₁ (run-row run r))))) top (at-most ys run r)
          where r = out-in (ys ++ [ (k , out b) ]) m

    region-met : Few JoinT k → Σ _ λ rs → Met K rs × outs rs ≡ rows
    region-met fe = go (reach (plain (concatMap f s)) (simulated (plain (concatMap f s))) [] (seen-at (plain (concatMap f s)) (reached fe (≼-refl {k}) (to-row (proj₂ (Region.sound R top)))) tt) tt tt)
      where
        go : (Σ _ λ ys → Met K (ys ++ [ (k , out b) ])) → Σ _ λ rs → Met K rs × outs rs ≡ rows
        go (ys , run) = ys ++ [ (k , out b) ] , run , region-run run

  -- Up to a value.
  module Value {ys k b} (run : Met K (ys ++ [ (k , out b) ])) {i q a s₁} (sb : Sub i q s₁ a) (y : Past (F a) s₁ k (out b)) where
    module Of {rx} (m : Met o (rx ++ [ (q , out a) ])) where
      outs-rx : outs (rx ++ [ (q , out a) ]) ≡ outs rx ∷ʳ (q , a)
      outs-rx = outs-++ rx [ (q , out a) ]

      vals : timed (rx ++ [ (q , out a) ]) ≡ at (outs rx) ∷ʳ (tick q , a)
      vals = trans (cong at outs-rx) (map-++ _ (outs rx) [ (q , a) ])

      before-it : Firsts o i (outs rx)
      before-it = firsts-last o (proj₂ (firsts o m)) outs-rx (proj₁ sb)

      T : Through i (outs rx)
      T = first-lanes before-it (λ lt → let (c , e , _) = ended-before sb lt in c , e)

      module M = More T sb y tt

      shown : timed (ys ++ [ (k , out b) ]) ≡ at (Through.rows T) ++ later (Through.clock T ⊔ tick q) (timed (M.own₀ ++ [ (M.k₀ , out b) ]))
      shown = trans (cong at (region-run M.region rows {ys = ys} run)) M.shown
        where
        rows : Through.rows T ++ M.mine ≡ (Through.rows T ++ outs M.lane₀) ∷ʳ (k , b)
        rows = trans (cong (Through.rows T ++_) (outs-++ M.lane₀ [ (k , out b) ])) (sym (++-assoc (Through.rows T) (outs M.lane₀) [ (k , b) ]))

    reads : (Σ (List (Pos × Ev A)) λ rx → Met o (rx ++ [ (q , out a) ])) → Reads (ys ++ [ (k , out b) ])
    reads (_ , m) = within (end-last ys run) m vals (Through.parts T) M.own shown
      where open Of m

  -- Up to the end.
  module Over {ys k} (run : Met K (ys ++ [ (k , end) ])) where
    x : K k end
    x = proj₁ (run-row run (∈-++⁺ʳ ys (here refl)))

    reads : JoinT k end → Reads (ys ++ [ (k , end) ])
    reads jk = done (all-done jk)
     where
     done : Done k → Reads (ys ++ [ (k , end) ])
     done ((e₀ , y₀ , e₀k) , h) = go (reach (plain s) (simulated (plain s)) [] (seen-at (plain s) y₀ tt) tt tt)
      where
        -- Every lane there is ends by now.
        lane-over : ∀ {j q a} → Nth j q a → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × c ≼ k
        lane-over {j} {q} {a} N = same (h (nth-val N) (j , a , N) (≺-≼-≺ {q} {e₀} {k} (val-end io (nth-val N) y₀) e₀k) (λ ()))
          where
            same : Ended (Lane q a) k → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × c ≼ k
            same (c , (j′ , s₁ , (N′ , St) , z) , ck) = as (nth-inj N′ N) N′ St
              where
                as : ∀ {j′} → j′ ≡ j → Nth j′ q a → Starts j′ q (Sched j′) s₁ → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × c ≼ k
                as refl N′ St = c , (q , a , s₁ , N′ , St , z) , ck

        go : (Σ (List (Pos × Ev A)) λ rx → Met o (rx ++ [ (e₀ , end) ])) → Reads (ys ++ [ (k , end) ])
        go (rx , m) = counted (firsts o m)
          where
            module Counted {n} (fs : Firsts o n (outs (rx ++ [ (e₀ , end) ]))) where
              over : ∀ {j} → (Σ Pos λ q → Σ A λ a → Nth j q a) → Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c
              over (_ , _ , N) = let (c , e , _) = lane-over N in c , e

              T : Through n (outs (rx ++ [ (e₀ , end) ]))
              T = first-lanes fs (λ lt → over (firsts-at o fs lt))

              there-on : ∀ {z} → z ∈ outs (ys ++ [ (k , end) ]) → z ∈ Through.rows T
              there-on {k′ , b′} i = placed (of-row (proj₁ (proj₁ (run-row run (out-in (ys ++ [ (k , end) ]) i)))))
                where
                  placed : (Σ ℕ λ j → LaneAt j k′ (out b′)) → (k′ , b′) ∈ Through.rows T
                  placed (j , l) = Through.all T (few-values {rx = rx} m fs (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ l)))))) l

              early : ∀ {j k′ b} → LaneAt j k′ (out b) → k′ ≼ k
              early {j} {k′} {b} (q , a , s₁ , sb , z) = from (lane-over (proj₁ sb))
                where
                  from : (Σ Pos λ c → Bounded.Ends 1 F o j (Sched j) c × c ≼ k) → k′ ≼ k
                  from (c , (_ , _ , _ , N , St , w) , ck) = as (sub-fun sb (N , St)) w
                    where
                      as : ∀ {q″ a″ s″} → q ≡ q″ × a ≡ a″ × s₁ ≡ s″ → Past (F a″) s″ c end → k′ ≼ k
                      as (refl , refl , refl) w = ≼-trans {k′} {c} {k} (by-end sb z tt w) ck

              back-on : ∀ {z} → z ∈ Through.rows T → z ∈ outs (ys ++ [ (k , end) ])
              back-on {k′ , b′} i = placed (Through.sound T i)
                where
                  placed : (Σ ℕ λ j → j < n × LaneAt j k′ (out b′)) → (k′ , b′) ∈ outs (ys ++ [ (k , end) ])
                  placed (_ , _ , l) = meets ys run x tt (to-row l) (early l)

              rows : outs (ys ++ [ (k , end) ]) ≡ Through.rows T
              rows = same-list (rising run) (Through.rises T) there-on back-on

            counted : (Σ ℕ λ n → Firsts o n (outs (rx ++ [ (e₀ , end) ]))) → Reads (ys ++ [ (k , end) ])
            counted (_ , fs) = whole refl (rx , e₀ , m , refl , refl) (Through.parts T) (cong at rows) (≤-antisym (late jk) (⊔-lub (clocked (Through.is T)) (tick-≼ {e₀} {k} e₀k)))
              where
                open Counted fs

                clocked : Through.clock T ≡ 0 ⊎ (Σ ℕ λ j → Σ Pos λ c → j < _ × LaneEnd j c × tick c ≡ Through.clock T) → Through.clock T ≤ tick k
                clocked (inj₁ eq)                           = ≤-trans (≤-reflexive eq) z≤n
                clocked (inj₂ (_ , c , _ , e′@(_ , _ , _ , N , _) , at-c)) = near (lane-over N)
                  where
                    near : (Σ Pos λ c′ → LaneEnd _ c′ × c′ ≼ k) → Through.clock T ≤ tick k
                    near (c′ , e″ , c′k) = ≤-trans (≤-reflexive (trans (sym at-c) (cong tick (ends-fun e′ e″)))) (tick-≼ {c′} {k} c′k)

                -- The whole ends as the source does, or as a lane does.
                late : JoinT k end → tick k ≤ Through.clock T ⊔ tick e₀
                late (Joining.oend y _) = ≤-trans (≤-reflexive (cong tick (end-uniq io y y₀))) (m≤n⊔m (Through.clock T) (tick e₀))
                late (Joining.lend _ _ (j , s₁ , (N , St) , z) _ _ _) = ≤-trans (Through.by T (few-values {rx = rx} m fs N) (_ , _ , s₁ , N , St , z)) (m≤m⊔n (Through.clock T) (tick e₀))
                late (Joining.lane _ _ _ _ ())
                late (Joining.run _ ())
                late (Joining.rend () _ _)

  chain : ∀ {rs} → Met (events (concatMap f s)) rs → Reads rs
  chain {rs} run = from (snoc-view rs) run
    where
      go : ∀ ys {k} e → Met K (ys ++ [ (k , e) ]) → K k e × Visible e → Reads (ys ++ [ (k , e) ])
      go ys {k} (out b) run (x , _) = met (of-row (proj₁ x))
        where
          met : (Σ ℕ λ j → LaneAt j k (out b)) → Reads (ys ++ [ (k , out b) ])
          met (_ , q , a , _ , sb , y) = Value.reads {ys = ys} run sb y (reach (plain s) (simulated (plain s)) [] (seen-at (plain s) (nth-val (proj₁ sb)) tt) tt tt)
      go ys end     run (x , _) = Over.reads {ys = ys} run (proj₁ x)
      go ys skip    run (_ , ())
      go ys (pin _) run (_ , ())

      from : ∀ {rs} → rs ≡ [] ⊎ (Σ _ λ ys → Σ _ λ y → rs ≡ ys ++ [ y ]) → Met K rs → Reads rs
      from (inj₁ eq)                     _   = none eq
      from (inj₂ (ys , (k , e) , refl)) run = go ys e run (run-row run (∈-++⁺ʳ ys (here refl)))
