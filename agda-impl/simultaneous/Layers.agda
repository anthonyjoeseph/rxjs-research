{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM READ THROUGH THE OPERATOR ON TOP: what a subscriber to a
-- `scan`, or to an `each` (a merge of `of`s), meets, read back as what a
-- subscriber to its source meets.  Generic in the source: nothing here
-- knows the batcher.
module simultaneous.Layers where

open import Data.List using (List; []; _∷_; concatMap; _++_; [_])
import Data.List as L
open import Data.List.Properties using (∷-injectiveʳ; ++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-concatMap⁺; ∈-++⁺ʳ; ∈-++⁺ˡ; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (Bool; T; not; true; false; if_then_else_)
open import Relation.Nullary using (¬_)
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open import Data.Unit using (tt)
import Data.Unit
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

open import Tree using (Obs; scan; map; of; takeWhile; merge; cold; mergeᶠ)
open import denotation.Position using (Pos; Path; root; _≟ᵖ_; _<ᵖ_; ix; last; _⊕_)
open import denotation.Events using (Timeline; fresh; ofᴱ; <ᵖ-apart; <ᵖ-between; <ᵖ-part; ix-<)
open import denotation.EmissionSet using (EmissionSet; Ev; out; end; skip; pin; _≺_; _≼_; enter; ⟦_⟧; module Scan; Den; module Op; InE;
  at-out; on-out; on-skip; Seen; Reach; Dep; Ended; LaneOf; module Merge; module TakeWhile;
  MapT; map-out; map-end; map-skip; map-pin)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Worlds using (InvAt; PinBy; Hots; ⊕-assoc; ⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (module AccF; of-end; of-end-row; of-idx; of-rows; of-in; of-reach)
open import denotation.Laws.Modulus using (≼-split; ≼-antisym; entered-reach; entered-few; ≺-trans; ≺-irrefl; ≺-absurd; ≼-refl; ≺→≼; ≺-≼-≺; ≼-trans; ≼-or-≻; ≺-ext)
open import denotation.Laws.Fold using (fold)
open import adequacy.SubOne using (scan-reach; map-reach; lift-in)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met; values; values-++; Ends)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (each)

-- A closed program's emission set, subscribed at the root.
at : ∀ {A} → Obs Timeline [] A → EmissionSet A
at s = enter (⟦ s ⟧ []) root

-- A closed program's rows are lawful.  Opaque: a consumer's `with` on a
-- layer would otherwise unfold the invariant over the whole program.
opaque
  inv-at : ∀ {A} (s : Obs Timeline [] A) → InvAt (Hots []) root (at s)
  inv-at s = inv-⟦⟧ s [] (λ ()) root (tt , λ ())

-- A closed program has one row at a position.
at-func : ∀ {A} (s : Obs Timeline [] A) {y e e′} → at s y e → at s y e′ → e ≡ e′
at-func s = InvAt.func (inv-at s)

-- A visible row is no pin.
pinby-vis : ∀ {A c} {e : Ev A} → Visible e → PinBy c e → ⊥
pinby-vis {e = out _} _ (_ , () , _)
pinby-vis {e = end}   _ (_ , () , _)
pinby-vis {e = skip}  ()
pinby-vis {e = pin _} ()

-- A visible row of a closed program lies at or before its end.
vis-end-at : ∀ {A} (s : Obs Timeline [] A) {q e c} → at s q e → Visible e → at s c end → q ≼ c
vis-end-at s x vi y cq = pinby-vis vi (InvAt.quiet (inv-at s) y x cq)

-- A visible row of a closed program is reached.
seen-at : ∀ {A} (s : Obs Timeline [] A) {q e} → at s q e → Visible e → Seen (at s) q e
seen-at s {e = out _} x _ = (x , vis-end-at s x tt) , entered-few (⟦ s ⟧ []) root tt x
seen-at s {e = end}   x _ = (x , vis-end-at s x tt) , entered-few (⟦ s ⟧ []) root tt x
seen-at s {e = skip}  _ ()
seen-at s {e = pin _} _ ()

-- The states a fold passes through, one per value.
scans : ∀ {A B : Set} → (B → A → B) → B → List A → List B
scans f z []       = []
scans f z (a ∷ as) = f z a ∷ scans f (f z a) as

-- Nothing is met past an end.
run-past-end : ∀ {A} {t : EmissionSet A} {q rs} → t q end → Run t (just q) rs → rs ≡ []
run-past-end _ []                                    = refl
run-past-end x ((((_ , prop) , _) , _ , aft , _) ∷ _) = ⊥-elim (prop x aft)

-- What a fold met lays out: the state stepped at each value, then the end.
scanRows : ∀ {A B : Set} → (B → A → B) → B → List (Pos × Ev A) → List (Pos × Ev B)
scanRows f b []                 = []
scanRows f b ((q , out a) ∷ rx) = (q , out (f b a)) ∷ scanRows f (f b a) rx
scanRows f b ((q , end) ∷ rx)   = (q , end) ∷ []
scanRows f b ((q , skip) ∷ rx)  = scanRows f b rx
scanRows f b ((q , pin _) ∷ rx) = scanRows f b rx

-- A SCAN IS ITS SOURCE, ROW FOR ROW: what is met of it is what is met of
-- its source at the same positions, each value the fold's state,
-- completing when it does.  A
-- value of the source has its fold, so a row least among the scan's is
-- least among the source's; the fold met is the fold of the values met,
-- for the one before a value is the value met before it.
module ScanLayer {A B : Set} (f : B → A → B) (z : B) (d : Den A) (P : Pos) (fu : ∀ {y e e′} → enter d P y e → enter d P y e′ → e ≡ e′) where
  open Scan f z (enter d P) using (Acc; acc₀; acc; ScanT; sval; sstep; spin; send)

  S  = enter d P
  Sc = enter (Op.scan f z d) P

  open AccF f z {S} fu using (acc-val; acc-func)

  toSc : ∀ {y e} → ScanT y e → Sc y e
  toSc x = x , scan-reach (entered-reach d P) x

  -- The fold so far, at the cursor: none before any value.
  data St : Maybe Pos → B → Set where
    none : St nothing z
    some : ∀ {q b} → Acc q b → St (just q) b

  -- What is least among the scan's rows is least among the source's.
  least-src : ∀ {c q} → (∀ {k e} → Sc k e → Visible e → After c k → q ≼ k)
            → ∀ {k e} → S k e → Visible e → After c k → q ≼ k
  least-src lst {e = out _} y _ ak kq = fold f z S (entered-few d P tt y) y λ { (_ , ac) → lst (toSc (sval ac)) tt ak kq }
  least-src lst {e = end}   y _ ak    = lst (toSc (send y)) tt ak

  least-scan : ∀ {c q} → (∀ {k e} → S k e → Visible e → After c k → q ≼ k)
             → ∀ {k e} → Sc k e → Visible e → After c k → q ≼ k
  least-scan lst (sval ac , _) _ ak = lst (proj₂ (acc-val ac)) tt ak
  least-scan lst (send y , _)  _ ak = lst y tt ak

  -- The fold met at a value is the state's, stepped by it.
  stepped : ∀ {c b q b′} → St c b → (ac : Acc q b′) → After c q → (∀ {k e} → Sc k e → Visible e → After c k → q ≼ k)
          → b′ ≡ f b (proj₁ (acc-val ac))
  stepped none (acc₀ _ _) _ _ = refl
  stepped none (acc ac′ _ lt _) _ lst = ⊥-elim (lst (toSc (sval ac′)) tt tt lt)
  stepped (some acs) (acc₀ _ mn) aft _ = ⊥-elim (mn (proj₂ (acc-val acs)) aft)
  stepped (some {q₀} acs) (acc {q₁} ac′ _ lt nx) aft lst =
    cong (λ w → f w _) (acc-func (≼-antisym {q₁} {q₀} (λ h → lst (toSc (sval ac′)) tt h lt) (λ h → nx (proj₂ (acc-val acs)) h aft)) ac′ acs)

  -- The fold at a value met, from the state.
  next : ∀ {c b q a} → St c b → S q (out a) → After c q → (∀ {k e} → S k e → Visible e → After c k → q ≼ k) → Acc q (f b a)
  next none       x _   lst = acc₀ x λ y → lst y tt tt
  next (some acs) x aft lst = acc acs x aft λ y → lst y tt

  out-go : ∀ {c b sc} → St c b → Run Sc c sc
         → Σ _ λ rx → Run S c rx × values sc ≡ scans f b (values rx) × (Ends sc → Ends rx) × sc ≡ scanRows f b rx
  out-go st [] = [] , [] , refl , (λ ()) , refl
  out-go {c} {b} st (((((sval ac , _) , prop) , _) , _ , aft , lst) ∷ run) with out-go (some ac) run
  ... | rx , run′ , eq , en , eqr =
    let ls = least-src {c} lst in
    (_ , out (proj₁ (acc-val ac))) ∷ rx ,
    (((proj₂ (acc-val ac) , λ y → prop (toSc (send y))) , entered-few d P tt (proj₂ (acc-val ac))) , tt , aft , ls) ∷ run′ ,
    cong₂ _∷_ e (trans eq (cong (λ w → scans f w (values rx)) e)) ,
    (λ { (here ()) ; (there h) → there (en h) }) ,
    cong₂ (λ w ys → (_ , out w) ∷ ys) e (trans eqr (cong (λ w → scanRows f w rx) e))
    where e = stepped st ac aft lst
  out-go {c} st (((((send y , r) , prop) , _) , _ , aft , lst) ∷ run) with run-past-end {t = Sc} (send y , r) run
  ... | refl =
    (_ , end) ∷ [] ,
    (((y , λ y′ → prop (toSc (send y′))) , entered-few d P tt y) , tt , aft , least-src {c} lst) ∷ [] ,
    refl , (λ _ → here refl) , refl
  out-go st (((((sstep _ , _) , _) , _) , () , _) ∷ _)
  out-go st (((((spin _ , _) , _) , _) , () , _) ∷ _)

  in-go : ∀ {c b rx} → St c b → Run S c rx
        → Σ _ λ sc → Run Sc c sc × values sc ≡ scans f b (values rx) × (Ends rx → Ends sc) × sc ≡ scanRows f b rx
  in-go st [] = [] , [] , refl , (λ ()) , refl
  in-go {c} {b} st (_∷_ {e = out a} (((x , prop) , _) , _ , aft , lst) run) with in-go (some (next st x aft lst)) run
  ... | sc , run′ , eq , en , eqr =
    (_ , out (f b a)) ∷ sc ,
    (((toSc (sval ac) , λ { (send y , _) → prop y }) , entered-few (Op.scan f z d) P tt (toSc (sval ac))) , tt , aft , least-scan {c} lst) ∷ run′ ,
    cong (f b a ∷_) eq ,
    (λ { (here ()) ; (there h) → there (en h) }) ,
    cong ((_ , out (f b a)) ∷_) eqr
    where ac = next st x aft lst
  in-go {c} st (_∷_ {e = end} (((x , prop) , _) , _ , aft , lst) run) with run-past-end {t = S} x run
  ... | refl =
    (_ , end) ∷ [] ,
    (((toSc (send x) , λ { (send y , _) → prop y }) , entered-few (Op.scan f z d) P tt (toSc (send x))) , tt , aft , least-scan {c} lst) ∷ [] ,
    refl , (λ _ → here refl) , refl
  in-go st (_∷_ {e = skip}  (_ , () , _) _)
  in-go st (_∷_ {e = pin _} (_ , () , _) _)

scan-out : ∀ {A B} (f : B → A → B) z (s : Obs Timeline [] A) {sc} → Met (at (scan f z s)) sc
         → Σ _ λ rx → Met (at s) rx × values sc ≡ scans f z (values rx) × (Ends sc → Ends rx)
scan-out f z s m with ScanLayer.out-go f z (⟦ s ⟧ []) root (InvAt.func (inv-at s)) ScanLayer.none m
... | rx , mx , eq , en , _ = rx , mx , eq , en

scan-in : ∀ {A B} (f : B → A → B) z (s : Obs Timeline [] A) {rx} → Met (at s) rx
        → Σ _ λ sc → Met (at (scan f z s)) sc × values sc ≡ scans f z (values rx) × (Ends rx → Ends sc)
scan-in f z s m with ScanLayer.in-go f z (⟦ s ⟧ []) root (InvAt.func (inv-at s)) ScanLayer.none m
... | sc , ms , eq , en , _ = sc , ms , eq , en

------------------------------------------------------------------------
-- Runs

to≺ : ∀ x y → x <ᵖ y ≡ true → x ≺ y
to≺ _ _ = Equivalence.from T-≡

from≺ : ∀ x y → x ≺ y → x <ᵖ y ≡ true
from≺ _ _ = Equivalence.to T-≡


run-++ : ∀ {A} {t : EmissionSet A} {c xs ys} → Run t c xs → Run t (cursor c xs) ys → Run t c (xs ++ ys)
run-++ []        r = r
run-++ (h ∷ run) r = h ∷ run-++ run r

run-tail : ∀ {A} {t : EmissionSet A} {c} xs {ys} → Run t c (xs ++ ys) → Run t (cursor c xs) ys
run-tail []       r         = r
run-tail (_ ∷ xs) (_ ∷ run) = run-tail xs run

cursor-++ : ∀ {A} c (xs ys : List (Pos × Ev A)) → cursor c (xs ++ ys) ≡ cursor (cursor c xs) ys
cursor-++ c []             ys = refl
cursor-++ c ((q , _) ∷ xs) ys = cursor-++ (just q) xs ys

cursor-snoc : ∀ {A} c (xs : List (Pos × Ev A)) {q e} → cursor c (xs ++ [ (q , e) ]) ≡ just q
cursor-snoc c xs {q} {e} = cursor-++ c xs [ (q , e) ]

-- A cursor is where the run began or a row it met.
cursor-in : ∀ {A} c (xs : List (Pos × Ev A)) {y} → cursor c xs ≡ just y → c ≡ just y ⊎ Σ (Ev A) λ e → (y , e) ∈ xs
cursor-in c []             eq = inj₁ eq
cursor-in c ((q , e) ∷ xs) eq with cursor-in (just q) xs eq
... | inj₁ refl     = inj₂ (e , here refl)
... | inj₂ (e′ , m) = inj₂ (e′ , there m)

after-≺ : ∀ c {k k′} → After c k → k ≺ k′ → After c k′
after-≺ nothing  _ _ = tt
after-≺ (just c) {k} {k′} a b = ≺-trans {c} {k} {k′} a b

-- Every row met past a cursor lies past it.
run-after : ∀ {A} {t : EmissionSet A} {c ys k e} → Run t (just c) ys → (k , e) ∈ ys → c ≺ k
run-after ((_ , _ , aft , _) ∷ _) (here refl) = aft
run-after {c = c} {k = k} ((_ , _ , aft , _) ∷ run) (there m) = ≺-trans {c} {_} {k} aft (run-after run m)

run-row : ∀ {A} {t : EmissionSet A} {c xs k e} → Run t c xs → (k , e) ∈ xs → t k e × Visible e
run-row ((((x , _) , _) , vi , _) ∷ _) (here refl) = x , vi
run-row (_ ∷ run) (there m) = run-row run m

-- A visible row before one met is met.
run-has : ∀ {A} {t : EmissionSet A} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′)
        → ∀ {c rs v e k ek} → Run t c rs → t v e → Visible e → After c v → v ≼ k → (k , ek) ∈ rs → (v , e) ∈ rs
run-has fu {rs = (q , e₁) ∷ _} {v} ((((x₁ , _) , _) , _ , _ , lst) ∷ run) x vi av vk m with ≼-split {q} {v} (lst x vi av)
... | inj₂ refl = here (cong (q ,_) (fu x x₁))
... | inj₁ qv with m
...   | here refl = ⊥-elim (vk qv)
...   | there m′  = there (run-has fu run x vi qv vk m′)

-- Two readers from one cursor meet one run, one a prefix of the other.
run-det : ∀ {A} {t : EmissionSet A} → (∀ {y e e′} → t y e → Visible e → t y e′ → Visible e′ → e ≡ e′)
        → ∀ {c xs ys} → Run t c xs → Run t c ys → Prefix _≡_ xs ys ⊎ Prefix _≡_ ys xs
run-det fu [] _ = inj₁ []
run-det fu (_ ∷ _) [] = inj₂ []
run-det fu (_∷_ {q = q₁} {e = e₁} h₁@(((x₁ , _) , _) , vi₁ , a₁ , l₁) r₁) (_∷_ {q = q₂} h₂@(((x₂ , _) , _) , vi₂ , a₂ , l₂) r₂)
  with ≼-antisym {q₁} {q₂} (l₁ x₂ vi₂ a₂) (l₂ x₁ vi₁ a₁)
... | refl with fu x₁ vi₁ x₂ vi₂
...   | refl with run-det fu r₁ r₂
...     | inj₁ p = inj₁ (refl ∷ p)
...     | inj₂ p = inj₂ (refl ∷ p)

-- Nothing is met past an end, so a run that ends is every run it begins.
prefix-end : ∀ {A} {t : EmissionSet A} {c xs ys} → Run t c ys → Prefix _≡_ xs ys → Ends xs → xs ≡ ys
prefix-end _ [] ()
prefix-end ((((x , _) , _) , _) ∷ run) (refl ∷ []) (here refl) with run-past-end x run
... | refl = refl
prefix-end ((((x , _) , _) , _) ∷ run) (refl ∷ (_ ∷ _)) (here refl) with run-past-end x run
... | ()
prefix-end (_ ∷ run) (refl ∷ p) (there h) = cong (_ ∷_) (prefix-end run p h)

ends-last : ∀ {A} {t : EmissionSet A} {c} ys {y} → Run t c (ys ++ [ y ]) → Ends (ys ++ [ y ]) → proj₂ y ≡ end
ends-last []       _ (here eq) = eq
ends-last (_ ∷ ys) ((((x , _) , _) , _) ∷ run) (here refl) = ⊥-elim (snoc-nonempty ys (run-past-end x run))
  where
    snoc-nonempty : ∀ {B : Set} (zs : List B) {z} → zs ++ [ z ] ≡ [] → ⊥
    snoc-nonempty []      ()
    snoc-nonempty (_ ∷ _) ()
ends-last (_ ∷ ys) (_ ∷ run) (there h) = ends-last ys run h

prefix-values : ∀ {A} {xs ys : List (Pos × Ev A)} → Prefix _≡_ xs ys → Prefix _≡_ (values xs) (values ys)
prefix-values [] = []
prefix-values (_∷_ {a = (_ , out _)} refl p) = refl ∷ prefix-values p
prefix-values (_∷_ {a = (_ , skip)}  refl p) = prefix-values p
prefix-values (_∷_ {a = (_ , end)}   refl p) = prefix-values p
prefix-values (_∷_ {a = (_ , pin _)} refl p) = prefix-values p

prefix-split : ∀ {A : Set} {xs ys : List A} → Prefix _≡_ xs ys → xs ≡ ys ⊎ Σ A λ z → Σ (List A) λ zs → ys ≡ xs ++ z ∷ zs
prefix-split {ys = []}     []       = inj₁ refl
prefix-split {ys = z ∷ zs} []       = inj₂ (z , zs , refl)
prefix-split (refl ∷ p) with prefix-split p
... | inj₁ eq            = inj₁ (cong (_ ∷_) eq)
... | inj₂ (z , zs , eq) = inj₂ (z , zs , cong (_ ∷_) eq)

-- A run ending in a row is not empty.
snoc≢[] : ∀ {B : Set} (r : List B) z → r ++ [ z ] ≡ [] → ⊥
snoc≢[] []      _ ()
snoc≢[] (_ ∷ _) _ ()

pre-∈ : ∀ {B : Set} {xs ys : List B} {x} → Prefix _≡_ xs ys → x ∈ xs → x ∈ ys
pre-∈ (refl ∷ _) (here refl) = here refl
pre-∈ (_ ∷ pr)   (there i)   = there (pre-∈ pr i)

pre-++ : ∀ {B : Set} {xs ys zs : List B} → Prefix _≡_ xs ys → Prefix _≡_ xs (ys ++ zs)
pre-++ []        = []
pre-++ (eq ∷ pr) = eq ∷ pre-++ pr

-- A row met before the last lies before it.
before-last : ∀ {A} {t : EmissionSet A} {c} xs {y e k e′} → Run t c (xs ++ [ (k , e′) ]) → (y , e) ∈ xs → y ≺ k
before-last (_ ∷ xs) (_ ∷ run) (here refl) = run-after run (++⁺ʳ xs (here refl))
before-last (_ ∷ xs) (_ ∷ run) (there i)   = before-last xs run i

snoc-view : ∀ {A : Set} (xs : List A) → xs ≡ [] ⊎ Σ (List A) λ ys → Σ A λ y → xs ≡ ys ++ [ y ]
snoc-view []       = inj₁ refl
snoc-view (x ∷ xs) with snoc-view xs
... | inj₁ refl           = inj₂ ([] , x , refl)
... | inj₂ (ys , y , refl) = inj₂ (x ∷ ys , y , refl)

-- Where a run met stands: nowhere yet, or at a row it met.
Last : ∀ {A} → EmissionSet A → Maybe Pos → List (Pos × Ev A) → Set
Last t nothing  rs = Data.Unit.⊤
Last t (just y) rs = Σ _ λ e → (y , e) ∈ rs × t y e × Visible e

last-met : ∀ {A} {t : EmissionSet A} {rs} → Run t nothing rs → Last t (cursor nothing rs) rs
last-met {t = t} {rs} run with snoc-view rs
... | inj₁ refl = tt
... | inj₂ (ys , (q , e) , refl) =
  subst (λ z → Last t z (ys ++ [ (q , e) ])) (sym (cursor-snoc nothing ys))
    (e , ∈-++⁺ʳ ys (here refl) , run-row run (∈-++⁺ʳ ys (here refl)))

last-in : ∀ {A : Set} (ys : List A) {y} xs {z zs} → ys ++ [ y ] ≡ xs ++ z ∷ zs → y ∈ (z ∷ zs)
last-in []       []       refl = here refl
last-in []       (_ ∷ []) ()
last-in []       (_ ∷ _ ∷ _) ()
last-in (_ ∷ ys) []       refl = there (∈-++⁺ʳ ys (here refl))
last-in (_ ∷ ys) (_ ∷ xs) eq   = last-in ys xs (∷-injectiveʳ eq)

------------------------------------------------------------------------
-- An each

-- A value's list, in its lane.
laneRows : ∀ {Y : Set} → Pos → ℕ → List Y → List (Pos × Ev Y)
laneRows q i []       = []
laneRows q i (y ∷ ys) = ((q ⊕ [ ix 1 ]) ⊕ [ ix i ] , out y) ∷ laneRows q (suc i) ys

-- What an each met lays out: each value's lane in turn, then the end.
eachRows : ∀ {X Y : Set} → (X → List Y) → List (Pos × Ev X) → List (Pos × Ev Y)
eachRows f []                 = []
eachRows f ((q , out a) ∷ sc) = laneRows q 0 (f a) ++ eachRows f sc
eachRows f ((q , end) ∷ sc)   = (q , end) ∷ []
eachRows f ((q , skip) ∷ sc)  = eachRows f sc
eachRows f ((q , pin _) ∷ sc) = eachRows f sc

-- AN EACH IS ITS SOURCE'S LANES IN TURN: every row told of an `each`
-- hangs under one row told of its source, a value's lane or its end, and
-- falls between its source row and the next.  So a source run read
-- lane by lane is the each's run, and an each's run is one read off the
-- source run reaching its last row's source row.  A merge row's rows
-- before it are finite only through the values before it, which the
-- source run names.  Generic in where the source is read.
module EachLayer {X Y : Set} (f : X → List Y) (d : Den X) (P : Pos) {H : Pos → Set} (IS : InvAt H P (enter d P)) where
  F : X → Den Y
  F x = Op.of (f x)

  S = enter d P
  E = enter (Op.flatMap (mergeᶠ nothing) F d) P

  module M = Merge F S

  fu : ∀ {y e e′} → S y e → S y e′ → e ≡ e′
  fu = InvAt.func IS

  ln : Pos → Pos
  ln q = q ⊕ [ ix 1 ]

  -- A row of the source under another is none.
  sole : ∀ {q e zs e′} → S q e → S (q ⊕ zs) e′ → zs ≡ []
  sole {zs = []}    _ _ = refl
  sole {zs = _ ∷ _} x y = ⊥-elim (InvAt.flat IS x y)

  ext-absurd : ∀ {q e y e′ zs} → S q e → S y e′ → q ≺ y → y ≡ q ⊕ zs → ⊥
  ext-absurd {q} x x′ lt eq with sole x (subst (λ w → S w _) eq x′)
  ... | refl = ≺-irrefl {q} (subst (q ≺_) (trans eq (⊕-identityʳ q)) lt)

  -- What lies under a row of the source lies before the rows past it.
  past-under : ∀ {q e q′ e′} → S q e → S q′ e′ → q ≺ q′ → ∀ ys → (q ⊕ ys) ≺ q′
  past-under {q} {q′ = q′} x x′ lt ys = to≺ (q ⊕ ys) q′ (<ᵖ-apart q q′ ys (from≺ q q′ lt) λ zs eq → ext-absurd x x′ lt eq)

  none-under : ∀ {q e y e′} ys → S q e → S y e′ → q ≺ y → y ≼ (q ⊕ ys) → ⊥
  none-under {q} {y = y} ys x x′ lt le with ≼-split {y} {q ⊕ ys} le
  ... | inj₂ eq = ext-absurd x x′ lt eq
  ... | inj₁ lt′ = ext-absurd x x′ lt (proj₂ (<ᵖ-between q y ys (from≺ q y lt) (from≺ y (q ⊕ ys) lt′)))

  vis-end : ∀ {q e c} → S q e → Visible e → S c end → q ≼ c
  vis-end x vi y cq = pinby-vis vi (InvAt.quiet IS y x cq)

  val-end : ∀ {q a c} → S q (out a) → S c end → q ≺ c
  val-end {q} {c = c} x y with ≼-split {q} {c} (vis-end x tt y)
  ... | inj₁ lt   = lt
  ... | inj₂ refl with fu x y
  ...   | ()

  seenS : ∀ {q e} → S q e → Visible e → Seen S q e
  seenS {e = out _} x _ = (x , vis-end x tt) , entered-few d P tt x
  seenS {e = end}   x _ = (x , vis-end x tt) , entered-few d P tt x
  seenS {e = skip}  _ ()
  seenS {e = pin _} _ ()

  lane-at : ∀ {q} {xs : List Y} {k} {e : Ev Y} → InE (ofᴱ (ln q) 0 xs) k e → Σ Path λ ys → k ≡ q ⊕ (ix 1 ∷ ys)
  lane-at {q} {xs} y with of-idx (ln q) 0 xs y
  ... | inj₁ (j , _ , eq) = ix j ∷ [] , trans eq (⊕-assoc q [ ix 1 ] [ ix j ])
  ... | inj₂ eq           = last ∷ [] , trans eq (⊕-assoc q [ ix 1 ] [ last ])

  lane-≼ : ∀ {q} {xs : List Y} {k} {e : Ev Y} → InE (ofᴱ (ln q) 0 xs) k e → q ≼ k
  lane-≼ {q} {xs} {k = k} y with lane-at {q} {xs} y
  ... | ys , eq = ≺→≼ {q} {k} (subst (q ≺_) (sym eq) (≺-ext q ys))

  -- A row told of the each, by the source row it hangs under.
  data Vis : Pos → Pos → Ev Y → Set where
    vlane : ∀ {q a k b} → S q (out a) → InE (ofᴱ (ln q) 0 (f a)) k (out b) → Vis k q (out b)
    vend  : ∀ {c} → S c end → Vis c c end

  lend-absurd : ∀ {q a c} → S q (out a) → InE (ofᴱ (ln q) 0 (f a)) c end → M.Done c → ⊥
  lend-absurd {q} {a} x y ((c₀ , y₀ , le) , _) with of-end (ln q) 0 (f a) y
  ... | refl = none-under (ix 1 ∷ last ∷ []) x y₀ (val-end x y₀) (subst (c₀ ≼_) (⊕-assoc q [ ix 1 ] [ last ]) le)

  vis : ∀ {k e} → E k e → Visible e → Σ Pos λ q → Vis k q e
  vis (M.val _ , _) ()
  vis (M.step _ , _) ()
  vis (M.opin _ , _) ()
  vis (M.oend x _ , _) _ = _ , vend x
  vis (M.opass _ _ , _) ()
  vis (M.lane {e = out _} x _ ((y , _) , _) _ _ , _) _ = _ , vlane x y
  vis (M.lane {e = end}   _ _ _ _ () , _) _
  vis (M.lane {e = skip}  _ _ _ _ _ , _) ()
  vis (M.lane {e = pin _} _ _ _ _ _ , _) ()
  vis (M.lend x _ ((y , _) , _) _ _ dn , _) _ = ⊥-elim (lend-absurd x y dn)
  vis (M.lpass _ _ _ _ _ _ , _) ()
  vis (M.hand _ _ _ _ _ , _) ()
  vis (M.left _ _ _ _ _ , _) ()
  vis (M.run () _ , _) _
  vis (M.rend () _ _ , _) _
  vis (M.rpass _ _ _ , _) ()
  vis (M.rhand _ _ , _) ()

  vis-anc : ∀ {k q e} → Vis k q e → Σ (Ev X) λ e₀ → S q e₀ × Visible e₀
  vis-anc (vlane x _) = _ , x , tt
  vis-anc (vend x)    = _ , x , tt

  vend-src : ∀ {k q} → Vis k q end → S q end
  vend-src (vend x) = x

  vis-under : ∀ {k q e} → Vis k q e → q ≼ k
  vis-under (vlane {q} {a} _ y) = lane-≼ {q} {f a} y
  vis-under (vend {c} _)  = ≼-refl {c}

  vis-before : ∀ {k q e q′ e′} → Vis k q e → S q′ e′ → q ≺ q′ → k ≺ q′
  vis-before {q′ = q′} (vlane {q} {a} x y) x′ lt with lane-at {q} {f a} y
  ... | ys , eq = subst (_≺ q′) (sym eq) (past-under x x′ lt (ix 1 ∷ ys))
  vis-before (vend _) _ lt = lt

  -- A row told of the each lies at or before its end.
  e-proper : ∀ {k q e c} → Vis k q e → S c end → k ≼ c
  e-proper (vend x) y = vis-end x tt y
  e-proper {k} {c = c} v@(vlane x _) y = ≺→≼ {k} {c} (vis-before v y (val-end x y))

  end-vend : ∀ {c} → E c end → S c end
  end-vend y with vis y tt
  ... | _ , vend z = z

  seenE : ∀ {k e} → E k e → Visible e → Seen E k e
  seenE {e = out _} x vi = (x , λ y → e-proper (proj₂ (vis x vi)) (end-vend y)) , entered-few (Op.flatMap (mergeᶠ nothing) F d) P tt x
  seenE {e = end}   x vi = (x , λ y → e-proper (proj₂ (vis x vi)) (end-vend y)) , entered-few (Op.flatMap (mergeᶠ nothing) F d) P tt x
  seenE {e = skip}  _ ()
  seenE {e = pin _} _ ()

  -- Where each row is anchored in its source, against where the each is read.
  Inv : Maybe Pos → Maybe Pos → Set
  Inv cS cE = ∀ {k q e} → Vis k q e → (After cE k → After cS q) × (After cS q → After cE k)

  -- WHAT A SOURCE RUN REACHES OF THE EACH.
  module Over (whole : List (Pos × Ev X)) (mw : Met S whole) where

    rowsOf : Pos × Ev X → List Pos
    rowsOf (q , out a) = q ∷ (q ⊕ [ ix 0 ]) ∷ of-rows (ln q) 0 (f a)
    rowsOf (q , _)     = q ∷ []

    module _ {q e₀} (qin : (q , e₀) ∈ whole) where
      private
        x₀  = proj₁ (run-row mw qin)
        vi₀ = proj₂ (run-row mw qin)
        ksS = proj₁ (proj₂ (seenS x₀ vi₀))
        hS  = proj₂ (proj₂ (seenS x₀ vi₀))

      ks : List Pos
      ks = concatMap (λ q′ → q′ ∷ (q′ ⊕ [ ix 0 ]) ∷ []) ksS ++ concatMap rowsOf whole

      in-whole : ∀ {r k′} → r ∈ whole → k′ ∈ rowsOf r → k′ ∈ ks
      in-whole m r = ∈-++⁺ʳ (concatMap _ ksS) (∈-concatMap⁺ rowsOf (any-map (λ { refl → r }) m))

      row-in : ∀ {q′ e′} → S q′ e′ → q′ ≼ q → q′ ∈ ks
      row-in {e′ = out _} x le = in-whole (run-has fu mw x tt tt le qin) (here refl)
      row-in {e′ = end}   x le = in-whole (run-has fu mw x tt tt le qin) (here refl)
      row-in {q′} {e′ = skip} x le with ≼-split {q′} {q} le
      ... | inj₁ lt = ∈-++⁺ˡ (lift-in (λ q′ → q′ ∷ (q′ ⊕ [ ix 0 ]) ∷ []) (here refl) (hS x lt))
      ... | inj₂ refl = ⊥-elim (skip-vis (fu x x₀) vi₀)
        where skip-vis : ∀ {e : Ev X} → skip ≡ e → Visible e → ⊥
              skip-vis refl ()
      row-in {q′} {e′ = pin r} x le with ≼-split {q′} {q} le
      ... | inj₁ lt = ∈-++⁺ˡ (lift-in (λ q′ → q′ ∷ (q′ ⊕ [ ix 0 ]) ∷ []) (here refl) (hS x lt))
      ... | inj₂ refl = ⊥-elim (pin-vis (fu x x₀) vi₀)
        where pin-vis : ∀ {e : Ev X} → pin r ≡ e → Visible e → ⊥
              pin-vis refl ()

      val-in : ∀ {q′ a′} → S q′ (out a′) → q′ ≼ q → (q′ ⊕ [ ix 0 ]) ∈ ks
      val-in x le = in-whole (run-has fu mw x tt tt le qin) (there (here refl))

      lane-in : ∀ {q′ a′ k′ e′} → S q′ (out a′) → q′ ≼ q → InE (ofᴱ (ln q′) 0 (f a′)) k′ e′ → k′ ∈ ks
      lane-in {q′} {a′} x le y = in-whole (run-has fu mw x tt tt le qin) (there (there (of-in (ln q′) 0 (f a′) y)))

      -- A merge row before a row anchored at `q` hangs under a source row at or before `q`.
      reachE : ∀ {k e} → Vis k q e → Reach M.JoinT k e
      reachE {k} {e} v = ks , pick
        where
          anc : ∀ {q′ e′ k′} → S q′ e′ → q′ ≼ k′ → k′ ≺ k → q′ ≼ q
          anc {q′} {k′ = k′} x le kk qq = ≺-absurd {k} {k′} (≺-≼-≺ {k} {q′} {k′} (vis-before v x qq) le) kk

          pick : ∀ {k′ e′} → M.JoinT k′ e′ → k′ ≺ k → Dep k e k′ e′ → k′ ∈ ks
          pick {k′} (M.val {q′} x) kk _ = val-in x (anc {k′ = k′} x (≺→≼ {q′} {q′ ⊕ [ ix 0 ]} (≺-ext q′ [])) kk)
          pick {k′} (M.step {q′} x) kk _ = row-in x (anc {k′ = k′} x (≼-refl {q′}) kk)
          pick {k′} (M.opin {q′} x) kk _ = row-in x (anc {k′ = k′} x (≼-refl {q′}) kk)
          pick {k′} (M.oend {q′} x _) kk _ = row-in x (anc {k′ = k′} x (≼-refl {q′}) kk)
          pick {k′} (M.opass {q′} x _) kk _ = row-in x (anc {k′ = k′} x (≼-refl {q′}) kk)
          pick {k′} (M.lane {q′} {a′} x _ ((y , _) , _) _ _) kk _ = lane-in x (anc {k′ = k′} x (lane-≼ {q′} {f a′} y) kk) y
          pick {k′} (M.lend {q′} {a′} x _ ((y , _) , _) _ _ _) kk _ = lane-in x (anc {k′ = k′} x (lane-≼ {q′} {f a′} y) kk) y
          pick {k′} (M.lpass {q′} {a′} x _ ((y , _) , _) _ _ _) kk _ = lane-in x (anc {k′ = k′} x (lane-≼ {q′} {f a′} y) kk) y
          pick (M.hand _ _ _ _ ()) _ _
          pick {k′} (M.left {q′} {a′} x _ ((y , _) , _) _ _) kk _ = lane-in x (anc {k′ = k′} x (lane-≼ {q′} {f a′} y) kk) y
          pick (M.run () _) _ _
          pick (M.rend () _ _) _ _
          pick (M.rpass () _ _) _ _
          pick (M.rhand () _) _ _

    -- A LANE READ IN ORDER: the value at `q`, its lane's rows met one by one.
    module Lane {q a} (sq : S q (out a)) (qin : (q , out a) ∈ whole) where
      p = ln q

      J : Maybe Pos → ℕ → List Y → Set
      J c i xs = (∀ {k q′ e} → Vis k q′ e → After c k → (q′ ≡ q × Σ Y λ b → e ≡ out b × InE (ofᴱ p i xs) k (out b)) ⊎ q ≺ q′)
               × (∀ {k q′ e} → Vis k q′ e → q ≺ q′ → After c k)
               × (∀ {k b} → InE (ofᴱ p i xs) k (out b) → After c k)

      at-i : ∀ i {q′ e′} → S q′ e′ → q ≺ q′ → (p ⊕ [ ix i ]) ≺ q′
      at-i i {q′} x′ lt = subst (_≺ q′) (sym (⊕-assoc q [ ix 1 ] [ ix i ])) (past-under sq x′ lt (ix 1 ∷ ix i ∷ []))

      in-rest : ∀ i (xs : List Y) {k′ e′} → InE (ofᴱ p (suc i) xs) k′ e′ → (p ⊕ [ ix i ]) ≺ k′
      in-rest i xs y with of-idx p (suc i) xs y
      ... | inj₁ (j , le , refl) = to≺ (p ⊕ [ ix i ]) (p ⊕ [ ix j ]) (<ᵖ-part p {ix i} {ix j} [] [] (ix-< le))
      ... | inj₂ refl            = to≺ (p ⊕ [ ix i ]) (p ⊕ [ last ]) (<ᵖ-part p {ix i} {last} [] [] refl)

      go : ∀ {c} i (xs : List Y) → (∀ {k e} → InE (ofᴱ p i xs) k e → InE (ofᴱ p 0 (f a)) k e) → J c i xs
         → Σ _ λ rows → Run E c rows × values rows ≡ xs × rows ≡ laneRows q i xs × Inv (just q) (cursor c rows)
      go {c} i [] _ (j₁ , j₂ , _) = [] , [] , refl , refl , λ v → fin v , j₂ v
        where
          fin : ∀ {k q′ e} → Vis k q′ e → After c k → q ≺ q′
          fin v ak with j₁ v ak
          ... | inj₁ (_ , _ , _ , ())
          ... | inj₂ lt = lt
      go {c} i (x ∷ xs) emb (j₁ , j₂ , j₃) with go (suc i) xs (λ y → emb (on-out y)) (j₁′ , j₂′ , j₃′)
        where
          k = p ⊕ [ ix i ]
          j₁′ : ∀ {k′ q′ e} → Vis k′ q′ e → After (just k) k′ → (q′ ≡ q × Σ Y λ b → e ≡ out b × InE (ofᴱ p (suc i) xs) k′ (out b)) ⊎ q ≺ q′
          j₁′ v ak with j₁ v (after-≺ c (j₃ at-out) ak)
          ... | inj₁ (refl , b , refl , at-out)   = ⊥-elim (≺-irrefl {k} ak)
          ... | inj₁ (refl , b , refl , on-out y) = inj₁ (refl , b , refl , y)
          ... | inj₂ lt                           = inj₂ lt
          j₂′ : ∀ {k′ q′ e} → Vis k′ q′ e → q ≺ q′ → After (just k) k′
          j₂′ {k′} {q′} v lt = ≺-≼-≺ {k} {q′} {k′} (at-i i (proj₁ (proj₂ (vis-anc v))) lt) (vis-under v)
          j₃′ : ∀ {k′ b} → InE (ofᴱ p (suc i) xs) k′ (out b) → After (just k) k′
          j₃′ y = in-rest i xs y
      ... | rows , run , eq , eqr , inv = (k , out x) ∷ rows , (seenE row tt , tt , j₃ at-out , mn) ∷ run , cong (x ∷_) eq , cong ((k , out x) ∷_) eqr , inv
        where
          k = p ⊕ [ ix i ]
          v : Vis k q (out x)
          v = vlane sq (emb at-out)
          row : E k (out x)
          row = M.lane sq tt ((emb at-out , of-reach p 0 (f a) {k} {out x}) , ≺-ext p []) (λ ()) tt , reachE qin v
          mn : ∀ {k′ e′} → E k′ e′ → Visible e′ → After c k′ → k ≼ k′
          mn {k′} y vi ak with vis y vi
          ... | q′ , v′ with j₁ v′ ak
          ...   | inj₁ (refl , b , refl , at-out)    = ≼-refl {k}
          ...   | inj₁ (refl , b , refl , on-out y′) = ≺→≼ {k} {k′} (in-rest i xs y′)
          ...   | inj₂ lt = ≺→≼ {k} {k′} (≺-≼-≺ {k} {q′} {k′} (at-i i (proj₁ (proj₂ (vis-anc v′))) lt) (vis-under v′))

    -- The source run read lane by lane.
    each-go : ∀ {cS cE sc} → (∀ {r} → r ∈ sc → r ∈ whole) → Inv cS cE → Run S cS sc
            → Σ _ λ rs → Run E cE rs × values rs ≡ concatMap f (values sc) × (Ends sc → Ends rs) × rs ≡ eachRows f sc
                       × Inv (cursor cS sc) (cursor cE rs)
    each-go _ inv [] = [] , [] , refl , (λ ()) , refl , inv
    each-go {cS} {cE} sub inv (_∷_ {q = q} {e = out a} {rs = sc′} (((x , _) , _) , _ , aft , lst) run)
      with Lane.go x (sub (here refl)) 0 (f a) (λ y → y) (j₁ , j₂ , j₃)
      where
        j₁ : ∀ {k q′ e} → Vis k q′ e → After cE k → (q′ ≡ q × Σ Y λ b → e ≡ out b × InE (ofᴱ (ln q) 0 (f a)) k (out b)) ⊎ q ≺ q′
        j₁ v ak with ≼-split {q} {_} (lst (proj₁ (proj₂ (vis-anc v))) (proj₂ (proj₂ (vis-anc v))) (proj₁ (inv v) ak))
        ... | inj₁ lt = inj₂ lt
        j₁ (vlane x′ y) ak | inj₂ refl with fu x′ x
        ... | refl = inj₁ (refl , _ , refl , y)
        j₁ (vend x′) ak | inj₂ refl with fu x x′
        ... | ()
        j₂ : ∀ {k q′ e} → Vis k q′ e → q ≺ q′ → After cE k
        j₂ v lt = proj₂ (inv v) (after-≺ cS aft lt)
        j₃ : ∀ {k b} → InE (ofᴱ (ln q) 0 (f a)) k (out b) → After cE k
        j₃ y = proj₂ (inv (vlane x y)) aft
    ... | rows , runL , eqL , eqrL , invL with each-go (λ m → sub (there m)) invL run
    ...   | rs′ , run′ , eq′ , en′ , eqr′ , inv′ =
      rows ++ rs′ , run-++ runL run′ ,
      trans (values-++ rows rs′) (cong₂ _++_ eqL eq′) ,
      (λ { (here ()) ; (there h) → ++⁺ʳ rows (en′ h) }) , cong₂ _++_ eqrL eqr′ ,
      subst (Inv (cursor (just q) sc′)) (sym (cursor-++ cE rows rs′)) inv′
    each-go {cS} {cE} sub inv (_∷_ {q = c} {e = end} (((x , _) , _) , _ , aft , lst) run) with run-past-end {t = S} x run
    ... | refl = (c , end) ∷ [] , (seenE row tt , tt , proj₂ (inv (vend x)) aft , mn) ∷ [] , refl , (λ _ → here refl) , refl , inv-end
      where
        lane-ended : ∀ {q′ a′} → S q′ (out a′) → q′ ≺ c → Ended (LaneOf F q′ a′) c
        lane-ended {q′} {a′} x′ lt =
          ln q′ ⊕ [ last ] , ((of-end-row (ln q′) 0 (f a′) , of-reach (ln q′) 0 (f a′) {ln q′ ⊕ [ last ]} {end}) , ≺-ext (ln q′) []) ,
          ≺→≼ {ln q′ ⊕ [ last ]} {c} (subst (_≺ c) (sym (⊕-assoc q′ [ ix 1 ] [ last ])) (past-under x′ x lt (ix 1 ∷ last ∷ [])))
        row : E c end
        row = M.oend x ((c , x , ≼-refl {c}) , λ x′ _ lt _ → lane-ended x′ lt) , reachE (sub (here refl)) (vend x)
        mn : ∀ {k′ e′} → E k′ e′ → Visible e′ → After cE k′ → c ≼ k′
        mn {k′} y vi ak with vis y vi
        ... | q′ , v′ = ≼-trans {c} {q′} {k′} (lst (proj₁ (proj₂ (vis-anc v′))) (proj₂ (proj₂ (vis-anc v′))) (proj₁ (inv v′) ak)) (vis-under v′)
        inv-end : Inv (just c) (just c)
        inv-end {k} {q′} v = fwd v , λ lt → ≺-≼-≺ {c} {q′} {k} lt (vis-under v)
          where
            fwd : ∀ {k q′ e} → Vis k q′ e → c ≺ k → c ≺ q′
            fwd {k} {q′} v ck with ≼-or-≻ q′ c
            ... | inj₂ lt = lt
            ... | inj₁ le with ≼-split {q′} {c} le
            ...   | inj₁ lt = ⊥-elim (≺-absurd {c} {k} ck (vis-before v x lt))
            fwd (vend _)     ck | inj₁ _ | inj₂ refl = ⊥-elim (≺-irrefl {c} ck)
            fwd (vlane x′ _) ck | inj₁ _ | inj₂ refl with fu x′ x
            ... | ()
    each-go _ _ (_∷_ {e = skip}  (_ , () , _) _)
    each-go _ _ (_∷_ {e = pin _} (_ , () , _) _)

  each-in′ : ∀ {sc} → Met S sc → Σ _ λ rs → Met E rs × values rs ≡ concatMap f (values sc) × (Ends sc → Ends rs)
  each-in′ {sc} m with Over.each-go sc m (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) m
  ... | rs , run , eq , en , _ , _ = rs , run , eq , en

  -- A SOURCE RUN REACHING THE ANCHOR OF AN EACH ROW MET lays out the each's
  -- run met up to that row, extended.
  found : (∀ {y e e′} → E y e → E y e′ → e ≡ e′) → ∀ {ys k e q e₀} → Met E (ys ++ [ (k , e) ]) → Vis k q e
        → ∀ rs″ → Met S (rs″ ++ [ (q , e₀) ])
        → Σ _ λ rs′ → Met E rs′ × Prefix _≡_ (ys ++ [ (k , e) ]) rs′
                    × values rs′ ≡ concatMap f (values (rs″ ++ [ (q , e₀) ])) × rs′ ≡ eachRows f (rs″ ++ [ (q , e₀) ])
  found fuE {ys} {k} {e} {q} {e₀} m v rs″ mS with Over.each-go (rs″ ++ [ (q , e₀) ]) mS (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) mS
  ... | rs′ , mE , eq , _ , eqr , inv = rs′ , mE , longer , eq , eqr
    where
      rl = ys ++ [ (k , e) ]

      longer : Prefix _≡_ rl rs′
      longer with run-det (λ x _ x′ _ → fuE x x′) m mE
      ... | inj₁ pr = pr
      ... | inj₂ pr with prefix-split pr
      ...   | inj₁ eq′ = subst (Prefix _≡_ rl) (sym eq′) (subst (λ w → Prefix _≡_ w rl) eq′ pr)
      ...   | inj₂ ((kz , ez) , zs , eq′) with run-tail rs′ (subst (Run E nothing) eq′ m)
      ...     | tl@((((xz , _) , _) , viz , az , _) ∷ tl′) with vis xz viz
      ...       | qz , vz =
        let qqz : q ≺ qz
            qqz = subst (λ w → After w qz) (cursor-snoc nothing rs″) (proj₁ (inv vz) az)
            kkz : k ≺ kz
            kkz = ≺-≼-≺ {k} {qz} {kz} (vis-before v (proj₁ (proj₂ (vis-anc vz))) qqz) (vis-under vz)
            kzk : kz ≼ k
            kzk = in-tail (last-in ys rs′ eq′)
        in ⊥-elim (kzk kkz)
        where
          in-tail : (k , e) ∈ ((kz , ez) ∷ zs) → kz ≼ k
          in-tail (here refl) = ≼-refl {kz}
          in-tail (there m′)  = ≺→≼ {kz} {k} (run-after tl′ m′)


-- AN EACH OF A CLOSED PROGRAM: its run met read off a source run, found
-- by the simulator.
module EachClosed {X Y : Set} (f : X → List Y) (s : Obs Timeline [] X) where
  open EachLayer f (⟦ s ⟧ []) root (inv-at s) using (E; S; Vis; vis; vis-anc; vend-src; seenS; found)

  each-out′ : ∀ {rs} → Met E rs
            → Σ _ λ sc → Met S sc × Prefix _≡_ (values rs) (concatMap f (values sc))
                       × (Ends rs → Ends sc × values rs ≡ concatMap f (values sc))
  each-out′ {rs} m with snoc-view rs
  ... | inj₁ refl = [] , [] , [] , λ ()
  ... | inj₂ (ys , (k , e) , refl) with run-row m (∈-++⁺ʳ ys (here refl))
  ...   | kE , vi with vis kE vi
  ...     | q , v with vis-anc v
  ...       | e₀ , x₀ , vi₀ with reach s (simulated s) [] (seenS x₀ vi₀) vi₀ tt
  ...         | rs″ , mS with found (at-func (each f s)) m v rs″ mS
  ...           | rs′ , mE , longer , eq , _ = rs″ ++ [ (q , e₀) ] , mS , pre , ends
    where
      sl = rs″ ++ [ (q , e₀) ]
      rl = ys ++ [ (k , e) ]

      pre : Prefix _≡_ (values rl) (concatMap f (values sl))
      pre = subst (Prefix _≡_ (values rl)) eq (prefix-values longer)

      ends : Ends rl → Ends sl × values rl ≡ concatMap f (values sl)
      ends h = ++⁺ʳ rs″ (here ((at-func s) x₀ (vend-src (subst (Vis k q) (ends-last ys m h) v)))) , trans (cong values (prefix-end mE longer h)) eq

each-out : ∀ {X Y} (f : X → List Y) (s : Obs Timeline [] X) {rs} → Met (at (each f s)) rs
         → Σ _ λ sc → Met (at s) sc × Prefix _≡_ (values rs) (concatMap f (values sc))
                    × (Ends rs → Ends sc × values rs ≡ concatMap f (values sc))
each-out f s = EachClosed.each-out′ f s

each-in : ∀ {X Y} (f : X → List Y) (s : Obs Timeline [] X) {sc} → Met (at s) sc
        → Σ _ λ rs → Met (at (each f s)) rs × values rs ≡ concatMap f (values sc) × (Ends sc → Ends rs)
each-in f s = EachLayer.each-in′ f (⟦ s ⟧ []) root (inv-at s)

------------------------------------------------------------------------
-- A map

-- A MAP IS ITS SOURCE, ROW FOR ROW: each row met of it is its source's
-- row, the value mapped.
module MapLayer {A B : Set} (g : A → B) (s : Obs Timeline [] A) where
  S  = at s
  Mp = at (map g s)

  toMp : ∀ {y e} → MapT g S y e → Mp y e
  toMp x = x , map-reach (entered-reach (⟦ s ⟧ []) root) x

  least-src : ∀ {c q} → (∀ {k e} → Mp k e → Visible e → After c k → q ≼ k)
            → ∀ {k e} → S k e → Visible e → After c k → q ≼ k
  least-src lst {e = out _} y _ = lst (toMp (map-out y)) tt
  least-src lst {e = end}   y _ = lst (toMp (map-end y)) tt

  out-go : ∀ {c rx} → Run Mp c rx → Σ _ λ sc → Run S c sc × values rx ≡ L.map g (values sc) × (Ends rx → Ends sc)
  out-go [] = [] , [] , refl , λ ()
  out-go {c} (((((map-out y , _) , _) , _) , _ , aft , lst) ∷ run) with out-go run
  ... | sc , run′ , eq , en =
    _ ∷ sc , (seen-at s y tt , tt , aft , least-src {c} lst) ∷ run′ , cong (g _ ∷_) eq , λ { (here ()) ; (there h) → there (en h) }
  out-go {c} (((((map-end y , r) , _) , _) , _ , aft , lst) ∷ run) with run-past-end {t = Mp} (map-end y , r) run
  ... | refl = _ ∷ [] , (seen-at s y tt , tt , aft , least-src {c} lst) ∷ [] , refl , λ _ → here refl
  out-go (((((map-skip _ , _) , _) , _) , () , _) ∷ _)
  out-go (((((map-pin _ , _) , _) , _) , () , _) ∷ _)

map-back : ∀ {A B} (g : A → B) (s : Obs Timeline [] A) {rx} → Met (at (map g s)) rx
         → Σ _ λ sc → Met (at s) sc × values rx ≡ L.map g (values sc) × (Ends rx → Ends sc)
map-back g s = MapLayer.out-go g s

------------------------------------------------------------------------
-- A takeWhile

-- A TAKEWHILE'S LAST VALUE FAILS: an inclusive takeWhile of a source that
-- never ends ends only at a failing value, so a run of it that ends has
-- met that value last.  Its end is the first failure's, whose kept copy
-- it has met, and past that failure nothing passes.
module TakeLayer {X : Set} (keep : X → Bool) (s : Obs Timeline [] X) (endless : ∀ {c} → at s c end → ⊥) where
  open TakeWhile true keep (at s) using (TakeT; Failed; pass; fail; stop; tend)

  K = at (takeWhile true keep s)

  -- Past a failing value's kept copy, no value is met.
  past-fail : ∀ {q a k x} → at s q (out a) → T (not (keep a)) → ¬ Failed q → K k (out x) → (q ⊕ [ ix 0 ]) ≺ k → ⊥
  past-fail {q} {a} xq na nf (pass {k} _ _ nk , _) lt = nk (q , a , xq , na , ≺-trans {q} {q ⊕ [ ix 0 ]} {k} (≺-ext q {ix 0} []) lt)
  past-fail {q} {a} xq na nf (fail {q′} xq′ na′ nf′ _ , _) lt with ≼-or-≻ q′ q
  ... | inj₂ qq′ = nf′ (q , a , xq , na , qq′)
  ... | inj₁ q′q with ≼-split {q′} {q} q′q
  ...   | inj₁ lt′  = nf (q′ , _ , xq′ , na′ , lt′)
  ...   | inj₂ refl = ≺-irrefl {q ⊕ [ ix 0 ]} lt

  -- A list of rows with no value has no values.
  quiet-values : ∀ (zs : List (Pos × Ev X)) → (∀ {k x} → (k , out x) ∈ zs → ⊥) → values zs ≡ []
  quiet-values []                 _ = refl
  quiet-values ((k , out x) ∷ zs) h = ⊥-elim (h (here refl))
  quiet-values ((k , skip) ∷ zs)  h = quiet-values zs (λ m → h (there m))
  quiet-values ((k , end) ∷ zs)   h = quiet-values zs (λ m → h (there m))
  quiet-values ((k , pin _) ∷ zs) h = quiet-values zs (λ m → h (there m))

  take-last′ : ∀ {sc} → Met K sc → Ends sc → Σ (List X) λ vs → Σ X λ x → values sc ≡ vs ++ [ x ] × T (not (keep x))
  take-last′ {sc} m en with snoc-view sc
  ... | inj₁ refl with en
  ...   | ()
  take-last′ {sc} m en | inj₂ (ys , (qe , e) , refl) with ends-last ys m en
  ... | refl with run-row m (∈-++⁺ʳ ys (here refl))
  ...   | (tend xe _ , _) , _ = ⊥-elim (endless xe)
  ...   | (stop {q} {a} xq na nf , (ks , rq)) , _ with ∈-∃++ inRun
    where
      kf = q ⊕ [ ix 0 ]
      kfq : kf ≺ (q ⊕ [ last ])
      kfq = to≺ kf (q ⊕ [ last ]) (<ᵖ-part q {ix 0} {last} [] [] refl)
      rowF : K kf (out a)
      rowF = fail xq na nf tt , ks , λ {k′} y lt _ → rq y (≺-trans {k′} {kf} {q ⊕ [ last ]} lt kfq) tt
      inRun : (kf , out a) ∈ (ys ++ [ (q ⊕ [ last ] , end) ])
      inRun = run-has (at-func (takeWhile true keep s)) m rowF tt tt (≺→≼ {kf} {q ⊕ [ last ]} kfq) (∈-++⁺ʳ ys (here refl))
  ...     | as , zs , eq = values as , a ,
    trans (cong values eq) (trans (values-++ as ((q ⊕ [ ix 0 ] , out a) ∷ zs)) (cong (λ w → values as ++ a ∷ w) (quiet-values zs past))) , na
    where
      kf = q ⊕ [ ix 0 ]
      tl : Run K (just kf) zs
      tl = subst (λ w → Run K w zs) (cursor-snoc nothing as)
             (run-tail (as ++ [ (kf , out a) ]) (subst (Run K nothing) (trans eq (sym (++-assoc as [ (kf , out a) ] zs))) m))
      past : ∀ {k x} → (k , out x) ∈ zs → ⊥
      past mem = past-fail xq na nf (proj₁ (run-row tl mem)) (run-after tl mem)

take-last : ∀ {X} (keep : X → Bool) (s : Obs Timeline [] X) → (∀ {c} → at s c end → ⊥) → ∀ {sc} → Met (at (takeWhile true keep s)) sc → Ends sc
          → Σ (List X) λ vs → Σ X λ x → values sc ≡ vs ++ [ x ] × T (not (keep x))
take-last keep s endless = TakeLayer.take-last′ keep s endless

------------------------------------------------------------------------
-- Beside a lone

-- A PROGRAM MERGED WITH A LONE NEVER ENDS: a merge ends only once every
-- lane has, and a lone, after its value, is silent forever.
module LoneLayer {X : Set} (s : Obs Timeline [] X) (a : X) where
  bs : List Bool
  bs = true ∷ false ∷ []

  laneˡ : Bool → Obs Timeline [] X
  laneˡ b = if b then s else cold (lone a)

  F : Bool → Den X
  F b = ⟦ laneˡ b ⟧ []

  O = enter (Op.of bs) root

  open Merge F O using (Done; oend; lend; lane; run; rend)

  lone-endless : ∀ {p c} → enter (F false) p c end → ⊥
  lone-endless (on-out (on-skip ()) , _)

  q₁ : Pos
  q₁ = root ⊕ [ ix 1 ]

  x₁ : O q₁ (out false)
  x₁ = on-out at-out , of-reach root 0 bs {q₁} {out false}

  undone : ∀ {c} → Done c → ⊥
  undone {c} ((c₀ , xo , c₀c) , lanes) with of-end root 0 bs (proj₁ xo)
  ... | refl with lanes x₁ tt (≺-≼-≺ {q₁} {root ⊕ [ last ]} {c} tt c₀c) (λ ())
  ...   | _ , (yL , _) , _ = lone-endless yL

  endless′ : ∀ {c} → at (merge s (cold (lone a))) c end → ⊥
  endless′ (oend _ d , _)         = undone d
  endless′ (lend _ _ _ _ _ d , _) = undone d
  endless′ (lane _ _ _ _ () , _)
  endless′ (run () _ , _)
  endless′ (rend () _ _ , _)

beside-lone : ∀ {X} (s : Obs Timeline [] X) (a : X) {c} → at (merge s (cold (lone a))) c end → ⊥
beside-lone s a = LoneLayer.endless′ s a
