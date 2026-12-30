{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM LAID OUT OVER ITS SOURCE: for an operator reading one source,
-- the rows its subscriber meets as a function of the rows the source's
-- does.  Layouts compose, so a law of a chain of such operators is a fact
-- about lists.
module composite.Layout where

open import Data.Bool using (Bool; true; false; T; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.Bool.Properties using (T-≡)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Tree using (map; scan; takeWhile)
open import denotation.Position using (Pos; root; ix; last; _⊕_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_; _≼_; ⟦_⟧; module TakeWhile; MapT; map-out;
  map-end; map-skip; map-pin)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≼-split; ≼-antisym; ≺-irrefl; ≺→≼; ≼-refl; ≺-trans; ≺-ext; ≼-or-≻; entered-reach)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import adequacy.Complete using (reach)
open import adequacy.SubOne using (map-reach; take-reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import simultaneous.Layers using (inv-at; at-func; seen-at; vis-end-at; run-past-end; run-row; run-det; after-≺; snoc-view;
  scanRows; module ScanLayer; eachRows; module EachLayer; to≺; run-after; before-last; last-in;
  prefix-split)
open import simultaneous.Relations using (Met; events)
open import simultaneous.SObs using (SObs; plain)
open import composite.Operators using (spread)
open import composite.Runs using (heard; _⊑_; _≈_)

------------------------------------------------------------------------
-- Layouts

Rows : Set → Set
Rows A = List (Pos × Ev A)

-- A run of the source laid out is a run of the program, and every run of
-- the program begins one.
record Laid {A B} (s : SObs [] A) (t : SObs [] B) (L : Rows A → Rows B) : Set where
  field
    onto : ∀ {rx} → Met (events s) rx → Met (events t) (L rx)
    from : ∀ {rs} → Met (events t) rs → Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (L rx)

open Laid public

laid-id : ∀ {A} (s : SObs [] A) → Laid s s (λ rx → rx)
laid-id s = record { onto = λ m → m ; from = λ {rs} m → rs , m , same rs }
  where
    same : ∀ {A : Set} (xs : List A) → Prefix _≡_ xs xs
    same []       = []
    same (x ∷ xs) = refl ∷ same xs

pre-refl : ∀ {A : Set} (xs : List A) → Prefix _≡_ xs xs
pre-refl []       = []
pre-refl (x ∷ xs) = refl ∷ pre-refl xs

pre-trans : ∀ {A : Set} {xs ys zs : List A} → Prefix _≡_ xs ys → Prefix _≡_ ys zs → Prefix _≡_ xs zs
pre-trans []         _          = []
pre-trans (refl ∷ p) (refl ∷ q) = refl ∷ pre-trans p q

-- A run's beginning is a run.
begins : ∀ {A} {t : EmissionSet A} {c xs ys} → Prefix _≡_ xs ys → Run t c ys → Run t c xs
begins []         _       = []
begins (refl ∷ p) (h ∷ r) = h ∷ begins p r

-- One layout over another, where the upper keeps beginnings.
laid-∘ : ∀ {A B C} {s : SObs [] A} {t : SObs [] B} {u : SObs [] C} {L M}
       → (∀ {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (M xs) (M ys)) → Laid s t L → Laid t u M → Laid s u (λ rx → M (L rx))
laid-∘ mono a b = record
  { onto = λ m → onto b (onto a m)
  ; from = λ m → let (ry , my , p) = from b m ; (rx , mx , q) = from a my in rx , mx , pre-trans p (mono q) }

-- Two layouts of one source that tell the same are one program.
pre-map : ∀ {A B C : Set} (f : A → C) (g : B → C) {xs ys zs} → Prefix _≡_ xs ys → L.map f ys ≡ L.map g zs → Σ _ λ ws → Prefix _≡_ ws zs × L.map f xs ≡ L.map g ws
pre-map f g []         _ = [] , [] , refl
pre-map f g {zs = z ∷ zs} (refl ∷ p) eq =
  let (ws , q , eq′) = pre-map f g p (tail-≡ eq) in z ∷ ws , refl ∷ q , cong₂ _∷_ (head-≡ eq) eq′
  where
    head-≡ : ∀ {X : Set} {x y : X} {xs ys} → _≡_ {A = List X} (x ∷ xs) (y ∷ ys) → x ≡ y
    head-≡ refl = refl
    tail-≡ : ∀ {X : Set} {x y : X} {xs ys} → _≡_ {A = List X} (x ∷ xs) (y ∷ ys) → xs ≡ ys
    tail-≡ refl = refl

laid-⊑ : ∀ {A B} {s : SObs [] A} {t u : SObs [] B} {L M} → Laid s t L → Laid s u M
       → (∀ {rx} → Met (events s) rx → heard (L rx) ≡ heard (M rx)) → t ⊑ u
laid-⊑ a b same m = let (rx , mx , p) = from a m ; (ws , q , eq) = pre-map _ _ p (same mx) in ws , begins q (onto b mx) , eq

laid-≈ : ∀ {A B} {s : SObs [] A} {t u : SObs [] B} {L M} → Laid s t L → Laid s u M
       → (∀ {rx} → Met (events s) rx → heard (L rx) ≡ heard (M rx)) → t ≈ u
laid-≈ a b same = laid-⊑ a b same , laid-⊑ b a (λ m → sym (same m))

-- A run whose last row another run meets begins it.
through : ∀ {A} {t : EmissionSet A} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′)
        → ∀ ys {k e rs} → Met t (ys ++ [ (k , e) ]) → Met t rs → (k , e) ∈ rs → Prefix _≡_ (ys ++ [ (k , e) ]) rs
through {t = t} fu ys {k} {e} {rs} m m′ mem with run-det (λ x _ x′ _ → fu x x′) m m′
... | inj₁ p = p
... | inj₂ p with prefix-split p
...   | inj₁ eq = subst (Prefix _≡_ (ys ++ [ (k , e) ])) (sym eq) (pre-refl _)
...   | inj₂ (z , zs , eq) = ⊥-elim (≺-irrefl {k} (k≺k (last-in ys rs eq)))
  where
    joined : Met t (rs ++ z ∷ zs)
    joined = subst (Met t) eq m

    k≺k : (k , e) ∈ (z ∷ zs) → k ≺ k
    k≺k = apart rs joined mem
      where
        apart : ∀ rs {c zs} → Run t c (rs ++ zs) → (k , e) ∈ rs → (k , e) ∈ zs → k ≺ k
        apart (_ ∷ rs) (_ ∷ run) (here refl) n = run-after run (∈-++⁺ʳ rs n)
        apart (_ ∷ rs) (_ ∷ run) (there l)   n = apart rs run l n

------------------------------------------------------------------------
-- scan

scan-laid : ∀ {A B} (f : B → A → B) z (s : SObs [] A) → Laid s (scan f z s) (scanRows f z)
scan-laid f z s = record { onto = there-on ; from = back-on }
  where
    open ScanLayer f z (⟦ plain s ⟧ []) root (at-func (plain s)) using (in-go; out-go; none)

    there-on : ∀ {rx} → Met (events s) rx → Met (events (scan f z s)) (scanRows f z rx)
    there-on m = let (sc , mc , _ , _ , eq) = in-go none m in subst (Met _) eq mc

    back-on : ∀ {rs} → Met (events (scan f z s)) rs → Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (scanRows f z rx)
    back-on m = let (rx , mx , _ , _ , eq) = out-go none m in rx , mx , subst (λ w → Prefix _≡_ w (scanRows f z rx)) (sym eq) (pre-refl (scanRows f z rx))

scanRows-pre : ∀ {A B : Set} (f : B → A → B) z {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (scanRows f z xs) (scanRows f z ys)
scanRows-pre f z []                          = []
scanRows-pre f z (_∷_ {a = _ , out a} refl p) = refl ∷ scanRows-pre f (f z a) p
scanRows-pre f z (_∷_ {a = _ , end} refl p)   = refl ∷ []
scanRows-pre f z (_∷_ {a = _ , skip} refl p)  = scanRows-pre f z p
scanRows-pre f z (_∷_ {a = _ , pin _} refl p) = scanRows-pre f z p

------------------------------------------------------------------------
-- map

mapRows : ∀ {A B : Set} → (A → B) → Rows A → Rows B
mapRows f []                 = []
mapRows f ((q , out a) ∷ rx) = (q , out (f a)) ∷ mapRows f rx
mapRows f ((q , end) ∷ rx)   = (q , end) ∷ []
mapRows f ((q , skip) ∷ rx)  = mapRows f rx
mapRows f ((q , pin _) ∷ rx) = mapRows f rx

mapRows-pre : ∀ {A B : Set} (f : A → B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (mapRows f xs) (mapRows f ys)
mapRows-pre f []                          = []
mapRows-pre f (_∷_ {a = _ , out a} refl p) = refl ∷ mapRows-pre f p
mapRows-pre f (_∷_ {a = _ , end} refl p)   = refl ∷ []
mapRows-pre f (_∷_ {a = _ , skip} refl p)  = mapRows-pre f p
mapRows-pre f (_∷_ {a = _ , pin _} refl p) = mapRows-pre f p

module _ {A B : Set} (f : A → B) (s : SObs [] A) where
  private
    S  = events s
    Mp = events (map f s)

    toMp : ∀ {y e} → MapT f S y e → Mp y e
    toMp x = x , map-reach (entered-reach (⟦ plain s ⟧ []) root) x

    least-src : ∀ {c q} → (∀ {k e} → Mp k e → Visible e → After c k → q ≼ k) → ∀ {k e} → S k e → Visible e → After c k → q ≼ k
    least-src lst {e = out _} y _ = lst (toMp (map-out y)) tt
    least-src lst {e = end}   y _ = lst (toMp (map-end y)) tt

    least-map : ∀ {c q} → (∀ {k e} → S k e → Visible e → After c k → q ≼ k) → ∀ {k e} → Mp k e → Visible e → After c k → q ≼ k
    least-map lst (map-out y , _) _ = lst y tt
    least-map lst (map-end y , _) _ = lst y tt

    there-on : ∀ {c rx} → Run S c rx → Run Mp c (mapRows f rx)
    there-on []                                                       = []
    there-on {c} (_∷_ {e = out _} (((x , _) , _) , _ , aft , lst) run) = (seen-at (plain (map f s)) (toMp (map-out x)) tt , tt , aft , least-map {c} lst) ∷ there-on run
    there-on {c} (_∷_ {e = end} (((x , _) , _) , _ , aft , lst) run)   = (seen-at (plain (map f s)) (toMp (map-end x)) tt , tt , aft , least-map {c} lst) ∷ []
    there-on (_∷_ {e = skip} (_ , () , _) _)
    there-on (_∷_ {e = pin _} (_ , () , _) _)

    back-on : ∀ {c rs} → Run Mp c rs → Σ _ λ rx → Run S c rx × Prefix _≡_ rs (mapRows f rx)
    back-on [] = [] , [] , []
    back-on {c} (((((map-out x , _) , _) , _) , _ , aft , lst) ∷ run) =
      let (rx , run′ , p) = back-on run in _ ∷ rx , (seen-at (plain s) x tt , tt , aft , least-src {c} lst) ∷ run′ , refl ∷ p
    back-on {c} (((((map-end x , r) , _) , _) , _ , aft , lst) ∷ run) with run-past-end {t = Mp} (map-end x , r) run
    ... | refl = _ ∷ [] , (seen-at (plain s) x tt , tt , aft , least-src {c} lst) ∷ [] , refl ∷ []
    back-on (((((map-skip _ , _) , _) , _) , () , _) ∷ _)
    back-on (((((map-pin _ , _) , _) , _) , () , _) ∷ _)

  map-laid : Laid s (map f s) (mapRows f)
  map-laid = record { onto = there-on ; from = back-on }

------------------------------------------------------------------------
-- A value replaced by a list

module _ {A B : Set} (f : A → List B) (s : SObs [] A) where
  open EachLayer f (⟦ plain s ⟧ []) root (inv-at (plain s)) using (E; S; vis; vis-anc; seenS; found; module Over)

  private
    there-on : ∀ {rx} → Met S rx → Met E (eachRows f rx)
    there-on {rx} m = let (rs , run , _ , _ , eq , _) = Over.each-go rx m (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) m in subst (Met E) eq run

    back-on : ∀ {rs} → Met E rs → Σ _ λ rx → Met S rx × Prefix _≡_ rs (eachRows f rx)
    back-on {rs} m with snoc-view rs
    ... | inj₁ refl = [] , [] , []
    ... | inj₂ (ys , (k , e) , refl) with run-row m (∈-++⁺ʳ ys (here refl))
    ...   | kE , vi with vis kE vi
    ...     | q , v with vis-anc v
    ...       | e₀ , x₀ , vi₀ with reach (plain s) (simulated (plain s)) [] (seenS x₀ vi₀) vi₀ tt
    ...         | rs″ , mS with found (at-func (plain (spread f s))) m v rs″ mS
    ...           | rs′ , _ , longer , _ , eq = rs″ ++ [ (q , e₀) ] , mS , subst (Prefix _≡_ _) eq longer

  spread-laid : Laid s (spread f s) (eachRows f)
  spread-laid = record { onto = there-on ; from = back-on }

pre-app : ∀ {A : Set} (xs : List A) {ys zs} → Prefix _≡_ ys zs → Prefix _≡_ (xs ++ ys) (xs ++ zs)
pre-app []       p = p
pre-app (x ∷ xs) p = refl ∷ pre-app xs p

eachRows-pre : ∀ {A B : Set} (f : A → List B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (eachRows f xs) (eachRows f ys)
eachRows-pre f []                          = []
eachRows-pre f (_∷_ {a = _ , out a} refl p) = pre-app _ (eachRows-pre f p)
eachRows-pre f (_∷_ {a = _ , end} refl p)   = refl ∷ []
eachRows-pre f (_∷_ {a = _ , skip} refl p)  = eachRows-pre f p
eachRows-pre f (_∷_ {a = _ , pin _} refl p) = eachRows-pre f p

------------------------------------------------------------------------
-- takeWhile

-- The failing value, if it is kept, and the completion after it.
cutRows : ∀ {A : Set} → Bool → Pos → A → Rows A
cutRows true  q a = (q ⊕ [ ix 0 ] , out a) ∷ (q ⊕ [ last ] , end) ∷ []
cutRows false q a = (q ⊕ [ last ] , end) ∷ []

takeRows : ∀ {A : Set} → Bool → (A → Bool) → Rows A → Rows A
takeRows i p []                 = []
takeRows i p ((q , out a) ∷ rx) = if p a then (q , out a) ∷ takeRows i p rx else cutRows i q a
takeRows i p ((q , end) ∷ rx)   = (q , end) ∷ []
takeRows i p ((q , skip) ∷ rx)  = takeRows i p rx
takeRows i p ((q , pin _) ∷ rx) = takeRows i p rx

takeRows-pre : ∀ {A : Set} i (p : A → Bool) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (takeRows i p xs) (takeRows i p ys)
takeRows-pre i p []                          = []
takeRows-pre i p (_∷_ {a = _ , out a} refl pr) with p a
... | true  = refl ∷ takeRows-pre i p pr
... | false = pre-refl _
takeRows-pre i p (_∷_ {a = _ , end} refl pr)   = refl ∷ []
takeRows-pre i p (_∷_ {a = _ , skip} refl pr)  = takeRows-pre i p pr
takeRows-pre i p (_∷_ {a = _ , pin _} refl pr) = takeRows-pre i p pr

module _ {A : Set} (i : Bool) (keep : A → Bool) (s : SObs [] A) where
  open TakeWhile i keep (events s) using (TakeT; Failed; pass; fail; stop; step; tend; left)

  private
    S = events s
    K = events (takeWhile i keep s)

    fu : ∀ {y e e′} → S y e → S y e′ → e ≡ e′
    fu = at-func (plain s)

    toK : ∀ {y e} → TakeT y e → K y e
    toK x = x , take-reach (entered-reach (⟦ plain s ⟧ []) root) (InvAt.flat (inv-at (plain s))) x

    seenK : ∀ {y e} → TakeT y e → (vi : Visible e) → _
    seenK x vi = seen-at (plain (takeWhile i keep s)) (toK x) vi

    -- A reader who has met only values that passed.
    Fine : Maybe Pos → Set
    Fine nothing  = ⊤
    Fine (just c) = Σ A λ a → S c (out a) × T (keep a) × ¬ Failed c

    -- Short of a row read next, nothing has failed.
    unfailed : ∀ {c q} → Fine c → (∀ {k e} → S k e → Visible e → After c k → q ≼ k) → ¬ Failed q
    unfailed {nothing}     _ lst (k , a , x , _ , lt) = lst x tt tt lt
    unfailed {just c} {q} (b , xc , kb , nf) lst (k , a , x , na , lt) with ≼-or-≻ k c
    ... | inj₂ ck = lst x tt ck lt
    ... | inj₁ kc with ≼-split {k} {c} kc
    ...   | inj₁ lt′ = nf (k , a , x , na , lt′)
    ...   | inj₂ refl with fu x xc
    ...     | refl = both kb na
      where
        both : ∀ {b} → T b → T (not b) → ⊥
        both {true} _ ()

    fine-no : ∀ {a} → T (keep a) → T (not (keep a)) → ⊥
    fine-no {a} h n with keep a
    fine-no h () | true
    fine-no () n | false

    ix0-last : ∀ q → (q ⊕ [ ix 0 ]) ≺ (q ⊕ [ last ])
    ix0-last q = to≺ (q ⊕ [ ix 0 ]) (q ⊕ [ last ]) (<ᵖ-part q {ix 0} {last} [] [] refl)

    -- A failure past a reader's cursor, by a row under it, is past it.
    failing : ∀ {c q a l} → Fine c → S q (out a) → T (not (keep a)) → ¬ Failed q → After c (q ⊕ [ l ]) → After c q
    failing {nothing} _ _ _ _ _ = tt
    failing {just c} {q} (_ , xc , kc , nfc) x na nf lt with ≼-or-≻ q c
    ... | inj₂ h = h
    ... | inj₁ le with ≼-split {q} {c} le
    ...   | inj₁ lt′ = ⊥-elim (nfc (q , _ , x , na , lt′))
    ...   | inj₂ refl with fu x xc
    ...     | refl = ⊥-elim (fine-no kc na)

    -- What lies past a cursor hangs under a source row past it.
    anchored : ∀ {c q} → Fine c → (∀ {k e} → S k e → Visible e → After c k → q ≼ k) → ∀ {k e} → K k e → Visible e → After c k → q ≼ k
    anchored fc lst (pass x _ _ , _) _ ak = lst x tt ak
    anchored fc lst (tend x _ , _)   _ ak = lst x tt ak
    anchored {q = q} fc lst (fail {q₁} x na nf _ , _) _ ak lt = lst x tt (failing fc x na nf ak) (≺-trans {q₁} {q₁ ⊕ [ ix 0 ]} {q} (≺-ext q₁ []) lt)
    anchored {q = q} fc lst (stop {q₁} x na nf , _) _ ak lt   = lst x tt (failing fc x na nf ak) (≺-trans {q₁} {q₁ ⊕ [ last ]} {q} (≺-ext q₁ []) lt)

    -- The first failure is one.
    one-fail : ∀ {q a q′ a′} → S q (out a) → T (not (keep a)) → ¬ Failed q → S q′ (out a′) → T (not (keep a′)) → ¬ Failed q′ → q ≡ q′
    one-fail {q} {q′ = q′} x n nf x′ n′ nf′ = ≼-antisym {q} {q′} (λ lt → nf (q′ , _ , x′ , n′ , lt)) (λ lt → nf′ (q , _ , x , n , lt))

    -- Past where a failure fell, what is met is the kept value or the end.
    module At {q a} (x : S q (out a)) (na : T (not (keep a))) (nf : ¬ Failed q) where
      ends : K (q ⊕ [ last ]) end
      ends = toK (stop x na nf)

      lone : ∀ {k e} → K k e → Visible e → q ≺ k → (k ≡ q ⊕ [ ix 0 ] × T i) ⊎ k ≡ q ⊕ [ last ]
      lone (pass _ _ nk , _) _ lt = ⊥-elim (nk (q , a , x , na , lt))
      lone (tend _ nk , _)   _ lt = ⊥-elim (nk (q , a , x , na , lt))
      lone (fail y ny nk ti , _) _ _ = inj₁ (cong (_⊕ [ ix 0 ]) (one-fail y ny nk x na nf) , ti)
      lone (stop y ny nk , _) _ _    = inj₂ (cong (_⊕ [ last ]) (one-fail y ny nk x na nf))

      end-run : ∀ {c} → After c (q ⊕ [ last ]) → (∀ {k e} → K k e → Visible e → After c k → (q ⊕ [ last ]) ≼ k) → Run K c ((q ⊕ [ last ] , end) ∷ [])
      end-run aft lst = (seenK (stop x na nf) tt , tt , aft , lst) ∷ []

      last-past : ∀ {k e} → K k e → Visible e → (q ⊕ [ ix 0 ]) ≺ k → k ≡ q ⊕ [ last ]
      last-past {k} y vi lt with lone y vi (≺-trans {q} {q ⊕ [ ix 0 ]} {k} (≺-ext q []) lt)
      ... | inj₁ (refl , _) = ⊥-elim (≺-irrefl {k} lt)
      ... | inj₂ eq         = eq

    no-incl : T i → i ≡ true
    no-incl = Equivalence.to T-≡

    cut-run : ∀ {c q a} → Fine c → (x : S q (out a)) → T (not (keep a)) → After c q → (∀ {k e} → S k e → Visible e → After c k → q ≼ k)
            → Run K c (cutRows i q a)
    cut-run {c} {q} {a} fc x na aft lst = go i refl
      where
        nf = unfailed {c} fc lst
        open At x na nf

        past-q : ∀ {k e} → K k e → Visible e → After c k → q ≺ k
        past-q {k} y vi ak with ≼-split {q} {k} (anchored {c} fc lst y vi ak)
        ... | inj₁ lt = lt
        past-q (pass y ky _ , _) vi ak      | inj₂ refl with fu x y
        ... | refl = ⊥-elim (fine-no ky na)
        past-q (tend y _ , _) vi ak         | inj₂ refl with fu x y
        ... | ()
        past-q (fail {q₁} y ny _ _ , _) vi ak | inj₂ refl = ⊥-elim (InvAt.flat (inv-at (plain s)) y x)
        past-q (stop {q₁} y ny _ , _) vi ak   | inj₂ refl = ⊥-elim (InvAt.flat (inv-at (plain s)) y x)

        go : ∀ b → i ≡ b → Run K c (cutRows b q a)
        go true  refl = (seenK (fail x na nf tt) tt , tt , after-≺ c aft (≺-ext q []) , least)
                      ∷ end-run (ix0-last q) (λ y vi lt → subst (λ w → (q ⊕ [ last ]) ≼ w) (sym (last-past y vi lt)) (≼-refl {q ⊕ [ last ]}))
          where
            least : ∀ {k e} → K k e → Visible e → After c k → (q ⊕ [ ix 0 ]) ≼ k
            least y vi ak with lone y vi (past-q y vi ak)
            ... | inj₁ (refl , _) = ≼-refl {q ⊕ [ ix 0 ]}
            ... | inj₂ refl       = ≺→≼ {q ⊕ [ ix 0 ]} {q ⊕ [ last ]} (ix0-last q)
        go false refl = end-run (after-≺ c aft (≺-ext q [])) least
          where
            least : ∀ {k e} → K k e → Visible e → After c k → (q ⊕ [ last ]) ≼ k
            least y vi ak with lone y vi (past-q y vi ak)
            ... | inj₁ (_ , ())
            ... | inj₂ refl = ≼-refl {q ⊕ [ last ]}

    there-on : ∀ {c rx} → Fine c → Run S c rx → Run K c (takeRows i keep rx)
    there-on fc [] = []
    there-on {c} fc (_∷_ {q = q} {e = out a} {rs = rx} (((x , _) , _) , _ , aft , lst) run) = go (keep a) refl
      where
        go : ∀ b → keep a ≡ b → Run K c (if b then (q , out a) ∷ takeRows i keep rx else cutRows i q a)
        go true  eq = (seenK (pass x ka nf) tt , tt , aft , anchored {c} fc lst) ∷ there-on (a , x , ka , nf) run
          where
            ka = Equivalence.from T-≡ eq
            nf = unfailed {c} fc lst
        go false eq = cut-run fc x (subst (λ b → T (not b)) (sym eq) tt) aft lst
    there-on {c} fc (_∷_ {e = end} (((x , _) , _) , _ , aft , lst) run) =
      (seenK (tend x (unfailed {c} fc lst)) tt , tt , aft , anchored {c} fc lst) ∷ []
    there-on _ (_∷_ {e = skip} (_ , () , _) _)
    there-on _ (_∷_ {e = pin _} (_ , () , _) _)

    -- A row met hangs under a source row, and is laid out once that row is.
    Under : Pos → Ev A → Set
    Under k e = Σ Pos λ q → Σ (Ev A) λ e₀ → S q e₀ × Visible e₀ × ¬ Failed q × (k , e) ∈ takeRows i keep [ (q , e₀) ]

    passing : ∀ {q e₀ r} rx → S q e₀ → Visible e₀ → ¬ Failed q → (∀ {j e} → (j , e) ∈ rx → S j e × j ≺ q) → r ∈ takeRows i keep [ (q , e₀) ] → r ∈ takeRows i keep (rx ++ [ (q , e₀) ])
    passing []                 _ _  _  _ m = m
    passing ((j , out a) ∷ rx) x vi nf h m with keep a in eq
    ... | true  = there (passing rx x vi nf (λ z → h (there z)) m)
    ... | false = ⊥-elim (nf (j , a , proj₁ (h (here refl)) , subst (λ b → T (not b)) (sym eq) tt , proj₂ (h (here refl))))
    passing ((j , end) ∷ rx)   x vi nf h m = ⊥-elim (vis-end-at (plain s) x vi (proj₁ (h (here refl))) (proj₂ (h (here refl))))
    passing ((j , skip) ∷ rx)  x vi nf h m = passing rx x vi nf (λ z → h (there z)) m
    passing ((j , pin _) ∷ rx) x vi nf h m = passing rx x vi nf (λ z → h (there z)) m

    under : ∀ {k e} → K k e → Visible e → Under k e
    under (pass {q} {a} x ka nf , _) _ = q , out a , x , tt , nf , subst (λ b → (q , out a) ∈ (if b then (q , out a) ∷ [] else cutRows i q a)) (sym (Equivalence.to T-≡ ka)) (here refl)
    under (tend x nf , _) _ = _ , end , x , tt , nf , here refl
    under (fail {q} {a} x na nf ti , _) _ = q , out a , x , tt , nf , cut (keep a) na i ti
      where
        cut : ∀ b → T (not b) → ∀ i → T i → (q ⊕ [ ix 0 ] , out a) ∈ (if b then (q , out a) ∷ [] else cutRows i q a)
        cut false _ true _ = here refl
        cut true  () _ _
    under (stop {q} {a} x na nf , _) _ = q , out a , x , tt , nf , cut (keep a) na i
      where
        cut : ∀ b → T (not b) → ∀ i → (q ⊕ [ last ] , end) ∈ (if b then (q , out a) ∷ [] else cutRows i q a)
        cut false _ true  = there (here refl)
        cut false _ false = here refl
        cut true  () _

    back-on : ∀ {rs} → Met K rs → Σ _ λ rx → Met S rx × Prefix _≡_ rs (takeRows i keep rx)
    back-on {rs} m with snoc-view rs
    ... | inj₁ refl = [] , [] , []
    ... | inj₂ (ys , (k , e) , refl) with run-row m (∈-++⁺ʳ ys (here refl))
    ...   | y , vi with under y vi
    ...     | q , e₀ , x , vi₀ , nf , mem with reach (plain s) (simulated (plain s)) [] (seen-at (plain s) x vi₀) vi₀ tt
    ...       | rx , mx = rx ++ [ (q , e₀) ] , mx ,
                through (at-func (plain (takeWhile i keep s))) ys m (there-on tt mx)
                  (passing rx x vi₀ nf (λ z → proj₁ (run-row mx (∈-++⁺ˡ z)) , before-last rx mx z) mem)

  takeWhile-laid : Laid s (takeWhile i keep s) (takeRows i keep)
  takeWhile-laid = record { onto = there-on tt ; from = back-on }
