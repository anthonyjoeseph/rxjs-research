{-# OPTIONS --safe --guardedness #-}

-- ONE SOURCE, READ THROUGH: the laws of operators over one source, each a
-- fact about the list its rows are laid out as.
module composite.proof.oneSource.Through where

open import Data.Bool using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length; filterᵇ; takeWhileᵇ)
import Data.List as L
open import Data.List.NonEmpty using (tail)
open import Data.List.Scans.Base using (scanl⁺)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷_; _∷ʳ_; minimum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁺ to all-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
import Data.List.Relation.Unary.Linked as Linked
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s; _<ᵇ_; _+_)
open import Data.Nat.Properties using (≤-trans; ≤-pred; <ᵇ⇒<; m≤n⇒m≤1+n; +-identityʳ; +-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no)

open import Tree using (of; map; scan; takeWhile)
open import denotation.Position using (Pos; Instant; _∙_; root; tick; ix; last; _⊕_)
open import denotation.EmissionSet using (out; skip; end; pin; Unpinned; _≺_; _≼_; at-out; at-end; on-out; InE)
open import denotation.Events using (ofᴱ; <ᵖ-part; ix-<)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Laws.Worlds.Leaves using (of-idx; of-reach)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import denotation.Simultaneity using (effect-tick)
open import sobs.proof.common.Layers using (inv-at; at-func; seen-at; after-≺; to≺; run-det; prefix-end; scanRows; laneRows; eachRows;
  prefix-values)
open import library.Readings using (instantOf)
open import library.Prefixes using (prefix-refl; prefix-trans)
open import library.Stamps using (Met; outs; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Layout using (Rows; Laid; onto; from; laid-∘; laid-id; laid-≈; scan-laid; scanRows-pre; mapRows; mapRows-pre; map-laid; spread-laid; eachRows-pre; takeRows; cutRows; takeRows-pre; takeWhile-laid; pre-map; begins)
open import composite.implementation.Operators using (mergeMap; filter; machine; take; counting; changed; paired; distinctUntilChanged; pairwise)
open import composite.proof.Runs using (heard; _⊑_; _≈_)
open import composite.proof.Shapes using (Pipeline; done; mapᵖ; filterᵖ; scanᵖ; takeWhileᵖ; piped; listed)

------------------------------------------------------------------------
-- Every output obeys a rule

linked-pre : ∀ {A : Set} {R : A → A → Set} {xs ys} → Prefix _≡_ xs ys → Linked R ys → Linked R xs
linked-pre []                  _       = []
linked-pre (refl ∷ [])         _       = [-]
linked-pre (refl ∷ (refl ∷ p)) (r ∷ l) = r ∷ linked-pre (refl ∷ p) l

all-pre : ∀ {A : Set} {P : A → Set} {xs ys} → Prefix _≡_ xs ys → All P ys → All P xs
all-pre []         _        = []
all-pre (refl ∷ p) (h ∷ hs) = h ∷ all-pre p hs

scan-linked : ∀ {A B} (R : B → B → Set) (f : B → A → B) z (s : Unbatched [] A) → (∀ b a → R b (f b a))
  → ∀ {rs} → Met (events (scan f z s)) rs → Linked R (values rs)
scan-linked R f z s r m = let (rx , _ , p) = from (scan-laid f z s) m in linked-pre (prefix-values p) (Linked.tail (steps z rx))
  where
    steps : ∀ b rx → Linked R (b ∷ values (scanRows f b rx))
    steps b []                 = [-]
    steps b ((_ , out a) ∷ rx) = r b a ∷ steps (f b a) rx
    steps b ((_ , end) ∷ rx)   = [-]
    steps b ((_ , skip) ∷ rx)  = steps b rx
    steps b ((_ , pin _) ∷ rx) = steps b rx

machineRows : ∀ {S A B : Set} → (S → A → S × List B) → S × List B → Rows A → Rows B
machineRows f z rx = eachRows proj₂ (scanRows (λ st a → f (proj₁ st) a) z rx)

machine-laid : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched [] A) → Laid s (machine f z s) (machineRows f (z , []))
machine-laid f z s = laid-∘ (eachRows-pre proj₂) (scan-laid _ _ s) (spread-laid proj₂ _)

lane-values : ∀ {Y : Set} q i (ys : List Y) rs → values (laneRows q i ys ++ rs) ≡ ys ++ values rs
lane-values q i []       rs = refl
lane-values q i (y ∷ ys) rs = cong (y ∷_) (lane-values q (suc i) ys rs)

distinct-neighbours : ∀ {A} (_≟ᴬ_ : DecidableEquality A) (s : Unbatched [] A) {rs}
  → Met (events (distinctUntilChanged _≟ᴬ_ s)) rs → Linked _≢_ (values rs)
distinct-neighbours {A} _≟_ s m = let (rx , _ , p) = from (machine-laid (changed _≟_) nothing s) m in linked-pre (prefix-values p) (start rx)
  where
    steps : ∀ b l rx → Linked _≢_ (b ∷ values (machineRows (changed _≟_) (just b , l) rx))
    steps b l []                 = [-]
    steps b l ((q , out a) ∷ rx) with b ≟ a
    ... | yes refl = steps b [] rx
    ... | no ne    = ne ∷ steps a [ a ] rx
    steps b l ((_ , end) ∷ rx)   = [-]
    steps b l ((_ , skip) ∷ rx)  = steps b l rx
    steps b l ((_ , pin _) ∷ rx) = steps b l rx

    start : ∀ {l} rx → Linked _≢_ (values (machineRows (changed _≟_) (nothing , l) rx))
    start []                 = []
    start ((q , out a) ∷ rx) = steps a [ a ] rx
    start ((_ , end) ∷ rx)   = []
    start ((_ , skip) ∷ rx)  = start rx
    start ((_ , pin _) ∷ rx) = start rx

pairwise-chains : ∀ {A} (s : Unbatched [] A) {rs} → Met (events (pairwise s)) rs → Linked (λ p q → proj₂ p ≡ proj₁ q) (values rs)
pairwise-chains {A} s m = let (rx , _ , p) = from (machine-laid paired nothing s) m in linked-pre (prefix-values p) (start rx)
  where
    Chain : A × A → A × A → Set
    Chain p q = proj₂ p ≡ proj₁ q

    steps : ∀ b c l rx → Linked Chain ((b , c) ∷ values (machineRows paired (just c , l) rx))
    steps b c l []                 = [-]
    steps b c l ((q , out a) ∷ rx) = refl ∷ steps c a [ (c , a) ] rx
    steps b c l ((_ , end) ∷ rx)   = [-]
    steps b c l ((_ , skip) ∷ rx)  = steps b c l rx
    steps b c l ((_ , pin _) ∷ rx) = steps b c l rx

    one : ∀ c l rx → Linked Chain (values (machineRows paired (just c , l) rx))
    one c l rx = Linked.tail (steps c c l rx)

    start : ∀ {l} rx → Linked Chain (values (machineRows paired (nothing , l) rx))
    start []                 = []
    start ((q , out a) ∷ rx) = one a [] rx
    start ((_ , end) ∷ rx)   = []
    start ((_ , skip) ∷ rx)  = start rx
    start ((_ , pin _) ∷ rx) = start rx

filter-holds : ∀ {A} (p : A → Bool) (s : Unbatched [] A) {rs} → Met (events (filter p s)) rs → All (λ a → T (p a)) (values rs)
filter-holds {A} p s m = let (rx , _ , pr) = from (spread-laid pick s) m in all-pre (prefix-values pr) (holds rx)
  where
    pick : A → List A
    pick a = if p a then a ∷ [] else []

    picked : ∀ a → All (λ a → T (p a)) (pick a)
    picked a with p a in eq
    ... | true  = subst T (sym eq) tt ∷ []
    ... | false = []

    holds : ∀ rx → All (λ a → T (p a)) (values (eachRows pick rx))
    holds []                 = []
    holds ((q , out a) ∷ rx) = subst (All _) (sym (lane-values q 0 (pick a) (eachRows pick rx))) (all-++ (picked a) (holds rx))
    holds ((_ , end) ∷ rx)   = []
    holds ((_ , skip) ∷ rx)  = holds rx
    holds ((_ , pin _) ∷ rx) = holds rx

length-pre : ∀ {A : Set} {xs ys : List A} → Prefix _≡_ xs ys → length xs ≤ length ys
length-pre []         = z≤n
length-pre (refl ∷ p) = s≤s (length-pre p)

take-bounds : ∀ {A} n (s : Unbatched [] A) {rs} → Met (events (take n s)) rs → length (values rs) ≤ n
take-bounds zero    s m = none m
  where
    none : ∀ {c rs} → Run (events (take zero s)) c rs → length (values rs) ≤ 0
    none []                                      = z≤n
    none (((((at-end , _) , _) , _) , _) ∷ run) = none run
take-bounds {A} (suc n) s m =
  let (rx , _ , p) = from (laid-∘ (eachRows-pre proj₂) (laid-∘ (takeRows-pre true keep) (scan-laid counting (0 , []) s) (takeWhile-laid true keep _)) (spread-laid proj₂ _)) m
  in ≤-trans (length-pre (prefix-values p)) (few 0 [] z≤n rx)
  where
    keep : ℕ × List A → Bool
    keep st = proj₁ st <ᵇ suc n

    few : ∀ i l → i ≤ n → ∀ rx → i + length (values (eachRows proj₂ (takeRows true keep (scanRows counting (i , l) rx)))) ≤ suc n
    few i l le []                 = subst (_≤ suc n) (sym (+-identityʳ i)) (m≤n⇒m≤1+n le)
    few i l le ((q , out a) ∷ rx) with suc i <ᵇ suc n in eq
    ... | true  = subst (_≤ suc n) (sym (+-suc i _)) (few (suc i) [ a ] (≤-pred (<ᵇ⇒< (suc i) (suc n) (subst T (sym eq) tt))) rx)
    ... | false = subst (_≤ suc n) (sym (trans (+-suc i 0) (cong suc (+-identityʳ i)))) (s≤s le)
    few i l le ((_ , end) ∷ rx)   = subst (_≤ suc n) (sym (+-identityʳ i)) (m≤n⇒m≤1+n le)
    few i l le ((_ , skip) ∷ rx)  = few i l le rx
    few i l le ((_ , pin _) ∷ rx) = few i l le rx

------------------------------------------------------------------------
-- Two programs are the same program

lane-heard : ∀ {Y : Set} q i (ys : List Y) rs → heard (laneRows q i ys ++ rs) ≡ L.map (λ y → tick q , out y) ys ++ heard rs
lane-heard q i []       rs = refl
lane-heard q i (y ∷ ys) rs =
  cong₂ _∷_ (cong (_, out y) (trans (effect-tick (q ⊕ [ ix 1 ]) _) (effect-tick q _))) (lane-heard q (suc i) ys rs)

mergeMap-of : ∀ {A B} (f : A → B) (s : Unbatched [] A) → mergeMap (λ a → of [ f a ]) s ≈ map f s
mergeMap-of {A} f s = laid-≈ (spread-laid (λ a → [ f a ]) s) (map-laid f s) (λ {rx} _ → same rx)
  where
    same : ∀ rx → heard (eachRows (λ a → [ f a ]) rx) ≡ heard (mapRows f rx)
    same []                 = refl
    same ((q , out a) ∷ rx) = trans (lane-heard q 0 [ f a ] _) (cong (_ ∷_) (same rx))
    same ((_ , end) ∷ rx)   = refl
    same ((_ , skip) ∷ rx)  = same rx
    same ((_ , pin _) ∷ rx) = same rx

filter-filter : ∀ {A} (p q : A → Bool) (s : Unbatched [] A) → filter q (filter p s) ≈ filter (λ a → p a ∧ q a) s
filter-filter {A} p q s = laid-≈ (laid-∘ (eachRows-pre (pick q)) (spread-laid (pick p) s) (spread-laid (pick q) _)) (spread-laid (pick (λ a → p a ∧ q a)) s) (λ {rx} _ → same rx)
  where
    pick : (A → Bool) → A → List A
    pick p a = if p a then a ∷ [] else []

    same : ∀ rx → heard (eachRows (pick q) (eachRows (pick p) rx)) ≡ heard (eachRows (pick (λ a → p a ∧ q a)) rx)
    same []                 = refl
    same ((k , out a) ∷ rx) with p a
    ... | false = same rx
    ... | true with q a
    ...   | false = same rx
    ...   | true  = trans (cong₂ _∷_ (cong (_, out a) t) (same rx)) (sym (lane-heard k 0 [ a ] (eachRows (pick (λ a → p a ∧ q a)) rx)))
      where
        t : tick (((((k ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ])) ≡ tick k
        t = trans (effect-tick ((k₁ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) _) (trans (effect-tick (k₁ ⊕ [ ix 0 ]) _) (trans (effect-tick k₁ _) (effect-tick k _)))
          where k₁ = k ⊕ [ ix 1 ]
    same ((_ , end) ∷ rx)   = refl
    same ((_ , skip) ∷ rx)  = same rx
    same ((_ , pin _) ∷ rx) = same rx

takeWhile-takeWhile : ∀ {A} i (p q : A → Bool) (s : Unbatched [] A) → takeWhile i q (takeWhile i p s) ≈ takeWhile i (λ a → p a ∧ q a) s
takeWhile-takeWhile {A} i p q s = laid-≈ (laid-∘ (takeRows-pre i q) (takeWhile-laid i p s) (takeWhile-laid i q _)) (takeWhile-laid i _ s) (λ {rx} _ → same rx)
  where
    cut-at : ∀ i k k′ (a : A) → tick k ≡ tick k′ → heard (cutRows i k a) ≡ heard (cutRows i k′ a)
    cut-at true  k k′ a t = cong₂ (λ x y → (x , out a) ∷ (y , end) ∷ []) (trans (effect-tick k _) (trans t (sym (effect-tick k′ _)))) (trans (effect-tick k _) (trans t (sym (effect-tick k′ _))))
    cut-at false k k′ a t = cong (λ y → (y , end) ∷ []) (trans (effect-tick k _) (trans t (sym (effect-tick k′ _))))

    cut-cut : ∀ i k a → heard (takeRows i q (cutRows i k a)) ≡ heard (cutRows i k a)
    cut-cut false k a = refl
    cut-cut true  k a with q a
    ... | true  = refl
    ... | false = cut-at true (k ⊕ [ ix 0 ]) k a (effect-tick k _)

    same : ∀ rx → heard (takeRows i q (takeRows i p rx)) ≡ heard (takeRows i (λ a → p a ∧ q a) rx)
    same []                 = refl
    same ((k , out a) ∷ rx) with p a
    ... | false = cut-cut i k a
    ... | true with q a
    ...   | true  = cong (_ ∷_) (same rx)
    ...   | false = refl
    same ((_ , end) ∷ rx)   = refl
    same ((_ , skip) ∷ rx)  = same rx
    same ((_ , pin _) ∷ rx) = same rx

------------------------------------------------------------------------
-- A pipeline of a list

-- Values shown in the subscribe frame, then the end.
data Flat {A : Set} : Rows A → List A → Set where
  done : ∀ {q} → tick q ≡ 0 → Flat ((q , end) ∷ []) []
  _∷_  : ∀ {q a rx xs} → tick q ≡ 0 → Flat rx xs → Flat ((q , out a) ∷ rx) (a ∷ xs)

flat-heard : ∀ {A} {rx ry : Rows A} {xs} → Flat rx xs → Flat ry xs → heard rx ≡ heard ry
flat-heard (done t) (done u) = cong (λ w → (w , end) ∷ []) (trans t (sym u))
flat-heard (t ∷ a)  (u ∷ b)  = cong₂ _∷_ (cong (_, _) (trans t (sym u))) (flat-heard a b)

pipeRows : ∀ {A B} → Pipeline A B → Rows A → Rows B
pipeRows done             rx = rx
pipeRows (mapᵖ f p)       rx = pipeRows p (mapRows f rx)
pipeRows (filterᵖ q p)    rx = pipeRows p (eachRows (λ a → if q a then a ∷ [] else []) rx)
pipeRows (scanᵖ f z p)    rx = pipeRows p (scanRows f z rx)
pipeRows (takeWhileᵖ q p) rx = pipeRows p (takeRows false q rx)

pipeRows-pre : ∀ {A B} (p : Pipeline A B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (pipeRows p xs) (pipeRows p ys)
pipeRows-pre done             pr = pr
pipeRows-pre (mapᵖ f p)       pr = pipeRows-pre p (mapRows-pre f pr)
pipeRows-pre (filterᵖ q p)    pr = pipeRows-pre p (eachRows-pre _ pr)
pipeRows-pre (scanᵖ f z p)    pr = pipeRows-pre p (scanRows-pre f z pr)
pipeRows-pre (takeWhileᵖ q p) pr = pipeRows-pre p (takeRows-pre false q pr)

pipe-laid : ∀ {A B} (p : Pipeline A B) (s : Unbatched [] A) → Laid s (piped p s) (pipeRows p)
pipe-laid done             s = laid-id s
pipe-laid (mapᵖ f p)       s = laid-∘ (pipeRows-pre p) (map-laid f s) (pipe-laid p _)
pipe-laid (filterᵖ q p)    s = laid-∘ (pipeRows-pre p) (spread-laid _ s) (pipe-laid p _)
pipe-laid (scanᵖ f z p)    s = laid-∘ (pipeRows-pre p) (scan-laid f z s) (pipe-laid p _)
pipe-laid (takeWhileᵖ q p) s = laid-∘ (pipeRows-pre p) (takeWhile-laid false q s) (pipe-laid p _)

pipe-flat : ∀ {A B} (p : Pipeline A B) {rx xs} → Flat rx xs → Flat (pipeRows p rx) (listed p xs)
pipe-flat done             h = h
pipe-flat (mapᵖ f p)       h = pipe-flat p (go h)
  where
    go : ∀ {rx xs} → Flat rx xs → Flat (mapRows f rx) (L.map f xs)
    go (done t) = done t
    go (t ∷ h)  = t ∷ go h
pipe-flat (filterᵖ q p)    h = pipe-flat p (go h)
  where
    go : ∀ {rx xs} → Flat rx xs → Flat (eachRows (λ a → if q a then a ∷ [] else []) rx) (filterᵇ q xs)
    go (done t) = done t
    go (_∷_ {q = k} {a} t h) with q a
    ... | true  = trans (effect-tick (k ⊕ [ ix 1 ]) _) (trans (effect-tick k _) t) ∷ go h
    ... | false = go h
pipe-flat (scanᵖ f z p)    h = pipe-flat p (go z h)
  where
    go : ∀ z {rx xs} → Flat rx xs → Flat (scanRows f z rx) (tail (scanl⁺ f z xs))
    go z (done t) = done t
    go z (t ∷ h)  = t ∷ go (f z _) h
pipe-flat (takeWhileᵖ q p) h = pipe-flat p (go h)
  where
    go : ∀ {rx xs} → Flat rx xs → Flat (takeRows false q rx) (takeWhileᵇ q xs)
    go (done t) = done t
    go (_∷_ {q = k} {a} t h) with q a
    ... | true  = t ∷ go h
    ... | false = done (trans (effect-tick k _) t)

-- What a subscriber to `of xs` meets, all of it.
ofRows : ∀ {A : Set} → ℕ → List A → Rows A
ofRows i []       = (root ⊕ [ last ] , end) ∷ []
ofRows i (x ∷ xs) = (root ⊕ [ ix i ] , out x) ∷ ofRows (suc i) xs

of-flat : ∀ {A : Set} i (xs : List A) → Flat (ofRows i xs) xs
of-flat i []       = done refl
of-flat i (x ∷ xs) = refl ∷ of-flat (suc i) xs

of-ends : ∀ {A : Set} i (xs : List A) → Ends (ofRows i xs)
of-ends i []       = here refl
of-ends i (x ∷ xs) = there (of-ends (suc i) xs)

module _ {A : Set} (all : List A) where
  private
    E = events (of all)

    later : ∀ i (xs : List A) {k e} → InE (ofᴱ root (suc i) xs) k e → (root ⊕ [ ix i ]) ≺ k
    later i xs y with of-idx root (suc i) xs y
    ... | inj₁ (j , le , refl) = to≺ (root ⊕ [ ix i ]) (root ⊕ [ ix j ]) (<ᵖ-part root {ix i} {ix j} [] [] (ix-< le))
    ... | inj₂ refl            = tt

    go : ∀ {c} i (xs : List A) → (∀ {k e} → InE (ofᴱ root i xs) k e → InE (ofᴱ root 0 all) k e)
       → (∀ {k e} → E k e → After c k → InE (ofᴱ root i xs) k e) → (∀ {k e} → InE (ofᴱ root i xs) k e → After c k) → Run E c (ofRows i xs)
    go {c} i []       emb cov aft = (seen-at (plain (of all)) (emb at-end , of-reach root 0 all {root ⊕ [ last ]} {end}) tt , tt , aft at-end , least) ∷ []
      where
        least : ∀ {k e} → E k e → Visible e → After c k → (root ⊕ [ last ]) ≼ k
        least y _ ak with cov y ak
        ... | at-end = λ ()
    go {c} i (x ∷ xs) emb cov aft = (seen-at (plain (of all)) (emb at-out , of-reach root 0 all {root ⊕ [ ix i ]} {out x}) tt , tt , aft at-out , least) ∷ go (suc i) xs (λ y → emb (on-out y)) cov′ (later i xs)
      where
        q = root ⊕ [ ix i ]
        least : ∀ {k e} → E k e → Visible e → After c k → q ≼ k
        least {k} y _ ak with cov y ak
        ... | at-out    = ≼-refl {q}
        ... | on-out y′ = ≺→≼ {q} {k} (later i xs y′)
        cov′ : ∀ {k e} → E k e → q ≺ k → InE (ofᴱ root (suc i) xs) k e
        cov′ y lt with cov y (after-≺ c (aft at-out) lt)
        ... | at-out    = ⊥-elim (≺-irrefl {q} lt)
        ... | on-out y′ = y′

  of-run : Met E (ofRows 0 all)
  of-run = go 0 all (λ y → y) (λ y _ → proj₁ y) (λ _ → tt)

  of-most : ∀ {rs} → Met E rs → Prefix _≡_ rs (ofRows 0 all)
  of-most m with run-det (λ x _ x′ _ → at-func (plain (of all)) x x′) m of-run
  ... | inj₁ p = p
  ... | inj₂ p = subst (λ w → Prefix _≡_ w (ofRows 0 all)) (prefix-end m p (of-ends 0 all)) (prefix-refl _)

-- Two programs whose whole runs tell the same are one.
whole-⊑ : ∀ {A} {s t : Unbatched [] A} {rs₀ rt₀} → (∀ {rs} → Met (events s) rs → Prefix _≡_ rs rs₀) → Met (events t) rt₀ → heard rs₀ ≡ heard rt₀ → s ⊑ t
whole-⊑ most run eq m = let (ws , q , eq′) = pre-map _ _ (most m) eq in ws , begins q run , eq′

pipeline-of : ∀ {A B} (p : Pipeline A B) (xs : List A) → piped p (of xs) ≈ of (listed p xs)
pipeline-of p xs =
  whole-⊑ {s = piped p (of xs)} {of (listed p xs)} (λ m → let (rx , mx , pr) = from laid m in prefix-trans pr (pipeRows-pre p (of-most xs mx))) (of-run (listed p xs)) same ,
  whole-⊑ {s = of (listed p xs)} {piped p (of xs)} (of-most (listed p xs)) (onto laid (of-run xs)) (sym same)
  where
    laid = pipe-laid p (of xs)
    same : heard (pipeRows p (ofRows 0 xs)) ≡ heard (ofRows 0 (listed p xs))
    same = flat-heard (pipe-flat p (of-flat 0 xs)) (of-flat 0 (listed p xs))

------------------------------------------------------------------------
-- Glitch-freedom

-- The beginning of a map's rows is a beginning's.
mapRows-cut : ∀ {A B : Set} (f : A → B) {rs} rx → Prefix _≡_ rs (mapRows f rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × outs rs ≡ L.map (λ r → proj₁ r , f (proj₂ r)) (outs rx′)
mapRows-cut f []                 []         = [] , [] , refl
mapRows-cut f ((q , out a) ∷ rx) []         = [] , [] , refl
mapRows-cut f ((q , end) ∷ rx)   []         = [] , [] , refl
mapRows-cut f ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , out a) ∷ rx′ , refl ∷ p′ , cong (_ ∷_) eq
mapRows-cut f ((q , end) ∷ rx)   (refl ∷ []) = (q , end) ∷ [] , refl ∷ [] , refl
mapRows-cut f ((q , skip) ∷ rx)  p          = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , skip) ∷ rx′ , refl ∷ p′ , eq
mapRows-cut f ((q , pin r) ∷ rx) p          = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , pin r) ∷ rx′ , refl ∷ p′ , eq

map-instants : ∀ {A B} (f : A → B) (s : Unbatched [] A) {rs} → Met (events (map f s)) rs
  → Σ _ λ rs′ → Met (events s) rs′ × outs rs ≡ L.map (λ r → proj₁ r , f (proj₂ r)) (outs rs′)
map-instants f s m = let (rx , mx , p) = from (map-laid f s) m ; (rx′ , p′ , eq) = mapRows-cut f rx p in rx′ , begins p′ mx , eq

scanRows-cut : ∀ {A B : Set} (f : B → A → B) z {rs} rx → Prefix _≡_ rs (scanRows f z rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × L.map proj₁ (outs rs) ≡ L.map proj₁ (outs rx′)
scanRows-cut f z []                 []         = [] , [] , refl
scanRows-cut f z ((q , out a) ∷ rx) []         = [] , [] , refl
scanRows-cut f z ((q , end) ∷ rx)   []         = [] , [] , refl
scanRows-cut f z ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = scanRows-cut f (f z a) rx p in (q , out a) ∷ rx′ , refl ∷ p′ , cong (q ∷_) eq
scanRows-cut f z ((q , end) ∷ rx)   (refl ∷ []) = (q , end) ∷ [] , refl ∷ [] , refl
scanRows-cut f z ((q , skip) ∷ rx)  p          = let (rx′ , p′ , eq) = scanRows-cut f z rx p in (q , skip) ∷ rx′ , refl ∷ p′ , eq
scanRows-cut f z ((q , pin r) ∷ rx) p          = let (rx′ , p′ , eq) = scanRows-cut f z rx p in (q , pin r) ∷ rx′ , refl ∷ p′ , eq

scan-instants : ∀ {A B} (f : B → A → B) z (s : Unbatched [] A) {rs} → Met (events (scan f z s)) rs
  → Σ _ λ rs′ → Met (events s) rs′ × L.map proj₁ (outs rs) ≡ L.map proj₁ (outs rs′)
scan-instants f z s m = let (rx , mx , p) = from (scan-laid f z s) m ; (rx′ , p′ , eq) = scanRows-cut f z rx p in rx′ , begins p′ mx , eq

-- Each row at its instant.
at-instant : ∀ {A : Set} → List (Pos × A) → List (Instant × A)
at-instant = L.map (λ r → instantOf (proj₁ r) , proj₂ r)

outs-pre : ∀ {A : Set} {xs ys : Rows A} → Prefix _≡_ xs ys → Prefix _≡_ (outs xs) (outs ys)
outs-pre []                          = []
outs-pre (_∷_ {a = _ , out _} refl p) = refl ∷ outs-pre p
outs-pre (_∷_ {a = _ , skip}  refl p) = outs-pre p
outs-pre (_∷_ {a = _ , end}   refl p) = outs-pre p
outs-pre (_∷_ {a = _ , pin _} refl p) = outs-pre p

pre-⊆ : ∀ {A B : Set} (f : A → B) {xs ys zs} → Prefix _≡_ xs ys → L.map f ys ⊆ zs → L.map f xs ⊆ zs
pre-⊆ f {zs = zs} [] _ = minimum zs
pre-⊆ f (refl ∷ p) (eq ∷ h)  = eq ∷ pre-⊆ f p h
pre-⊆ f (refl ∷ p) (z ∷ʳ h)  = z ∷ʳ pre-⊆ f (refl ∷ p) h

filter-instants : ∀ {A} (p : A → Bool) (s : Unbatched [] A) {rs} → Met (events (filter p s)) rs
  → Σ _ λ rs′ → Met (events s) rs′
      × L.map (λ r → instantOf (proj₁ r) , proj₂ r) (outs rs) ⊆ L.map (λ r → instantOf (proj₁ r) , proj₂ r) (outs rs′)
filter-instants {A} p s m = let (rx , mx , pr) = from (spread-laid pick s) m in rx , mx , pre-⊆ _ (outs-pre pr) (among rx)
  where
    pick : A → List A
    pick a = if p a then a ∷ [] else []

    under : ∀ q ys zs → instantOf ((q ⊕ ys) ⊕ zs) ≡ instantOf q
    under (_ ∙ _) _ _ = refl

    among : ∀ rx → at-instant (outs (eachRows pick rx)) ⊆ at-instant (outs rx)
    among []                 = []
    among ((q , out a) ∷ rx) with p a
    ... | true  = cong (_, a) (under q _ _) ∷ among rx
    ... | false = _ ∷ʳ among rx
    among ((_ , end) ∷ rx)   = minimum _
    among ((_ , skip) ∷ rx)  = among rx
    among ((_ , pin _) ∷ rx) = among rx

------------------------------------------------------------------------
-- Subscriptions

end-stops : ∀ {A} (s : Unbatched [] A) {c k e} → events s c end → events s k e → Unpinned e → k ≼ c
end-stops s y x u lt with InvAt.quiet (inv-at (plain s)) y x lt
... | _ , refl , _ = u
