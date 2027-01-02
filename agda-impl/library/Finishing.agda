{-# OPTIONS --safe --guardedness #-}

-- WHAT A COMPLETED RUN SHOWED: its values, with and without their ticks,
-- for a program alone, a literal list, a `map` and a `takeWhile`; and the
-- values of several lanes one after another (`Lanes`).
module library.Finishing where

import Data.List as L
import Data.List.Relation.Unary.All.Properties as All
import Data.Sum as Sum
open import adequacy.Simulated using () renaming (cursor to simulated)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; concat; filterᵇ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; map-∘; ∷-injective; ∷ʳ-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there; Any)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; map-out; map-skip; map-pin; map-end)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Read using (Run; []; _∷_)
open import library.Layers using (run-past-end; run-has; run-row; snoc-view; seen-at; prefix-end; prefix-values)
open import library.Stamps using (Met; outs; values; Ends; outs-++)
open import library.Programs using (steady; events; Unbatched; plain)
open import library.SameList using (ends-snoc; in-outs; Over; at)
open import library.LayoutRows using (Rows)
open import library.LaidOut using (begins; map-laid; mapRows; takeRows; takeWhile-laid)
open import library.Merged using (val-end)
open import library.Runs using (Finishes; Live; timed)
open import Data.Bool using (Bool; true; false; T)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Tree using (of; map; takeWhile)
open import adequacy.Complete using (reach)
open import library.Prefixes using (prefix-ext; prefix-++)
open import library.LaidOut using (from; onto)
open import library.PrefixRows using (ofRows; of-run; of-most)
open import library.Stepped using (instantly; ofRows-timed; through)

------------------------------------------------------------------------
-- A completed program's values

values-timed : ∀ {A : Set} (rs : Rows A) → values rs ≡ L.map proj₂ (timed rs)
values-timed rs = map-∘ (outs rs)

-- What completes, completes at some tick.
finished : ∀ {A} (s : Unbatched steady [] A) {vs} → Finishes s vs → Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ vs
finished s (rs , m , e , refl) = go rs (ends-split m e) m
  where
    ends-split : ∀ {t : EmissionSet _} {c rs} → Run t c rs → Ends rs → Σ _ λ ys → Σ _ λ k → rs ≡ ys ++ [ (k , end) ]
    ends-split (_∷_ {q = q} {e = end} (((x , _) , _) , _) run) (here refl) with run-past-end x run
    ... | refl = [] , q , refl
    ends-split (_∷_ {q = q} {e} _ run) (there i) = let (ys , k , eq) = ends-split run i in (q , e) ∷ ys , k , cong (_ ∷_) eq

    go : ∀ rs → (Σ _ λ ys → Σ _ λ k → rs ≡ ys ++ [ (k , end) ]) → Met (events s) rs → Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ values rs
    go rs (ys , k , refl) m = _ , _ , (ys , k , m , refl , refl) , sym (values-timed rs)

over-finishes : ∀ {A} (s : Unbatched steady [] A) {ws d} → Over s ws d → Finishes s (L.map proj₂ ws)
over-finishes s (rs , c , m , refl , _) = _ , m , ends-snoc rs , values-timed (rs ++ [ (c , end) ])

-- A run that completes has met every value.
all-met : ∀ {A H p} {t : EmissionSet A} → InvAt H p t → ∀ {rs} → Met t rs → Ends rs → ∀ {q a} → t q (out a) → (q , a) ∈ outs rs
all-met I {rs} m e {q} x = go (ended rs e)
  where
    ended : ∀ rs → Ends rs → Σ Pos λ c → (c , end) ∈ rs
    ended (_ ∷ _)  (here refl) = _ , here refl
    ended (_ ∷ rs) (there i)   = let (c , j) = ended rs i in c , there j

    go : (Σ Pos λ c → (c , end) ∈ rs) → _
    go (c , i) = in-outs (run-has (InvAt.func I) m x tt tt (≺→≼ {q} {c} (val-end I x (proj₁ (run-row m i)))) i)

-- A run up to any of its values.
upto : ∀ {A} (s : Unbatched steady [] A) {rs} xs {ys} → Met (events s) rs → values rs ≡ xs ++ ys → Σ _ λ rs′ → Met (events s) rs′ × values rs′ ≡ xs
upto s {rs} xs m eq = let (rs′ , p , eq′) = go rs xs eq in rs′ , begins p m , eq′
  where
    go : ∀ rs xs {ys} → values rs ≡ xs ++ ys → Σ _ λ rs′ → Prefix _≡_ rs′ rs × values rs′ ≡ xs
    go rs               []       _  = [] , [] , refl
    go ((q , out a) ∷ rs) (x ∷ xs) eq = let (rs′ , p , eq′) = go rs xs (proj₂ (∷-injective eq)) in _ ∷ rs′ , refl ∷ p , cong₂ _∷_ (proj₁ (∷-injective eq)) eq′
    go ((q , skip) ∷ rs)  (x ∷ xs) eq = let (rs′ , p , eq′) = go rs (x ∷ xs) eq in _ ∷ rs′ , refl ∷ p , eq′
    go ((q , pin _) ∷ rs) (x ∷ xs) eq = let (rs′ , p , eq′) = go rs (x ∷ xs) eq in _ ∷ rs′ , refl ∷ p , eq′
    go ((q , end) ∷ rs)   (x ∷ xs) eq = let (rs′ , p , eq′) = go rs (x ∷ xs) eq in _ ∷ rs′ , refl ∷ p , eq′

------------------------------------------------------------------------
-- The lanes of some values, each to its end

data Lanes {A B : Set} (f : A → Unbatched steady [] B) : List A → List B → Set where
  []  : Lanes f [] []
  _∷_ : ∀ {a as vs ws} → Finishes (f a) vs → Lanes f as ws → Lanes f (a ∷ as) (vs ++ ws)

module _ {A B : Set} {f : A → Unbatched steady [] B} where
  lanes-++ : ∀ {as bs vs ws} → Lanes f as vs → Lanes f bs ws → Lanes f (as ++ bs) (vs ++ ws)
  lanes-++ []       ms = ms
  lanes-++ {ws = ws} (_∷_ {vs = vs} {us} l ls) ms = subst (Lanes f _) (sym (++-assoc vs us ws)) (l ∷ lanes-++ ls ms)

  lanes-split : ∀ as {bs vs} → Lanes f (as ++ bs) vs → Σ _ λ us → Σ _ λ ws → Lanes f as us × Lanes f bs ws × vs ≡ us ++ ws
  lanes-split []       ls       = [] , _ , [] , ls , refl
  lanes-split (_ ∷ as) (_∷_ {vs = vs} l ls) = let (us , ws , p , q , eq) = lanes-split as ls in
    vs ++ us , ws , l ∷ p , q , trans (cong (vs ++_) eq) (sym (++-assoc vs us ws))

  one : ∀ {a vs} → Lanes f [ a ] vs → Finishes (f a) vs
  one {a} (_∷_ {vs = vs} l []) = subst (Finishes (f a)) (sym (++-identityʳ vs)) l

  -- The lane that showed the last of the values.
  last-lane : ∀ {as us} bs {b} → Lanes f as us → us ≡ bs ∷ʳ b
    → Σ _ λ as₁ → Σ A λ a → Σ _ λ as₂ → Σ _ λ bs₁ → Σ _ λ ws → as ≡ as₁ ++ a ∷ as₂ × Lanes f as₁ bs₁ × Finishes (f a) (ws ∷ʳ b) × bs ≡ bs₁ ++ ws
  last-lane []      [] ()
  last-lane (_ ∷ _) [] ()
  last-lane bs {b} (_∷_ {a} {as} {vs} {us} l ls) eq = go (snoc-view us) ls eq
    where
      go : ∀ {us} → us ≡ [] ⊎ (Σ _ λ zs → Σ _ λ z → us ≡ zs ++ [ z ]) → Lanes f as us → vs ++ us ≡ bs ∷ʳ b
         → Σ _ λ as₁ → Σ A λ a′ → Σ _ λ as₂ → Σ _ λ bs₁ → Σ _ λ ws → a ∷ as ≡ as₁ ++ a′ ∷ as₂ × Lanes f as₁ bs₁ × Finishes (f a′) (ws ∷ʳ b) × bs ≡ bs₁ ++ ws
      go (inj₁ refl) ls eq = [] , a , as , [] , bs , refl , [] , subst (Finishes (f a)) (trans (sym (++-identityʳ vs)) eq) l , refl
      go (inj₂ (zs , z , refl)) ls eq with ∷ʳ-injective (vs ++ zs) bs (trans (++-assoc vs zs [ z ]) eq)
      ... | refl , refl = let (as₁ , a′ , as₂ , bs₁ , ws , e , ls₁ , l′ , e′) = last-lane zs ls refl in
        a ∷ as₁ , a′ , as₂ , vs ++ bs₁ , ws , cong (a ∷_) e , l ∷ ls₁ , l′ , trans (cong (vs ++_) e′) (sym (++-assoc vs bs₁ ws))

timed-++ : ∀ {A : Set} (rs ss : Rows A) → timed (rs ++ ss) ≡ timed rs ++ timed ss
timed-++ rs ss = trans (cong at (outs-++ rs ss)) (map-++ _ (outs rs) (outs ss))

of-timed : ∀ {A} (xs : List A) {rx} → Met (events {steady} (of xs)) rx → Σ (List (ℕ × A)) λ ws → instantly xs ≡ timed rx ++ ws × (Ends rx → timed rx ≡ instantly xs)
of-timed xs {rx} m = begun (prefix-ext most)
  where
    most = of-most xs m

    begun : (Σ _ λ ws → ofRows 0 xs ≡ rx ++ ws) → Σ _ λ ws → instantly xs ≡ timed rx ++ ws × (Ends rx → timed rx ≡ instantly xs)
    begun (ws , eq) = timed ws , trans (sym (ofRows-timed 0 xs)) (trans (cong timed eq) (timed-++ rx ws)) ,
      λ e → trans (cong timed (prefix-end (of-run xs) most e)) (ofRows-timed 0 xs)

of-values : ∀ {A} (xs : List A) {rx} → Met (events {steady} (of xs)) rx → Σ (List A) λ ws → xs ≡ values rx ++ ws × (Ends rx → values rx ≡ xs)
of-values xs {rx} m = let (ws , eq , full) = of-timed xs m in
  L.map proj₂ ws , trans (sym (bare xs)) (trans (cong (L.map proj₂) eq) (trans (map-++ proj₂ (timed rx) ws) (cong (_++ L.map proj₂ ws) (sym (values-timed rx))))) ,
  λ e → trans (values-timed rx) (trans (cong (L.map proj₂) (full e)) (bare xs))
  where
    bare : ∀ {X : Set} (xs : List X) → L.map proj₂ (instantly xs) ≡ xs
    bare []       = refl
    bare (x ∷ xs) = cong (x ∷_) (bare xs)

module _ {A B : Set} (f : A → B) where
  -- A value put through, at its tick.
  apply : ℕ × A → ℕ × B
  apply r = proj₁ r , f (proj₂ r)

  mapRows-timed : ∀ {t : EmissionSet A} {c rx} → Run t c rx → timed (mapRows f rx) ≡ L.map apply (timed rx)
  mapRows-timed []                                          = refl
  mapRows-timed (_∷_ {e = out _} _ run)                     = cong (_ ∷_) (mapRows-timed run)
  mapRows-timed (_∷_ {e = skip} _ run)                      = mapRows-timed run
  mapRows-timed (_∷_ {e = pin _} _ run)                     = mapRows-timed run
  mapRows-timed (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  applied : ∀ ts → L.map proj₂ (L.map apply ts) ≡ L.map f (L.map proj₂ ts)
  applied ts = trans (sym (map-∘ ts)) (map-∘ ts)

  mapRows-values : ∀ {t : EmissionSet A} {c rx} → Run t c rx → values (mapRows f rx) ≡ L.map f (values rx)
  mapRows-values {rx = rx} run = trans (values-timed (mapRows f rx)) (trans (cong (L.map proj₂) (mapRows-timed run)) (trans (applied (timed rx)) (cong (L.map f) (sym (values-timed rx)))))

  mapRows-ends : ∀ rx → Ends (mapRows f rx) → Ends rx
  mapRows-ends ((_ , out _) ∷ rx) (here ())
  mapRows-ends ((_ , out _) ∷ rx) (there i) = there (mapRows-ends rx i)
  mapRows-ends ((_ , end) ∷ rx)   _         = here refl
  mapRows-ends ((_ , skip) ∷ rx)  i         = there (mapRows-ends rx i)
  mapRows-ends ((_ , pin _) ∷ rx) i         = there (mapRows-ends rx i)

  -- What begins a layout is the layout of a beginning.
  mapRows-begun : ∀ rx {rs} → Prefix _≡_ rs (mapRows f rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′
  mapRows-begun []                 []         = [] , [] , refl
  mapRows-begun ((q , out a) ∷ rx) []         = [] , [] , refl
  mapRows-begun ((q , end) ∷ rx)   []         = [] , [] , refl
  mapRows-begun ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , cong (_ ∷_) eq
  mapRows-begun ((q , end) ∷ rx)   (refl ∷ []) = [ (q , end) ] , refl ∷ [] , refl
  mapRows-begun ((q , skip) ∷ rx)  p = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , eq
  mapRows-begun ((q , pin _) ∷ rx) p = let (rx′ , p′ , eq) = mapRows-begun rx p in _ ∷ rx′ , refl ∷ p′ , eq

  map-read : ∀ (s : Unbatched steady [] A) {rs} → Met (events (map f s)) rs → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
  map-read s m = laid (from (map-laid f s) m)
    where
      laid : ∀ {rs} → (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (mapRows f rx)) → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
      laid (rx , mx , p) = short (mapRows-begun rx p)
        where
          short : ∀ {rs} → (Σ _ λ rx′ → Prefix _≡_ rx′ rx × rs ≡ mapRows f rx′) → Σ _ λ rx → Met (events s) rx × timed rs ≡ L.map apply (timed rx) × (Ends rs → Ends rx)
          short (rx′ , p′ , refl) = rx′ , begins p′ mx , mapRows-timed (begins p′ mx) , mapRows-ends rx′

concat-pre : ∀ {A : Set} {xs ys : List (List A)} → Prefix _≡_ xs ys → Prefix _≡_ (concat xs) (concat ys)
concat-pre []         = []
concat-pre {xs = x ∷ _} (refl ∷ p) = prefix-++ x (concat-pre p)

live-map : ∀ {A B} (f : A → B) (s : Unbatched steady [] A) → Live s → Live (map f s)
live-map f s lv T = let (ks , h) = lv T in ks , λ { (map-out x , _) → h x ; (map-skip x , _) → h x ; (map-pin x , _) → h x ; (map-end x , _) → h x }

map-finishes : ∀ {A B} (f : A → B) (s : Unbatched steady [] A) {vs} → Finishes s vs → Finishes (map f s) (L.map f vs)
map-finishes f s (rs , m , e , refl) = _ , onto (map-laid f s) m , ended rs e , mapRows-values f m
  where
    ended : ∀ rx → Ends rx → Ends (mapRows f rx)
    ended ((_ , end) ∷ _)    _         = here refl
    ended ((_ , out _) ∷ rx) (there e) = there (ended rx e)
    ended ((_ , skip) ∷ rx)  (there e) = ended rx e
    ended ((_ , pin _) ∷ rx) (there e) = ended rx e

module _ {A : Set} (p : A → Bool) where
  takeRows-values : ∀ {t : EmissionSet A} {c rx} → Run t c rx → values (takeRows true p rx) ≡ through p (values rx)
  takeRows-values []                        = refl
  takeRows-values (_∷_ {e = out a} _ run) with p a
  ... | true  = cong (a ∷_) (takeRows-values run)
  ... | false = refl
  takeRows-values (_∷_ {e = skip} _ run)    = takeRows-values run
  takeRows-values (_∷_ {e = pin _} _ run)   = takeRows-values run
  takeRows-values (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  Halted : Rows A → Set
  Halted rx = Ends rx ⊎ Any (λ a → p a ≡ false) (values rx)

  takeRows-ends : ∀ rx → Ends (takeRows true p rx) → Halted rx
  takeRows-ends ((q , out a) ∷ rx) i with p a in eq
  ... | false = inj₂ (here eq)
  takeRows-ends ((q , out a) ∷ rx) (there i) | true = Sum.map there there (takeRows-ends rx i)
  takeRows-ends ((q , end) ∷ rx)   _ = inj₁ (here refl)
  takeRows-ends ((q , skip) ∷ rx)  i = Sum.map₁ there (takeRows-ends rx i)
  takeRows-ends ((q , pin _) ∷ rx) i = Sum.map₁ there (takeRows-ends rx i)

  through-read : ∀ (s : Unbatched steady [] A) {rs} → Met (events (takeWhile true p s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (through p (values rx)) × (Ends rs → Halted rx × values rs ≡ through p (values rx))
  through-read s {rs} m = laid (from (takeWhile-laid true p s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (takeRows true p rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (through p (values rx)) × (Ends rs → Halted rx × values rs ≡ through p (values rx))
      laid (rx , mx , q) = rx , mx , subst (Prefix _≡_ (values rs)) (takeRows-values mx) (prefix-values q) , ended
        where
          ended : Ends rs → Halted rx × values rs ≡ through p (values rx)
          ended e = takeRows-ends rx (subst Ends eq e) , trans (cong values eq) (takeRows-values mx)
            where eq = prefix-end (onto (takeWhile-laid true p s) mx) q e

filter-map : ∀ {X : Set} {p : X → Bool} (xs : List (ℕ × X)) → L.map proj₂ (filterᵇ (λ r → p (proj₂ r)) xs) ≡ filterᵇ p (L.map proj₂ xs)
filter-map []                       = refl
filter-map {p = p} ((_ , x) ∷ xs) with p x
... | true  = cong (x ∷_) (filter-map xs)
... | false = filter-map xs

-- A value shown is in a run.
shown-in : ∀ {A} (t : Unbatched steady [] A) {q a} → events t q (out a) → Σ _ λ rs → Met (events t) rs × a ∈ values rs
shown-in t {q} {a} x = let (rx , m) = reach (plain t) (simulated (plain t)) [] (seen-at (plain t) x tt) tt tt in
  rx ++ [ (q , out a) ] , m , ∈-map⁺ proj₂ (in-outs (∈-++⁺ʳ rx (here refl)))
