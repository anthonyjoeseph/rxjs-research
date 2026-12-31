{-# OPTIONS --safe --guardedness #-}

-- LANES IN TURN, by their values alone.  A run of a `concatMap` is some
-- values' programs, each to its end, and one more's so far; so nesting one
-- in another either way shows the same values.
module composite.proof.flatMap.Turns where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; map-∘; ∷-injective; ∷ʳ-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; _⊔_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet)
open import denotation.Laws.Modulus using (≺→≼)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Read using (Run; []; _∷_)
open import sobs.proof.common.Layers using (run-past-end; run-has; run-row; snoc-view)
open import library.Stamps using (Met; outs; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched)
open import composite.proof.common.Chain using (ends-snoc; in-outs; later; Over; module Chain)
open import composite.proof.common.Layout using (Rows; begins)
import composite.proof.common.Onto as Onto
open import composite.proof.common.Merged using (val-end)
open import composite.implementation.Operators using (concatMap)
open import composite.proof.Runs using (Finishes; Live; timed)
open import composite.proof.Shapes using (SameValues)

------------------------------------------------------------------------
-- A completed program's values

values-timed : ∀ {A : Set} (rs : Rows A) → values rs ≡ L.map proj₂ (timed rs)
values-timed rs = map-∘ (outs rs)

-- What completes, completes at some tick.
finished : ∀ {A} (s : Unbatched [] A) {vs} → Finishes s vs → Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ vs
finished s (rs , m , e , refl) = go rs (ends-split m e) m
  where
    ends-split : ∀ {t : EmissionSet _} {c rs} → Run t c rs → Ends rs → Σ _ λ ys → Σ _ λ k → rs ≡ ys ++ [ (k , end) ]
    ends-split (_∷_ {q = q} {e = end} (((x , _) , _) , _) run) (here refl) with run-past-end x run
    ... | refl = [] , q , refl
    ends-split (_∷_ {q = q} {e} _ run) (there i) = let (ys , k , eq) = ends-split run i in (q , e) ∷ ys , k , cong (_ ∷_) eq

    go : ∀ rs → (Σ _ λ ys → Σ _ λ k → rs ≡ ys ++ [ (k , end) ]) → Met (events s) rs → Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ values rs
    go rs (ys , k , refl) m = _ , _ , (ys , k , m , refl , refl) , sym (values-timed rs)

over-finishes : ∀ {A} (s : Unbatched [] A) {ws d} → Over s ws d → Finishes s (L.map proj₂ ws)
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
upto : ∀ {A} (s : Unbatched [] A) {rs} xs {ys} → Met (events s) rs → values rs ≡ xs ++ ys → Σ _ λ rs′ → Met (events s) rs′ × values rs′ ≡ xs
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

data Lanes {A B : Set} (f : A → Unbatched [] B) : List A → List B → Set where
  []  : Lanes f [] []
  _∷_ : ∀ {a as vs ws} → Finishes (f a) vs → Lanes f as ws → Lanes f (a ∷ as) (vs ++ ws)

module _ {A B : Set} {f : A → Unbatched [] B} where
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

------------------------------------------------------------------------
-- A `concatMap`'s runs

module _ {A B : Set} (f : A → Unbatched [] B) (s : Unbatched [] A) where
  open Chain f s using (Parts; []; _∷_; Reads; none; within; whole; chain)

  data Turns (rs : Rows B) : Set where
    none   : rs ≡ [] → Turns rs
    within : ∀ {rx as a bs r} → ¬ Ends rs → Met (events s) rx → values rx ≡ as ∷ʳ a → Lanes f as bs → Met (events (f a)) r → values rs ≡ bs ++ values r → Turns rs
    whole  : ∀ {as} → Finishes s as → Lanes f as (values rs) → Turns rs

  private
    bare : ∀ {X : Set} u (vs : List (ℕ × X)) → L.map proj₂ (later u vs) ≡ L.map proj₂ vs
    bare u vs = sym (map-∘ vs)

    parts-lanes : ∀ {u as bs w} → Parts u as bs w → Lanes f (L.map proj₂ as) (L.map proj₂ bs)
    parts-lanes [] = []
    parts-lanes (_∷_ {u} {t = t} {a} {vs = vs} {bs} p ps) =
      subst (Lanes f _) (sym (trans (map-++ proj₂ (later (u ⊔ t) vs) bs) (cong (_++ L.map proj₂ bs) (bare (u ⊔ t) vs)))) (over-finishes (f a) p ∷ parts-lanes ps)

    lanes-parts : ∀ u as {vs} → Lanes f (L.map proj₂ as) vs → Σ _ λ bs → Σ ℕ λ w → Parts u as bs w × L.map proj₂ bs ≡ vs
    lanes-parts u []             []                   = [] , u , [] , refl
    lanes-parts u ((t , a) ∷ as) (_∷_ {ws = ws} l ls) = go (finished (f a) l)
      where
        go : ∀ {vs} → (Σ _ λ xs → Σ ℕ λ d → Over (f a) xs d × L.map proj₂ xs ≡ vs) → Σ _ λ bs → Σ ℕ λ w → Parts u ((t , a) ∷ as) bs w × L.map proj₂ bs ≡ vs ++ ws
        go (xs , d , p , refl) = let (bs , w , ps , eq) = lanes-parts ((u ⊔ t) + d) as ls in
          _ , w , p ∷ ps , trans (map-++ proj₂ (later (u ⊔ t) xs) bs) (cong₂ _++_ (bare (u ⊔ t) xs) eq)

    last-timed : ∀ {rx : Rows A} {as a} → values rx ≡ as ∷ʳ a → Σ _ λ ts → Σ ℕ λ t → timed rx ≡ ts ∷ʳ (t , a) × L.map proj₂ ts ≡ as
    last-timed {rx} eq = go (Onto.unsnoc proj₂ (timed rx) (trans (sym (values-timed rx)) eq))
      where
        go : ∀ {as a} → (Σ _ λ ts → Σ _ λ z → timed rx ≡ ts ∷ʳ z × L.map proj₂ ts ≡ as × proj₂ z ≡ a) → Σ _ λ ts → Σ ℕ λ t → timed rx ≡ ts ∷ʳ (t , a) × L.map proj₂ ts ≡ as
        go (ts , (t , _) , eq , eq′ , refl) = ts , t , eq , eq′

  turns : ∀ {rs} → Met (events (concatMap f s)) rs → Turns rs
  turns {rs} m = go (chain m)
    where
      go : Reads rs → Turns rs
      go (none eq) = none eq
      go (within {rx} {as} {t} {a} {bs} {u} {r} n mx vals ps mr eq) =
        within n mx (trans (values-timed rx) (trans (cong (L.map proj₂) vals) (map-++ proj₂ as [ (t , a) ]))) (parts-lanes ps) mr
          (trans (values-timed rs) (trans (cong (L.map proj₂) eq) (trans (map-++ proj₂ bs _) (cong (L.map proj₂ bs ++_) (trans (bare (u ⊔ t) (timed r)) (sym (values-timed r)))))))
      go (whole _ ov ps eq _) = whole (over-finishes s ov) (subst (Lanes f _) (trans (cong (L.map proj₂) (sym eq)) (sym (values-timed rs))) (parts-lanes ps))

  turned : ∀ {vs} → Finishes (concatMap f s) vs → Σ _ λ as → Finishes s as × Lanes f as vs
  turned (rs , m , e , refl) = go (turns m)
    where
      go : Turns rs → Σ _ λ as → Finishes s as × Lanes f as (values rs)
      go (none refl)            = ⊥-elim (nil e)
        where
          nil : Ends {B} [] → ⊥
          nil ()
      go (within n _ _ _ _ _) = ⊥-elim (n e)
      go (whole fin ls)       = _ , fin , ls

  module Never-hangs (lv : Live (concatMap f s)) where
    open Onto.Whole-run f s (Onto.live-few f s lv) using (onto-within)

    run-within : ∀ {rx as a bs r} → Met (events s) rx → values rx ≡ as ∷ʳ a → Lanes f as bs → Met (events (f a)) r
               → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs ++ values r
    run-within {rx} {r = r} mx eq ls mr = go (last-timed {rx} eq) ls
      where
        go : ∀ {as bs} → (Σ _ λ ts → Σ ℕ λ t → timed rx ≡ ts ∷ʳ (t , _) × L.map proj₂ ts ≡ as) → Lanes f as bs → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs ++ values r
        go (ts , t , eq , refl) ls = placed (lanes-parts 0 ts ls)
          where
            placed : ∀ {bs} → (Σ _ λ xs → Σ ℕ λ w → Parts 0 ts xs w × L.map proj₂ xs ≡ bs) → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs ++ values r
            placed (xs , w , ps , refl) = let (rs , m , e) = onto-within mx eq ps mr in
              rs , m , trans (values-timed rs) (trans (cong (L.map proj₂) e) (trans (map-++ proj₂ xs _) (cong (L.map proj₂ xs ++_) (trans (bare (w ⊔ t) (timed r)) (sym (values-timed r))))))

    run-lanes : ∀ {rx bs} → Met (events s) rx → Lanes f (values rx) bs → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs
    run-lanes {rx} mx ls = go (snoc-view (values rx)) refl ls
      where
        go : ∀ {us bs} → us ≡ [] ⊎ (Σ _ λ zs → Σ _ λ z → us ≡ zs ++ [ z ]) → values rx ≡ us → Lanes f us bs → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs
        go (inj₁ refl)            _  []  = [] , [] , refl
        go (inj₂ (zs , z , refl)) eq ls  = lastly (lanes-split zs ls)
          where
            lastly : ∀ {bs} → (Σ _ λ us → Σ _ λ ws → Lanes f zs us × Lanes f [ z ] ws × bs ≡ us ++ ws) → Σ _ λ rs → Met (events (concatMap f s)) rs × values rs ≡ bs
            lastly (us , ws , ls₁ , l , refl) = let (r , mr , _ , e) = one l ; (rs , m , e′) = run-within mx eq ls₁ mr in rs , m , trans e′ (cong (us ++_) e)

    finishes : ∀ {as bs} → Finishes s as → Lanes f as bs → Finishes (concatMap f s) bs
    finishes fin ls = go (finished s fin) ls
      where
        go : ∀ {as bs} → (Σ _ λ ws → Σ ℕ λ d → Over s ws d × L.map proj₂ ws ≡ as) → Lanes f as bs → Finishes (concatMap f s) bs
        go (ws , _ , ov , refl) ls = placed (lanes-parts 0 ws ls)
          where
            placed : ∀ {bs} → (Σ _ λ xs → Σ ℕ λ w → Parts 0 ws xs w × L.map proj₂ xs ≡ bs) → Finishes (concatMap f s) bs
            placed (_ , _ , ps , refl) = over-finishes (concatMap f s) (Onto.onto-whole f s (λ {v} _ → Onto.live-few f s lv v) ov ps)

    -- Nor does the program of a value whose turn comes.
    turn-live : ∀ {rx as a ys bs} → Met (events s) rx → values rx ≡ as ++ a ∷ ys → Lanes f as bs → Live (f a)
    turn-live {as = as} {a} {ys} mx eq ls = cut (upto s (as ∷ʳ a) {ys} mx (trans eq (sym (++-assoc as [ a ] ys))))
      where
        cut : (Σ _ λ rx → Met (events s) rx × values rx ≡ as ∷ʳ a) → Live (f a)
        cut (rx , mx , eq) = go (last-timed {rx} eq) ls
          where
            go : ∀ {as bs} → (Σ _ λ ts → Σ ℕ λ t → timed rx ≡ ts ∷ʳ (t , a) × L.map proj₂ ts ≡ as) → Lanes f as bs → Live (f a)
            go (ts , t , eq , refl) ls = Onto.turn-live f s lv mx eq (proj₁ (proj₂ (proj₂ (lanes-parts 0 ts ls))))

------------------------------------------------------------------------
-- Nested either way

module _ {A B C : Set} (g : B → Unbatched [] C) (f : A → Unbatched [] B) (s : Unbatched [] A)
         (lvˡ : Live (concatMap g (concatMap f s))) (lvʳ : Live (concatMap (λ a → concatMap g (f a)) s)) where
  private
    h : A → Unbatched [] C
    h a = concatMap g (f a)

    inner : Unbatched [] B
    inner = concatMap f s

    lv-inner : Live inner
    lv-inner = Onto.outer-live g inner lvˡ

    module Kˡ = Never-hangs g inner lvˡ
    module Kʳ = Never-hangs h s lvʳ
    module M  = Never-hangs f s lv-inner

    Reached : (t : Unbatched [] C) → List C → Set
    Reached t vs = Σ _ λ rs → Met (events t) rs × vs ≡ values rs

    -- Each value's inner lanes, put through `g`, are its one lane.
    nest : ∀ {rx} pre {rest suf bs cs cs₀} → Met (events s) rx → values rx ≡ pre ++ rest ++ suf → Lanes h pre cs₀ → Lanes f rest bs → Lanes g bs cs → Lanes h rest cs
    nest pre mx eq done []                                  []  = []
    nest {rx} pre {suf = suf} {cs₀ = cs₀} mx eq done (_∷_ {a} {as} {vs} l ls) gs = go (lanes-split vs gs)
      where
        go : ∀ {cs} → (Σ _ λ us → Σ _ λ ws → Lanes g vs us × Lanes g _ ws × cs ≡ us ++ ws) → Lanes h (a ∷ as) cs
        go (us , ws , g₁ , g₂ , refl) = l′ ∷ nest (pre ∷ʳ a) mx (trans eq (sym (++-assoc pre [ a ] (as ++ suf)))) (lanes-++ done (l′ ∷ [])) ls g₂
          where
            l′ : Finishes (h a) us
            l′ = Never-hangs.finishes g (f a) (Kʳ.turn-live {rx} mx eq done) l g₁

    unnest : ∀ {as cs} → Lanes h as cs → Σ _ λ bs → Lanes f as bs × Lanes g bs cs
    unnest []                 = [] , [] , []
    unnest (_∷_ {a} l ls) = let (vs , fin , g₁) = turned g (f a) l ; (bs , f₂ , g₂) = unnest ls in vs ++ bs , fin ∷ f₂ , lanes-++ g₁ g₂

    -- Up to a value of the inner, and its lane so far.
    core : ∀ {rx as ys a bs₁ r′ ws b cs r} → Met (events s) rx → values rx ≡ as ++ a ∷ ys → Lanes f as bs₁ → Met (events (f a)) r′ → values r′ ≡ ws ∷ʳ b
         → Lanes g (bs₁ ++ ws) cs → Met (events (g b)) r → Reached (concatMap h s) (cs ++ values r)
    core {as = as} {ys} {a} {bs₁} {r = r} mx eq fs mr′ eq′ gs mr = go (lanes-split bs₁ gs)
      where
        go : ∀ {cs} → (Σ _ λ us → Σ _ λ ws → Lanes g bs₁ us × Lanes g _ ws × cs ≡ us ++ ws) → Reached (concatMap h s) (cs ++ values r)
        go (us , ws , g₁ , g₂ , refl) = lane (Never-hangs.run-within g (f a) (Kʳ.turn-live {ys = ys} mx eq hs) mr′ eq′ g₂ mr)
          where
            hs : Lanes h as us
            hs = nest [] {suf = a ∷ ys} mx eq [] fs g₁

            lane : (Σ _ λ r″ → Met (events (h a)) r″ × values r″ ≡ ws ++ values r) → Reached (concatMap h s) ((us ++ ws) ++ values r)
            lane (r″ , m″ , e″) = cut (upto s (as ∷ʳ a) {ys} mx (trans eq (sym (++-assoc as [ a ] ys))))
              where
                cut : (Σ _ λ rx → Met (events s) rx × values rx ≡ as ∷ʳ a) → Reached (concatMap h s) ((us ++ ws) ++ values r)
                cut (_ , mx′ , eq″) = let (rs , m , e) = Kʳ.run-within mx′ eq″ hs m″ in rs , m , trans (++-assoc us ws (values r)) (trans (cong (us ++_) (sym e″)) (sym e))

    -- Up to a value that is the last of a lane run to its end.
    core-over : ∀ {rx as us bs b cs r} → Met (events s) rx → values rx ≡ as → Lanes f as us → us ≡ bs ∷ʳ b → Lanes g bs cs → Met (events (g b)) r → Reached (concatMap h s) (cs ++ values r)
    core-over {rx} {bs = bs} {r = r} mx eq fs e gs mr = go (last-lane bs fs e) gs
      where
        go : ∀ {bs cs} → (Σ _ λ as₁ → Σ A λ a → Σ _ λ as₂ → Σ _ λ bs₁ → Σ _ λ ws → _ ≡ as₁ ++ a ∷ as₂ × Lanes f as₁ bs₁ × Finishes (f a) (ws ∷ʳ _) × bs ≡ bs₁ ++ ws)
           → Lanes g bs cs → Reached (concatMap h s) (cs ++ values r)
        go (as₁ , a , as₂ , bs₁ , ws , e , fs₁ , (r′ , mr′ , _ , er′) , refl) gs = core {ys = as₂} {r = r} mx (trans eq e) fs₁ mr′ er′ gs mr

    rightward : ∀ {rs} → Met (events (concatMap g inner)) rs → Σ _ λ rs′ → Met (events (concatMap h s)) rs′ × values rs ≡ values rs′ × (Ends rs → Ends rs′)
    rightward {rs} m = go (turns g inner m)
      where
        Out = Σ _ λ rs′ → Met (events (concatMap h s)) rs′ × values rs ≡ values rs′ × (Ends rs → Ends rs′)

        unended : ∀ {vs} → ¬ Ends rs → values rs ≡ vs → Reached (concatMap h s) vs → Out
        unended n eq (rs′ , m′ , e) = rs′ , m′ , trans eq e , λ i → ⊥-elim (n i)

        go : Turns g inner rs → Out
        go (none refl) = [] , [] , refl , λ ()
        go (within {rx} {bs} {b} {cs} {r} n mx eq gs mr e) = by (turns f s mx)
          where
            by : Turns f s rx → Out
            by (none refl) = ⊥-elim (nil bs eq)
              where
                nil : ∀ (bs : List B) → [] ≡ bs ∷ʳ b → ⊥
                nil []      ()
                nil (_ ∷ _) ()
            by (whole (ry , my , _ , ey) fs) = unended n e (core-over {r = r} my ey fs eq gs mr)
            by (within {ry} {as} {a} {bs₁} {r′} _ my ey fs mr′ e′) = pick (snoc-view (values r′)) refl
              where
                pick : ∀ {us} → us ≡ [] ⊎ (Σ _ λ zs → Σ _ λ z → us ≡ zs ++ [ z ]) → values r′ ≡ us → Out
                pick (inj₁ refl) none′ = unended n e (short (upto s as {[ a ]} my ey))
                  where
                    short : (Σ _ λ ry → Met (events s) ry × values ry ≡ as) → Reached (concatMap h s) (cs ++ values r)
                    short (_ , my , ey) = core-over {r = r} my ey fs (trans (sym (++-identityʳ bs₁)) (trans (cong (bs₁ ++_) (sym none′)) (trans (sym e′) eq))) gs mr
                pick (inj₂ (zs , z , refl)) some = lined (∷ʳ-injective (bs₁ ++ zs) bs (trans (++-assoc bs₁ zs [ z ]) (trans (cong (bs₁ ++_) (sym some)) (trans (sym e′) eq))))
                  where
                    lined : bs₁ ++ zs ≡ bs × z ≡ b → Out
                    lined (refl , refl) = unended n e (core {ys = []} {r = r} my ey fs mr′ some gs mr)
        go (whole fin gs) = let (_ , fs , ls) = turned f s fin in over (Kʳ.finishes fs (nest-all fs ls gs))
          where
            nest-all : ∀ {as bs cs} → Finishes s as → Lanes f as bs → Lanes g bs cs → Lanes h as cs
            nest-all {as} (_ , my , _ , ey) ls gs = nest [] {suf = []} my (trans ey (sym (++-identityʳ as))) [] ls gs

            over : Finishes (concatMap h s) (values rs) → Out
            over (rs′ , m′ , e , eq) = rs′ , m′ , sym eq , λ _ → e

    leftward : ∀ {rs} → Met (events (concatMap h s)) rs → Σ _ λ rs′ → Met (events (concatMap g inner)) rs′ × values rs ≡ values rs′ × (Ends rs → Ends rs′)
    leftward {rs} m = go (turns h s m)
      where
        Out = Σ _ λ rs′ → Met (events (concatMap g inner)) rs′ × values rs ≡ values rs′ × (Ends rs → Ends rs′)

        go : Turns h s rs → Out
        go (none refl) = [] , [] , refl , λ ()
        go (whole fin hs) = let (_ , fs , gs) = unnest hs ; (rs′ , m′ , e , eq) = Kˡ.finishes (M.finishes fin fs) gs in rs′ , m′ , sym eq , λ _ → e
        go (within {rx} {as} {a} {cs} {r} n mx eq hs mr e) = by (unnest hs) (turns g (f a) mr)
          where
            unended : ∀ {vs} → values rs ≡ vs → Reached (concatMap g inner) vs → Out
            unended eq (rs′ , m′ , e) = rs′ , m′ , trans eq e , λ i → ⊥-elim (n i)

            -- Every lane of `g` so far is over.
            all-over : ∀ {bs cs′} → (Σ _ λ rx → Met (events inner) rx × values rx ≡ bs) → Lanes g bs cs′ → Reached (concatMap g inner) cs′
            all-over (_ , mx , refl) gs = let (rs′ , m′ , e) = Kˡ.run-lanes mx gs in rs′ , m′ , sym e

            by : (Σ _ λ bs → Lanes f as bs × Lanes g bs cs) → Turns g (f a) r → Out
            by (bs , fs , gs) (none refl) =
              unended (trans e (++-identityʳ cs)) (all-over (let (rx′ , mx′ , e′) = M.run-within mx eq fs [] in rx′ , mx′ , trans e′ (++-identityʳ bs)) gs)
            by (bs , fs , gs) (whole (r′ , mr′ , _ , er′) gs′) =
              unended e (all-over (let (rx′ , mx′ , e′) = M.run-within mx eq fs mr′ in rx′ , mx′ , trans e′ (cong (bs ++_) er′)) (lanes-++ gs gs′))
            by (bs , fs , gs) (within {r′} {ws} {b} {cs₂} {r″} _ mr′ er′ gs′ mr″ e″) = inner-run (M.run-within mx eq fs mr′)
              where
                inner-run : (Σ _ λ rx′ → Met (events inner) rx′ × values rx′ ≡ bs ++ values r′) → Out
                inner-run (_ , mx′ , e′) = let (rs′ , m′ , e‴) = Kˡ.run-within mx′ (trans e′ (trans (cong (bs ++_) er′) (sym (++-assoc bs ws [ b ])))) (lanes-++ gs gs′) mr″ in
                  unended (trans e (trans (cong (cs ++_) e″) (sym (++-assoc cs cs₂ (values r″))))) (rs′ , m′ , sym e‴)

  concatMap-assoc : SameValues (concatMap g (concatMap f s)) (concatMap (λ a → concatMap g (f a)) s)
  concatMap-assoc = rightward , leftward
