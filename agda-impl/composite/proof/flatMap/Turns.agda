{-# OPTIONS --safe --guardedness #-}

-- LANES IN TURN, by their values alone.  A run of a `concatMap` is some
-- values' programs, each to its end, and one more's so far; so nesting one
-- in another either way shows the same values.
module composite.proof.flatMap.Turns where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; map-∘; ∷ʳ-injective)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using ([]; _∷_)
open import Data.Nat using (ℕ; _⊔_; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import denotation.Read using ([]; _∷_)
open import library.Layers using (snoc-view)
open import library.Stamps using (Met; values; Ends)
open import library.Programs using (steady; events; Unbatched)
open import library.SameList using (later; Over)
open import composite.proof.common.Chain using (module Chain)
open import library.LayoutRows using (Rows)
import composite.proof.common.Onto as Onto
open import library.RunEnds using (unsnoc)
open import composite.implementation.Operators using (concatMap)
open import library.Runs using (Finishes; Live; timed)
open import composite.proof.Shapes using (SameValues)
open import library.Finishing using (values-timed; finished; over-finishes; upto; Lanes; []; _∷_; lanes-++; lanes-split; one;
  last-lane)

------------------------------------------------------------------------
-- A `concatMap`'s runs

module _ {A B : Set} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) where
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
    last-timed {rx} eq = go (unsnoc proj₂ (timed rx) (trans (sym (values-timed rx)) eq))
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

module _ {A B C : Set} (g : B → Unbatched steady [] C) (f : A → Unbatched steady [] B) (s : Unbatched steady [] A)
         (lvˡ : Live (concatMap g (concatMap f s))) (lvʳ : Live (concatMap (λ a → concatMap g (f a)) s)) where
  private
    h : A → Unbatched steady [] C
    h a = concatMap g (f a)

    inner : Unbatched steady [] B
    inner = concatMap f s

    lv-inner : Live inner
    lv-inner = Onto.outer-live g inner lvˡ

    module Kˡ = Never-hangs g inner lvˡ
    module Kʳ = Never-hangs h s lvʳ
    module M  = Never-hangs f s lv-inner

    Reached : (t : Unbatched steady [] C) → List C → Set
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
