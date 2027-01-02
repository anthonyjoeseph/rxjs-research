{-# OPTIONS --safe --guardedness #-}

-- THE LIVE RUN SHOWS THE KEY-ORDERED CHAIN'S ROWS, both ways: with any
-- fuel its rows are a chain's, and a chain's are its with enough.  As the
-- pushed loop's (`adequacy.Driven`), its rows are read up to their first
-- completion, where a chain ends.  A turn is a step of the chain or none
-- (`adequacy.Lived.Next`), and between steps the calls only return.
open import operation.driver.Scripted using (Memory; module Scripted)
open import operation.driver.Pure using (PureObs; module Machine)
open import Data.List using ([]; _∷_; [_]; _++_; length)

module adequacy.Lived.Runs (V : Memory) (R : Set) (o : PureObs [] R) where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; n≤1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Events using (fixed) renaming (ending to endingᵀ)
open import operation.Live using (Inbox; made; told)
open import operation.driver.Scripted using (Script)
open import adequacy.Driven using (toEnd; path-end; shown)
open import adequacy.Path using (Path; []; tau; val; then)
open import adequacy.Pushed.Reach using (Reached; begins)
open import adequacy.Rows using (Steps; []; tau; val; fin)
open import adequacy.Lived.Moves V R o using (module L; Live; live; turn; Goes; one; _then_; none; ends; Rel; settling; looping; ticking; done; stops; falls; steps)
open import adequacy.Lived.Next V R o using (next)
open import adequacy.Lived.Sane V R using (sane)

open Memory V using (Mem; blank)
open Scripted V R using (Sim; sim; lived; module Liveᴹ)
open Liveᴹ using (Conf; Shown; Stepped; moved; starting; quiet; load; nx; cp; calm; poke)
private
  module Lᴸ = Scripted.Live.Loop V R
  module Ends = Scripted.Live.Ends V R

------------------------------------------------------------------------
-- A run only adds rows

private
  Grown : Shown R → Shown R → Set
  Grown rs rs′ = Σ (Shown R) λ q → rs′ ≡ rs ++ q

  same : ∀ {rs} → Grown rs rs
  same = [] , sym (++-identityʳ _)

  turned-grows : ∀ f s → Grown (Sim.rows s) (Sim.rows (proj₂ (L.turned f s)))
  turned-grows (L.settle b) s@(sim k m h rs n) = go (calm k ∧ not (Lᴸ.below b (Lᴸ.next k))) (Lᴸ.step k)
    where
      go : ∀ x (st : Stepped R) → Grown rs (Sim.rows (proj₂ (L.settled b x st s)))
      go true  st                         = same
      go false (moved _ r _)              = r , refl
      go false (starting (fixed _) _ _)   = same
      go false (starting (endingᵀ _) _ _) = same
      go false (Liveᴹ.turn _)             = same
      go false quiet                      = same
  turned-grows (L.push π) (sim k m h rs n) = go (calm k)
    where
      go : ∀ x → Grown rs (Sim.rows (proj₂ (L.pushed (Lᴸ.next k) x (poke π k) (sim k m h rs n))))
      go false = same
      go true  = same
  turned-grows (L.burst r π) s = same
  turned-grows (L.shuts r π) s = same
  turned-grows (L.halts r)   s = same
  turned-grows L.drains      s with Ends.ready (Sim.conf s)
  ... | nothing = same
  ... | just _  = same
  turned-grows L.frees       s = same
  turned-grows L.ticks       s with Machine.ready (Scripted.viewed V R (Sim.mem s) (Sim.conf s))
  ... | nothing      = same
  ... | just (π , _) = go (poke π (Sim.conf s))
    where
      enters : ∀ t → Grown (Sim.rows s) (Sim.rows (proj₂ (L.entersᵐ t s)))
      enters ([]    , _) = same
      enters (_ ∷ _ , _) = same
      go : ∀ pk → Grown (Sim.rows s) (Sim.rows (proj₂ (L.woken π pk s)))
      go (Liveᴹ.leaf _ (made r) _ _ _) = enters (L.scripted (L.drains ∷ L.frees ∷ []) r π (Lᴸ.asked (poke π (Sim.conf s))) (Script.from (Inbox.own (Memory.read V r (Sim.mem s)))) (Script.left (Inbox.own (Memory.read V r (Sim.mem s)))) (Sim.mem s))
      go (Liveᴹ.leaf _ (told _) _ _ _) = same
      go Liveᴹ.gone                         = same

  mutual
    grows : ∀ n fs s → Grown (Sim.rows s) (Sim.rows (L.exec n fs s))
    grows n       []                 s = same
    grows n       (L.shuts r π ∷ fs) s = grows n fs (L.shuttered r π s)
    grows n       (L.halts r ∷ fs)   s = grows n fs (L.halted r s)
    grows n       (L.frees ∷ fs)     s = grows n fs (L.freed s)
    grows zero    (L.settle _ ∷ fs)  s = grows zero fs s
    grows zero    (L.push _ ∷ fs)    s = grows zero fs s
    grows zero    (L.burst _ _ ∷ fs) s = grows zero fs s
    grows zero    (L.drains ∷ fs)    s = grows zero fs s
    grows zero    (L.ticks ∷ fs)     s = grows zero fs s
    grows (suc n) (f@(L.settle _) ∷ fs)  s = after-turn n f fs s
    grows (suc n) (f@(L.push _) ∷ fs)    s = after-turn n f fs s
    grows (suc n) (f@(L.burst _ _) ∷ fs) s = after-turn n f fs s
    grows (suc n) (f@L.drains ∷ fs)      s = after-turn n f fs s
    grows (suc n) (f@L.ticks ∷ fs)       s = after-turn n f fs s

    after-turn : ∀ n f fs s → let t = L.turned f (L.spent n s) in Grown (Sim.rows s) (Sim.rows (L.exec n (proj₁ t ++ fs) (proj₂ t)))
    after-turn n f fs s = both (turned-grows f (L.spent n s)) (grows n (proj₁ t ++ fs) (proj₂ t))
      where
        t = L.turned f (L.spent n s)
        both : ∀ {a b c : Shown R} → Grown a b → Grown b c → Grown a c
        both {a} (q , refl) (q′ , refl) = q ++ q′ , ++-assoc a q q′

  -- Out of fuel, nothing more is shown.
  spent : ∀ fs s → Sim.rows (L.exec zero fs s) ≡ Sim.rows s
  spent []                 s = refl
  spent (L.shuts r π ∷ fs) s = spent fs (L.shuttered r π s)
  spent (L.halts r ∷ fs)   s = spent fs (L.halted r s)
  spent (L.frees ∷ fs)     s = spent fs (L.freed s)
  spent (L.settle _ ∷ fs)  s = spent fs s
  spent (L.push _ ∷ fs)    s = spent fs s
  spent (L.burst _ _ ∷ fs) s = spent fs s
  spent (L.drains ∷ fs)    s = spent fs s
  spent (L.ticks ∷ fs)     s = spent fs s

  -- … nor with no call left.
  L-out : ∀ n s → L.exec n [] s ≡ s
  L-out zero    s = refl
  L-out (suc n) s = refl

------------------------------------------------------------------------
-- Runs, some turns on

-- What a run from `x` shows, with so much fuel.
rows : ℕ → Live → Bool → Shown R → ℕ → Shown R
rows n (live ls k m) h rs f = Sim.rows (L.exec n ls (sim k m h rs f))

private
  -- Fuel spent: either all of it, with no more shown, or it is there.
  onward : ∀ {r x y} → Goes r x y → ∀ n h rs f → rows n x h rs f ≡ rs ⊎ Σ ℕ λ n′ → n′ < n × Σ Bool λ h′ → Σ ℕ λ f′ → rows n x h rs f ≡ rows n′ y h′ (rs ++ r) f′
  onward {x = x} g                zero    h rs f = inj₁ (spent (Live.calls x) _)
  onward (one (turn t))           (suc n) h rs f = inj₂ (n , ≤-refl , _ , _ , cong Sim.rows (proj₂ (t n h rs f)))
  onward {r} {y = y} (turn t then g) (suc n) h rs f with t n h rs f
  ... | h₁ , e rewrite ++-identityʳ rs with onward g n h₁ rs n
  ...   | inj₁ e₁                          = inj₁ (trans (cong Sim.rows e) e₁)
  ...   | inj₂ (n′ , lt , h₂ , f₂ , e₁)    = inj₂ (n′ , ≤-trans lt (n≤1+n _) , h₂ , f₂ , trans (cong Sim.rows e) e₁)

  -- With so many more turns, it is.
  turns : ∀ {r x y} → Goes r x y → Σ ℕ λ n₀ → ∀ n h rs f → Σ Bool λ h′ → Σ ℕ λ f′ → rows (n₀ + n) x h rs f ≡ rows n y h′ (rs ++ r) f′
  turns (one (turn t))      = 1 , λ n h rs f → _ , _ , cong Sim.rows (proj₂ (t n h rs f))
  turns (turn t then g) with turns g
  ... | n₀ , go = suc n₀ , on
    where
      on : ∀ n h rs f → _
      on n h rs f with t (n₀ + n) h rs f
      ... | h₁ , e rewrite ++-identityʳ rs with go n h₁ rs (n₀ + n)
      ...   | h₂ , f₂ , e₁ = h₂ , f₂ , trans (cong Sim.rows e) e₁

  path-of : ∀ {x rs k₀} → Rel x rs k₀ → Path (Machine.load o) rs k₀
  path-of (settling _ _ _ R₀) = Reached.path R₀
  path-of (looping _ _ R₀)    = Reached.path R₀
  path-of (ticking _ R₀)      = Reached.path R₀
  path-of (done R₀)           = Reached.path R₀

  -- With no more shown, a chain shows it.
  cut : ∀ {x rs k₀ rs′} → Rel x rs k₀ → rs′ ≡ rs → Steps (Machine.load o) (toEnd rs′)
  cut X refl = shown (path-of X)

  -- However much fuel, a chain shows the rows.
  runs-steps : ∀ N n → n ≤ N → ∀ {x rs k₀} → Rel x rs k₀ → ∀ h f → Steps (Machine.load o) (toEnd (rows n x h rs f))
  runs-steps zero    _ z≤n {x} X h f = cut X (spent (Live.calls x) _)
  runs-steps (suc N) n le {x} {rs} X h f with next X
  ... | stops e _ = cut X (trans (cong (λ ls → rows n (live ls (Live.conf x) (Live.mem x)) h rs f) e) (cong Sim.rows (L-out n (sim (Live.conf x) (Live.mem x) h rs f))))
  ... | falls g _ Y with onward g n h rs f
  ...   | inj₁ e = cut X e
  ...   | inj₂ (n′ , lt , h′ , f′ , e) rewrite e | ++-identityʳ rs = runs-steps N n′ (≤-pred (≤-trans lt le)) Y h′ f′
  runs-steps (suc N) n le {rs = rs} X h f | steps g _ _ Y with onward g n h rs f
  ...   | inj₁ e = cut X e
  ...   | inj₂ (n′ , lt , h′ , f′ , e) rewrite e = runs-steps N n′ (≤-pred (≤-trans lt le)) Y h′ f′
  runs-steps (suc N) n le {rs = rs} X h f | ends {y} {p} g ke with onward g n h rs f
  ...   | inj₁ e = cut X e
  ...   | inj₂ (n′ , _ , h′ , f′ , e) with grows n′ (Live.calls y) (sim (Live.conf y) (Live.mem y) h′ (rs ++ [ (p , cp) ]) f′)
  ...     | q , e′ rewrite e | e′ | ++-assoc rs [ (p , cp) ] q = subst (Steps _) (sym (path-end (path-of X) ((p , cp) ∷ q))) (then (path-of X) (fin ke))

  -- Some fuel shows these rows next, whatever came before.
  record Reaches (x : Live) (rs : Shown R) : Set where
    constructor reaches
    field
      fuel  : ℕ
      shows : ∀ h r f → Σ (Shown R) λ q → rows fuel x h r f ≡ r ++ q × toEnd q ≡ rs

  at-once : ∀ {x} → Reaches x []
  at-once {x} = reaches 0 λ h r f → [] , trans (spent (Live.calls x) _) (sym (++-identityʳ r)) , refl

  later : ∀ {r x y rs rs′} → Goes r x y → (∀ q → toEnd q ≡ rs → toEnd (r ++ q) ≡ rs′) → Reaches y rs → Reaches x rs′
  later {r} g ok (reaches n go) with turns g
  ... | n₀ , on = reaches (n₀ + n) λ h rs f → let (h′ , f′ , e) = on n h rs f ; (q , e₁ , e₂) = go h′ (rs ++ r) f′ in
                  r ++ q , trans e (trans e₁ (++-assoc rs r q)) , ok q e₂

  -- After a completion, whatever is shown.
  last-row : ∀ {x y p} → Goes [ (p , cp) ] x y → Reaches x [ (p , cp) ]
  last-row {p = p} g = later g (λ q _ → refl) at-once

  -- However long a chain, some fuel shows its rows.
  steps-runs : ∀ N {x rs k₀ rs′} → length (Live.calls x) ≤ N → Rel x rs k₀ → Steps k₀ rs′ → Reaches x rs′
  steps-runs N le X st with next X
  steps-runs zero    le X st | falls g lt Y with ≤-trans lt le
  ... | ()
  steps-runs (suc N) le X st | falls g lt Y = later g (λ _ e → e) (steps-runs N (≤-pred (≤-trans lt le)) Y st)
  steps-runs N le X []         | stops _ _         = at-once
  steps-runs N le X []         | steps _ _ _ _     = at-once
  steps-runs N le X []         | ends _ _          = at-once
  steps-runs N le X (tau e st) | stops _ d         with trans (sym d) e
  ... | ()
  steps-runs N le X (val e st) | stops _ d         with trans (sym d) e
  ... | ()
  steps-runs N le X (fin e)    | stops _ d         with trans (sym d) e
  ... | ()
  steps-runs N le X (tau e st) | ends _ d          with trans (sym d) e
  ... | ()
  steps-runs N le X (val e st) | ends _ d          with trans (sym d) e
  ... | ()
  steps-runs N le X (fin e)    | ends g d          with trans (sym d) e
  ... | refl = last-row g
  steps-runs N le X (tau e st) | steps {r = []} g d _ Y with trans (sym d) e
  ... | refl = later g (λ _ e → e) (steps-runs _ ≤-refl Y st)
  steps-runs N le X (tau e st) | steps {r = (_ , nx _) ∷ _} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (tau e st) | steps {r = (_ , cp) ∷ _} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (val e st) | steps {r = []} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (val e st) | steps {r = (_ , nx _) ∷ []} g d _ Y with trans (sym d) e
  ... | refl = later g (λ _ e → cong (_ ∷_) e) (steps-runs _ ≤-refl Y st)
  steps-runs N le X (val e st) | steps {r = (_ , cp) ∷ _} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (fin e)    | steps {r = []} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (fin e)    | steps {r = (_ , nx _) ∷ _} g d _ Y with trans (sym d) e
  ... | ()
  steps-runs N le X (fin e)    | steps {r = (_ , cp) ∷ []} g d _ Y with trans (sym d) e
  ... | refl = last-row g

  -- The live run as it is subscribed.
  starts : Rel (live L.begun (load o) blank) [] (Machine.load o)
  starts = settling none ends (sane [] [] []) (begins o)

------------------------------------------------------------------------
-- The two directions

-- With any fuel, what the live run has shown is what a chain in key order
-- shows.
lived-steps : ∀ n → Steps (Machine.load o) (toEnd (lived n o))
lived-steps n = subst (λ r → Steps _ (toEnd r)) (sym (L.lived-exec n o)) (runs-steps n n ≤-refl starts true n)

-- Whatever a chain in key order shows, the live run shows at some fuel.
steps-lived : ∀ {rs} → Steps (Machine.load o) rs → Σ ℕ λ n → toEnd (lived n o) ≡ rs
steps-lived st with steps-runs _ ≤-refl starts st
... | reaches n go with go true [] n
...   | q , e₁ , e₂ = n , trans (cong toEnd (trans (L.lived-exec n o) e₁)) e₂
