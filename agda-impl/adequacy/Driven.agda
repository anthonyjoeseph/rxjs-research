{-# OPTIONS --safe --guardedness #-}

-- THE LOOP IS THE STEPS.  `operation.Observable`'s loop, run by the pure
-- driver with fuel, is PUSHED every value its timelines make: a first
-- frame from inside its subscription, every later step by the world's
-- clock.  The emission set is read in key order (`adequacy.KeyOrder`):
-- the machine stepped with every tape keyed, each tape's turn taken
-- where its key is the least.  The two show the same rows, and that is
-- what is stated here, both ways.
--
-- The loop runs on past the root's completion, as a live run must to
-- tear down; a chain ends there.  So the loop's rows are read up to their
-- first completion (`toEnd`).
--
-- A turn of the loop is a step of the chain or none (`adequacy.Pushed`):
-- so with fuel for so many turns the chain is as long, and a chain's next
-- step is always some turns away.
module adequacy.Driven where

open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.Bool using (true; false; _∧_; not)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import operation.driver.Pure using (PureObs; module Machine; module World)
open Machine using (Conf; Shown; Stepped; moved; starting; turn; quiet; load; nx; cp; calm; poke)
open import adequacy.Path using (Chain; path; []; tau; val; then; _▸_)
open import adequacy.Rows using (Steps; []; tau; val; fin)
open import adequacy.Pushed.Stack using (module Stack)
open import adequacy.Pushed.Turn using (Inv; starts; Stepping; Turn; pops; opens; steps; ends; turn-of; push-turn)

-- What the loop shows of a program, with fuel: subscribed, then every
-- event the world's clock holds.
driven : ∀ {R} → ℕ → PureObs [] R → Shown R
driven {R} n o = Sim.rows (ended (λ _ → true) n o)
  where open World R using (Sim; ended)

-- A run's rows up to its first completion.
toEnd : ∀ {R} → Shown R → Shown R
toEnd []                = []
toEnd ((p , nx a) ∷ rs) = (p , nx a) ∷ toEnd rs
toEnd ((p , cp) ∷ rs)   = [ (p , cp) ]

------------------------------------------------------------------------
-- Rows, as a turn shows them

-- A run from one conf to another shows no completion.
path-end : ∀ {R} {k k′ : Conf R} {rs} → Chain k rs k′ → ∀ q → toEnd (rs ++ q) ≡ rs ++ toEnd q
path-end []          q = refl
path-end (tau _ pth) q = path-end pth q
path-end (val _ pth) q = cong (_ ∷_) (path-end pth q)

-- … so what it shows is a chain's.
shown : ∀ {R} {k k′ : Conf R} {rs} → Chain k rs k′ → Steps k (toEnd rs)
shown {k = k} {rs = rs} pth = subst (Steps k) (trans (sym (path-end pth [])) (cong toEnd (++-identityʳ rs))) (then pth [])

module _ {R : Set} where
  open World R using (Sim; sim; ended; deliver; module Loop)
  open Stack R

  private
    Grown : Shown R → Shown R → Set
    Grown rs rs′ = Σ (Shown R) λ q → rs′ ≡ rs ++ q

    same : ∀ {rs} → Grown rs rs
    same = [] , sym (++-identityʳ _)

    -- A turn only adds rows.
    turned-grows : ∀ f s → Grown (Sim.rows s) (Sim.rows (proj₂ (turned f s)))
    turned-grows (settle b) s@(sim k c r n) = go (calm k ∧ not (Loop.below b (Loop.next k))) (Loop.step k)
      where
        go : ∀ x (st : Stepped R) → Grown r (Sim.rows (proj₂ (settled b x st s)))
        go true  st                = same
        go false (moved _ rs _)    = rs , refl
        go false (starting _ _ _)  = same
        go false (turn _)          = same
        go false quiet             = same
    turned-grows (push π) s@(sim k c r n) = go (calm k) (deliver (poke π k))
      where
        go : ∀ x m → Grown r (Sim.rows (proj₂ (pushed (Loop.next k) x m s)))
        go false m        = same
        go true  nothing  = same
        go true  (just _) = same
    turned-grows (burst b) s = go (Machine.ready (Sim.conf s))
      where
        go : ∀ m → Grown (Sim.rows s) (Sim.rows (proj₂ (looped b m s)))
        go nothing  = same
        go (just _) = same

    grows : ∀ n fs s → Grown (Sim.rows s) (Sim.rows (exec n fs s))
    grows zero    fs       s = same
    grows (suc n) []       s = same
    grows (suc n) (f ∷ fs) s@(sim k c r _) with turned f (sim k c r n) | turned-grows f (sim k c r n)
    ... | gs , s′ | q , e with grows n (gs ++ fs) s′
    ...   | q′ , e′ = q ++ q′ , trans e′ (trans (cong (_++ q′) e) (++-assoc r q q′))

  module _ (o : PureObs [] R) where
    private
      -- However many turns, a chain shows their rows.
      turns-steps : ∀ {I} n fs {k} c {rs} f → Chain (load o) rs k → Inv o I fs k → Steps (load o) (toEnd (Sim.rows (exec n fs (sim k c rs f))))
      turns-steps zero    fs       c f pth i = shown pth
      turns-steps (suc n) []       c f pth i = shown pth
      turns-steps (suc n) (g ∷ fs) c {rs} f pth i with turn-of o (g ∷ fs) (path pth) i
      ... | pops  e i′ rewrite e c rs n = turns-steps n fs c n pth i′
      ... | opens _ e i′ rewrite e c rs n = turns-steps n _ c n pth i′
      ... | steps record { rs = []; turns = ts ; key = ke ; inv = i′ } with ts c rs n
      ...   | c′ , e rewrite e = turns-steps n _ c′ n (pth ▸ tau ke []) i′
      turns-steps (suc n) (g ∷ fs) c {rs} f pth i | steps record { rs = (p , nx a) ∷ []; turns = ts ; key = ke ; inv = i′ } with ts c rs n
      ...   | c′ , e rewrite e = turns-steps n _ c′ n (pth ▸ val ke []) i′
      turns-steps (suc n) (g ∷ fs) {k} c {rs} f pth i | steps record { g = g′ ; gs = gs ; k′ = k′ ; rs = (p , cp) ∷ []; turns = ts ; key = ke } with ts c rs n
      ...   | c′ , e rewrite e with grows n (g′ ∷ gs ++ fs) (sim k′ c′ (rs ++ [ (p , cp) ]) n)
      ...     | q , e′ rewrite e′ | ++-assoc rs [ (p , cp) ] q = subst (Steps (load o)) (sym (path-end pth ((p , cp) ∷ q))) (then pth (fin ke))

      -- Some number of turns shows these rows next, whatever the clock,
      -- the rows before and the fuel.
      Reaches : List Frame → Conf R → Shown R → Set
      Reaches fs k rs = Σ ℕ λ n → ∀ c r f → Σ (Shown R) λ q → Sim.rows (exec n fs (sim k c r f)) ≡ r ++ q × toEnd q ≡ rs

      -- After a turn showing `rs`.
      later : ∀ {g gs fs k k′ rs rs′} → (∀ c r n → Σ ℕ λ c′ → turned g (sim k c r n) ≡ (gs , sim k′ c′ (r ++ rs) n)) → Reaches (gs ++ fs) k′ rs′
            → Σ ℕ λ n → ∀ c r f → Σ (Shown R) λ q → Sim.rows (exec n (g ∷ fs) (sim k c r f)) ≡ r ++ (rs ++ q) × toEnd q ≡ rs′
      later {g} {gs} {fs} {k} {k′} {rs} {rs′} ts (n , h) = suc n , go
        where
          go : ∀ c r f → Σ (Shown R) λ q → Sim.rows (exec (suc n) (g ∷ fs) (sim k c r f)) ≡ r ++ (rs ++ q) × toEnd q ≡ rs′
          go c r f with ts c r n
          ... | c′ , e rewrite e with h c′ (r ++ rs) n
          ...   | q , e₁ , e₂ = q , trans e₁ (++-assoc r rs q) , e₂

      -- A turn that shows nothing and is no step.
      idle-turn : ∀ {g gs fs k rs′} → (∀ c r n → turned g (sim k c r n) ≡ (gs , sim k c r n)) → Reaches (gs ++ fs) k rs′ → Reaches (g ∷ fs) k rs′
      idle-turn {g} {k = k} ts = later {g = g} {k = k} {rs = []} (λ c r n → c , trans (ts c r n) (cong (λ z → _ , sim k c z n) (sym (++-identityʳ r))))

      -- A turn's value, and what follows it.
      tells : ∀ {g fs k p a rs′} → (Σ ℕ λ n → ∀ c r f → Σ (Shown R) λ q → Sim.rows (exec n (g ∷ fs) (sim k c r f)) ≡ r ++ ([ (p , nx a) ] ++ q) × toEnd q ≡ rs′)
            → Reaches (g ∷ fs) k ((p , nx a) ∷ rs′)
      tells (n , h) = n , λ c r f → _ , proj₁ (proj₂ (h c r f)) , cong (_ ∷_) (proj₂ (proj₂ (h c r f)))

      -- With no turn left, no step is.
      spent-chain : ∀ {I k rs} → Turn o I [] k → Steps k rs → Reaches [] k rs
      spent-chain (ends d) []        = 0 , λ c r f → [] , sym (++-identityʳ r) , refl
      spent-chain (ends d) (tau e _) with trans (sym d) e
      ... | ()
      spent-chain (ends d) (val e _) with trans (sym d) e
      ... | ()
      spent-chain (ends d) (fin e)   with trans (sym d) e
      ... | ()

      mutual
        -- However long a chain, some number of turns shows its rows.
        steps-turns : ∀ {I} fs {k rs rs′} → Chain (load o) rs k → Inv o I fs k → Steps k rs′ → Reaches fs k rs′
        steps-turns []       pth i st = spent-chain (turn-of o [] (path pth) i) st
        steps-turns (g ∷ fs) pth i st with turn-of o (g ∷ fs) (path pth) i
        ... | pops  ts i′ = idle-turn ts (steps-turns fs pth i′ st)
        ... | opens _ ts i′ = idle-turn ts (stepped pth (push-turn o (path pth) i′) st)
        ... | steps s     = stepped pth s st

        -- From a turn that is a step: the chain's own, and on.
        stepped : ∀ {I g fs k rs rs′} → Chain (load o) rs k → Stepping o I g fs k → Steps k rs′ → Reaches (g ∷ fs) k rs′
        stepped {g = g} {k = k} pth s [] = 0 , λ c r f → [] , sym (++-identityʳ r) , refl
        stepped {g = g} {k = k} pth record { rs = []; turns = ts ; key = ke ; inv = i } (tau e st) with trans (sym ke) e
        ... | refl = later {g = g} {k = k} ts (steps-turns _ (pth ▸ tau ke []) i st)
        stepped pth record { rs = (_ , nx _) ∷ [] ; key = ke } (tau e st) with trans (sym ke) e
        ... | ()
        stepped pth record { rs = (_ , cp) ∷ [] ; key = ke } (tau e st) with trans (sym ke) e
        ... | ()
        stepped pth record { rs = [] ; key = ke } (val e st) with trans (sym ke) e
        ... | ()
        stepped {g = g} {k = k} pth record { rs = (p , nx a) ∷ [] ; turns = ts ; key = ke ; inv = i } (val e st) with trans (sym ke) e
        ... | refl = tells {g} {k = k} (later {g = g} {k = k} ts (steps-turns _ (pth ▸ val ke []) i st))
        stepped pth record { rs = (_ , cp) ∷ [] ; key = ke } (val e st) with trans (sym ke) e
        ... | ()
        stepped pth record { rs = [] ; key = ke } (fin e) with trans (sym ke) e
        ... | ()
        stepped pth record { rs = (_ , nx _) ∷ [] ; key = ke } (fin e) with trans (sym ke) e
        ... | ()
        stepped {g = g} {k = k} pth record { rs = (p , cp) ∷ [] ; turns = ts ; key = ke ; inv = i } (fin e) with trans (sym ke) e
        ... | refl with later {g = g} {k = k} ts (0 , λ c r f → [] , sym (++-identityʳ r) , refl)
        ...   | n , h = n , λ c r f → let (q , e₁ , _) = h c r f in (p , cp) ∷ q , e₁ , refl

    --------------------------------------------------------------------
    -- The two directions

    -- With any fuel, what the loop has shown is what a chain in key order
    -- shows.
    loop-steps : (n : ℕ) → Steps (load o) (toEnd (driven n o))
    loop-steps n = subst (λ s → Steps (load o) (toEnd (Sim.rows s))) (sym (ended-exec n o)) (turns-steps n _ 0 n [] (starts o))

    -- Whatever a chain in key order shows, the loop shows at some fuel.
    steps-loop : ∀ {rs} → Steps (load o) rs → Σ ℕ λ n → toEnd (driven n o) ≡ rs
    steps-loop st with steps-turns _ [] (starts o) st
    ... | n , h with h 0 [] n
    ...   | q , e₁ , e₂ = n , trans (cong (λ s → toEnd (Sim.rows s)) (ended-exec n o)) (trans (cong toEnd e₁) e₂)
