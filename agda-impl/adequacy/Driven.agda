{-# OPTIONS --safe --guardedness #-}

-- THE LOOP IS THE STEPS.  `operation.Observable`'s loop, run by the pure
-- driver with fuel, shows what a chain of the driver's steps shows, and
-- every chain is the loop's at some fuel.  So what is proven of the steps
-- (`adequacy.Simulation`, `adequacy.Complete`) is proven of the loop the
-- live driver runs.
--
-- The loop runs on past the root's completion, as a live run must to
-- tear down; a chain ends there.  So the loop's rows are read up to their
-- first completion (`toEnd`).
--
-- Fuel is the number of steps: `spin` spends one at each turn of the
-- loop, and a turn takes one step or stops.  The loop stops where the
-- machine is calm with nothing owed, which is where its step is `quiet`.
module adequacy.Driven where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

import Tree
open import denotation.Events using (emit; stall; close)
open import operation.driver.Pure using (PureObs; module Machine; module Driver; play; ending; over)
open Machine using (Shown; load; nx; cp; Conf; ⟨_,_,_,_⟩; Ctx; St; CS; Stepped; moved; starting; turn; quiet; gone; leaf;
  top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody; free; cpAt; cutAt; overAt; pend;
  coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS; rising; subscribing; absorbed;
  admit; rise; run; begin; killAll; closed; closedUp; unsubIf; cut; search; plug; calm; next) renaming (step to stepᴹ)
open import adequacy.Found using (Marked; ofK; attK; conK; joinK; leafK; stopK; cutK; found-mark)
open import adequacy.Rows using (Steps; []; tau; val; fin)

-- What the loop shows of a program, with fuel.
driven : ∀ {R} → ℕ → PureObs [] R → Shown R
driven {R} n o = Sim.rows (proj₂ (Mᴾ.on (Loop.subscribe o) (blank n)))
  where open Driver R using (Sim; Mᴾ; blank; module Loop)

-- A run's rows up to its first completion.
toEnd : ∀ {R} → Shown R → Shown R
toEnd []                = []
toEnd ((p , nx a) ∷ rs) = (p , nx a) ∷ toEnd rs
toEnd ((p , cp) ∷ rs)   = [ (p , cp) ]

------------------------------------------------------------------------
-- A step shows at most one row

Few : ∀ {R} → Stepped R → Set
Few (moved _ (_ ∷ _ ∷ _) _) = ⊥
Few _                       = ⊤

admit-few : ∀ {R Γ A B} (c : Ctx R Γ B) op (f : A → PureObs Γ B) ω d n q o ls a p → Few (admit c op f ω d n q o ls a p)
admit-few c (Tree.mergeᶠ nothing)  f ω d n q o ls a p = tt
admit-few c (Tree.mergeᶠ (just m)) f ω d n q o ls a p = tt
admit-few c Tree.switchᶠ           f ω d n q o ls a p with killAll ls
... | _ = tt
admit-few c Tree.exhaustᶠ          f ω d n q o ls a p with n ≡ᵇ 0
... | true  = tt
... | false = tt

rise-few : ∀ {R Γ A} (c : Ctx R Γ A) s e p → Few (rise c s e p)
rise-few top                       s e      p = tt
rise-few (inMap f c)               s e      p = tt
rise-few (inScan f z c)            s (nx a) p = tt
rise-few (inScan f z c)            s cp     p = tt
rise-few (inCut l a c)             s e      p = tt
rise-few (inLn b c)                s e      p = tt
rise-few (inTake i q free c)       s (nx a) p with q a | i
... | true  | _     = tt
... | false | true  = tt
... | false | false = tt
rise-few (inTake i q free c)       s cp     p = tt
rise-few (inTake i q (cpAt r) c)   s e      p = tt
rise-few (inTake i q (cutAt r) c)  s e      p = tt
rise-few (inTake i q (overAt r) c) s e      p = tt
rise-few (inOuter op f ω d n q ls c) o (nx a) p = admit-few c op f ω d n q o ls a p
rise-few (inOuter op f ω d n q ls c) o cp     p = tt
rise-few (inLanes op f ω d n q o pre post c) s (nx b) p = tt
rise-few (inLanes op f ω d n q o pre post c) s cp     p = tt
rise-few (inSrc k b c)             s (nx a) p = tt
rise-few (inSrc k b c)             s cp     p = tt
rise-few (inBody k o c)            s (nx b) p = tt
rise-few (inBody k o c)            s cp     p = tt

begin-few : ∀ {R Γ A} (c : Ctx R Γ A) (o : PureObs Γ A) p → Few (begin c o p)
begin-few c (Tree.cold x)          p = tt
begin-few c Tree.empty             p = tt
begin-few c (Tree.of xs)           p = tt
begin-few c (Tree.map f s)         p = tt
begin-few c (Tree.scan f z s)      p = tt
begin-few c (Tree.takeWhile i q s) p = tt
begin-few c (Tree.flatMap op f s)  p = tt
begin-few c (Tree.connect s b)     p = tt
begin-few c (Tree.connected x)     p with closedUp c x
... | true  = tt
... | false = tt
begin-few c (Tree.defer l)         p = tt

run-few : ∀ {R Γ A} (c : Ctx R Γ A) {s : St Γ A} {m} → Marked s m → ∀ r → Few (run c s m r)
run-few c (ofK i p xs) r with closed c | xs
... | true  | _     = tt
... | false | []    = tt
... | false | _ ∷ _ = tt
run-few c (attK l p s) r with unsubIf (not l) s
... | _ = tt
run-few c (conK k o b _ (inj₁ refl)) r with CS.bodyAt k
... | just _  = tt
... | nothing = tt
run-few c (conK k o b _ (inj₂ (inj₁ refl))) r with CS.attSrc k | unsubIf (not (CS.srcLive k) ∨ closed c) o
... | just _  | _ = tt
... | nothing | _ = tt
run-few c (conK k o b _ (inj₂ (inj₂ refl))) r with CS.owedAt k | unsubIf (CS.srcAtt k) o
... | just _  | _ = tt
... | nothing | _ = tt
run-few c (joinK j g x q (nx a) ib) r = tt
run-few c (joinK j g x q cp ib)     r = tt
run-few c (leafK b l)               r = tt
run-few c (stopK i q p s)           r = tt
run-few c (cutK i q p s)            r with cut s
... | _ = tt

step-few : ∀ {R} (k : Conf R) → Few (stepᴹ k)
step-few ⟨ c , s , rising e , p ⟩ = rise-few c s e p
step-few ⟨ c , pend o q , subscribing , p ⟩ = begin-few c o q
step-few ⟨ c , coldS b l , subscribing , p ⟩ = tt
step-few ⟨ c , ofS i q xs , subscribing , p ⟩ = tt
step-few ⟨ c , doneS , subscribing , p ⟩ = tt
step-few ⟨ c , mapS f s , subscribing , p ⟩ = tt
step-few ⟨ c , scanS f z s , subscribing , p ⟩ = tt
step-few ⟨ c , cutS l a s , subscribing , p ⟩ = tt
step-few ⟨ c , lnS b s , subscribing , p ⟩ = tt
step-few ⟨ c , takeS i q w s , subscribing , p ⟩ = tt
step-few ⟨ c , flatS op f ω d n q o ls , subscribing , p ⟩ = tt
step-few ⟨ c , connS k o b , subscribing , p ⟩ = tt
step-few ⟨ c , joinS j g x ib , subscribing , p ⟩ = tt
step-few ⟨ c , s , absorbed , p ⟩ with search top (plug c s) in fd
... | nothing = tt
... | just _  = run-few _ (found-mark c s fd) p

------------------------------------------------------------------------
-- A turn of the loop is a step

module _ {R : Set} where
  open Driver R using (Sim; sim; Mᴾ; blank; spin; still; Step; silent; value; complete; drained; took; step; module Loop)
  open Sim using (conf; rows; fuel)

  -- What a step leaves of the world, beside what it is read as: the same
  -- configuration, its one row behind those shown.
  data After (s : Sim) : Step → Bool × Sim → Set₁ where
    hushed : ∀ {t u k} → After s (silent t k) (true , sim k u (rows s) (fuel s))
    showed : ∀ {t u p a k} → After s (value t p a k) (true , sim k u (rows s ++ [ (p , nx a) ]) (fuel s))
    closes : ∀ {p u k} → After s (complete p) (true , sim k u (rows s ++ [ (p , cp) ]) (fuel s))
    idles  : After s drained (false , s)

  after : ∀ self (x : Stepped R) → Few x → ∀ s → After s (took x) (Mᴾ.on (Loop.taken self x) s)
  after self (moved k [] t)              _ s rewrite ++-identityʳ (rows s) = hushed
  after self (moved k ((p , nx a) ∷ []) t) _ s = showed
  after self (moved k ((p , cp) ∷ []) t)   _ s = closes
  after self (starting x p k)            _ s = hushed
  after self quiet                       _ s = idles
  after self (turn gone)                 _ s = idles
  after self (turn (leaf true (ending e) cl dv st)) _ s = hushed
  after self (turn (leaf false l cl dv st)) _ s = hushed
  after self (turn (leaf true (play _ _ _ _ _) true dv st)) _ s = hushed
  after self (turn (leaf true over true dv st)) _ s = hushed
  after self (turn (leaf true (play _ _ _ _ (emit a k)) false dv st)) _ s = hushed
  after self (turn (leaf true (play _ _ _ _ (stall k)) false dv st)) _ s = hushed
  after self (turn (leaf true (play _ _ _ _ (close k)) false dv st)) _ s = hushed
  after self (turn (leaf true over false dv st)) _ s = hushed

  -- The loop stops only where the step is quiet.
  stops : ∀ (k : Conf R) → calm k ∧ not (Loop.below nothing (next k)) ≡ true → stepᴹ k ≡ quiet
  stops ⟨ c , s , absorbed , p ⟩ e with search top (plug c s)
  stops ⟨ c , s , absorbed , p ⟩ ()   | just _
  ... | nothing = refl

  -- The loop with fuel, from a world.
  looped : ℕ → Sim → Sim
  looped n s = proj₂ (Mᴾ.on (spin n Loop.call (Loop.settling nothing)) s)

  -- A turn: a step taken and the loop run on, or the loop over.
  data Turned (n : ℕ) (s : Sim) : Step → Sim → Set₁ where
    hushed : ∀ {t u k} → Turned n s (silent t k) (looped n (sim k u (rows s) (fuel s)))
    showed : ∀ {t u p a k} → Turned n s (value t p a k) (looped n (sim k u (rows s ++ [ (p , nx a) ]) (fuel s)))
    closes : ∀ {p u k} → Turned n s (complete p) (looped n (sim k u (rows s ++ [ (p , cp) ]) (fuel s)))
    idles  : Turned n s drained s

  turned : ∀ n s → Turned n s (step (conf s)) (looped (suc n) s)
  turned n s with calm (conf s) ∧ not (Loop.below nothing (next (conf s))) in e
  ... | true  rewrite stops (conf s) e = idles
  ... | false with took (stepᴹ (conf s)) | Mᴾ.on (Loop.taken (spin n Loop.call) (stepᴹ (conf s))) s | after (spin n Loop.call) (stepᴹ (conf s)) (step-few (conf s)) s
  ...   | _ | _ | hushed = hushed
  ...   | _ | _ | showed = showed
  ...   | _ | _ | closes = closes
  ...   | _ | _ | idles  = idles

  ------------------------------------------------------------------------
  -- The loop's rows, and a chain's

  -- The loop adds to the rows shown what a chain shows.
  adds : ∀ n s → Σ (Shown R) λ sh → rows (looped n s) ≡ rows s ++ sh × Steps (conf s) (toEnd sh)
  adds zero    s = [] , sym (++-identityʳ (rows s)) , []
  adds (suc n) s with step (conf s) in e | looped (suc n) s | turned n s
  ... | _ | _ | hushed {u = u} {k} =
    let (sh , eq , st) = adds n (sim k u (rows s) (fuel s)) in sh , eq , tau e st
  ... | _ | _ | showed {u = u} {p} {a} {k} =
    let (sh , eq , st) = adds n (sim k u (rows s ++ [ (p , nx a) ]) (fuel s))
    in (p , nx a) ∷ sh , trans eq (++-assoc (rows s) _ sh) , val e st
  ... | _ | _ | closes {p} {u} {k} =
    let (sh , eq , _) = adds n (sim k u (rows s ++ [ (p , cp) ]) (fuel s))
    in (p , cp) ∷ sh , trans eq (++-assoc (rows s) _ sh) , fin e
  ... | _ | _ | idles = [] , sym (++-identityʳ (rows s)) , []

  -- A chain's rows the loop adds, with a turn for each step.
  size : ∀ {k : Conf R} {rs} → Steps k rs → ℕ
  size []         = 0
  size (tau _ st) = suc (size st)
  size (val _ st) = suc (size st)
  size (fin _)    = 1

  -- A turn whose step is known, read.
  hush : ∀ {n s x w t k} → Turned n s x w → x ≡ silent t k → Σ ℕ λ u → w ≡ looped n (sim k u (rows s) (fuel s))
  hush hushed refl = _ , refl

  show : ∀ {n s x w t p a k} → Turned n s x w → x ≡ value t p a k → Σ ℕ λ u → w ≡ looped n (sim k u (rows s ++ [ (p , nx a) ]) (fuel s))
  show showed refl = _ , refl

  shut : ∀ {s x w p} → Turned 0 s x w → x ≡ complete p → rows w ≡ rows s ++ [ (p , cp) ]
  shut closes refl = refl

  reaches : ∀ {k : Conf R} {rs} (st : Steps k rs) s → conf s ≡ k → Σ (Shown R) λ sh → rows (looped (size st) s) ≡ rows s ++ sh × toEnd sh ≡ rs
  reaches [] s refl = [] , sym (++-identityʳ (rows s)) , refl
  reaches (tau {k′ = k′} e st) s refl =
    let (u , w)       = hush (turned (size st) s) e
        (sh , eq , en) = reaches st (sim k′ u (rows s) (fuel s)) refl
    in sh , trans (cong rows w) eq , en
  reaches (val {k′ = k′} {p = p} {a} e st) s refl =
    let (u , w)       = show (turned (size st) s) e
        (sh , eq , en) = reaches st (sim k′ u (rows s ++ [ (p , nx a) ]) (fuel s)) refl
    in (p , nx a) ∷ sh , trans (trans (cong rows w) eq) (++-assoc (rows s) _ sh) , cong ((p , nx a) ∷_) en
  reaches (fin {p = p} e) s refl = [ (p , cp) ] , shut (turned 0 s) e , refl

  -- The world once the root is subscribed.
  began : PureObs [] R → ℕ → Sim
  began o n = sim (load o) 0 [] n

------------------------------------------------------------------------
-- The two directions

loop-steps : ∀ {R} (o : PureObs [] R) (n : ℕ) → Steps (load o) (toEnd (driven n o))
loop-steps o n =
  let (_ , eq , st) = adds n (began o n)
  in subst (λ z → Steps (load o) (toEnd z)) (sym eq) st

steps-loop : ∀ {R} (o : PureObs [] R) {rs} → Steps (load o) rs → Σ ℕ λ n → toEnd (driven n o) ≡ rs
steps-loop o st =
  let (_ , eq , en) = reaches st (began o (size st)) refl
  in size st , trans (cong toEnd eq) en
