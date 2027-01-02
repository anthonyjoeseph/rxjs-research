{-# OPTIONS --safe --guardedness #-}

-- THE LIVE RUN AS A STACK MACHINE, as `adequacy.Pushed.Stack` has the pure
-- one: the calls not yet returned are a list of frames, and a unit of fuel
-- runs one turn of the top one.  What the driver does as a call returns —
-- a cold stopped, its burst closed, the lock let go — takes no turn.  The
-- run with some fuel is that many turns (`lived-exec`).
open import operation.driver.Scripted using (Memory; module Scripted)

module adequacy.Lived.Stack (V : Memory) (R : Set) where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import denotation.Events using (fixed; Frame∞; From∞; emit; stall; close) renaming (ending to endingᵀ)
open import denotation.Position using (Pos; ix; last; tick; shutAt; _▸_; _⊕_)
open import operation.Key using (Key)
open import operation.Live using (Inbox; opened; sent; keeps; returned; oldest; made; owed) renaming (done to doneᴸ; over to overᴸ)
open import operation.driver.Pure using (PureObs; Tape; play; ending; over; rest; opening; module Machine)
open import operation.driver.Scripted using (Script; script; early)

open Memory V using (Mem; new; read; write; blank)
open Scripted V R hiding (load; turn; bursts)
open Mˢ using (on)
open Liveᴹ using (Conf; Stepped; moved; starting; turn; quiet; Torn; Poke; gone; leaf; nx; cp; poke; calm; load; spot)
open Live using (halt; tears; takes; send; asks; begins; modify; drain; module Ends; module Loop) renaming (drains to drainsᴸ; pulse to pulseᴸ)
open Loop using (settling; pulse; call; below; next; taken; asked; ask; drive)

-- A call not yet returned: the machine settling under a bound; a push; a
-- cold's subscription, as it plays its burst, and what it does as it
-- returns; a cold stopped; the instant's ends told, and the lock let go;
-- the world's clock.
data Frame : Set₁ where
  settle : Maybe Key → Frame
  push   : List ℕ → Frame
  burst  : ∀ {A} → Made A → List ℕ → Frame
  shuts  : ∀ {A} → Made A → List ℕ → Frame
  halts  : ∀ {A} → Made A → Frame
  drains : Frame
  frees  : Frame
  ticks  : Frame

------------------------------------------------------------------------
-- What is done to memory

inCell : ∀ {A} → Made A → (Inbox Script A → Inbox Script A) → Mem → Mem
inCell r f m = write r (f (read r m)) m

-- A stopped cold's script is as it was.
haltᵐ : ∀ {A} → Made A → Mem → Mem
haltᵐ r = inCell r (λ b → keeps (Inbox.own b) b)

tearsᵐ : Torn → Mem → Mem
tearsᵐ []                 m = m
tearsᵐ ((_ , made r) ∷ t) m = tearsᵐ t (haltᵐ r m)
tearsᵐ (_ ∷ t)            m = tearsᵐ t m

shutsᵐ : ∀ {A} → Made A → Bool → Mem → Mem
shutsᵐ r true  m = haltᵐ r (inCell r returned m)
shutsᵐ r false m = inCell r returned m

-- A leaf pushed: whether it was taken, and what it left.
Took : Set₁
Took = Bool × Conf R × Mem

took : ∀ {A} → Conf R → Made A → Bool → (Liveᴹ.Ev A → Bool → Pos → Conf R) → Maybe (Maybe A × Pos × Inbox Script A) → Mem → Took
took k r cl    dv nothing                 m = false , k , m
took k r cl    dv (just (nothing , p , b)) m = true , dv cp false p , write r b m
took k r true  dv (just (just _ , _ , b))  m = false , k , write r b m
took k r false dv (just (just a , p , b))  m = true , dv (nx a) true p , write r b m

takesᵐ : Poke R → Conf R → Mem → Took
takesᵐ gone                               k m = false , k , m
takesᵐ (leaf true (made r) cl dv st)      k m = took k r cl (λ e → dv e (made r)) (oldest (λ o _ → Script.put o) (tick (Conf.pos k)) (read r m)) m
takesᵐ (leaf false (made r) cl dv st)     k m = false , k , m
takesᵐ (leaf true (owed a e) false dv st) k m = true , dv (nx a) (doneᴸ e) true (e ⊕ (ix 0 ∷ [])) , m
takesᵐ (leaf true (owed a e) true dv st)  k m = true , st overᴸ , m
takesᵐ (leaf false (owed a e) cl dv st)   k m = true , st overᴸ , m
takesᵐ (leaf true (doneᴸ e) false dv st)  k m = true , dv cp overᴸ false (e ⊕ (last ∷ [])) , m
takesᵐ (leaf true (doneᴸ e) true dv st)   k m = true , st overᴸ , m
takesᵐ (leaf false (doneᴸ e) cl dv st)    k m = true , st overᴸ , m
takesᵐ (leaf true overᴸ cl dv st)         k m = false , k , m
takesᵐ (leaf false overᴸ cl dv st)        k m = false , k , m

------------------------------------------------------------------------
-- One turn

settled : Maybe Key → Bool → Stepped R → Sim → List Frame × Sim
settled b true  st                         s                = [] , s
settled b false (moved k r t)              (sim _ m h rs n) = settle b ∷ [] , sim k (tearsᵐ t m) h (rs ++ r) n
settled b false (starting (endingᵀ a) p κ) (sim _ m h rs n) = settle b ∷ [] , sim (κ (owed a (shutAt p))) m h rs n
settled b false (starting (fixed f) p κ)   (sim _ m h rs n) =
  burst r π ∷ shuts r π ∷ settle b ∷ [] , sim (κ (made r)) (proj₂ c) h rs n
  where
    c = new (opened p (script p p (opening p (f p)))) m
    r = proj₁ c
    π = spot (κ (made r))
settled b false (turn pk)                  s                = [] , s
settled b false quiet                      s                = [] , s

pushed : Maybe Key → Bool → Poke R → Sim → List Frame × Sim
pushed b false pk s                = [] , s
pushed b true  pk (sim k m h rs n) = (if proj₁ t then settle b ∷ [] else []) , sim (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) h rs n
  where t = takesᵐ pk k m

-- A script's step, of the cold at `π`: what it sends pushed, its
-- completion followed by its stop; then `fs`.
scripted : ∀ {A} → List Frame → Made A → List ℕ → Bool → Pos → Tape A → Mem → List Frame × Mem
scripted fs r π cl    p over                       m = [] , m
scripted fs r π cl    p (ending e)                 m =
  push π ∷ halts r ∷ fs , inCell r (sent nothing) (inCell r (keeps (script p e over)) m)
scripted fs r π true  p (play τ u i t fr)          m = [] , inCell r (keeps (script p p over)) m
scripted fs r π false p (play τ u i t (emit a k))  m =
  push π ∷ fs , inCell r (sent (just a)) (inCell r (keeps (script p (u ▸ ix i) (play τ u (suc i) t k))) m)
scripted fs r π false p (play τ u i t (stall k))   m = [] , inCell r (keeps (script p p (play τ u (suc i) t (Frame∞.force k)))) m
scripted fs r π false p (play τ u i t (close k))   m = [] , inCell r (keeps (script p p (rest τ (u ▸ last) (From∞.force k)))) m

burstsᵐ : ∀ {A} → Made A → List ℕ → Bool → List Frame × Mem → Mem → List Frame × Mem
burstsᵐ r π false (fs , m′) m = [] , m
burstsᵐ r π true  (fs , m′) m = fs ++ burst r π ∷ [] , m′

-- A cold woken enters the lock where it sends.
entersᵐ : List Frame × Mem → Sim → List Frame × Sim
entersᵐ ([]     , m′) (sim k m h rs n) = ticks ∷ [] , sim k m′ h rs n
entersᵐ (f ∷ fs , m′) (sim k m h rs n) = (f ∷ fs) ++ ticks ∷ [] , sim k m′ true rs n

woken : List ℕ → Poke R → Sim → List Frame × Sim
woken π (leaf _ (made r) _ _ _) s =
  entersᵐ (scripted (drains ∷ frees ∷ []) r π (asked (poke π (Sim.conf s))) (Script.from o) (Script.left o) (Sim.mem s)) s
  where o = Inbox.own (read r (Sim.mem s))
woken π _                       s = ticks ∷ [] , s

drained : Maybe (List ℕ × Key) → Sim → List Frame × Sim
drained nothing        s = [] , s
drained (just (π , _)) s = push π ∷ drains ∷ [] , s

ticked : Maybe (List ℕ × Key) → Sim → List Frame × Sim
ticked nothing        s = [] , s
ticked (just (π , _)) s = woken π (poke π (Sim.conf s)) s

turned : Frame → Sim → List Frame × Sim
turned (settle b)  s = settled b (calm k ∧ not (below b (next k))) (Loop.step k) s where k = Sim.conf s
turned (push π)    s = pushed (next k) (calm k) (poke π k) s where k = Sim.conf s
turned (burst r π) (sim k m h rs n) = proj₁ t , sim k (proj₂ t) h rs n
  where
    o = Inbox.own (read r m)
    t = burstsᵐ r π (early o) (scripted [] r π (asked (poke π k)) (Script.from o) (Script.left o) m) m
turned drains      s = drained (Ends.ready (Sim.conf s)) s
turned ticks       s = ticked (Machine.ready (viewed (Sim.mem s) (Sim.conf s))) s
turned _           s = [] , s

spent : ℕ → Sim → Sim
spent n (sim k m h r _) = sim k m h r n

shuttered : ∀ {A} → Made A → List ℕ → Sim → Sim
shuttered r π (sim k m h rs n) = sim k (shutsᵐ r (asked (poke π k)) m) h rs n

halted : ∀ {A} → Made A → Sim → Sim
halted r (sim k m h rs n) = sim k (haltᵐ r m) h rs n

freed : Sim → Sim
freed (sim k m _ rs n) = sim k m false rs n

-- As many turns as there is fuel; past it, calls only return.
exec : ℕ → List Frame → Sim → Sim
exec n       []               s = s
exec n       (shuts r π ∷ fs) s = exec n fs (shuttered r π s)
exec n       (halts r ∷ fs)   s = exec n fs (halted r s)
exec n       (frees ∷ fs)     s = exec n fs (freed s)
exec zero    (f ∷ fs)         s = exec zero fs s
exec (suc n) (f ∷ fs)         s = exec n (proj₁ t ++ fs) (proj₂ t)
  where t = turned f (spent n s)

-- A run, as so many turns.
begun : List Frame
begun = settle nothing ∷ drains ∷ frees ∷ ticks ∷ []

------------------------------------------------------------------------
-- The run is its turns

private
  done : ∀ {X : Set} → Mˢ X → Sim → Sim
  done a s = proj₂ (on a s)

  tears-is : ∀ t k m h rs n → done (tears t) (sim k m h rs n) ≡ sim k (tearsᵐ t m) h rs n
  tears-is []                   k m h rs n = refl
  tears-is ((_ , made r) ∷ t)   k m h rs n = tears-is t k (haltᵐ r m) h rs n
  tears-is ((_ , owed a e) ∷ t) k m h rs n = tears-is t k m h rs n
  tears-is ((_ , doneᴸ e) ∷ t)  k m h rs n = tears-is t k m h rs n
  tears-is ((_ , overᴸ) ∷ t)    k m h rs n = tears-is t k m h rs n

  takes-is : ∀ pk k m h rs n → let t = takesᵐ pk k m in on (takes pk) (sim k m h rs n) ≡ (proj₁ t , sim (proj₁ (proj₂ t)) (proj₂ (proj₂ t)) h rs n)
  takes-is gone                               k m h rs n = refl
  takes-is (leaf false (made r) cl dv st)     k m h rs n = refl
  takes-is (leaf false (owed a e) cl dv st)   k m h rs n = refl
  takes-is (leaf false (doneᴸ e) cl dv st)    k m h rs n = refl
  takes-is (leaf false overᴸ cl dv st)        k m h rs n = refl
  takes-is (leaf true (owed a e) false dv st) k m h rs n = refl
  takes-is (leaf true (owed a e) true dv st)  k m h rs n = refl
  takes-is (leaf true (doneᴸ e) false dv st)  k m h rs n = refl
  takes-is (leaf true (doneᴸ e) true dv st)   k m h rs n = refl
  takes-is (leaf true overᴸ cl dv st)         k m h rs n = refl
  takes-is (leaf true (made r) cl dv st)      k m h rs n with oldest (λ o _ → Script.put o) (tick (Conf.pos k)) (read r m) | cl
  ... | nothing                | _     = refl
  ... | just (nothing , _ , _) | _     = refl
  ... | just (just _ , _ , _)  | true  = refl
  ... | just (just _ , _ , _)  | false = refl

  -- From `s` with frames on top, the turns go as the driver's run does.
  As : List Frame → List Frame → Sim → Sim → Set₁
  As gs fs s s′ = (exec (Sim.fuel s) (gs ++ fs) s ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ Sim.fuel s × Sim.held s′ ≡ Sim.held s

  -- After a turn, what it left to run.
  Runs : ℕ → Bool → List Frame → List Frame × Sim → Sim → Set₁
  Runs n h fs (gs , s) s′ = (exec n (gs ++ fs) s ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ n × Sim.held s′ ≡ h

  up : ∀ {n h} fs t s′ → Runs n h fs t s′ → (exec n (proj₁ t ++ fs) (proj₂ t) ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ suc n × Sim.held s′ ≡ h
  up fs t s′ (e , le , he) = e , ≤-trans le (n≤1+n _) , he

  -- A push that runs as its frame does, while there is fuel for it.
  Pushes : ℕ → (List ℕ → Mˢ ⊤) → Set₁
  Pushes n P = ∀ π fs s → Sim.fuel s ≤ n → Sim.held s ≡ true → As (push π ∷ []) fs s (done (P π) s)

  less : ∀ {n P} → Pushes (suc n) P → Pushes n P
  less h π fs s le = h π fs s (≤-trans le (n≤1+n _))

  ----------------------------------------------------------------------
  -- A cold's turn, and its burst

  turn-ok : ∀ {A} (r : Made A) π P fs k m rs f → Pushes f P
          → let t = scripted [] r π (asked (poke π k)) (Script.from (Inbox.own (read r m))) (Script.left (Inbox.own (read r m))) m in
            Runs f true fs (proj₁ t , sim k (proj₂ t) true rs f) (done (Scripted.turn V R r (send P r π) (asks ask π)) (sim k m true rs f))
  turn-ok r π P fs k m rs f h with Script.left (Inbox.own (read r m))
  ... | over     = refl , ≤-refl , refl
  ... | ending e = h π (halts r ∷ fs) (sim k _ true rs f) ≤-refl refl
  ... | play τ u i t fr with asked (poke π k) | fr
  ...   | true  | _        = refl , ≤-refl , refl
  ...   | false | emit a κ = h π fs (sim k _ true rs f) ≤-refl refl
  ...   | false | stall κ  = refl , ≤-refl , refl
  ...   | false | close κ  = refl , ≤-refl , refl

  ++-one : ∀ (gs : List Frame) f fs → (gs ++ f ∷ []) ++ fs ≡ gs ++ f ∷ fs
  ++-one []       f fs = refl
  ++-one (g ∷ gs) f fs rewrite ++-one gs f fs = refl

  Bursts : ∀ {A} → Made A → (List ℕ → Mˢ ⊤) → List ℕ → (⊤ → Mˢ ⊤) → ⊤ → Mˢ ⊤
  Bursts r P π = Scripted.bursts V R r (send P r π) (asks ask π)

  burst-ok : ∀ n {A} (r : Made A) π P → Pushes n P → ∀ {j} fs s → Sim.fuel s ≤ n → n ≤ j → Sim.held s ≡ true
           → As (burst r π ∷ []) fs s (done (spin j (Bursts r P π) tt) s)
  burst-ok n       r π P h {zero}  fs (sim k m h′ rs zero)    le _ refl = refl , z≤n , refl
  burst-ok n       r π P h {suc j} fs (sim k m h′ rs zero)    le _ refl = refl , z≤n , refl
  burst-ok zero    r π P h         fs (sim k m h′ rs (suc f)) () _ _
  burst-ok (suc n) r π P h {zero}  fs (sim k m h′ rs (suc f)) _ () _
  burst-ok (suc n) r π P h {suc j} fs (sim k m h′ rs (suc f)) (s≤s le) (s≤s n≤j) refl with early (Inbox.own (read r m))
  ... | false = refl , n≤1+n f , refl
  ... | true with turn-ok r π P (burst r π ∷ fs) k m rs f (λ π′ fs′ s′ l → h π′ fs′ s′ (≤-trans l (≤-trans le (n≤1+n n))))
  ...   | e , l , he with burst-ok n r π P (less {P = P} h) {j} fs (done (Scripted.turn V R r (send P r π) (asks ask π)) (sim k m true rs f)) (≤-trans l le) n≤j he
  ...     | e′ , l′ , he′ = trans (cong (λ gs → exec f gs _) (++-one (proj₁ (scripted [] r π (asked (poke π k)) (Script.from (Inbox.own (read r m))) (Script.left (Inbox.own (read r m))) m)) (burst r π) fs)) (trans e e′)
                          , ≤-trans l′ (≤-trans l (n≤1+n f)) , trans he′ he

  -- What a cold's subscription does as it returns.
  shuts-is : ∀ {A} (r : Made A) π s → done ((modify r returned then λ _ → ask π) then λ d → if d then halt r else still tt) s ≡ shuttered r π s
  shuts-is r π (sim k m h rs n) with asked (poke π k)
  ... | true  = refl
  ... | false = refl

  ----------------------------------------------------------------------
  -- The loop

  frameOf : Loop.Call → Frame
  frameOf (settling b) = settle b
  frameOf (pulse π)    = push π

  Calls : ℕ → Set₁
  Calls n = ∀ c fs s {m} → Sim.fuel s ≤ n → n ≤ m → Sim.held s ≡ true → As (frameOf c ∷ []) fs s (done (spin m call c) s)

  Looped : ℕ → Maybe Key → Bool → Mˢ ⊤
  Looped m b go = if go then spin m call (settling b) else still tt

  -- The settling's turn, whatever its step.
  settle-ok : ∀ {n m f} → Calls n → f ≤ n → n ≤ m → ∀ b fs fin st k μ rs
            → Runs f true fs (settled b fin st (sim k μ true rs f))
                   (done (if fin then still tt else (taken (spin m call) st then Looped m b)) (sim k μ true rs f))
  settle-ok ih le lm b fs true  st              k μ rs = refl , ≤-refl , refl
  settle-ok ih le lm b fs false (turn pk)       k μ rs = refl , ≤-refl , refl
  settle-ok ih le lm b fs false quiet           k μ rs = refl , ≤-refl , refl
  settle-ok {m = m} {f} ih le lm b fs false (moved k′ rs′ t) k μ rs rewrite tears-is t k′ μ true (rs ++ rs′) f = ih (settling b) fs _ le lm refl
  settle-ok ih le lm b fs false (starting (endingᵀ a) p κ) k μ rs = ih (settling b) fs _ le lm refl
  settle-ok {n} {m} {f} ih le lm b fs false (starting (fixed g) p κ) k μ rs =
    go (burst-ok f r π P (λ π′ fs′ s′ l → ih (pulse π′) fs′ s′ (≤-trans l le) lm) {f} (shuts r π ∷ settle b ∷ fs) (sim (κ (made r)) (proj₂ c) true rs f) ≤-refl ≤-refl refl)
    where
      P : List ℕ → Mˢ ⊤
      P π′ = spin m call (pulse π′)
      c = new (opened p (script p p (opening p (g p)))) μ
      r = proj₁ c
      π = spot (κ (made r))
      s₁ = sim (κ (made r)) (proj₂ c) true rs f
      s₂ = done (spin f (Bursts r P π) tt) s₁
      go : As (burst r π ∷ []) (shuts r π ∷ settle b ∷ fs) s₁ s₂
         → Runs f true fs (settled b false (starting (fixed g) p κ) (sim k μ true rs f)) (done (taken (spin m call) (starting (fixed g) p κ) then Looped m b) (sim k μ true rs f))
      go (e , l , he) with ih (settling b) fs (shuttered r π s₂) (≤-trans l le) lm he
      ... | e′ , l′ , he′ rewrite shuts-is r π s₂ = trans e e′ , ≤-trans l′ l , trans he′ he

  -- The push's turn, whatever its leaf.
  push-ok : ∀ {n m f} → Calls n → f ≤ n → n ≤ m → ∀ b fs rest pk k μ rs
          → Runs f true fs (pushed b rest pk (sim k μ true rs f)) (done (if rest then (takes pk then Looped m b) else still tt) (sim k μ true rs f))
  push-ok ih le lm b fs false pk k μ rs = refl , ≤-refl , refl
  push-ok {m = m} {f} ih le lm b fs true pk k μ rs rewrite takes-is pk k μ true rs f with takesᵐ pk k μ
  ... | false , k′ , μ′ = refl , ≤-refl , refl
  ... | true  , k′ , μ′ = ih (settling b) fs (sim k′ μ′ true rs f) le lm refl

  calls-ok : ∀ n → Calls n
  calls-ok n       (settling b) fs (sim k μ h rs zero) {zero}  le lm refl = refl , z≤n , refl
  calls-ok n       (settling b) fs (sim k μ h rs zero) {suc m} le lm refl = refl , z≤n , refl
  calls-ok n       (pulse π)    fs (sim k μ h rs zero) {zero}  le lm refl = refl , z≤n , refl
  calls-ok n       (pulse π)    fs (sim k μ h rs zero) {suc m} le lm refl = refl , z≤n , refl
  calls-ok (suc n) (settling b) fs (sim k μ h rs (suc f)) {suc m} (s≤s le) (s≤s lm) refl =
    up fs (settled b (calm k ∧ not (below b (next k))) (Loop.step k) (sim k μ true rs f)) (done (if calm k ∧ not (below b (next k)) then still tt else (taken (spin m call) (Loop.step k) then Looped m b)) (sim k μ true rs f)) (settle-ok (calls-ok n) le lm b fs (calm k ∧ not (below b (next k))) (Loop.step k) k μ rs)
  calls-ok (suc n) (pulse π)    fs (sim k μ h rs (suc f)) {suc m} (s≤s le) (s≤s lm) refl =
    up fs (pushed (next k) (calm k) (poke π k) (sim k μ true rs f)) (done (if calm k then (takes (poke π k) then Looped m (next k)) else still tt) (sim k μ true rs f)) (push-ok (calls-ok n) le lm (next k) fs (calm k) (poke π k) k μ rs)

  -- The driver's own entry to it.
  pulses : ∀ n → Pushes n pulseᴸ
  pulses n π fs s le he = calls-ok (Sim.fuel s) (pulse π) fs s ≤-refl ≤-refl he

  ----------------------------------------------------------------------
  -- The instant's ends, and the clock

  drain-ok : ∀ n {j} fs s → Sim.fuel s ≤ n → n ≤ j → Sim.held s ≡ true → As (drains ∷ []) fs s (done (spin j (drainsᴸ pulseᴸ) tt) s)
  drain-ok n       {zero}  fs (sim k m h rs zero)    le _ refl = refl , z≤n , refl
  drain-ok n       {suc j} fs (sim k m h rs zero)    le _ refl = refl , z≤n , refl
  drain-ok zero            fs (sim k m h rs (suc f)) () _ _
  drain-ok (suc n) {zero}  fs (sim k m h rs (suc f)) _ () _
  drain-ok (suc n) {suc j} fs (sim k m h rs (suc f)) (s≤s le) (s≤s n≤j) refl with Ends.ready k
  ... | nothing = refl , n≤1+n f , refl
  ... | just (π , _) with pulses f π (drains ∷ fs) (sim k m true rs f) ≤-refl refl
  ...   | e , l , he with drain-ok n {j} fs (done (pulseᴸ π) (sim k m true rs f)) (≤-trans l le) n≤j he
  ...     | e′ , l′ , he′ = trans e e′ , ≤-trans l′ (≤-trans l (n≤1+n f)) , trans he′ he

  -- What an entry does as it is left.
  leaves-ok : ∀ fs s → Sim.held s ≡ true → let s′ = freed (done (drain pulseᴸ) s) in
              (exec (Sim.fuel s) (drains ∷ frees ∷ fs) s ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ Sim.fuel s
  leaves-ok fs s he with drain-ok (Sim.fuel s) (frees ∷ fs) s ≤-refl ≤-refl he
  ... | e , l , _ = e , l

  Entered : List Frame → List Frame × Sim → ℕ → Sim → Set₁
  Entered fs (gs , s) f s′ = (exec f (gs ++ fs) s ≡ exec (Sim.fuel s′) (ticks ∷ fs) s′) × Sim.fuel s′ ≤ f × Sim.held s′ ≡ false

  wake-ok : ∀ π pk k m rs f → poke π k ≡ pk → Entered [] (woken π pk (sim k m false rs f)) f (done (wakes π pk) (sim k m false rs f))
  wake-ok π gone                     k m rs f _ = refl , ≤-refl , refl
  wake-ok π (leaf _ (owed a e) _ _ _) k m rs f _ = refl , ≤-refl , refl
  wake-ok π (leaf _ (doneᴸ e) _ _ _)  k m rs f _ = refl , ≤-refl , refl
  wake-ok π (leaf _ overᴸ _ _ _)      k m rs f _ = refl , ≤-refl , refl
  wake-ok π (leaf _ (made r) _ _ _)   k m rs f _ with Script.left (Inbox.own (read r m))
  ... | over     = refl , ≤-refl , refl
  ... | ending e = go (pulses f π (halts r ∷ drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) ≤-refl refl)
    where
      m′ = inCell r (sent nothing) (inCell r (keeps (script (Script.from (Inbox.own (read r m))) e over)) m)
      s₁ = done (pulseᴸ π) (sim k m′ true rs f)
      go : As (push π ∷ []) (halts r ∷ drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) s₁
         → (exec f (push π ∷ halts r ∷ drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) ≡ _) × _ × _
      go (e₁ , l , he) with leaves-ok (ticks ∷ []) (halted r s₁) he
      ... | e₂ , l₂ = trans e₁ e₂ , ≤-trans l₂ l , refl
  ... | play τ u i t fr with asked (poke π k) | fr
  ...   | true  | _        = refl , ≤-refl , refl
  ...   | false | stall κ  = refl , ≤-refl , refl
  ...   | false | close κ  = refl , ≤-refl , refl
  ...   | false | emit a κ = go (pulses f π (drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) ≤-refl refl)
    where
      m′ = inCell r (sent (just a)) (inCell r (keeps (script (Script.from (Inbox.own (read r m))) (u ▸ ix i) (play τ u (suc i) t κ))) m)
      s₁ = done (pulseᴸ π) (sim k m′ true rs f)
      go : As (push π ∷ []) (drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) s₁
         → (exec f (push π ∷ drains ∷ frees ∷ ticks ∷ []) (sim k m′ true rs f) ≡ _) × _ × _
      go (e₁ , l , he) with leaves-ok (ticks ∷ []) s₁ he
      ... | e₂ , l₂ = trans e₁ e₂ , ≤-trans l₂ l , refl

  out : ∀ n s → exec n [] s ≡ s
  out zero    s = refl
  out (suc n) s = refl

  clock-ok : ∀ n {j} s → Sim.fuel s ≤ n → n ≤ j → Sim.held s ≡ false → exec (Sim.fuel s) (ticks ∷ []) s ≡ done (spin j clocks tt) s
  clock-ok n       {zero}  (sim k m h rs zero)    le _ refl = refl
  clock-ok n       {suc j} (sim k m h rs zero)    le _ refl = refl
  clock-ok zero            (sim k m h rs (suc f)) () _ _
  clock-ok (suc n) {zero}  (sim k m h rs (suc f)) _ () _
  clock-ok (suc n) {suc j} (sim k m h rs (suc f)) (s≤s le) (s≤s n≤j) refl with Machine.ready (viewed m k)
  ... | nothing = out f _
  ... | just (π , _) with wake-ok π (poke π k) k m rs f refl
  ...   | e , l , he = trans e (clock-ok n {j} (done (wakes π (poke π k)) (sim k m false rs f)) (≤-trans l le) n≤j he)

-- A program's run, as so many turns: the root settled, the ends its
-- instant owes, then the clock's.
lived-exec : ∀ n (o : PureObs [] R) → lived n o ≡ Sim.rows (exec n begun (sim (load o) blank true [] n))
lived-exec n o with calls-ok n (settling nothing) (drains ∷ frees ∷ ticks ∷ []) (sim (load o) blank true [] n) {n} ≤-refl ≤-refl refl
... | e , l , he with leaves-ok (ticks ∷ []) (done (spin n call (settling nothing)) (sim (load o) blank true [] n)) he
...   | e₂ , l₂ = sym (cong Sim.rows (trans e (trans e₂ (clock-ok (Sim.fuel s) s ≤-refl ≤-refl refl))))
  where s = freed (done (drain pulseᴸ) (done (spin n call (settling nothing)) (sim (load o) blank true [] n)))
