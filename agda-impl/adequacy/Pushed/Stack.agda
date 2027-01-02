{-# OPTIONS --safe --guardedness #-}

-- THE PUSHED LOOP AS A STACK MACHINE.  The pure driver's loops call one
-- another: a settling starts a cold, whose first frame is pushed from
-- inside it, and each push settles in turn.  Here the calls not yet
-- returned are a list of frames, and a unit of fuel runs one turn of the
-- top one.  The loop run with some fuel is that many turns (`ended-exec`).
module adequacy.Pushed.Stack where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import denotation.Position using (Time; Pos; tick)
open import denotation.Events using (seat; tape)
open import operation.Key using (Key; after; _<ᴷ_)
open import operation.driver.Pure using (PureObs; opening; module Machine; module World)
open Machine using (Conf; Stepped; moved; starting; turn; quiet; load; poke; calm)

module Stack (R : Set) where
  open World R using (Sim; sim; Mᴾ; act; spin; pushes; deliver; takes; still; _then_; later; latest; ended; events; module Loop)
  open Mᴾ using (on)
  open Loop using (settling; pulse; call; below; next; taken)

  -- A call not yet returned: the machine settling under a bound, a push,
  -- or a loop of pushes — a first frame's, from inside the subscription
  -- at a position, or the clock's.
  data Frame : Set where
    settle : Maybe Key → Frame
    push   : List ℕ → Frame
    burst  : Maybe Pos → Frame

  -- Which keys a loop of pushes takes.
  takes? : Maybe Pos → Key → Bool
  takes? (just p) d = d <ᴷ after p
  takes? nothing  d = true

  ------------------------------------------------------------------------
  -- One turn

  settled : Maybe Key → Bool → Stepped R → Sim → List Frame × Sim
  settled b true  st               s = [] , s
  settled b false (moved k r t)    (sim _ c rs n) = settle b ∷ [] , sim k (latest r (later c (tick (Conf.pos k)))) (rs ++ r) n
  settled b false (starting x p k) (sim _ c rs n) = burst (just p) ∷ settle b ∷ [] , sim (k (opening (seat x p) (tape x p))) (later c (tick p)) rs n
  settled b false (turn pk)        s = [] , s
  settled b false quiet            s = [] , s

  pushed : Maybe Key → Bool → Maybe (Time × Conf R) → Sim → List Frame × Sim
  pushed b false m              s              = [] , s
  pushed b true  nothing        s              = [] , s
  pushed b true  (just (t , k)) (sim _ c rs n) = settle b ∷ [] , sim k (later c t) rs n

  looped : Maybe Pos → Maybe (List ℕ × Key) → Sim → List Frame × Sim
  looped b nothing        s = [] , s
  looped b (just (π , d)) s = (if takes? b d then push π ∷ burst b ∷ [] else []) , s

  turned : Frame → Sim → List Frame × Sim
  turned (settle b) s = settled b (calm k ∧ not (below b (next k))) (Loop.step k) s where k = Sim.conf s
  turned (push π)   s = pushed (next k) (calm k) (deliver (poke π k)) s where k = Sim.conf s
  turned (burst b)  s = looped b (Machine.ready (Sim.conf s)) s

  spent : ℕ → Sim → Sim
  spent n (sim k c r _) = sim k c r n

  -- As many turns as there is fuel.
  exec : ℕ → List Frame → Sim → Sim
  exec zero    fs       s = s
  exec (suc n) []       s = s
  exec (suc n) (f ∷ fs) s = exec n (proj₁ t ++ fs) (proj₂ t)
    where t = turned f (spent n s)

  ------------------------------------------------------------------------
  -- The loop is its turns

  private
    -- From `s` with a frame on top, the turns go as the loop's run does.
    As : List Frame → Frame → Sim → Sim → Set₁
    As fs f s s′ = (exec (Sim.fuel s) (f ∷ fs) s ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ Sim.fuel s

    -- After a turn, what it left to run.
    Runs : ℕ → List Frame → List Frame × Sim → Sim → Set₁
    Runs n fs (gs , s) s′ = (exec n (gs ++ fs) s ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ n

    up : ∀ {n fs t s′} → Runs n fs t s′ → (exec n (proj₁ t ++ fs) (proj₂ t) ≡ exec (Sim.fuel s′) fs s′) × Sim.fuel s′ ≤ suc n
    up (e , le) = e , ≤-trans le (n≤1+n _)

    done : ∀ {X : Set} → Mᴾ X → Sim → Sim
    done a s = proj₂ (on a s)

    -- A push that runs as its frame does, while there is fuel for it.
    Pushes : ℕ → (List ℕ → Mᴾ ⊤) → Set₁
    Pushes n P = ∀ π fs s → Sim.fuel s ≤ n → As fs (push π) s (done (P π) s)

    less : ∀ {n P} → Pushes (suc n) P → Pushes n P
    less h π fs s le = h π fs s (≤-trans le (n≤1+n _))

    -- A loop of pushes runs as its frame does.
    loop-ok : ∀ n b P → Pushes n P → ∀ {j} fs s → Sim.fuel s ≤ n → n ≤ j → As fs (burst b) s (done (spin j (pushes (takes? b) P) tt) s)
    loop-ok n b P h {zero}  fs (sim k c r zero)    le _ = refl , z≤n
    loop-ok n b P h {suc j} fs (sim k c r zero)    le _ = refl , z≤n
    loop-ok zero    b P h fs (sim k c r (suc f)) () _
    loop-ok (suc n) b P h {zero} fs (sim k c r (suc f)) _ ()
    loop-ok (suc n) b P h {suc j} fs (sim k c r (suc f)) (s≤s le) (s≤s n≤j) with Machine.ready k
    ... | nothing = refl , n≤1+n f
    ... | just (π , d) with takes? b d
    ...   | false = refl , n≤1+n f
    ...   | true with h π (burst b ∷ fs) (sim k c r f) (≤-trans le (n≤1+n n))
    ...     | e , l with loop-ok n b P (less {P = P} h) {j} fs (done (P π) (sim k c r f)) (≤-trans l le) n≤j
    ...       | e′ , l′ = trans e e′ , ≤-trans l′ (≤-trans l (n≤1+n f))

    frameOf : Loop.Call → Frame
    frameOf (settling b) = settle b
    frameOf (pulse π)    = push π

    Calls : ℕ → Set₁
    Calls n = ∀ c fs s {m} → Sim.fuel s ≤ n → n ≤ m → As fs (frameOf c) s (done (spin m call c) s)

    -- The settling's turn, whatever its step.
    settle-ok : ∀ {n m f} → Calls n → f ≤ n → n ≤ m → ∀ b fs fin st k c r
              → Runs f fs (settled b fin st (sim k c r f))
                     (done (if fin then still tt else (taken (spin m call) st then λ go → if go then spin m call (settling b) else still tt)) (sim k c r f))
    settle-ok ih le lm b fs true  st               k c r = refl , ≤-refl
    settle-ok ih le lm b fs false (moved k′ rs t)  k c r = ih (settling b) fs _ le lm
    settle-ok ih le lm b fs false (turn pk)        k c r = refl , ≤-refl
    settle-ok ih le lm b fs false quiet            k c r = refl , ≤-refl
    settle-ok {n} {m} {f} ih le lm b fs false (starting x p κ) k c r
      with loop-ok f (just p) (λ π → spin m call (pulse π)) (λ π fs′ s′ l → ih (pulse π) fs′ s′ (≤-trans l le) lm) {f} (settle b ∷ fs)
                   (sim (κ (opening (seat x p) (tape x p))) (later c (tick p)) r f) ≤-refl ≤-refl
    ... | e , l with ih (settling b) fs _ (≤-trans l le) lm
    ...   | e′ , l′ = trans e e′ , ≤-trans l′ l

    -- The push's turn, whatever its leaf.
    push-ok : ∀ {n m f} → Calls n → f ≤ n → n ≤ m → ∀ b fs rest pk k c r
            → Runs f fs (pushed b rest (deliver pk) (sim k c r f))
                   (done (if rest then (takes pk then λ d → if d then spin m call (settling b) else still tt) else still tt) (sim k c r f))
    push-ok ih le lm b fs false pk k c r = refl , ≤-refl
    push-ok ih le lm b fs true  pk k c r with deliver pk
    ... | nothing      = refl , ≤-refl
    ... | just (t , k′) = ih (settling b) fs _ le lm

    calls-ok : ∀ n → Calls n
    calls-ok n       (settling b) fs (sim k c r zero) {zero}  le lm = refl , z≤n
    calls-ok n       (settling b) fs (sim k c r zero) {suc m} le lm = refl , z≤n
    calls-ok n       (pulse π)    fs (sim k c r zero) {zero}  le lm = refl , z≤n
    calls-ok n       (pulse π)    fs (sim k c r zero) {suc m} le lm = refl , z≤n
    calls-ok (suc n) (settling b) fs (sim k c r (suc f)) {suc m} (s≤s le) (s≤s lm) =
      up (settle-ok (calls-ok n) le lm b fs (calm k ∧ not (below b (next k))) (Loop.step k) k c r)
    calls-ok (suc n) (pulse π)    fs (sim k c r (suc f)) {suc m} (s≤s le) (s≤s lm) =
      up (push-ok (calls-ok n) le lm (next k) fs (calm k) (poke π k) k c r)

  -- A program's run, as so many turns: the root settled, then the clock's
  -- pushes.
  ended-exec : ∀ n (o : PureObs [] R) → ended (λ _ → true) n o ≡ exec n (settle nothing ∷ burst nothing ∷ []) (sim (load o) 0 [] n)
  ended-exec n o with calls-ok n (settling nothing) (burst nothing ∷ []) (sim (load o) 0 [] n) {n} ≤-refl ≤-refl
  ... | e , l = sym (trans e (clock (done (spin n call (settling nothing)) (sim (load o) 0 [] n))))
    where
      clock : ∀ s → exec (Sim.fuel s) (burst nothing ∷ []) s ≡ done (events (λ _ → true) tt) s
      clock s with loop-ok (Sim.fuel s) nothing (λ π → Loop.drive (pulse π)) (λ π fs s′ _ → calls-ok (Sim.fuel s′) (pulse π) fs s′ ≤-refl ≤-refl)
                            [] s ≤-refl ≤-refl
      ... | e , _ = trans e (out (Sim.fuel s′) s′)
        where
          s′ = done (events (λ _ → true) tt) s
          out : ∀ n s → exec n [] s ≡ s
          out zero    s = refl
          out (suc n) s = refl
