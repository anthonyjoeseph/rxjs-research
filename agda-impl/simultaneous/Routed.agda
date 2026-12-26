{-# OPTIONS --safe --guardedness #-}

-- WHAT A STREAM HOLDS.  A stream subscribed at `p` HOLDS (`Held`) when
-- its begins are named for their instants, every value, stop, over and
-- end outside the bursts it is exempt for finds the count holding a route
-- of its own instant, and its dead instants stay dead (`Shut`).  An
-- instant's root (`simultaneous.Readings`) is shared by a whole
-- synchronous burst: the subscribe frame, or one async emission.
--
-- NO ROUTE OUTLIVES ITS INSTANT: every row finds the count holding no
-- route, or routes of its own instant.  An instant's routes are stopped,
-- ended by its over, or carried by an end within it; a reader watching
-- the stream never sees a route of a past instant still open.
--
-- THE EXEMPT BURSTS are the subscribe bursts of the stream itself and of
-- every connect it reads under, each within its own instant: what runs
-- there runs synchronously under the subscription, so whatever route
-- covers it is held above, by the row that subscribed.  A begin may lie
-- there: a reader subscribed inside an async emission joins the routes its
-- source holds at the first emit it meets, in that same instant.
--
-- AN INSTANT'S NAME IS READ OFF ITS ROOT: the cold's step at `I` renders
-- under a lane at `I ⊕ [ ix 1 ]`, where `mint` is subscribed, and a
-- completion's step one queued lane and one `of` further down.
--
-- A VALUE STEP'S OVER IS SENT ONCE ITS VALUE'S CASCADE IS DONE, from the
-- third row of the `of` the step renders, the value the second.  Every
-- value and end of the instant is an effect of the value or of a
-- subscription made in its cascade, and every over an effect of the
-- over's row: so the over trails them all in every stream at once.
module simultaneous.Routed where

open import Data.Bool using (T)
open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any as Any
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; sub; inside; _⊕_; cascade; _∙_; frame; instant)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; end; Den; enter; _≺_; _≼_; Few)
open import denotation.Read using (Visible; After; cursor)
open import Data.Maybe using (nothing)
open import Data.List.Membership.Propositional using (_∈_)
open import simultaneous.InstEmit using (Mark; instEmit; value; mark; begin; stop; over; subscribed; completed; laneDone)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Shut using (r₀)
open import denotation.Laws.Worlds using (Ok; _⊑_; Plain; plain-ix; _∪ʰ_; widen; real-snoc; shrink)
open import Data.Empty using (⊥)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; count)

------------------------------------------------------------------------
-- What a stream holds

-- The name a cold's step at instant `I` mints.
nm : Pos → Pos
nm (cascade t e last ∙ []) = cascade t e last ∙ (ix 1 ∷ ix 0 ∷ ix 1 ∷ [])
nm (cascade t e l ∙ [])    = cascade t e l ∙ (ix 1 ∷ [])
nm _                       = root

nameOf : Pos → Pos
nameOf y = nm (rootOf y)

-- A name's instant.
nm-inst : ∀ K → instant (nm (K ∙ [])) ≡ K
nm-inst frame                 = refl
nm-inst (cascade t e last)    = refl
nm-inst (cascade t e (ix _))  = refl
nm-inst (cascade t e (sub _)) = refl

-- One name, one instant.
root-inj : ∀ {a b} → nameOf a ≡ nameOf b → rootOf a ≡ rootOf b
root-inj {a} {b} e = cong (_∙ []) (trans (sym (nm-inst (instantOf a))) (trans (cong instant e) (nm-inst (instantOf b))))

name-inst : ∀ {a b} → nameOf a ≡ nameOf b → instantOf a ≡ instantOf b
name-inst {a} {b} e = cong instantOf (root-inj {a} {b} e)

-- A cold's value step.
data Valued : Pos → Set where
  valued : ∀ {t e i} → Valued (cascade t e (ix i) ∙ [])

-- Where a value step's over is sent from.
opos : Pos → Pos
opos I = nm I ⊕ (ix 0 ∷ ix 1 ∷ ix 2 ∷ [])

-- `y` and all it causes lie before `o`.
Before : Pos → Pos → Set
Before y o = y ≺ o × ¬ (y ⊑ o)

-- In a value step, before its over.
Early : Pos → Set
Early y = Valued (rootOf y) → Before y (opos (rootOf y))

-- `y` lies in the subscribe burst at `c`, within its instant.
Sync : Pos → Pos → Set
Sync c y = T (inside c y) × rootOf y ≡ rootOf c

-- In one of the bursts `cs`.
Ex : List Pos → Pos → Set
Ex cs y = Any (λ c → Sync c y) cs

-- In the instant of one of the bursts `cs`.
data InI (y : Pos) : List Pos → Set where
  atI   : ∀ {c cs} → rootOf y ≡ rootOf c → InI y (c ∷ cs)
  pastI : ∀ {c cs} → InI y cs → InI y (c ∷ cs)

ExI : List Pos → Pos → Set
ExI cs y = InI y cs

-- A burst lies in its instant.
ex-exI : ∀ {cs y} → Ex cs y → ExI cs y
ex-exI (Any.here (_ , r)) = atI r
ex-exI (Any.there e)      = pastI (ex-exI e)

-- What a position causes lies in its instant.
exI-ext : ∀ {cs y} zs → ExI cs y → ExI cs (y ⊕ zs)
exI-ext {y = _ ∙ _} _  (atI r)   = atI r
exI-ext {y = _ ∙ _} zs (pastI x) = pastI (exI-ext zs x)

-- Positions of one instant are exempt together.
exI-root : ∀ {cs y y′} → rootOf y ≡ rootOf y′ → ExI cs y → ExI cs y′
exI-root e (atI r)   = atI (trans (sym e) r)
exI-root e (pastI x) = pastI (exI-root e x)

-- The routes a run's rows leave counted.
cnt : ∀ {A} → List (Pos × Ev (IE A)) → Routes
cnt rs = L.foldl count r₀ (values rs)

-- A DEAD INSTANT STAYS DEAD: past a point where the run's count holds no
-- route of the instant it last began, no value of that instant outside
-- the instants of the exempt bursts `cs`.  Inside one, the subscription
-- holds the route above; at the top the only burst is the subscribe
-- frame's, which every begin follows.
--
-- A WHOLE BURST'S INSTANT IS EXEMPT, not the burst alone.  A flatMap
-- subscribed inside a binder's row subscribes its trackers past that
-- row: a binder in scope that ends in the instant releases the route a
-- lane joined from it, the scan stops it with no tracker holding the
-- instant, and the binder above, still holding it, sends a later row of
-- the instant the outer and a new lane read with a begin.
Shut : ∀ {A : Set} → List Pos → EmissionSet (IE A) → Set
Shut cs t = ∀ {rs} → Met t rs → ∀ r₁ r₂ → rs ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
          → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
          → ∀ {y a j} → (y , out (instEmit (value a) j)) ∈ r₂ → rootOf y ≡ rootOf q → ¬ ExI cs y → ⊥

-- What closes an instant: its end, or a completion.
data Closes {A : Set} : Ev (IE A) → Set where
  cl-end  : Closes end
  cl-done : ∀ {n} → Closes (out (instEmit (mark completed) n))

-- A dead instant stays dead to the end: nothing closes it after, outside
-- the exempt instants.
ShutEnd : ∀ {A : Set} → List Pos → EmissionSet (IE A) → Set
ShutEnd cs t = ∀ {rs} → Met t rs → ∀ r₁ r₂ → rs ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
             → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
             → ∀ {y e} → (y , e) ∈ r₂ → Closes e → rootOf y ≡ rootOf q → ¬ ExI cs y → ⊥

-- A row a route carries: a value, a stop, an over, a completion, and the end.
data Carried {A : Set} : Ev (IE A) → Set where
  c-value : ∀ {a n} → Carried (out (instEmit (value a) n))
  c-stop  : ∀ {n} → Carried (out (instEmit (mark stop) n))
  c-over  : ∀ {n} → Carried (out (instEmit (mark over) n))
  c-done  : ∀ {n} → Carried (out (instEmit (mark completed) n))
  c-end   : Carried end

-- A mark read above a flatMap: never one a flatMap's scan consumes.
data Routing : Mark → Set where
  r-begin      : Routing begin
  r-stop       : Routing stop
  r-over       : Routing over
  r-subscribed : Routing subscribed
  r-completed  : Routing completed

-- IDLE BETWEEN ROWS: wherever a run met, not ended, has nothing told of
-- before a position few rows precede, the count holds no route or routes
-- of that position's instant.  A route never waits past its instant for
-- a row; a hang before it has infinitely many rows before it.
Idle : ∀ {A} → EmissionSet (IE A) → Set
Idle t = ∀ {rs} → Met t rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ∀ {w} → Few t w → After (cursor nothing rs) w
       → (∀ {y e} → t y e → Visible e → After (cursor nothing rs) y → w ≼ y)
       → proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w

-- A stop finds a route to stop even inside an exempt burst: no route is
-- stopped twice.
record Held {A : Set} (t : EmissionSet (IE A)) (cs : List Pos) : Set where
  field
    named   : ∀ {y n} → t y (out (instEmit (mark begin) n)) → n ≡ nameOf y
    covered : ∀ {rs} → Met t rs → ∀ r₁ {y e} r₂ → rs ≡ r₁ ++ (y , e) ∷ r₂ → Carried e → ¬ Ex cs y
            → Σ ℕ λ k → cnt r₁ ≡ (nameOf y , suc k)
    exact   : ∀ {rs} → Met t rs → ∀ r₁ {y n} r₂ → rs ≡ r₁ ++ (y , out (instEmit (mark stop) n)) ∷ r₂
            → Σ ℕ λ k → proj₂ (cnt r₁) ≡ suc k
    routing : ∀ {y m n} → t y (out (instEmit (mark m) n)) → Routing m
    shut    : Shut cs t
    shut-end : ShutEnd cs t
    early   : ∀ {y a n} → t y (out (instEmit (value a) n)) → Early y
    ends    : ∀ {y} → t y end → Early y
    done    : ∀ {y n} → t y (out (instEmit (mark completed) n)) → Early y
    late    : ∀ {y n} → t y (out (instEmit (mark over) n)) → Valued (rootOf y) × opos (rootOf y) ⊑ y
    idle    : Idle t

-- Held at every admissible subscription, exempt for its own burst and
-- `cs`: reachable, clear of the hot rows `H`, and `F`.  No subscription
-- is made in a value step past its value.
HeldD : ∀ {A} → (Pos → Set) → (Pos → Set) → Den (IE A) → List Pos → Set
HeldD H F d cs = ∀ p → Ok H p → F p → Early p → Held (enter d p) (p ∷ cs)

-- A row a lane can hang on: a value, or an end a queued lane waits for,
-- and the `laneDone` a lane's end follows.
data Shown {A : Set} : Ev (IE A) → Set where
  s-value : ∀ {a n} → Shown (out (instEmit (value a) n))
  s-done  : ∀ {k n} → Shown (out (instEmit (mark (laneDone k)) n))
  s-end   : Shown end

-- EVERY ROW A LANE CAN HANG ON IS ADMISSIBLE.  Marks may fall anywhere:
-- no former subscribes on one.
Placed : ∀ {A} → (Pos → Set) → EmissionSet (IE A) → Set
Placed F t = ∀ {y e} → t y e → Shown e → F y

PlacedD : ∀ {A} → (Pos → Set) → (Pos → Set) → Den (IE A) → Set
PlacedD H F d = ∀ p → Ok H p → F p → Early p → Placed F (enter d p)

-- AN ADMISSIBILITY FORMERS CAN KEEP: past an admissible row a plain step
-- stays admissible where the hot rows `H` are clear of it, any step but
-- a second child stays admissible anywhere, and so does a reader's copy.
record Adm (H F : Pos → Set) : Set where
  field
    step : ∀ {q l} → Ok H q → F q → Plain l → F (q ⊕ (l ∷ []))
    bare : ∀ {q l} → F q → (l ≡ ix 1 → ⊥) → F (q ⊕ (l ∷ []))
    copy : ∀ {h e} → F h → F (h ⊕ (sub e ∷ []))

-- More hot rows keep an admissibility.
adm-∪ : ∀ {B H F} {t : EmissionSet B} → Adm H F → Adm (H ∪ʰ t) F
adm-∪ {t = t} a = record
  { step = λ (r , d) → Adm.step a (r , λ hh w ins → d (inj₂ hh) (widen t w) ins)
  ; bare = Adm.bare a
  ; copy = Adm.copy a }

-- A child of a reachable position clear of the hot rows is as clear.
ok-ix : ∀ {H} p {i} → Ok H p → Ok H (p ⊕ [ ix i ])
ok-ix p (r , d) = real-snoc p plain-ix r , λ hh w ins → d hh (shrink w) ins

-- Any child of an admissible row clear of the hot rows is admissible.
adm-at : ∀ {H F q} → Adm H F → Ok H q → F q → ∀ l → F (q ⊕ [ l ])
adm-at a ok fq (ix 1)             = Adm.step a ok fq plain-ix
adm-at a ok fq (ix 0)             = Adm.bare a fq λ ()
adm-at a ok fq (ix (suc (suc _))) = Adm.bare a fq λ ()
adm-at a ok fq (sub _)            = Adm.copy a fq
adm-at a ok fq last               = Adm.bare a fq λ ()
