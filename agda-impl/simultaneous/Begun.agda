{-# OPTIONS --safe --guardedness #-}

-- WORK DONE AFTER AN INSTANT'S END WAS ANNOUNCED IN IT.  Say `u` asked for
-- its instant's end, and a reading subscribed before that end shows a row
-- at or past it, in that instant.  Then in between it showed a value
-- answering `u` (`Found`): in an elaborated program, a `begin`.  So a
-- batch holding values asks again, and is not told its instant is over
-- while a batch it reads still holds some.
--
-- One rule per operator, each reading its input's answer: an answer is a
-- value, so an operator owes only that it passes such a value on.  What a
-- reading cannot answer itself is excused (`C`): another lane or a
-- connect's subscription does.  Whether a joiner or a scan has a row is
-- not decided, so answers are read classically.
module simultaneous.Begun where

open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; _<_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (¬_)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; sub; last; shutAt; instant; _⊕_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Few; Truncate; Den; hot; Proper; enter; _≺_; _≼_; MapT; Rejoin; map-out; map-end;
  body; shown; ended; late; at-out; on-out; LaneOf; Superseded; module Op; module Scan; module TakeWhile; module Joining; module Bounded; module Switch; module Exhaust; module Connecting)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Connect using (lawful; ok₀)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺→≼; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≼-or-≻; ≺-absurd; reach-few)
open import denotation.Laws.Worlds using (Ok; Lawful; InvAt; InvD; _∪ʰ_; ok-in; ok-step; plain-ix; step; here; inW; real-snoc)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Read using (Visible)
open import adequacy.SubOne using (acc-at)
open import simultaneous.Asking using (Asked; asked; ahead; ask-down; ask-mid)
open import simultaneous.Keeps using (Own; own-ix; own-last; own-sub; Keep)
open import simultaneous.Spread using (few-of; few-down; reached; past-sub; under-≺)
open import simultaneous.TakeCut using (inst-⊕)

------------------------------------------------------------------------
-- Answers

-- A value answering `u`, past it and before its instant's end.
record Found {A : Set} (P : A → Set) (u : Pos) (t : EmissionSet A) : Set where
  constructor found
  field
    {at}  : Pos
    {val} : A
    row   : t at (out val)
    is    : P val
    from  : u ≺ at
    to    : at ≺ shutAt u
open Found

-- `u` is answered, here or elsewhere.
data Got {A : Set} (C : Pos → Set) (P : A → Set) (u : Pos) (t : EmissionSet A) : Set where
  excused : C u → Got C P u t
  answer  : Found P u t → Got C P u t

-- Whatever is shown at or past `u`'s end is answered.
record Ans {A : Set} (C : Pos → Set) (P : A → Set) (u : Pos) (t : EmissionSet A) : Set where
  constructor ans
  field answers : ∀ {y e} → t y e → Visible e → Asked u y → ¬ ¬ Got C P u t
open Ans

-- So a reading subscribed at `p`, for whoever is told past `p`.
record At {A : Set} (d : Den A) (C : Pos → Set) (P : A → Set) (p : Pos) : Set where
  constructor at-p
  field reads : ∀ {u} → p ≺ shutAt u → Ans C P u (enter d p)
open At

through : ∀ {A B : Set} {C : Pos → Set} {P : A → Set} {P′ : B → Set} {u} {t : EmissionSet A} {t′ : EmissionSet B}
        → (Found P u t → ¬ ¬ Found P′ u t′) → ¬ ¬ Got C P u t → ¬ ¬ Got C P′ u t′
through f g k = g λ { (excused c) → k (excused c) ; (answer r) → f r λ r′ → k (answer r′) }

now : ∀ {A : Set} → A → ¬ ¬ A
now a k = k a

-- An answer comes before what it answers for.
sooner : ∀ {A : Set} {P : A → Set} {u y} {t : EmissionSet A} (r : Found P u t) → Asked u y → r .at ≺ y
sooner {u = u} {y} r (asked _ h) = ≺-≼-≺ {r .at} {shutAt u} {y} (r .to) h

few-vis : ∀ {A : Set} {T : EmissionSet A} {y e} → Truncate T y e → Visible e → Few T y
few-vis {y = y} {out a} (_ , F) v = reach-few {q = y} {out a} tt F
few-vis {y = y} {end}   (_ , F) v = reach-few {q = y} {end} tt F

-- What precedes a shown row is itself shown.
cut : ∀ {A : Set} {C : Pos → Set} {P : A → Set} {u} {t : EmissionSet A}
    → (∀ {y e} → Truncate t y e → Visible e → Asked u y → ¬ ¬ Got C P u t) → Ans C P u (Truncate t)
cut h .answers {y} x v a k = h x v a λ
  { (excused c) → k (excused c)
  ; (answer r) → k (answer (found (reached (r .row) (few-down (≺→≼ {r .at} {y} (sooner r a)) (few-vis x v))) (r .is) (r .from) (r .to))) }

-- An answer passed on, at a later position still before the end.
later : ∀ {A B : Set} {P : A → Set} {P′ : B → Set} {u} {t : EmissionSet A} {t′ : EmissionSet B}
      → (r : Found P u t) → ∀ {k b} → t′ k (out b) → P′ b → r .at ≺ k → k ≺ shutAt u → Found P′ u t′
later {u = u} r {k} x p h l = found x p (≺-trans {u} {r .at} {k} (r .from) h) l

------------------------------------------------------------------------
-- What never waits for an end

-- Before `u`'s end, if in its instant.
Before : Pos → Pos → Set
Before u y = instant u ≡ instant y → y ≺ shutAt u

before-down : ∀ u {q l} → Own l → Before u q → Before u (q ⊕ [ l ])
before-down u {q} {l} o h e = ahead {q} {u} [] o (h (trans e (inst-⊕ q [ l ])))

-- A reading that never waits for `u`'s end.
Quiet : ∀ {A : Set} → Pos → Den A → Set
Quiet u = Keep {Before u} λ {q} {l} → before-down u {q} {l}

vac-at : ∀ {A : Set} {d : Den A} {C P p} → (∀ {u} → p ≺ shutAt u → C u ⊎ Quiet u d) → At d C P p
vac-at h .reads lt .answers x v (asked e past) k with h lt
... | inj₁ c = k (excused c)
... | inj₂ q = past (q .Keep.keeps _ (λ _ → lt) x e)

-- A property a reading's answers have, weakened, and its excuses widened.
widen : ∀ {A : Set} {t : EmissionSet A} {C C′ : Pos → Set} {P u} → (C u → C′ u) → Ans C P u t → Ans C′ P u t
widen f g .answers x v a k = g .answers x v a λ { (excused c) → k (excused (f c)) ; (answer r) → k (answer r) }

------------------------------------------------------------------------
-- One input

map-at : ∀ {A B : Set} {f : A → B} {d : Den A} {C} {P : A → Set} {P′ : B → Set} {p}
       → (∀ {a} → P a → P′ (f a)) → At d C P p → At (Op.map f d) C P′ p
map-at {f = f} {d} {C} {P} {P′} {p} h g .reads {u} lt = cut λ
  { (map-out x , _) v a → go x tt a ; (map-end x , _) v a → go x tt a }
  where
    go : ∀ {y e} → enter d p y e → Visible e → Asked u y → ¬ ¬ Got C P′ u (MapT f (enter d p))
    go x v a = through (λ r → now (found (map-out (r .row)) (h (r .is)) (r .from) (r .to))) (g .reads lt .answers x v a)

scan-at : ∀ {A B : Set} {f : B → A → B} {z : B} {d : Den A} {C} {P : A → Set} {P′ : B → Set} {p}
        → (∀ {b a} → P a → P′ (f b a)) → At d C P p → At (Op.scan f z d) C P′ p
scan-at {f = f} {z} {d} {C} {P} {P′} {p} h g .reads {u} lt = cut λ
  { (Scan.sval ac , _) v a → go (proj₂ (acc-at ac)) tt a ; (Scan.send x , _) v a → go x tt a }
  where
    go : ∀ {y e} → enter d p y e → Visible e → Asked u y → ¬ ¬ Got C P′ u (Scan.ScanT f z (enter d p))
    go x v a = through (λ r k → fold f z (enter d p) (few-of d p (r .row) tt) (r .row) λ { (_ , ac) → k (found (Scan.sval ac) (h (r .is)) (r .from) (r .to)) })
                       (g .reads lt .answers x v a)

take-at : ∀ {A : Set} {i} {keep : A → Bool} {d : Den A} {C} {P : A → Set} {p}
        → (∀ {a} → P a → T (keep a)) → At d C P p → At (Op.takeWhile i keep d) C P p
take-at {i = i} {keep} {d} {C} {P} {p} h g .reads {u} lt = cut λ
  { (TakeWhile.pass x _ nf , _) v a         → go x tt nf a
  ; (TakeWhile.fail {q} x _ nf _ , _) v a   → go x tt nf (ask-down q [] own-ix a)
  ; (TakeWhile.stop {q} x _ nf , _) v a     → go x tt nf (ask-down q [] own-last a)
  ; (TakeWhile.tend x nf , _) v a           → go x tt nf a }
  where
    open TakeWhile i keep (enter d p) using (Failed; TakeT; pass)
    go : ∀ {y e} → enter d p y e → Visible e → ¬ Failed y → Asked u y → ¬ ¬ Got C P u TakeT
    go {y} x v nf a = through (λ r → now (found (pass (r .row) (h (r .is)) λ { (q , b , z , nk , qk) → nf (q , b , z , nk , ≺-trans {q} {r .at} {y} qk (sooner r a)) })
                                                (r .is) (r .from) (r .to)))
                              (g .reads lt .answers x v a)

defer-at : ∀ {A : Set} {d : Den A} {C} {P : A → Set} {p} → At d C P (p ⊕ [ ix 1 ]) → At (Op.defer d) C P p
defer-at {p = p} g .reads {u} lt = cut λ { (body x , _) v a →
  through (λ r → now (found (body (r .row)) (r .is) (r .from) (r .to))) (g .reads (ahead {p} {u} [] own-ix lt) .answers x v a) }

-- A joined run: its answer is heard by whoever joined before it.
hot-at : ∀ {A : Set} {t : EmissionSet A} {C C′ : Pos → Set} {P : A → Set} {P′ : A → Set} {p}
       → (∀ {u} → p ≺ shutAt u → Ans C P u t) → (∀ {u} → C u → C′ u)
       → (∀ {u} → p ≺ shutAt u → (r : Found P u t) → C′ u ⊎ (p ≺ r .at × P′ (r .val))) → At (hot t) C′ P′ p
hot-at {t = t} {C} {C′} {P} {P′} {p} g w split .reads {u} lt = cut λ
  { (shown {q} {out _} x _ _ , _) v a → go x tt (ask-down q [] own-sub a)
  ; (ended {q} x _ , _) v a           → go x tt (ask-down q [] own-sub a)
  ; (late _ _ , _) v a                → λ _ → Asked.past a (ahead {p} {u} [] own-last lt) }
  where
    go : ∀ {y e} → t y e → Visible e → Asked u y → ¬ ¬ Got C′ P′ u (Rejoin p t)
    go x v a k = g lt .answers x v a λ
      { (excused c) → k (excused (w c))
      ; (answer r) → heard r (split lt r) }
      where
        heard : (r : Found P u t) → C′ u ⊎ (p ≺ r .at × P′ (r .val)) → ⊥
        heard r (inj₁ c)        = k (excused c)
        heard r (inj₂ (pk , o)) = k (answer (later r (shown (r .row) tt pk) o (≺-ext (r .at) []) (ahead {r .at} {u} [] own-sub (r .to))))

------------------------------------------------------------------------
-- Joiners

-- A lane's subscription is admissible.
kid-ok : ∀ {A : Set} {H p q e} {o : EmissionSet A} → Ok H p → InvAt H p o → o q e → Ok H (q ⊕ [ ix 1 ])
kid-ok {q = q} ok I x = ok-in ok (step (inW (InvAt.world I x)) plain-ix) (real-snoc q plain-ix (InvAt.real I x))

-- A joiner's shown rows are a lane's, or its outer's end.
module _ {A B : Set} {Lane : Pos → A → EmissionSet B} {o : EmissionSet A} {Over Runs : Pos → Set} {Cut : Pos → Pos → Set} {Hand : Pos → Set}
         {C : Pos → Set} {P : B → Set} {u : Pos} where
  private
    J = Joining.JoinT Lane o (λ _ _ → ⊥) Over Runs Cut Hand

  joiner-ans : (∀ {y} → o y end → Asked u y → ¬ ¬ Got C P u J)
             → (∀ {q a y e} → o q (out a) → Runs q → Lane q a y e → ¬ Cut q y → Visible e → Asked u y → ¬ ¬ Got C P u J)
             → Ans C P u (Truncate J)
  joiner-ans outer lanes = cut λ
    { (Joining.oend x _ , _) v a                       → outer x a
    ; (Joining.lane {e = out _} x R y nc _ , _) v a    → lanes x R y nc tt a
    ; (Joining.lend x R y nc _ _ , _) v a              → lanes x R y nc tt a
    ; (Joining.run () _ , _)
    ; (Joining.rend () _ _ , _) }

-- Lanes at their values' second children.
module LaneAt {A B : Set} {H p} (ok : Ok H p) {f : A → Den B} {d : Den A} (Is : InvD H d) (If : ∀ a → InvD H (f a))
              (Runs : Pos → Set) (Cut : Pos → Pos → Set) (up : ∀ {q k k′} → k ≺ k′ → Cut q k → Cut q k′)
              {C : Pos → Set} {Pₒ : A → Set} {P : B → Set} where
  o = enter d p
  Io = Is p ok
  open Joining (LaneOf f) o (λ _ _ → ⊥) (λ c → Σ Pos λ c₀ → o c₀ end × c₀ ≼ c) Runs Cut (λ _ → ⊥) using (JoinT; lane)

  lanes-at : At d C Pₒ p → (∀ {u} → Found Pₒ u o → Found P u JoinT) → (∀ {q a} → o q (out a) → At (f a) C P (q ⊕ [ ix 1 ]))
           → ∀ {u} → p ≺ shutAt u → Ans C P u (Truncate JoinT)
  lanes-at g turn gl {u} lt = joiner-ans (λ x a → outer x tt a) λ {q} {b} {y} x R z nc v a → by {q} {b} {y} x R z nc v a (≼-or-≻ (shutAt u) (q ⊕ [ ix 1 ]))
    where
      outer : ∀ {y e} → o y e → Visible e → Asked u y → ¬ ¬ Got C P u JoinT
      outer x v a = through (λ r → now (turn r)) (g .reads lt .answers x v a)

      by : ∀ {q b y e} → o q (out b) → Runs q → LaneOf f q b y e → ¬ Cut q y → Visible e → Asked u y
         → (shutAt u ≼ (q ⊕ [ ix 1 ]) ⊎ (q ⊕ [ ix 1 ]) ≺ shutAt u) → ¬ ¬ Got C P u JoinT
      by {q} {b} {y} x R (z , sy) nc v a (inj₁ le) = outer x tt (ask-down q [] own-ix (ask-mid {u} {q ⊕ [ ix 1 ]} {y} le sy a))
      by {q} {b} {y} x R (z , sy) nc v a (inj₂ l) = through
        (λ r → now (found (lane x R (r .row , past-sub (If b (q ⊕ [ ix 1 ]) (kid-ok ok Io x)) (r .row)) (λ c → nc (up {q} {r .at} {y} (sooner r a) c)) tt) (r .is) (r .from) (r .to)))
        (gl x .reads l .answers z v a)

-- A bounded merge's lane, late, was freed by one that ended late.
module BoundAt {A B : Set} {H p} (ok : Ok H p) (n : ℕ) {f : A → Den B} {d : Den A} (Is : InvD H d) (If : ∀ a → InvD H (f a))
               {C : Pos → Set} {P : B → Set} where
  o = enter d p
  open Bounded n f o using (JoinT; lane; Sub; room; freed; queued)
  open BoundedI ok n f If (Is p ok) using (okS; LI; kth-lane; ending)
  open Nths o using (nth-val)

  bound-at : At d C (λ _ → ⊥) p → (∀ {i q s a} → Sub i q s a → Ok H s → At (f a) C P s) → At (Op.flatMap (mergeᶠ (just n)) f d) C P p
  bound-at g gl .reads {u} lt = joiner-ans (λ x a → outer x tt a) λ { {y = y} x _ (i , s , sb , z , sy) _ v a → by i (<-wellFounded i) {y = y} sb z sy v a }
    where
      outer : ∀ {y e} → o y e → Visible e → Asked u y → ¬ ¬ Got C P u JoinT
      outer x v a = through (λ r → ⊥-elim (r .is)) (g .reads lt .answers x v a)

      by : ∀ i → Acc _<_ i → ∀ {q s b y e} → Sub i q s b → enter (f b) s y e → s ≺ y → Visible e → Asked u y → ¬ ¬ Got C P u JoinT
      by i (acc rs) {q} {s} {b} {y} sb z sy v a with ≼-or-≻ (shutAt u) s
      ... | inj₂ l = through (λ r → now (found (lane (nth-val (proj₁ sb)) (i , b , proj₁ sb) (i , s , sb , r .row , past-sub (LI sb) (r .row)) (λ ()) tt) (r .is) (r .from) (r .to)))
                             (gl sb (okS sb) .reads l .answers z v a)
      ... | inj₁ le with proj₂ sb
      ...   | room _    = outer (nth-val (proj₁ sb)) tt (ask-down q [] own-ix (ask-mid {u} {s} {y} le sy a))
      ...   | freed _ _ = outer (nth-val (proj₁ sb)) tt (ask-down q [] own-ix (ask-mid {u} {s} {y} le sy a))
      ...   | queued {c} _ _ kc _ _ with kth-lane i kc
      ...     | ending {j} j<i (_ , _ , _ , nj , stj , z′ , sc) refl = by j (rs j<i) {y = c} (nj , stj) z′ sc tt (ask-down c [] own-ix (ask-mid {u} {s} {y} le sy a))

------------------------------------------------------------------------
-- FlatMap

exhaust-runs : ∀ {A B : Set} (f : A → Den B) (o : EmissionSet A) → Pos → Set
exhaust-runs f o = Exhaust.Run f o

-- An operator whose outer answers nothing itself.
flat-at : ∀ {A B : Set} {H p} (ok : Ok H p) op {f : A → Den B} {d : Den A} → InvD H d → (∀ a → InvD H (f a)) → ∀ {C} {P : B → Set}
        → At d C (λ _ → ⊥) p → (∀ a {q} → Ok H q → At (f a) C P q) → At (Op.flatMap op f d) C P p
flat-at ok (mergeᶠ nothing) Is If g gl .reads =
  LaneAt.lanes-at ok Is If _ (λ _ _ → ⊥) (λ _ ()) g (λ r → ⊥-elim (r .is)) (λ {_} {a} x → gl a (kid-ok ok (Is _ ok) x))
flat-at ok (mergeᶠ (just n)) Is If g gl = BoundAt.bound-at ok n Is If g λ {_} {_} {_} {a} _ → gl a
flat-at {p = p} ok switchᶠ {f} {d} Is If g gl .reads =
  LaneAt.lanes-at ok Is If _ (Superseded (enter d p)) (λ {_} {k} {k′} l → λ { (q , a , x , qq , qk) → q , a , x , qq , ≺-trans {q} {k} {k′} qk l })
    g (λ r → ⊥-elim (r .is)) (λ {_} {a} x → gl a (kid-ok ok (Is _ ok) x))
flat-at {p = p} ok exhaustᶠ {f} {d} Is If g gl .reads =
  LaneAt.lanes-at ok Is If (exhaust-runs f (enter d p)) (λ _ _ → ⊥) (λ _ ()) g (λ r → ⊥-elim (r .is)) (λ {_} {a} x → gl a (kid-ok ok (Is _ ok) x))

-- A list whose first element answers.
data Leads {A : Set} (P : A → Set) : List A → Set where
  leads : ∀ {x xs} → P x → Leads P (x ∷ xs)

of-lead : ∀ {A : Set} {P : A → Set} {xs} s → Leads P xs → Σ A λ x → enter (Op.of xs) s (s ⊕ [ ix 0 ]) (out x) × P x
of-lead s (leads {x} {xs} p) = x , (at-out , of-reach s 0 (x ∷ xs) {s ⊕ [ ix 0 ]} {out x}) , p

-- Each value read out as a list.
each-at : ∀ {A B : Set} {H p} (ok : Ok H p) {g : A → List B} {d : Den A} → InvD H d → (∀ a → InvD H (Op.of (g a))) → ∀ {C} {Pₒ : A → Set} {P : B → Set}
        → (∀ {a} → Pₒ a → Leads P (g a)) → (∀ xs {q} → At (Op.of xs) C P q) → At d C Pₒ p → At (Op.flatMap (mergeᶠ nothing) (λ a → Op.of (g a)) d) C P p
each-at {p = p} ok {g} {d} Is If {P = P} h vac gd .reads = LaneAt.lanes-at ok Is If _ (λ _ _ → ⊥) (λ _ ()) gd turn (λ {_} {a} _ → vac (g a))
  where
    turn : ∀ {u} → Found _ u (enter d p) → Found P u _
    turn r with of-lead (r .at ⊕ [ ix 1 ]) (h (r .is))
    ... | _ , x , px = later r (Joining.lane (r .row) tt (x , ≺-ext k₁ []) (λ ()) tt) px (≺-trans {r .at} {k₁} {k₁ ⊕ [ ix 0 ]} (≺-ext (r .at) []) (≺-ext k₁ []))
                         (ahead {k₁} {_} [] own-ix (ahead {r .at} {_} [] own-ix (r .to)))
      where k₁ = r .at ⊕ [ ix 1 ]
