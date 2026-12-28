{-# OPTIONS --safe --guardedness #-}

-- WHAT IT IS FOR A SUBTERM'S CUTS TO CORRESPOND (`Rel`): the record
-- `simultaneous.TableRel.rel` builds former by former, and the tables'
-- rows (`TR`) and shapes (`Sh`) it is stated over.
module simultaneous.TableCorr where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Bool using (T)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]) renaming (map₁ to ⊎-map₁)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; inside; tick; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; pin; Unpinned; EmissionSet; _≺_; _≼_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (rows)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.Attribution using (One; Shown; Live)

open import simultaneous.TableKit using (Got; TR; M)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- TWO RUNS CORRESPOND along `φ`, subscribed at `s` and `s*`: each
-- unpinned plain row on its image, a late skip put late instead, as
-- every pin is (`put`, homed in the subscription's instant or a carried
-- row's before it), past the run's end too, where a joiner still live
-- shows its lane's pins; each shown elaborated row back on a plain one; each
-- live elaborated row in the subscription's instant or a carried row's,
-- the image at or before it unless the row leads its instant (an async
-- step's `begin` comes before the step's value), or heard from a hot; the images keeping the
-- order and the instants of the rows they image.
--
-- A pin is put on an elaborated pin whose connect has no image of a value
-- past the plain connect before it, and a pin or a skip no later than the
-- image of any row after it: what a takeWhile keeps of one, it keeps of
-- the other.
--
-- A LATE row (`Late`) has no image to speak of, only a late placement: a
-- skip a hot's pin or late row became for its reader, whose image the
-- source never placed.  The order facts are over the rest.
--
-- A HEARD row (`Hd`) is the elaborated side's alone: a flatMap's scan
-- watches every hot in scope, so it shows a skip in an instant a hot emits
-- in though nothing of the plain run is in that instant.  A row is placed
-- or heard; which rows are heard is the subterm's own (`Rel.Hd`), and
-- `simultaneous.TableEnv.Out` ties each to a hot's row.
record Corr {A : Set} (s s* : Pos) (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late Hd : Pos → Set) (L : EmissionSet A) (L* : EmissionSet (IE A)) : Set where
  Imaged : Pos → Ev A → Set
  Imaged k e = Σ (Ev (IE A)) λ e′ → L* (φ k) e′ × M e e′

  Homed : Pos → Set
  Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → L k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  PutAt : Pos → Set
  PutAt k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → L* l e′ × Put k l) × Homed k

  -- No unpinned row of its instant lies before `k`.
  Leads : Pos → Set
  Leads k = ∀ {k′ e′} → L k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  -- A pin put on an elaborated pin, its connect's past the plain one's.
  PinAt : Pos → Pos → Set
  PinAt k p = (Σ Pos λ l → Σ Pos λ p′ → L* l (pin p′) × Put k l
                × (∀ {k₀ a} → L k₀ (out a) → φ k₀ ≺ p′ → k₀ ≺ p))
            × Homed k

  field
    row→   : ∀ {k e} → L k e → Unpinned e → (Imaged k e × ¬ Late k) ⊎ (e ≡ skip × Late k × PutAt k)
    late-put : ∀ {k e} → Late k → L k e → e ≡ skip × PutAt k
    pin→   : ∀ {k p} → L k (pin p) → PinAt k p
    put-before : ∀ {k l k′ e′} → L k skip → Put k l → L k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′
    pin-before : ∀ {k p l k′ e′} → L k (pin p) → Put k l → L k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′
    shown← : ∀ {l e′} → L* l e′ → Shown (One valuesOf) e′
           → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ k × L k e × Unpinned e × ¬ Late k × M e e′
    place  : ∀ {m e′} → L* m e′ → Live L* m
           → (instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev A) λ e → L k e × Unpinned e × ¬ Late k × Imaged k e × (φ k ≼ m ⊎ Leads k) × instantOf (φ k) ≡ instantOf m) ⊎ Hd m
    mono   : ∀ {k k′ e e′} → L k e → L k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′ → k ≺ k′ → φ k ≺ φ k′
    inst   : ∀ {k k′ e e′} → L k e → L k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′
           → (instantOf (φ k) ≡ instantOf (φ k′) ⇔ instantOf k ≡ instantOf k′)
    home   : ∀ {k e} → L k e → Unpinned e → ¬ Late k → (instantOf (φ k) ≡ instantOf s* ⇔ instantOf k ≡ instantOf s)

-- A late row is a skip: a row that is not is not late.
nl-ev : ∀ {A s s* φ Put Late Hd} {L : EmissionSet A} {L* : EmissionSet (IE A)} → Corr s s* φ Put Late Hd L L*
      → ∀ {k e} → L k e → ¬ e ≡ skip → ¬ Late k
nl-ev C x ns lt = ns (proj₁ (Corr.late-put C lt x))

-- A table's positions.
keys : ∀ {X : Set} → Maybe (Tb.Listed X) → List Pos
keys nothing  = []
keys (just L) = map proj₁ (rows L)

in-keys : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {k e} → TR m k e → k ∈ keys m
in-keys (L , refl , r) = ∈-map⁺ proj₁ r

-- A correspondence carries to runs holding the same rows.
corr-≃ : ∀ {A s s* φ Put Late Hd} {L K : EmissionSet A} {L* K* : EmissionSet (IE A)}
       → (∀ {k e} → L k e → K k e) → (∀ {k e} → K k e → L k e)
       → (∀ {k e} → L* k e → K* k e) → (∀ {k e} → K* k e → L* k e)
       → Corr s s* φ Put Late Hd L L* → Corr s s* φ Put Late Hd K K*
corr-≃ {A} {s} {s*} {φ} {Put} {Late} {Hd} {L} {K} {L*} {K*} to from to* from* C = record
  { row→ = λ x un → [ (λ { (im , nl) → inj₁ (imaged im , nl) }) , (λ { (eq , lt , pa) → inj₂ (eq , lt , putAt pa) }) ] (C.row→ (from x) un)
  ; late-put = λ lt x → let (eq , pa) = C.late-put lt (from x) in eq , putAt pa
  ; pin→ = λ x → pinAt (C.pin→ (from x))
  ; put-before = λ x pl x′ un′ nl lt → C.put-before (from x) pl (from x′) un′ nl lt
  ; pin-before = λ x pl x′ un′ nl lt → C.pin-before (from x) pl (from x′) un′ nl lt
  ; shown← = λ y sh → let (k , e , eq , x , un , nl , m) = C.shown← (from* y) sh in k , e , eq , to x , un , nl , m
  ; place = λ {m} y lv → ⊎-map₁ [ inj₁ , (λ { (k , e , x , un , nl , im , le , eq) → inj₂ (k , e , to x , un , nl , imaged im , leadsOr {k} {m} le , eq) }) ] (C.place (from* y) (λ yc → lv (to* yc)))
  ; mono = λ x x′ → C.mono (from x) (from x′)
  ; inst = λ x x′ → C.inst (from x) (from x′)
  ; home = λ x → C.home (from x)
  }
  where
    module C = Corr C

    Imaged : Pos → Ev A → Set
    Imaged k e = Σ (Ev (IE A)) λ e′ → K* (φ k) e′ × M e e′

    imaged : ∀ {k e} → C.Imaged k e → Imaged k e
    imaged (e′ , y , m) = e′ , to* y , m

    Homed : Pos → Set
    Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → K k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

    homed : ∀ {k} → C.Homed k → Homed k
    homed (inj₁ eq) = inj₁ eq
    homed (inj₂ (k₀ , e₀ , x , un , nl , im , lt , eq)) = inj₂ (k₀ , e₀ , to x , un , nl , imaged im , lt , eq)

    leadsOr : ∀ {k m} → φ k ≼ m ⊎ C.Leads k → φ k ≼ m ⊎ (∀ {k′ e′} → K k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
    leadsOr (inj₁ le) = inj₁ le
    leadsOr (inj₂ ld) = inj₂ (λ x → ld (from x))

    putAt : ∀ {k} → C.PutAt k → (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → K* l e′ × Put k l) × Homed k
    putAt ((l , e′ , y , pl) , h) = (l , e′ , to* y , pl) , homed h

    pinAt : ∀ {k p} → C.PinAt k p
          → (Σ Pos λ l → Σ Pos λ p′ → K* l (pin p′) × Put k l × (∀ {k₀ a} → K k₀ (out a) → φ k₀ ≺ p′ → k₀ ≺ p)) × Homed k
    pinAt ((l , p′ , y , pl , past) , h) = (l , p′ , to* y , pl , λ x lt → past (from x) lt) , homed h

-- A CUT A RECORD SPEAKS FOR (`Sp`): one where its subscription is
-- aligned with every hot in scope.  A record's facts about a cut's own
-- correspondence hold there only, each asking for it as an instance.
record OkAt (Sp : ℕ → Set) (N : ℕ) : Set where
  constructor okAt
  field at-ok : Sp N
open OkAt public

-- Every cut: a record with no hot in scope speaks for all.
Every : ℕ → Set
Every _ = ⊤

instance
  every : ∀ {N} → OkAt Every N
  every = okAt tt

-- EACH ELABORATED OVERRUN IS NO EARLIER THAN A PLAIN ONE.
Overs : (Pos → Set) → (Pos → Set) → Set
Overs V V* = ∀ {b*} → V* b* → Σ Pos λ b → V b × tick b ≤ tick b*

-- WHAT EVERY TABLE OF CUTS OWES, on either side alone: it is a run's.
-- There is one, of one event per position, none under another's, a pin
-- inside its connect, every row and every pin's connect at or past the
-- subscription.  Every program's tables do
-- (`simultaneous.TableSide.tab-side`), so no former proves it of its own.
record Side {X : Set} (P : ℕ → Maybe (Tb.Listed X)) (s : Pos) : Set where
  field
    func      : ∀ {N y e e′} → TR (P N) y e → TR (P N) y e′ → e ≡ e′
    flat      : ∀ {N y e l ys e′} → TR (P N) y e → TR (P N) (y ⊕ (l ∷ ys)) e′ → ⊥
    pin-in    : ∀ {N l r} → TR (P N) l (pin r) → T (inside r l)
    got       : ∀ N → Got (P N)
    after     : ∀ {N k e} → TR (P N) k e → s ≼ k
    pin-after : ∀ {N l r} → TR (P N) l (pin r) → s ≼ r

-- A SUBTERM'S CUTS CORRESPOND, each along its own map and late
-- placement, read off the two families of tables, each table a run's
-- (`side`, `side*`), every image at or past the subscription.
--
-- WHERE EACH CUT RUNS OVER is the index (`V`, `V*`,
-- `simultaneous.Overrun`): the elaborated cut overruns in no instant
-- before every plain overrun (`over`), so where the plain cut is the
-- plain program, the elaborated cut is the elaborated one.
--
-- LATE ROWS (`Late`) have no image: the order facts are over the rest.
record Rel {A : Set} (Sp : ℕ → Set) (P : ℕ → Maybe (Tb.Listed A)) (Q : ℕ → Maybe (Tb.Listed (IE A))) (V V* : ℕ → Pos → Set) (s s* : Pos) : Set₁ where
  field
    φ       : ℕ → Pos → Pos
    Put     : ℕ → Pos → Pos → Set
    Late    : ℕ → Pos → Set
    Hd      : ℕ → Pos → Set
    side    : Side P s
    side*   : Side Q s*
    corr    : ∀ N ⦃ _ : OkAt Sp N ⦄ → Corr s s* (φ N) (Put N) (Late N) (Hd N) (TR (P N)) (TR (Q N))
    over    : ∀ N ⦃ _ : OkAt Sp N ⦄ → Overs (V N) (V* N)
    after-φ : ∀ {N k e} ⦃ _ : OkAt Sp N ⦄ → TR (P N) k e → Unpinned e → ¬ Late N k → s* ≼ φ N k

  open Side side public
  open Side side* public renaming (func to func*; flat to flat*; pin-in to pin-in*; got to got*; after to after*; pin-after to pin-after*)
