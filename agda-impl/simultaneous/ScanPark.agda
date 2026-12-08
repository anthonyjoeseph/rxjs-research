{-# OPTIONS --guardedness #-}

-- FLATMAP'S SCAN PARKS ROUTES ONLY WHILE A CONNECT HOLDS ITS INSTANT
-- (`past-park`): a cut parks only when one holds it, an unpark empties
-- the park when none does, and a new instant or its over empties it too.
-- Only a connect's report moves the live routes (`live-last`): the entry
-- an index holds is the last report of that index, or none.
module simultaneous.ScanPark where

open import Data.Bool using (true; false; _∧_; _∨_; if_then_else_)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊓_)
import Data.Nat as ℕ
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; sym; cong)
open import Relation.Nullary using (does; yes; no)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (Flat; outerB; laneB; closeB; isZero; lone; module Elaborate)
open import simultaneous.HeldComb using (past; init)
open import simultaneous.ScanLive using (holds-at)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; Out; Input; react; onMark; begun; entered;
  bump; share; stopped; overed; cut; unpark; arrive; ended; burstOver; left; anyHolds; holds; setAt; anew; stops)

Row : Set → Set
Row B = Pos × Ev (Maybe (Input B))

------------------------------------------------------------------------
-- Parked only while held

Parked : Flat Pos → Set
Parked s = Flat.parked s ≡ 0 ⊎ anyHolds (Flat.at s) (Flat.live s) ≡ true

-- A step beside a connect's: the live routes untouched, parking kept.
record Kept (s s′ : Flat Pos) : Set where
  constructor kept
  field
    live≡ : Flat.live s′ ≡ Flat.live s
    park  : Parked s → Parked s′

kept-trans : ∀ {s₁ s₂ s₃} → Kept s₁ s₂ → Kept s₂ s₃ → Kept s₁ s₃
kept-trans (kept l₁ p₁) (kept l₂ p₂) = kept (trans l₂ l₁) (λ x → p₂ (p₁ x))


-- Emptied: a new instant, or its over.
emptied : ∀ {s s′} → Flat.live s′ ≡ Flat.live s → Flat.parked s′ ≡ 0 → Kept s s′
emptied l z = kept l (λ _ → inj₁ z)

cut-kept : ∀ {B} k n s → Kept s (proj₁ (cut {B} k n s))
cut-kept k n s with Flat.spent s | anyHolds (Flat.at s) (Flat.live s) in h
... | true  | _     = kept refl (λ x → x)
... | false | true  = kept refl (λ _ → inj₂ h)
... | false | false = kept refl (λ x → x)

bump-kept : ∀ b f s → Kept s (bump b f s)
bump-kept outerB f s = kept refl (λ x → x)
bump-kept laneB  f s = kept refl (λ x → x)
bump-kept closeB f s = kept refl (λ x → x)

entered-kept : ∀ b n s → Kept s (entered b n s)
entered-kept b n s with does (n ≟ᵖ Flat.at s)
... | true  = bump-kept b suc s
... | false = kept-trans (emptied refl refl) (bump-kept b suc (anew n s))

begun-kept : ∀ {B} b n s → Kept s (proj₁ (begun {B} b n s))
begun-kept b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
... | true  = kept refl (λ x → x)
... | false = entered-kept b n s

stopped-kept : ∀ {B} b n s k → Kept s (proj₁ (stopped {B} b n s k))
stopped-kept b n s zero    = kept refl (λ x → x)
stopped-kept b n s (suc _) = kept-trans (bump-kept b (_∸ 1) s) (cut-kept 1 n (bump b (_∸ 1) s))

overed-kept : ∀ {B} n s → Kept s (proj₁ (overed {B} n s))
overed-kept n s with Flat.spent s
... | true  = kept refl (λ x → x)
... | false = emptied refl refl

arrive-kept : ∀ {B} op n s → Kept s (proj₁ (arrive {B} op n s))
arrive-kept (mergeᶠ (just _)) n s = kept refl (λ x → x)
arrive-kept (mergeᶠ nothing)  n s = kept refl (λ x → x)
arrive-kept switchᶠ           n s = kept-trans (kept refl (λ x → x)) (cut-kept (Flat.lanes s) n (record s { active = 0 ; lanes = 0 }))
arrive-kept exhaustᶠ          n s = kept refl (λ x → x)

ended-kept : ∀ {B} k n s → Kept s (proj₁ (ended {B} k n s))
ended-kept k n s with isZero (Flat.queue s)
... | false = kept refl (λ x → x)
... | true with Flat.finished s ∧ isZero (Flat.active s)
...   | true  = kept refl (λ x → x)
...   | false = kept-trans (kept refl (λ x → x)) (cut-kept (k + Flat.held s) n (record s { held = 0 }))

burst-kept : ∀ {B} h n s → Kept s (proj₁ (burstOver {B} h n s))
burst-kept true  n s = kept refl (λ x → x)
burst-kept false n s = kept-trans (kept refl (λ x → x)) (cut-kept (Flat.held s) n (record s { held = 0 }))

left-kept : ∀ {B} n s → Kept s (proj₁ (left {B} n s))
left-kept n s with isZero (Flat.active s) ∧ isZero (Flat.queue s)
... | true  = kept refl (λ x → x)
... | false = kept-trans (kept refl (λ x → x)) (cut-kept (Flat.outer s) n (record s { outer = 0 }))

onMark-kept : ∀ {B} op b mk n s → Kept s (proj₁ (onMark {B} op b s mk n))
onMark-kept op b begin         n s = begun-kept b n s
onMark-kept op b stop          n s = stopped-kept b n s (if Flat.spent s then 0 else share b s)
onMark-kept op b over          n s = overed-kept n s
onMark-kept op b outerOpen     n s = arrive-kept op n s
onMark-kept op b outerClose    n s = kept refl (λ x → x)
onMark-kept op b laneStart     n s = kept refl (λ x → x)
onMark-kept op b (laneDone kd) n s =
  kept-trans (kept refl (λ x → x)) (ended-kept (kd ⊓ Flat.lanes s) n (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ kd ; dead = true }))
onMark-kept op b burstEnd      n s = burst-kept (isZero (Flat.held s) ∨ Flat.dead s) n s
onMark-kept op b outerDone     n s = kept-trans (kept refl (λ x → x)) (left-kept n (record s { finished = true }))
onMark-kept op b subscribed    n s = kept refl (λ x → x)
onMark-kept op b completed     n s = kept refl (λ x → x)

-- A branch's row keeps the live routes and the parking.
react-kept : ∀ {B} op (o : Out B) b v → Kept (proj₁ o) (proj₁ (react op o (just (inj₁ (b , v)))))
react-kept op o b (instEmit (value w) n) = kept refl (λ x → x)
react-kept op o b (instEmit (mark mk) n) = onMark-kept op b mk n (proj₁ o)

unpark-park : ∀ {B} n s → Parked (proj₁ (unpark {B} n s))
unpark-park n s with anyHolds (Flat.at s) (Flat.live s) in h
... | true  = inj₂ h
... | false = inj₁ refl

unpark-live : ∀ {B} n s → Flat.live (proj₁ (unpark {B} n s)) ≡ Flat.live s
unpark-live n s with anyHolds (Flat.at s) (Flat.live s)
... | true  = refl
... | false = refl

react-park : ∀ {B} op (o : Out B) x → Parked (proj₁ o) → Parked (proj₁ (react op o x))
react-park op o (just (inj₁ (b , v))) p = Kept.park (react-kept op o b v) p
react-park op o (just (inj₂ (i , r))) p = unpark-park _ (record (proj₁ o) { live = setAt i r (Flat.live (proj₁ o)) })
react-park op o nothing               p = p

-- THE SCAN PARKS ONLY WHILE HELD, past any rows.
past-park : ∀ {B} op (o : Out B) rx → Parked (proj₁ o) → Parked (proj₁ (past op o rx))
past-park op o []                  p = p
past-park op o ((q , out x) ∷ rx)  p = past-park op (react op o x) rx (react-park op o x p)
past-park op o ((q , end) ∷ rx)    p = p
past-park op o ((q , skip) ∷ rx)   p = past-park op o rx p
past-park op o ((q , pin _) ∷ rx)  p = past-park op o rx p

init-park : ∀ {B} → Parked (proj₁ (init {B}))
init-park = inj₁ refl

-- AN UNPARK SENDS NO STOP while nothing is parked or a route is held.
unpark-free : ∀ {B} s {n k} → Parked s → instEmit (mark stop) k ∈ proj₂ (unpark {B} n s) → ⊥
unpark-free s p i with anyHolds (Flat.at s) (Flat.live s)
unpark-free s p       () | true
unpark-free s (inj₁ z) i | false = none (Flat.parked s) z i
  where
    none : ∀ {B} {k′ n′} k → k ≡ 0 → instEmit (mark stop) k′ ∈ stops {B} k n′ → ⊥
    none zero refl ()
unpark-free s (inj₂ ()) i | false

------------------------------------------------------------------------
-- The live routes, by index

entry : ℕ → List Routes → Routes
entry i       []      = root , 0
entry zero    (x ∷ _) = x
entry (suc i) (_ ∷ σ) = entry i σ

holds-zero : ∀ {m n} → holds m (n , 0) ≡ true → ⊥
holds-zero {m} {n} h = proj₂ (holds-at {m} {n , 0} h) refl

entry-set : ∀ i r σ → entry i (setAt i r σ) ≡ r
entry-set zero    r []      = refl
entry-set zero    r (_ ∷ σ) = refl
entry-set (suc i) r []      = entry-set i r []
entry-set (suc i) r (_ ∷ σ) = entry-set i r σ

entry-other : ∀ i i′ r σ {m} → (i ≡ i′ → ⊥) → holds m (entry i (setAt i′ r σ)) ≡ true → holds m (entry i σ) ≡ true
entry-other zero    zero     r σ       ne h = ⊥-elim (ne refl)
entry-other zero    (suc i′) r []      {m} ne h = ⊥-elim (holds-zero {m} {root} h)
entry-other zero    (suc i′) r (x ∷ σ) ne h = h
entry-other (suc i) zero     r []      ne h = h
entry-other (suc i) zero     r (x ∷ σ) ne h = h
entry-other (suc i) (suc i′) r []      ne h = entry-other i i′ r [] (λ e → ne (cong suc e)) h
entry-other (suc i) (suc i′) r (x ∷ σ) ne h = entry-other i i′ r σ (λ e → ne (cong suc e)) h

-- A route set holding the instant holds it among the live.
setAt-holds : ∀ i r σ {m} → holds m r ≡ true → anyHolds m (setAt i r σ) ≡ true
setAt-holds zero    r []      h rewrite h = refl
setAt-holds zero    r (_ ∷ σ) h rewrite h = refl
setAt-holds (suc i) r []      {m} h rewrite setAt-holds i r [] h = ∨-zeroʳ (holds m (root , 0))
setAt-holds (suc i) r (x ∷ σ) {m} h rewrite setAt-holds i r σ h = ∨-zeroʳ (holds m x)

-- Another route holding the instant still holds it.
setAt-keeps : ∀ i r σ {m} → anyHolds m σ ≡ true → (holds m (entry i σ) ≡ true → ⊥) → anyHolds m (setAt i r σ) ≡ true
setAt-keeps i       r []      () _
setAt-keeps zero    r (x ∷ σ) {m} h ne with holds m x
... | true  = ⊥-elim (ne refl)
... | false rewrite h = ∨-zeroʳ (holds m r)
setAt-keeps (suc i) r (x ∷ σ) {m} h ne with holds m x
... | true  = refl
... | false = setAt-keeps i r σ h ne

------------------------------------------------------------------------
-- The live routes past a run

NoI : ∀ {B} → ℕ → List (Row B) → Set
NoI i rs = ∀ {k r} → (k , out (just (inj₂ (i , r)))) ∈ rs → ⊥

-- Where an index's held route came from: the start, or its last report.
Last : ∀ {B} → Out B → List (Row B) → ℕ → Pos → Set
Last {B} o rx i m = (holds m (entry i (Flat.live (proj₁ o))) ≡ true × NoI i rx)
                  ⊎ Σ (List (Row B)) λ ra → Σ Pos λ q → Σ Routes λ r → Σ (List (Row B)) λ rb
                    → rx ≡ ra ++ (q , out (just (inj₂ (i , r)))) ∷ rb × NoI i rb × holds m r ≡ true

private
  cons : ∀ {B} {o : Out B} {rx i m} q e → (∀ {k r} → (q , e) ≡ (k , out (just (inj₂ (i , r)))) → ⊥) → Last o rx i m
       → Last o ((q , e) ∷ rx) i m
  cons {o = o} q e ne (inj₁ (h , nb)) = inj₁ (h , λ { (here eq) → ne (sym eq) ; (there x) → nb x })
  cons {o = o} q e ne (inj₂ (ra , q′ , r , rb , refl , nb , hr)) = inj₂ ((q , e) ∷ ra , q′ , r , rb , refl , nb , hr)

-- THE ENTRY AN INDEX HOLDS past a run is its last report there, or the
-- start's.
live-last : ∀ {B} op (o : Out B) rx i {m} → (∀ {k} → (k , end) ∈ rx → ⊥)
          → holds m (entry i (Flat.live (proj₁ (past op o rx)))) ≡ true → Last o rx i m
live-last op o []                 i ne h = inj₁ (h , λ ())
live-last op o ((q , end) ∷ rx)   i ne h = ⊥-elim (ne (here refl))
live-last op o ((q , skip) ∷ rx)  i ne h = cons {o = o} q skip (λ ()) (live-last op o rx i (λ e → ne (there e)) h)
live-last op o ((q , pin c) ∷ rx) i ne h = cons {o = o} q (pin c) (λ ()) (live-last op o rx i (λ e → ne (there e)) h)
live-last {B} op o ((q , out x) ∷ rx) i {m} ne h = step x (live-last op (react op o x) rx i (λ e → ne (there e)) h)
  where
    step : ∀ x → Last (react op o x) rx i m → Last o ((q , out x) ∷ rx) i m
    step x (inj₂ (ra , q′ , r , rb , refl , nb , hr)) = inj₂ ((q , out x) ∷ ra , q′ , r , rb , refl , nb , hr)
    step (just (inj₁ (b , v))) (inj₁ (h′ , nb)) =
      cons {o = o} q _ (λ ()) (inj₁ (subst (λ σ → holds m (entry i σ) ≡ true) (Kept.live≡ (react-kept op o b v)) h′ , nb))
    step nothing (inj₁ (h′ , nb)) = cons {o = o} q _ (λ ()) (inj₁ (h′ , nb))
    step (just (inj₂ (i′ , r))) (inj₁ (h′ , nb)) with i ℕ.≟ i′
    ... | yes refl = inj₂ ([] , q , r , rx , refl , nb ,
                       subst (λ c → holds m c ≡ true) (entry-set i r (Flat.live (proj₁ o)))
                         (subst (λ σ → holds m (entry i σ) ≡ true) (unpark-live _ (record (proj₁ o) { live = setAt i r (Flat.live (proj₁ o)) })) h′))
    ... | no ne′ = cons {o = o} q _ (λ { refl → ne′ refl })
                     (inj₁ (entry-other i i′ r (Flat.live (proj₁ o)) ne′
                              (subst (λ σ → holds m (entry i σ) ≡ true) (unpark-live _ (record (proj₁ o) { live = setAt i′ r (Flat.live (proj₁ o)) })) h′)
                           , nb))
