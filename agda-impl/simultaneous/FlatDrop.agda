{-# OPTIONS --safe --guardedness #-}

-- WHERE THE SCAN'S COUNTERS RUN OUT: a step leaves them empty, live, only
-- by stopping routes it finds no connect in scope holding, or keeping a
-- state already empty, at the same instant, sending no begin.  So a run
-- that has begun an instant and ends with its counters empty and live
-- passes a last such drop, past which it sends no begin (`last-drop`).
module simultaneous.FlatDrop where

open import Data.Bool using (true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (zero; suc; _+_; _∸_; _⊓_)
open import Data.Nat.Properties using (+-suc; m⊓n+n∸m≡n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (does)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (Flat; outerB; laneB; closeB; isZero; lone; module Elaborate)
open import simultaneous.FlatSim using (tot; NoCB; park; holdₖ; hold₀; cut₀; outer₀)
open import simultaneous.HeldComb using (outRows; past; lay; lay-in)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Out; Input; react; onMark; begun; entered;
  stopped; overed; cut; unpark; arrive; ended; burstOver; left; anyHolds; share; bump)

-- An output sending no begin.
NoBegin : ∀ {B} → List (IE B) → Set
NoBegin xs = ∀ {n} → instEmit (mark begin) n ∈ xs → ⊥

-- Rows sending no begin.
NoBegins : ∀ {B} → List (Pos × Ev (IE B)) → Set
NoBegins rs = ∀ {k n} → (k , out (instEmit (mark begin) n)) ∈ rs → ⊥

-- A step from `s` keeping the counters empty: at the instant, live, and
-- sending no begin.
Kept : ∀ {B} → Flat Pos → Out B → Set
Kept s o = Flat.at s ≡ Flat.at (proj₁ o) × Flat.spent s ≡ false × tot s ≡ 0 × NoBegin (proj₂ o)

-- No connect in scope holds a route of the instant.
Dropped : Flat Pos → Set
Dropped s = anyHolds (Flat.at s) (Flat.live s) ≡ false

-- A step from `s` leaving its counters empty and live holdₖ them so, or
-- dropped them.
record Step {B} (s : Flat Pos) (o : Out B) : Set where
  constructor step
  field run : Flat.spent (proj₁ o) ≡ false → tot (proj₁ o) ≡ 0 → Kept s o ⊎ Dropped (proj₁ o)

private
  nb-nil : ∀ {B} → NoBegin {B} []
  nb-nil ()

  -- A state reached keeping its counters: empty before, the same instant.
  same : ∀ {B} {s s′ : Flat Pos} {xs : List (IE B)} → Flat.at s ≡ Flat.at s′ → Flat.spent s ≡ Flat.spent s′ → tot s ≡ tot s′
       → NoBegin xs → Step {B} s (s′ , xs)
  same ea es et nb = step λ sp t0 → inj₁ (ea , trans es sp , trans et t0 , nb)

  handed : ∀ k o x h p → k + (o + x + h + p) ≡ o + (k + x) + h + p
  handed = solve-∀

  emptied : ∀ k o h p → k + (o + 0 + h + p) ≡ o + k + h + p
  emptied = solve-∀

-- Routes cut from a state `s′` splitting `k` of `s`'s off.
cut-step : ∀ {B s} s′ k n → Flat.at s′ ≡ Flat.at s → Flat.spent s′ ≡ Flat.spent s → k + tot s′ ≡ tot s
         → Step {B} s (cut k n s′)
cut-step {s = s} s′ k n ea es et with Flat.spent s′ in sp′ | anyHolds (Flat.at s′) (Flat.live s′) in ah
... | true  | _     = step λ sp _ → ⊥-elim (t≢f (trans (sym sp′) sp))
  where
    t≢f : true ≡ false → ⊥
    t≢f ()
... | false | true  = same (sym ea) (trans (sym es) (sym sp′))
                        (trans (sym et) (sym (park (Flat.outer s′) (Flat.lanes s′) (Flat.held s′) (Flat.parked s′) k))) nb-nil
... | false | false = step λ _ _ → inj₂ ah

-- A lane's routes, holdₖ for its successor or cut.
ended-step : ∀ {B s} s₁ k n → Flat.at s₁ ≡ Flat.at s → Flat.spent s₁ ≡ Flat.spent s → k + tot s₁ ≡ tot s
           → Step {B} s (ended k n s₁)
ended-step {s = s} s₁ k n ea es et with Flat.queue s₁
... | suc _ = same (sym ea) (sym es) (trans (sym et) (sym (holdₖ (Flat.outer s₁) (Flat.lanes s₁) (Flat.held s₁) (Flat.parked s₁) k))) nb-nil
... | zero with Flat.finished s₁ | Flat.active s₁
...   | true  | zero  = same (sym ea) (sym es) (trans (sym et) (sym (holdₖ (Flat.outer s₁) (Flat.lanes s₁) (Flat.held s₁) (Flat.parked s₁) k))) nb-nil
...   | true  | suc _ = cut-step _ (k + Flat.held s₁) n ea es (trans (cut₀ k (Flat.outer s₁) (Flat.lanes s₁) (Flat.held s₁) (Flat.parked s₁)) et)
...   | false | _     = cut-step _ (k + Flat.held s₁) n ea es (trans (cut₀ k (Flat.outer s₁) (Flat.lanes s₁) (Flat.held s₁) (Flat.parked s₁)) et)

-- The outer ended, from a state agreeing with `s`.
left-step : ∀ {B s} s₁ n → Flat.at s₁ ≡ Flat.at s → Flat.spent s₁ ≡ Flat.spent s → tot s₁ ≡ tot s → Step {B} s (left n s₁)
left-step s₁ n ea es et with isZero (Flat.active s₁) ∧ isZero (Flat.queue s₁)
... | true  = same (sym ea) (sym es) (sym et) nb-nil
... | false = cut-step _ (Flat.outer s₁) n ea es
                (trans (outer₀ (Flat.outer s₁) (Flat.lanes s₁) (Flat.held s₁) (Flat.parked s₁)) et)

-- A connect in scope moved.
unpark-step : ∀ {B s} s₁ n → Flat.at s₁ ≡ Flat.at s → Flat.spent s₁ ≡ Flat.spent s → tot s₁ ≡ tot s → Step {B} s (unpark n s₁)
unpark-step s₁ n ea es et with anyHolds (Flat.at s₁) (Flat.live s₁) in ah
... | true  = same (sym ea) (sym es) (sym et) nb-nil
... | false = step λ _ _ → inj₂ ah

-- A branch's begin: holdₖ only where the instant is over, else counted.
begun-step : ∀ {B} b n s → (b ≡ closeB → ⊥) → Step {B} s (begun b n s)
begun-step b n s nc with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
... | true  = same refl refl refl nb-nil
... | false = step λ _ t0 → ⊥-elim (counted b nc t0)
  where
    counted : ∀ b → (b ≡ closeB → ⊥) → tot (entered b n s) ≡ 0 → ⊥
    counted b nc t0 with does (n ≟ᵖ Flat.at s)
    counted outerB nc () | true
    counted laneB  nc t0 | true with trans (sym (cong (λ x → x + Flat.held s + Flat.parked s) (+-suc (Flat.outer s) (Flat.lanes s)))) t0
    ... | ()
    counted closeB nc t0 | true  = nc refl
    counted outerB nc () | false
    counted laneB  nc () | false
    counted closeB nc t0 | false = nc refl

-- A branch's stop: holdₖ where the scan counts no route of the branch.
stopped-k : ∀ {B} b n s k → share b s ≡ k → Step {B} s (stopped b n s k)
stopped-k b      n s zero    e = same refl refl refl nb-nil
stopped-k outerB n s (suc j) e = cut-step _ 1 n refl refl
  (trans (cong (λ x → 1 + (x ∸ 1 + Flat.lanes s + Flat.held s + Flat.parked s)) e)
    (cong (λ x → x + Flat.lanes s + Flat.held s + Flat.parked s) (sym e)))
stopped-k laneB  n s (suc j) e = cut-step _ 1 n refl refl
  (trans (cong (λ x → 1 + (Flat.outer s + (x ∸ 1) + Flat.held s + Flat.parked s)) e)
    (trans (cong (λ x → x + Flat.held s + Flat.parked s) (sym (+-suc (Flat.outer s) j)))
      (cong (λ x → Flat.outer s + x + Flat.held s + Flat.parked s) (sym e))))
stopped-k closeB n s (suc j) ()

stopped-v : ∀ {B} b n s v → Flat.spent s ≡ v → Step {B} s (stopped b n s (if v then 0 else share b s))
stopped-v b n s true  e = step λ sp _ → ⊥-elim (t≢f (trans (sym e) sp))
  where
    t≢f : true ≡ false → ⊥
    t≢f ()
stopped-v b n s false e = stopped-k b n s (share b s) refl

stopped-step : ∀ {B} b n s → Step {B} s (stopped b n s (if Flat.spent s then 0 else share b s))
stopped-step b n s = stopped-v b n s (Flat.spent s) refl

-- The instant's over: no state past it is live, unless one was.
overed-step : ∀ {B} n s → Step {B} s (overed n s)
overed-step n s with Flat.spent s in sp
... | true  = step λ sp′ _ → ⊥-elim (t≢f (trans (sym sp) sp′))
  where
    t≢f : true ≡ false → ⊥
    t≢f ()
... | false = step λ ()

arrive-step : ∀ {B} op n s → Step {B} s (arrive op n s)
arrive-step (mergeᶠ (just _)) n s = same refl refl refl nb-nil
arrive-step (mergeᶠ nothing)  n s = same refl refl refl nb-nil
arrive-step switchᶠ           n s = cut-step _ (Flat.lanes s) n refl refl (emptied (Flat.lanes s) (Flat.outer s) (Flat.held s) (Flat.parked s))
arrive-step exhaustᶠ          n s = same refl refl refl nb-nil

onMark-step : ∀ {B} op b m n s → (m ≡ begin → b ≡ closeB → ⊥) → Step {B} s (onMark op b s m n)
onMark-step op b begin      n s nc = begun-step b n s (nc refl)
onMark-step op b stop       n s nc = stopped-step b n s
onMark-step op b over       n s nc = overed-step n s
onMark-step op b outerOpen  n s nc = arrive-step op n s
onMark-step op b outerClose n s nc = same refl refl refl nb-nil
onMark-step op b laneStart  n s nc = same refl refl refl nb-nil
onMark-step op b (laneDone kd) n s nc =
  ended-step (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ kd ; dead = true }) (kd ⊓ Flat.lanes s) n refl refl
    (trans (handed (kd ⊓ Flat.lanes s) (Flat.outer s) (Flat.lanes s ∸ kd) (Flat.held s) (Flat.parked s))
      (cong (λ x → Flat.outer s + x + Flat.held s + Flat.parked s) (m⊓n+n∸m≡n kd (Flat.lanes s))))
onMark-step op b burstEnd   n s nc with isZero (Flat.held s) ∨ Flat.dead s
... | true  = same refl refl refl nb-nil
... | false = cut-step _ (Flat.held s) n refl refl (hold₀ (Flat.outer s) (Flat.lanes s) (Flat.held s) (Flat.parked s))
onMark-step op b outerDone  n s nc = left-step (record s { finished = true }) n refl refl refl
onMark-step op b subscribed n s nc = same refl refl refl λ { (here ()) ; (there ()) }
onMark-step op b completed  n s nc = same refl refl refl λ { (here ()) ; (there ()) }

-- EVERY STEP LEAVING THE COUNTERS EMPTY AND LIVE KEPT THEM SO, OR FOUND
-- NO CONNECT IN SCOPE HOLDING THE INSTANT.
react-step : ∀ {B} op (o : Out B) x → NoCB x → Step (proj₁ o) (react op o x)
react-step op o (just (inj₁ (b , instEmit (value v) n))) nc = same refl refl refl λ { (here ()) ; (there ()) }
react-step op o (just (inj₁ (b , instEmit (mark m) n)))  nc = onMark-step op b m n (proj₁ o) (λ { refl refl → nc refl })
react-step op o (just (inj₂ (j , r)))                    nc = unpark-step _ root refl refl refl
react-step op o nothing                                  nc = same refl refl refl nb-nil

------------------------------------------------------------------------
-- The last drop

-- Empty, live, at `n`, with no connect in scope holding it.
Dry : Flat Pos → Pos → Set
Dry s n = Flat.at s ≡ n × Flat.spent s ≡ false × tot s ≡ 0 × Dropped s

-- A run from `o` ending empty and live at `n` passed a last drop, past
-- which it sends no begin; or every step holdₖ the counters `o` had.
Drop : ∀ {B} → FlatOp → Out B → List (Pos × Ev (Maybe (Input B))) → Pos → Set
Drop op o rx n =
  (Σ (List _) λ rx₀ → Σ (List _) λ rx₀′ → rx ≡ rx₀ ++ rx₀′ × Dry (proj₁ (past op o rx₀)) n × NoBegins (outRows op (past op o rx₀) rx₀′))
  ⊎ (Flat.at (proj₁ o) ≡ n × Flat.spent (proj₁ o) ≡ false × tot (proj₁ o) ≡ 0 × NoBegins (outRows op o rx))

private
  lay-nb : ∀ {B} q j (xs : List (IE B)) → NoBegin xs → NoBegins (lay q j xs)
  lay-nb q j xs nb i with lay-in q j xs i
  ... | _ , _ , _ , refl , vi = nb vi

  ++-nb : ∀ {B} (r₁ : List (Pos × Ev (IE B))) {r₂} → NoBegins r₁ → NoBegins r₂ → NoBegins (r₁ ++ r₂)
  ++-nb r₁ n₁ n₂ i with ∈-++⁻ r₁ i
  ... | inj₁ i₁ = n₁ i₁
  ... | inj₂ i₂ = n₂ i₂

  end-nb : ∀ {B} q → NoBegins {B} ((q , end) ∷ [])
  end-nb q (here ())
  end-nb q (there ())

opaque
  last-drop′ : ∀ {B} op (o : Out B) rx n → (∀ {q x} → (q , out x) ∈ rx → NoCB x)
             → Flat.at (proj₁ (past op o rx)) ≡ n → Flat.spent (proj₁ (past op o rx)) ≡ false → tot (proj₁ (past op o rx)) ≡ 0
             → Drop op o rx n
  last-drop′ op o [] n nc at sp t0 = inj₂ (at , sp , t0 , λ ())
  last-drop′ op o ((q , out x) ∷ rx) n nc at sp t0 with last-drop′ op (react op o x) rx n (λ i → nc (there i)) at sp t0
  ... | inj₁ (rx₀ , rx₀′ , refl , d , nb) = inj₁ ((q , out x) ∷ rx₀ , rx₀′ , refl , d , nb)
  ... | inj₂ (at′ , sp′ , t0′ , nb′) with Step.run (react-step op o x (nc (here refl))) sp′ t0′
  ...   | inj₁ (ea , es , et , nbx) = inj₂ (trans ea at′ , es , et , ++-nb (lay q 0 (proj₂ (react op o x))) (lay-nb q 0 _ nbx) nb′)
  ...   | inj₂ dr = inj₁ ((q , out x) ∷ [] , rx , refl , (at′ , sp′ , t0′ , dr) , nb′)
  last-drop′ op o ((q , end) ∷ rx) n nc at sp t0 = inj₂ (at , sp , t0 , end-nb q)
  last-drop′ op o ((q , skip) ∷ rx) n nc at sp t0 with last-drop′ op o rx n (λ i → nc (there i)) at sp t0
  ... | inj₁ (rx₀ , rx₀′ , refl , d , nb) = inj₁ ((q , skip) ∷ rx₀ , rx₀′ , refl , d , nb)
  ... | inj₂ r = inj₂ r
  last-drop′ op o ((q , pin p) ∷ rx) n nc at sp t0 with last-drop′ op o rx n (λ i → nc (there i)) at sp t0
  ... | inj₁ (rx₀ , rx₀′ , refl , d , nb) = inj₁ ((q , pin p) ∷ rx₀ , rx₀′ , refl , d , nb)
  ... | inj₂ r = inj₂ r
