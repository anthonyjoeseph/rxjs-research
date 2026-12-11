{-# OPTIONS --guardedness #-}

-- A SPENT INSTANT STAYS SPENT UNTIL THE SCAN SENDS A BEGIN: only `begun`
-- clears `spent`, through `entered`, and it sends one.  So a run sending no
-- begin from a spent state ends spent (`past-spent`), and a run sending no
-- begin and ending unspent meets no branch's begin (`begin-free`).
module simultaneous.ScanSpent where

open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_∸_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Relation.Nullary using (does)

open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; skip; pin)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (Flat; Branch; isZero; lone; module Elaborate)
open import simultaneous.HeldComb using (outRows; past; lay)
open import simultaneous.FlatDrop using (NoBegin; NoBegins)
open import simultaneous.FlatLanes using (bump-sp; ∧-t)
open import simultaneous.ScanAbove using (Keeps; quiet-keeps; unpark-keeps; stopped-cases; cut-keeps)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Out; Input; react; onMark; begun; overed; left; share; setAt)

private
  lay-nb⁻ : ∀ {B} q j (xs : List (IE B)) → NoBegins (lay q j xs) → NoBegin xs
  lay-nb⁻ q j (x ∷ xs) nb (here refl) = nb (here refl)
  lay-nb⁻ q j (x ∷ xs) nb (there i)   = lay-nb⁻ q _ xs (λ k → nb (there k)) i

-- A begin the scan meets sending nothing leaves its instant spent.
begun-spent : ∀ {B} b n s → NoBegin (proj₂ (begun {B} b n s)) → Flat.spent (proj₁ (begun {B} b n s)) ≡ true
begun-spent b n s nb with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s in e
... | true  = ∧-t {does (n ≟ᵖ Flat.at s)} {Flat.spent s} e
... | false = ⊥-elim (nb (here refl))

overed-spent : ∀ {B} n s → Flat.spent s ≡ true → Flat.spent (proj₁ (overed {B} n s)) ≡ true
overed-spent n s e with Flat.spent s in eq
... | true  = eq
... | false = ⊥-elim (f≢t e)
  where
    f≢t : false ≡ true → ⊥
    f≢t ()

left-spent : ∀ {B} n s → Flat.spent s ≡ true → Flat.spent (proj₁ (left {B} n s)) ≡ true
left-spent n s e with isZero (Flat.active s) ∧ isZero (Flat.queue s)
... | true  = e
... | false = trans (Keeps.sp≡ (cut-keeps (Flat.outer s) n (record s { outer = 0 }))) e

mark-spent : ∀ {B} op b s m n → Flat.spent s ≡ true → NoBegin (proj₂ (onMark {B} op b s m n)) → Flat.spent (proj₁ (onMark {B} op b s m n)) ≡ true
mark-spent {B} op b s begin n e nb = begun-spent b n s nb
mark-spent {B} op b s stop  n e nb =
  [ (λ k → trans (Keeps.sp≡ k) e) , (λ k → trans (Keeps.sp≡ k) (trans (bump-sp b (_∸ 1) s) e)) ]′
    (stopped-cases b n s (if Flat.spent s then 0 else share b s))
mark-spent {B} op b s over          n e nb = overed-spent n s e
mark-spent {B} op b s outerDone     n e nb = left-spent n (record s { finished = true }) e
mark-spent {B} op b s outerOpen     n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b outerOpen n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s outerClose    n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b outerClose n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s laneStart     n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b laneStart n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s (laneDone kd) n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b (laneDone kd) n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s burstEnd      n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b burstEnd n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s subscribed    n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b subscribed n s (λ ()) (λ ()) (λ ()) (λ ()))) e
mark-spent {B} op b s completed     n e nb = trans (Keeps.sp≡ (quiet-keeps {B} op b completed n s (λ ()) (λ ()) (λ ()) (λ ()))) e

react-spent : ∀ {B} op (o : Out B) x → Flat.spent (proj₁ o) ≡ true → NoBegin (proj₂ (react op o x)) → Flat.spent (proj₁ (react op o x)) ≡ true
react-spent op (s , _) (just (inj₁ (b , instEmit (value v) n))) e nb = e
react-spent op (s , _) (just (inj₁ (b , instEmit (mark m) n)))  e nb = mark-spent op b s m n e nb
react-spent op (s , _) (just (inj₂ (i , r)))                    e nb = trans (Keeps.sp≡ (unpark-keeps _ (record s { live = setAt i r (Flat.live s) }))) e
react-spent op (s , _) nothing                                  e nb = e

past-spent : ∀ {B} op (o : Out B) rx → Flat.spent (proj₁ o) ≡ true → NoBegins (outRows op o rx) → Flat.spent (proj₁ (past op o rx)) ≡ true
past-spent op o []                 e nb = e
past-spent op o ((q , out x) ∷ rx) e nb =
  past-spent op (react op o x) rx (react-spent op o x e (lay-nb⁻ q 0 _ (λ i → nb (∈-++⁺ˡ i)))) (λ i → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i))
past-spent op o ((q , end) ∷ rx)   e nb = e
past-spent op o ((q , skip) ∷ rx)  e nb = past-spent op o rx e nb
past-spent op o ((q , pin _) ∷ rx) e nb = past-spent op o rx e nb

-- A RUN SENDING NO BEGIN AND ENDING UNSPENT MEETS NO BRANCH'S BEGIN: one
-- it meets either sends a begin, or finds its instant spent, which the
-- rest of the run keeps.
begin-free : ∀ {B} op (o : Out B) rx → (∀ {c} → (c , end) ∈ rx → ⊥) → NoBegins (outRows op o rx) → Flat.spent (proj₁ (past op o rx)) ≡ false
           → ∀ {q} {b : Branch} {n} → (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx → ⊥
begin-free {B} op o ((q , out x) ∷ rx) ne nb sp {b = b} {n} (here refl) =
  f≢t (trans (sym sp) (past-spent op (react op o x) rx (begun-spent {B} b n (proj₁ o) (lay-nb⁻ q 0 _ (λ i → nb (∈-++⁺ˡ i))))
                         (λ i → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i))))
  where
    f≢t : false ≡ true → ⊥
    f≢t ()
begin-free op o ((q , out x) ∷ rx) ne nb sp (there i) =
  begin-free op (react op o x) rx (λ k → ne (there k)) (λ k → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) k)) sp i
begin-free op o ((q , end) ∷ rx)   ne nb sp i         = ne (here refl)
begin-free op o ((q , skip) ∷ rx)  ne nb sp (there i) = begin-free op o rx (λ k → ne (there k)) nb sp i
begin-free op o ((q , pin _) ∷ rx) ne nb sp (there i) = begin-free op o rx (λ k → ne (there k)) nb sp i
