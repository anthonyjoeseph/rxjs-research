{-# OPTIONS --guardedness #-}

-- A RUN SENDING NO BEGIN KEEPS ITS INSTANT, AND KEEPS IT OVER ONCE SPENT
-- (`run-quiet`): only a begin moves the instant or clears the over.  So a
-- run at an instant, sending no begin and live at its end, reads no begin
-- of the instant (`nb-begin`): one it read it would have sent, or found
-- the instant over, which nothing past it undoes.
module simultaneous.QuietRun where

open import Data.Bool using (true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (suc; _∸_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (does)

open import Tree using (FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; end; skip; pin)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (Flat; isZero; lone; module Elaborate)
open import simultaneous.FlatDrop using (NoBegin; NoBegins)
open import simultaneous.FlatLanes using (bump-sp; ∧-t)
open import simultaneous.HeldComb using (outRows; past; lay)
open import simultaneous.ScanAbove using (Keeps; quiet-keeps; stopped-cases; cut-keeps; unpark-keeps; at-same)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Out; Input; react; onMark; begun; overed; share; setAt)

-- A step keeping the instant, and the over once spent.
Calm : Flat Pos → Flat Pos → Set
Calm s s′ = Flat.at s′ ≡ Flat.at s × (Flat.spent s ≡ true → Flat.spent s′ ≡ true)

calm-trans : ∀ {s₁ s₂ s₃} → Calm s₁ s₂ → Calm s₂ s₃ → Calm s₁ s₃
calm-trans (a₁ , p₁) (a₂ , p₂) = trans a₂ a₁ , λ e → p₂ (p₁ e)

keeps-calm : ∀ {s s′} → Keeps s s′ → Calm s s′
keeps-calm k = Keeps.at≡ k , λ e → trans (Keeps.sp≡ k) e

-- No output laid out sends a begin its step sent.
lay-nb⁻ : ∀ {B} q j (xs : List (IE B)) → NoBegins (lay q j xs) → NoBegin xs
lay-nb⁻ q j (x ∷ xs) nb (here refl) = nb (here refl)
lay-nb⁻ q j (x ∷ xs) nb (there i)   = lay-nb⁻ q (suc j) xs (λ i′ → nb (there i′)) i

-- A begin sending nothing found its instant over.
begun-sent : ∀ {B} b n s → NoBegin (proj₂ (begun {B} b n s)) → proj₁ (begun {B} b n s) ≡ s × Flat.spent s ≡ true
begun-sent b n s nb with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s in d
... | true  = refl , ∧-t {does (n ≟ᵖ Flat.at s)} {Flat.spent s} d
... | false = ⊥-elim (nb (here refl))

overed-calm : ∀ {B} n s → Calm s (proj₁ (overed {B} n s))
overed-calm n s with Flat.spent s in sp
... | true  = refl , λ _ → sp
... | false = refl , λ _ → refl

-- A MARK SENDING NO BEGIN IS CALM.
mark-quiet : ∀ {B} op b m n s → NoBegin (proj₂ (onMark {B} op b s m n)) → Calm s (proj₁ (onMark {B} op b s m n))
mark-quiet op b begin n s nb = let e = proj₁ (begun-sent b n s nb) in cong Flat.at e , λ sp → trans (cong Flat.spent e) sp
mark-quiet {B} op b stop n s nb with stopped-cases {B} b n s (if Flat.spent s then 0 else share b s)
... | inj₁ k = keeps-calm k
... | inj₂ k = at-same op b stop n s (λ ()) , λ e → trans (Keeps.sp≡ k) (trans (bump-sp b (_∸ 1) s) e)
mark-quiet op b over n s nb = overed-calm n s
mark-quiet op b outerDone n s nb with isZero (Flat.active s) ∧ isZero (Flat.queue s)
... | true  = refl , λ e → e
... | false = keeps-calm (cut-keeps (Flat.outer s) n (record s { finished = true ; outer = 0 }))
mark-quiet op b outerOpen     n s nb = keeps-calm (quiet-keeps op b outerOpen n s (λ ()) (λ ()) (λ ()) (λ ()))
mark-quiet op b outerClose    n s nb = refl , λ e → e
mark-quiet op b laneStart     n s nb = refl , λ e → e
mark-quiet op b (laneDone kd) n s nb = keeps-calm (quiet-keeps op b (laneDone kd) n s (λ ()) (λ ()) (λ ()) (λ ()))
mark-quiet op b burstEnd      n s nb = keeps-calm (quiet-keeps op b burstEnd n s (λ ()) (λ ()) (λ ()) (λ ()))
mark-quiet op b subscribed    n s nb = refl , λ e → e
mark-quiet op b completed     n s nb = refl , λ e → e

-- A STEP SENDING NO BEGIN IS CALM.
react-quiet : ∀ {B} op (o : Out B) x → NoBegin (proj₂ (react op o x)) → Calm (proj₁ o) (proj₁ (react op o x))
react-quiet op o (just (inj₁ (b , instEmit (value v) n))) nb = refl , λ e → e
react-quiet op o (just (inj₁ (b , instEmit (mark m) n)))  nb = mark-quiet op b m n (proj₁ o) nb
react-quiet {B} op o (just (inj₂ (i , r)))                nb =
  keeps-calm (unpark-keeps {B} root (record (proj₁ o) { live = setAt i r (Flat.live (proj₁ o)) }))
react-quiet op o nothing                                  nb = refl , λ e → e

-- A RUN SENDING NO BEGIN IS CALM.
run-quiet : ∀ {B} op (o : Out B) rx → NoBegins (outRows op o rx) → Calm (proj₁ o) (proj₁ (past op o rx))
run-quiet op o []                  nb = refl , λ e → e
run-quiet op o ((q , out x) ∷ rx)  nb =
  calm-trans {proj₁ o} {proj₁ (react op o x)} {proj₁ (past op (react op o x) rx)} (react-quiet op o x (lay-nb⁻ q 0 _ (λ i → nb (∈-++⁺ˡ i))))
             (run-quiet op (react op o x) rx (λ i → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i)))
run-quiet op o ((q , end) ∷ rx)    nb = refl , λ e → e
run-quiet op o ((q , skip) ∷ rx)   nb = run-quiet op o rx nb
run-quiet op o ((q , pin _) ∷ rx)  nb = run-quiet op o rx nb

-- A RUN AT AN INSTANT, SENDING NO BEGIN, LIVE AT ITS END AND NOT ENDING,
-- READS NO BEGIN OF THE INSTANT.
nb-begin : ∀ {B} op (o : Out B) rx {k b N} → Flat.at (proj₁ o) ≡ N → NoBegins (outRows op o rx)
         → Flat.spent (proj₁ (past op o rx)) ≡ false → (∀ {c} → (c , end) ∈ rx → ⊥)
         → (k , out (just (inj₁ (b , instEmit (mark begin) N)))) ∈ rx → ⊥
nb-begin op o ((q , out x) ∷ rx) {b = b} {N} at nb sp ne (here refl) = t≢f (trans (sym (proj₂ calm spent₁)) sp)
  where
    bs = begun-sent b N (proj₁ o) (lay-nb⁻ q 0 _ (λ i → nb (∈-++⁺ˡ i)))
    spent₁ = trans (cong Flat.spent (proj₁ bs)) (proj₂ bs)
    calm = run-quiet op (react op o x) rx (λ i → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i))

    t≢f : true ≡ false → ⊥
    t≢f ()
nb-begin op o ((q , out x) ∷ rx) at nb sp ne (there i) =
  nb-begin op (react op o x) rx (trans (proj₁ (react-quiet op o x (lay-nb⁻ q 0 _ (λ i′ → nb (∈-++⁺ˡ i′))))) at)
    (λ i′ → nb (∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i′)) sp (λ i′ → ne (there i′)) i
nb-begin op o ((q , end) ∷ rx)    at nb sp ne _         = ne (here refl)
nb-begin op o ((q , skip) ∷ rx)   at nb sp ne (there i) = nb-begin op o rx at nb sp (λ i′ → ne (there i′)) i
nb-begin op o ((q , pin _) ∷ rx)  at nb sp ne (there i) = nb-begin op o rx at nb sp (λ i′ → ne (there i′)) i
