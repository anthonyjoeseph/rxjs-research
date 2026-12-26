{-# OPTIONS --safe --guardedness #-}

-- A COLD'S STREAM, STEP BY STEP.  A subscribe burst steps one label under
-- the subscription; its close creates the first timer, each frame's close
-- the next (`Cre`), every frame at a later tick.  So a deeper row lies
-- later (`asc`), a position holds one row (`fun`), nothing follows an end
-- (`ends`), and one cold's streams at two subscriptions of one tick step
-- together (`Walk`).
module simultaneous.ColdWalk where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.Nat using (zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (<-cmp; <-irrefl; <-≤-trans; ≤-<-trans; <⇒≤; ≤-refl; ≤-reflexive; m≤m+n; n<1+n; m<m+n; +-monoʳ-≤; +-monoʳ-<; suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Label; ix; last; cascade; _∙_; _⊕_; _▸_; instant; tick; tickᴿ; nested; fired)
open import denotation.Events using (Events; From; Frame; start; frames; burst; done; quiet; at; emit; stall; close; module Frame∞; module From∞; <ᵖ-ix; <ᵖ-▸)
open import denotation.EmissionSet using (Ev; end; Work; InE; at-out; at-skip; at-end; on-out; on-skip; _≺_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-ext)
open import denotation.Simultaneity using (effect-tick; step-tick)
open import simultaneous.Instants using (past-tick)

------------------------------------------------------------------------
-- One stream's rows by depth

det : ∀ {A} {ev : Events A} {y y′ e e′} (x : InE ev y e) (x′ : InE ev y′ e′) → depth x ≡ depth x′ → _≡_ {A = Pos × Ev A} (y , e) (y′ , e′)
det at-out      at-out       _ = refl
det at-skip     at-skip      _ = refl
det at-end      at-end       _ = refl
det (on-out x)  (on-out x′)  q = det x x′ (suc-injective q)
det (on-skip x) (on-skip x′) q = det x x′ (suc-injective q)

-- Nothing lies deeper than an end.
end-deep : ∀ {A} {ev : Events A} {y y′ e′} (x : InE ev y end) (x′ : InE ev y′ e′) → depth x′ ≤ depth x
end-deep at-end      at-end       = z≤n
end-deep (on-out x)  at-out       = z≤n
end-deep (on-out x)  (on-out x′)  = s≤s (end-deep x x′)
end-deep (on-skip x) at-skip      = z≤n
end-deep (on-skip x) (on-skip x′) = s≤s (end-deep x x′)

------------------------------------------------------------------------
-- A deeper row lies later

slot : ∀ r i → (r ▸ ix i) ≺ (r ▸ ix (suc i))
slot r i = Equivalence.from T-≡ (<ᵖ-▸ r (<ᵖ-ix i))

slot-last : ∀ r i → (r ▸ ix i) ≺ (r ▸ last)
slot-last r i = Equivalence.from T-≡ (<ᵖ-▸ r refl)

-- What stands before a burst's next slot, and before every later tick,
-- stands before each of its rows.
mutual
  over-b : ∀ {A t} τ r i (b : Frame A t) z → tickᴿ r ≤ τ + t → tick z ≤ τ + t → z ≺ (r ▸ ix i) → ∀ {y e} → InE (burst τ r i b) y e → z ≺ y
  over-b τ r i (emit _ k) z le lz h at-out      = h
  over-b τ r i (emit _ k) z le lz h (on-out x)  = over-b τ r (suc i) k z le lz (≺-trans {z} {r ▸ ix i} {r ▸ ix (suc i)} h (slot r i)) x
  over-b τ r i (stall k)  z le lz h at-skip     = h
  over-b τ r i (stall k)  z le lz h (on-skip x) = over-b τ r (suc i) (Frame∞.force k) z le lz (≺-trans {z} {r ▸ ix i} {r ▸ ix (suc i)} h (slot r i)) x
  over-b τ r i (close k)  z le lz h at-skip     = h
  over-b {t = t} τ r i (close k) z le lz h (on-skip x) =
    over-f τ (r ▸ last) (From∞.force k) z (≤-<-trans lz (+-monoʳ-< τ (n<1+n t))) (≺-trans {z} {r ▸ ix i} {r ▸ last} h (slot-last r i)) x

  over-f : ∀ {A t} τ a (m : From A t) z → tick z < τ + t → z ≺ a → ∀ {y e} → InE (frames τ a m) y e → z ≺ y
  over-f τ a done          z lz h at-end = h
  over-f τ a quiet         z lz h ()
  over-f τ a (at t′ le b)  z lz h x      =
    let lt = <-≤-trans lz (+-monoʳ-≤ τ le) in over-b τ (fired (τ + t′) a) 0 b z ≤-refl (<⇒≤ lt) (past-tick z lt) x

-- The rows after a slot, and after the close.
next-b : ∀ {A t} τ r i (b : Frame A t) → tickᴿ r ≤ τ + t → ∀ {y e} → InE (burst τ r (suc i) b) y e → (r ▸ ix i) ≺ y
next-b τ r i b le = over-b τ r (suc i) b (r ▸ ix i) le (subst (_≤ _) (sym (step-tick r (ix i))) le) (slot r i)

next-f : ∀ {A t} τ r i (m : From A (suc t)) → tickᴿ r ≤ τ + t → ∀ {y e} → InE (frames τ (r ▸ last) m) y e → (r ▸ ix i) ≺ y
next-f {t = t} τ r i m le = over-f τ (r ▸ last) m (r ▸ ix i) (subst (_< _) (sym (step-tick r (ix i))) (≤-<-trans le (+-monoʳ-< τ (n<1+n t)))) (slot-last r i)

mutual
  asc-b : ∀ {A t} τ r i (b : Frame A t) → tickᴿ r ≤ τ + t → ∀ {y y′ e e′} (x : InE (burst τ r i b) y e) (x′ : InE (burst τ r i b) y′ e′) → depth x < depth x′ → y ≺ y′
  asc-b τ r i (emit _ k) le at-out      (on-out x′)  _        = next-b τ r i k le x′
  asc-b τ r i (emit _ k) le (on-out x)  (on-out x′)  (s≤s lt) = asc-b τ r (suc i) k le x x′ lt
  asc-b τ r i (stall k)  le at-skip     (on-skip x′) _        = next-b τ r i (Frame∞.force k) le x′
  asc-b τ r i (stall k)  le (on-skip x) (on-skip x′) (s≤s lt) = asc-b τ r (suc i) (Frame∞.force k) le x x′ lt
  asc-b τ r i (close k)  le at-skip     (on-skip x′) _        = next-f τ r i (From∞.force k) le x′
  asc-b τ r i (close k)  le (on-skip x) (on-skip x′) (s≤s lt) = asc-f τ (r ▸ last) (From∞.force k) x x′ lt

  asc-f : ∀ {A t} τ a (m : From A t) → ∀ {y y′ e e′} (x : InE (frames τ a m) y e) (x′ : InE (frames τ a m) y′ e′) → depth x < depth x′ → y ≺ y′
  asc-f τ a done         at-end at-end ()
  asc-f τ a (at t′ _ b)  x      x′     lt = asc-b τ (fired (τ + t′) a) 0 b ≤-refl x x′ lt

-- A COLD'S DEEPER ROW LIES LATER, wherever it is subscribed.
asc : ∀ {A} p (m : From A 0) {y y′ e e′} (x : InE (start p m) y e) (x′ : InE (start p m) y′ e′) → depth x < depth x′ → y ≺ y′
asc p (at zero _ b)        x x′ lt = asc-b (tick p) (nested p) 0 b (m≤m+n (tick p) 0) x x′ lt
asc p (at (suc n) le b) x x′ lt = asc-f (tick p) (p ⊕ [ last ]) (at (suc n) le b) x x′ lt
asc p done              x x′ lt = asc-f {t = 0} (tick p) (p ⊕ [ last ]) done x x′ lt

-- And past its subscription.
past-start : ∀ {A} s (m : From A 0) {y e} → InE (start s m) y e → s ≺ y
past-start s done              at-end = ≺-ext s []
past-start s (at zero _ b)     x      = over-b (tick s) (nested s) 0 b s (m≤m+n (tick s) 0) (m≤m+n (tick s) 0) (≺-ext s []) x
past-start s (at (suc n) _ b) x      = over-b (tick s) (fired (tick s + suc n) (s ⊕ [ last ])) 0 b s ≤-refl (m≤m+n (tick s) (suc n)) (past-tick s (m<m+n (tick s) (s≤s z≤n))) x

-- So a position holds one row, and nothing follows an end.
fun : ∀ {A} p (m : From A 0) {y e e′} (x : InE (start p m) y e) (x′ : InE (start p m) y e′) → depth x ≡ depth x′
fun p m {y} x x′ with <-cmp (depth x) (depth x′)
... | tri< h _ _ = ⊥-elim (≺-irrefl {y} (asc p m x x′ h))
... | tri≈ _ q _ = q
... | tri> _ _ h = ⊥-elim (≺-irrefl {y} (asc p m x′ x h))

ends : ∀ {A} p (m : From A 0) {c k e} → InE (start p m) c end → InE (start p m) k e → ¬ c ≺ k
ends p m {c} {k} x x′ ck with <-cmp (depth x′) (depth x)
... | tri< h _ _ = ≺-irrefl {c} (≺-trans {c} {k} {c} ck (asc p m x′ x h))
... | tri≈ _ q _ = ≺-irrefl {c} (subst (c ≺_) (cong proj₁ (det x′ x q)) ck)
... | tri> _ _ h = <-irrefl refl (<-≤-trans h (end-deep x x′))

------------------------------------------------------------------------
-- One cold's stream at two subscriptions of one tick, step by step:
-- `C` relates what creates a timer.

-- A step: of the subscribe burst, of a timer, or the end.
data Step {A : Set} (p q : Pos) (C : Pos → Pos → Set) : Pos → Pos → Ev A → Set where
  now  : ∀ i {e} → Work e → Step p q C (p ⊕ [ ix i ]) (q ⊕ [ ix i ]) e
  late : ∀ i {a a* T e} → C a a* → tick a < T → tick a* < T → Work e → Step p q C (cascade T a (ix i) ∙ []) (cascade T a* (ix i) ∙ []) e
  stop : ∀ {a a*} → C a a* → Step p q C a a* end

module Walk {A : Set} (p q : Pos) (tk : tick q ≡ tick p) (C : Pos → Pos → Set)
  (first : C (p ⊕ [ last ]) (q ⊕ [ last ]))
  (then  : ∀ {a a* T} → C a a* → tick a < T → tick a* < T → C (cascade T a last ∙ []) (cascade T a* last ∙ [])) where

  S : Pos → Pos → Ev A → Set
  S = Step p q C

  -- The step the other stream takes.
  With : ∀ {k e} (ev ev* : Events A) → InE ev k e → Set
  With {k} {e} ev ev* x = Σ Pos λ k* → Σ (InE ev* k* e) λ x* → depth x* ≡ depth x × S k k* e

  under : ∀ τ {t t′} → t ≤ t′ → ∀ {T} → T < τ + t → T < τ + t′
  under τ le h = <-≤-trans h (+-monoʳ-≤ τ le)

  mutual
    frm : ∀ {t} τ {a a*} (m : From A t) → C a a* → tick a < τ + t → tick a* < τ + t → ∀ {k e} (x : InE (frames τ a m) k e)
        → With (frames τ a m) (frames τ a* m) x
    frm τ done        c h h* at-end = _ , at-end , refl , stop c
    frm τ quiet       c h h* ()
    frm τ (at _ le b) c h h* x      = fir τ 0 b c (under τ le h) (under τ le h*) x

    fir : ∀ {t} τ i {a a*} (b : Frame A t) → C a a* → tick a < τ + t → tick a* < τ + t → ∀ {k e} (x : InE (burst τ (fired (τ + t) a) i b) k e)
        → With (burst τ (fired (τ + t) a) i b) (burst τ (fired (τ + t) a*) i b) x
    fir τ i (emit _ k) c h h* at-out      = _ , at-out , refl , late i c h h* tt
    fir τ i (emit _ k) c h h* (on-out x)  = let (_ , y , d , s) = fir τ (suc i) k c h h* x in _ , on-out y , cong suc d , s
    fir τ i (stall k)  c h h* at-skip     = _ , at-skip , refl , late i c h h* tt
    fir τ i (stall k)  c h h* (on-skip x) = let (_ , y , d , s) = fir τ (suc i) (Frame∞.force k) c h h* x in _ , on-skip y , cong suc d , s
    fir τ i (close k)  c h h* at-skip     = _ , at-skip , refl , late i c h h* tt
    fir {t} τ i (close k) c h h* (on-skip x) =
      let (_ , y , d , s) = frm τ (From∞.force k) (then c h h*) (+-monoʳ-< τ (n<1+n t)) (+-monoʳ-< τ (n<1+n t)) x in _ , on-skip y , cong suc d , s

  -- The first creators' ticks.
  t₀ : ∀ {n} → tick (p ⊕ [ last ]) < tick p + suc n
  t₀ = subst (_< tick p + _) (sym (effect-tick p [ last ])) (m<m+n (tick p) (s≤s z≤n))

  t₀* : ∀ {n} → tick (q ⊕ [ last ]) < tick p + suc n
  t₀* = subst (_< tick p + _) (sym (trans (effect-tick q [ last ]) tk)) (m<m+n (tick p) (s≤s z≤n))

  nes : ∀ i (b : Frame A 0) {k e} (x : InE (burst (tick p) (nested p) i b) k e) → With (burst (tick p) (nested p) i b) (burst (tick p) (nested q) i b) x
  nes i (emit _ k) at-out      = _ , at-out , refl , now i tt
  nes i (emit _ k) (on-out x)  = let (_ , y , d , s) = nes (suc i) k x in _ , on-out y , cong suc d , s
  nes i (stall k)  at-skip     = _ , at-skip , refl , now i tt
  nes i (stall k)  (on-skip x) = let (_ , y , d , s) = nes (suc i) (Frame∞.force k) x in _ , on-skip y , cong suc d , s
  nes i (close k)  at-skip     = _ , at-skip , refl , now i tt
  nes i (close k)  (on-skip x) = let (_ , y , d , s) = frm (tick p) (From∞.force k) first t₀ t₀* x in _ , on-skip y , cong suc d , s

  -- EACH STEP AT `p` HAS ITS STEP AT `q`.
  walk : ∀ (m : From A 0) {k e} (x : InE (start p m) k e) → With (start p m) (start q m) x
  walk (at zero _ b)     x      = subst (λ τ → With _ (burst τ (nested q) 0 b) x) (sym tk) (nes 0 b x)
  walk (at (suc n) le b) x      = subst (λ τ → With _ (frames τ (q ⊕ [ last ]) (at (suc n) le b)) x) (sym tk) (fir (tick p) 0 b first t₀ t₀* x)
  walk done              at-end = _ , at-end , refl , stop first
  walk quiet             ()

------------------------------------------------------------------------
-- What creates a timer, at two subscriptions

data Cre (p q : Pos) : Pos → Pos → Set where
  first : Cre p q (p ⊕ [ last ]) (q ⊕ [ last ])
  then  : ∀ {a a* T} → Cre p q a a* → tick a < T → tick a* < T → Cre p q (cascade T a last ∙ []) (cascade T a* last ∙ [])

-- No earlier than its subscription.
cre-tick : ∀ {p q a a*} → Cre p q a a* → tick p ≤ tick a
cre-tick {p} first    = ≤-reflexive (sym (effect-tick p [ last ]))
cre-tick (then c h _) = <⇒≤ (≤-<-trans (cre-tick c) h)

-- An instant's tick; so a timer's instant is not its subscription's.
tick-at : ∀ x {T e l} → instant x ≡ cascade T e l → tick x ≡ T
tick-at (cascade _ _ _ ∙ _) refl = refl

cre-off : ∀ {p q a a* T l} → Cre p q a a* → tick a < T → ¬ cascade T a l ≡ instant p
cre-off {p} c h q = <-irrefl (tick-at p (sym q)) (≤-<-trans (cre-tick c) h)

-- A cold's own steps.
steps : ∀ {A} p (m : From A 0) {k e} (x : InE (start p m) k e) → Σ Pos λ k* → Step p p (Cre p p) k k* e
steps p m x = let (k* , _ , _ , s) = Walk.walk p p refl (Cre p p) first then m x in k* , s

-- A step in the subscription's instant lies under it; any other is its
-- instant alone.
step-at : ∀ {A p k k*} {e : Ev A} → Step p p (Cre p p) k k* e → (Σ Label λ l → k ≡ p ⊕ [ l ]) ⊎ (¬ instant k ≡ instant p × k ≡ (instant k ∙ []))
step-at (now i _)           = inj₁ (ix i , refl)
step-at (late _ c h _ _)    = inj₂ (cre-off c h , refl)
step-at (stop first)        = inj₁ (last , refl)
step-at (stop (then c h _)) = inj₂ (cre-off c h , refl)
