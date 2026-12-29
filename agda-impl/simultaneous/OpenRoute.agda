{-# OPTIONS --safe --guardedness #-}

-- WHERE A RUN STANDS WITH A ROUTE OPEN.  An open route was opened by a
-- begin the run met, of its instant (`opened`), so whatever lies between
-- the rows met and a later row of that instant lies in it too (`settle`).
-- A stream whose open routes always have such a row to come (`Idle`)
-- names its next row's instant (`idle-row`), and that of any wait before
-- its next row (`waits`).
module simultaneous.OpenRoute where

open import simultaneous.Readings using (instantOf)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; <-irrefl)
open import denotation.Simultaneity using (ℕ-lt)
open import Data.Bool using (T)
open import Data.Nat using (_+_; ℕ; zero; suc; _<_; s≤s; z≤n) renaming (_≟_ to _≟ⁿ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Product as P
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≢_; _≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (decidable-stable)

open import denotation.Position using (frame; cascade; last; _≟ⁱ_; lt; isLt; lexi; Instant; Pos; _∙_; _≟ᵖ_; instant; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; pin; end; _≺_; _≼_)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws.Modulus using (≺-trans; ≼-≺-≺; ≼-or-≻; ≺→≼; ≼-split; ≼-refl; ≺-≼-≺)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Relations using (Met; values)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Idle; ToCome; cnt; nm; nameOf; name-inst)
open import simultaneous.Instants using (btw)
open import simultaneous.Project using (run-prefix)
open import simultaneous.Layers using (run-tail; run-after; run-row)
open import simultaneous.LiveRuns using (run-below; pre-noend)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; count)

------------------------------------------------------------------------
-- Rows met

-- A visible row before one met is met, with some row.
run-has-ex : ∀ {A} {t : EmissionSet A} {c rs v e k ek} → Run t c rs → t v e → Visible e → After c v → v ≼ k → (k , ek) ∈ rs
           → Σ (Ev A) λ e′ → (v , e′) ∈ rs
run-has-ex {rs = (q , e₁) ∷ _} {v} ((_ , _ , _ , lst) ∷ run) x vi av vk m with ≼-split {q} {v} (lst x vi av)
... | inj₂ refl = e₁ , here refl
... | inj₁ qv with m
...   | here refl = ⊥-elim (vk qv)
...   | there m′  = P.map₂ there (run-has-ex run x vi qv vk m′)

values-∈ : ∀ {A} {x : A} rs → x ∈ values rs → Σ Pos λ q → (q , out x) ∈ rs
values-∈ ((q , out _) ∷ rs) (here refl) = q , here refl
values-∈ ((q , out _) ∷ rs) (there m)   = P.map₂ there (values-∈ rs m)
values-∈ ((q , skip) ∷ rs)  m           = P.map₂ there (values-∈ rs m)
values-∈ ((q , pin _) ∷ rs) m           = P.map₂ there (values-∈ rs m)
values-∈ ((q , end) ∷ rs)   m           = P.map₂ there (values-∈ rs m)

-- The cursor past a run holding a row: a row of it, at or past that row.
cur : ∀ {A} {t : EmissionSet A} {c} rs {q e} → Run t c rs → (q , e) ∈ rs
    → Σ Pos λ c′ → cursor c rs ≡ just c′ × q ≼ c′ × Σ (Ev A) λ e′ → (c′ , e′) ∈ rs
cur []                       []        ()
cur ((q , e) ∷ [])           (_ ∷ [])  (here refl) = q , refl , ≼-refl {q} , e , here refl
cur ((q , e) ∷ ((r , f) ∷ rs)) (_ ∷ run) (here refl) with cur ((r , f) ∷ rs) run (here refl)
... | c′ , ec , rc , e′ , m = c′ , ec , ≺→≼ {q} {c′} (≺-≼-≺ {q} {r} {c′} (run-after run (here refl)) rc) , e′ , there m
cur (_ ∷ rs)                 (_ ∷ run) (there i) with cur rs run i
... | c′ , ec , rc , e′ , m = c′ , ec , rc , e′ , there m

-- A row told of is still to come, or was met.
aft-or-in : ∀ {A} {t : EmissionSet A} {rs y e} → Run t nothing rs → t y e → Visible e
          → After (cursor nothing rs) y ⊎ Σ (Ev A) λ e′ → (y , e′) ∈ rs
aft-or-in {rs = []}                    mt x vi = inj₁ tt
aft-or-in {rs = rs@((_ , _) ∷ _)} {y} mt x vi with cur rs mt (here refl)
... | c′ , ec , _ , _ , m with ≼-or-≻ y c′
...   | inj₂ h  = inj₁ (subst (λ z → After z y) (sym ec) h)
...   | inj₁ yc = inj₂ (run-has-ex mt x vi tt yc m)

------------------------------------------------------------------------
-- A position past every instant met

timeOf : Instant → ℕ
timeOf frame           = 0
timeOf (cascade t _ _) = t

-- Past `c`, in an instant other than `q`'s.
beyond : Pos → Pos → Pos
beyond (i ∙ _) (j ∙ _) = cascade (suc (timeOf i + timeOf j)) root last ∙ []

beyond-after : ∀ c q → c ≺ beyond c q
beyond-after (frame ∙ _)         (_ ∙ _) = tt
beyond-after (cascade t e l ∙ p) (j ∙ _) = bump (ℕ-lt (s≤s (m≤m+n t (timeOf j))))
  where
    bump : ∀ {c r s} → c ≡ lt → T (isLt (lexi (lexi c r) s))
    bump refl = tt

beyond-other : ∀ c q → instantOf (beyond c q) ≢ instantOf q
beyond-other (i ∙ _) (frame ∙ _)         ()
beyond-other (i ∙ _) (cascade t e l ∙ _) eq = <-irrefl refl (subst (t <_) (cong timeOf eq) (s≤s (m≤n+m t (timeOf i))))

-- Past a met row and before a row of its instant, only that instant.
mid : ∀ q c w y → q ≼ c → c ≺ w → w ≼ y → instant q ≡ instant y → instant w ≡ instant q
mid q c w y qc cw wy eq with ≼-split {w} {y} wy
... | inj₂ refl = sym eq
... | inj₁ wy′  = btw q w y (≼-≺-≺ {q} {c} {w} qc cw) wy′ eq

-- PAST TWO POSITIONS AND THE WHOLE INSTANT OF THE SECOND there is one.
horizon : ∀ c b → Σ Pos λ w → c ≺ w × b ≺ w × (∀ {y} → nameOf y ≡ nameOf b → y ≺ w)
horizon c b = [ (λ cb → at b (≼-≺-≺ {c} {b} {beyond b b} cb (beyond-after b b)) (beyond-after b b))
              , (λ bc → at c (beyond-after c b) (≺-trans {b} {c} {beyond c b} bc (beyond-after c b))) ]′ (≼-or-≻ c b)
  where
    at : ∀ m → c ≺ beyond m b → b ≺ beyond m b → Σ Pos λ w → c ≺ w × b ≺ w × (∀ {y} → nameOf y ≡ nameOf b → y ≺ w)
    at m cw bw = beyond m b , cw , bw , λ {y} ny → [ (λ wy → ⊥-elim (apart {y} wy ny)) , (λ yw → yw) ]′ (≼-or-≻ (beyond m b) y)
      where
        apart : ∀ {y} → beyond m b ≼ y → nameOf y ≡ nameOf b → ⊥
        apart {y} wy ny = beyond-other m b (mid b b (beyond m b) y (≼-refl {b}) bw wy (name-inst {b} {y} (sym ny)))

------------------------------------------------------------------------
-- What an open count says

-- An open route was opened by a begin of it, or was open already.
rise-step : ∀ {A} c (x : IE A) {n} → proj₁ (count c x) ≡ n → 0 < proj₂ (count c x)
          → x ≡ instEmit (mark begin) n ⊎ (proj₁ c ≡ n × 0 < proj₂ c)
rise-step (m , k) (instEmit (mark begin) n′) e po with n′ ≟ᵖ m
... | yes refl = inj₁ (cong (λ z → instEmit (mark begin) z) e)
... | no _     = inj₁ (cong (λ z → instEmit (mark begin) z) e)
rise-step (m , zero)  (instEmit (mark stop) _) e ()
rise-step (m , suc k) (instEmit (mark stop) _) e po = inj₂ (e , s≤s z≤n)
rise-step (m , k) (instEmit (mark over) _)       e ()
rise-step (m , k) (instEmit (mark outerOpen) _)  e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark outerClose) _) e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark laneStart) _)  e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark (laneDone _)) _)   e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark burstEnd) _)   e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark outerDone) _)  e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark subscribed) _) e po = inj₂ (e , po)
rise-step (m , k) (instEmit (mark completed) _)  e po = inj₂ (e , po)
rise-step (m , k) (instEmit (value _) _)         e po = inj₂ (e , po)

rise : ∀ {A} c (xs : List (IE A)) {n k} → L.foldl count c xs ≡ (n , suc k)
     → instEmit (mark begin) n ∈ xs ⊎ (proj₁ c ≡ n × 0 < proj₂ c)
rise c []       refl = inj₂ (refl , s≤s z≤n)
rise c (x ∷ xs) eq with rise (count c x) xs eq
... | inj₁ i        = inj₁ (there i)
... | inj₂ (e , po) with rise-step c x e po
...   | inj₁ refl = inj₁ (here refl)
...   | inj₂ r    = inj₂ r


module _ {A : Set} {t : EmissionSet (IE A)} (named : ∀ {y n} → t y (out (instEmit (mark begin) n)) → n ≡ nameOf y) where

  -- An open route was opened by a begin met of its instant.
  opened : ∀ {rs} → Met t rs → ¬ proj₂ (cnt rs) ≡ 0
         → Σ Pos λ b → (b , out (instEmit (mark begin) (proj₁ (cnt rs)))) ∈ rs × nameOf b ≡ proj₁ (cnt rs)
  opened {rs} mt nz with cnt rs in ec
  ... | n , zero  = ⊥-elim (nz refl)
  ... | n , suc k with rise r₀ (values rs) ec
  ...   | inj₂ (_ , ())
  ...   | inj₁ bi with values-∈ rs bi
  ...     | b , bm = b , bm , sym (named (proj₁ (run-row mt bm)))

  -- Past every row met, no later than a row of the open route's instant:
  -- in that instant.
  settle : ∀ {rs} → Met t rs → ¬ proj₂ (cnt rs) ≡ 0 → ∀ {w y} → (∀ {k e} → (k , e) ∈ rs → k ≼ w) → w ≼ y
         → nameOf y ≡ proj₁ (cnt rs) → nameOf w ≡ proj₁ (cnt rs)
  settle mt nz {w} {y} bw wy ny with opened mt nz
  ... | b , bm , nb with ≼-split {b} {w} (bw bm)
  ...   | inj₂ refl = nb
  ...   | inj₁ bw′ with ≼-split {w} {y} wy
  ...     | inj₂ refl = ny
  ...     | inj₁ wy′  = trans (cong (λ i → nm (i ∙ [])) (btw b w y bw′ wy′ (name-inst {b} {y} (trans nb (sym ny))))) nb

  -- WHERE THE NEXT ROW WAITS, an open count names the instant.
  waits : Idle t → ∀ {rs} → Met t rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ∀ {w} → After (cursor nothing rs) w
        → (∀ {y e} → t y e → Visible e → After (cursor nothing rs) y → w ≼ y)
        → proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w
  waits idle {rs} mt ne {w} aw lw with proj₂ (cnt rs) ≟ⁿ 0
  ... | yes z = inj₁ z
  ... | no nz = inj₂ (decidable-stable (proj₁ (cnt rs) ≟ᵖ nameOf w) λ ng → idle mt ne nz λ (y , e , ty , vy , ay , ny) →
    ng (sym (settle mt nz {w} {y} (λ {k} m → ≺→≼ {k} {w} (run-below mt aw m)) (lw ty vy ay) ny)))

held-waits : ∀ {A} {t : EmissionSet (IE A)} {cs} → Held t cs → ∀ {rs} → Met t rs → (∀ {c} → (c , end) ∈ rs → ⊥) → ∀ {w}
           → After (cursor nothing rs) w → (∀ {y e} → t y e → Visible e → After (cursor nothing rs) y → w ≼ y)
           → proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w
held-waits H = waits (Held.named H) (Held.idle H)

-- AT A ROW, THE RUN MET BEFORE IT IS IDLE: its count holds no route, or
-- routes of the row's instant.
idle-row : ∀ {A} {t : EmissionSet (IE A)} {cs} → Held t cs → ∀ r₁ {y e} → Met t (r₁ ++ [ (y , e) ])
         → proj₂ (cnt r₁) ≡ 0 ⊎ proj₁ (cnt r₁) ≡ nameOf y
idle-row H r₁ m with run-tail r₁ m
... | (_ , _ , ac , lst) ∷ [] = held-waits H (run-prefix r₁ m) (pre-noend r₁ m) ac lst
