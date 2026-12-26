{-# OPTIONS --safe --guardedness #-}

-- WHAT AN AGREEMENT CARRIES.  Two emission sets agreeing up to `Q` have
-- alike, at or before it, everything a proof reads off the rows so far:
-- the values and their count (`nth-ag`), the ends met (`live-ag`), the
-- instants passed (`rank-ag`), the rows reached (`seen-ag`).  Each is
-- `denotation.Laws.Limit.Local`, so what a stage has its limit has.
module simultaneous.Carry where

open import Data.List using (List)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (mk⇔; Equivalence)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (EmissionSet; Seen; _≺_; _≼_; module Values)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; ≺→≼; ≼-or-≻; ≺-≼-≺; ≼-≺-≺)
open import denotation.Laws.ConnectNe using (proper-ag)
open import denotation.Laws.Join using (module Join)
open import denotation.Laws.Truth using (few-ag)
open import simultaneous.Attribution using (Live; V; vrow)
open import simultaneous.Relations using (Rank; Before)

open Values using (Nth)
open Equivalence using (to; from)

module _ {X : Set} {Q : Pos} {t t′ : EmissionSet X} (ag : AgreeTo Q t t′) where
  private
    fwd : ∀ {y e} → y ≼ Q → t y e → t′ y e
    fwd {y} yQ = proj₁ (upto ag {y} yQ)

    bwd : ∀ {y e} → y ≼ Q → t′ y e → t y e
    bwd {y} yQ = proj₂ (upto ag {y} yQ)

    under : ∀ {y k} → y ≺ k → k ≼ Q → y ≼ Q
    under {y} {k} yk kQ = ≺→≼ {y} {Q} (≺-≼-≺ {y} {k} {Q} yk kQ)

    before-to : ∀ {u u′ : EmissionSet X} {k i} → (∀ {y e} → y ≺ k → u y e → u′ y e) → Before u k i → Before u′ k i
    before-to tr (ne , inj₁ fr)                  = ne , inj₁ fr
    before-to tr (ne , inj₂ (k′ , e , x , lt , eq)) = ne , inj₂ (k′ , e , tr lt x , lt , eq)

  v-ag : ∀ {A : Set} (f : X → List A) → AgreeTo Q (V f t) (V f t′)
  v-ag f = ⟨ (λ yQ → (λ { (vrow r fx) → vrow (fwd yQ r) fx }) , (λ { (vrow r fx) → vrow (bwd yQ r) fx })) ⟩

  nth-ag : ∀ {A : Set} (f : X → List A) {i k a} → k ≼ Q → Nth (V f t) i k a → Nth (V f t′) i k a
  nth-ag {A} f kQ n = Join.BoundedJ.nth-to {A} {A} Q 0 (v-ag f) kQ n

  live-ag : ∀ {k} → k ≼ Q → Live t k → Live t′ k
  live-ag {k} kQ lk {c} x with ≼-or-≻ c Q
  ... | inj₁ cQ = lk (bwd cQ x)
  ... | inj₂ Qc = ≺→≼ {k} {c} (≼-≺-≺ {k} {Q} {c} kQ Qc)

  rank-ag : ∀ {k n} → k ≼ Q → Rank t k n → Rank t′ k n
  rank-ag {k} kQ (is , ap , len , h) =
    is , ap , len , mk⇔ (λ m → before-to (λ {y} yk → fwd (under {y} {k} yk kQ)) (to h m))
                        (λ b → from h (before-to (λ {y} yk → bwd (under {y} {k} yk kQ)) b))

  seen-ag : ∀ {k e} → k ≼ Q → Seen t k e → Seen t′ k e
  seen-ag {k} kQ (pr , F) = proj₁ (upto (proper-ag ag) {k} kQ) pr , few-ag ag kQ F
