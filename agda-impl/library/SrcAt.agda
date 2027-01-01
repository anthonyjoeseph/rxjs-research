{-# OPTIONS --safe --guardedness #-}

-- A CONNECT'S SOURCE, AS ITS BODY READS IT (`src-at`): what the body may
-- know of the source's rows, whoever is told by the connect's
-- subscription excused too.
module library.SrcAt where

open import Data.List using ([]; [_])
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; ix; shutAt; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Few; Den; hot; Proper; enter; _≺_; _≼_)
open import denotation.Laws.Connect using (lawful)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; ≼-or-≻)
open import denotation.Laws.Worlds using (Ok; Lawful; InvD; _∪ʰ_; ok-step)
open import denotation.Read using (Visible)
open import library.Asking using (Asked; ahead)
open import library.Begun using (Found; Got; Ans; At; sooner; widen; excused; answer; ans; found)
open import library.Keeps using (own-ix)
open import library.Spread using (few-of; past-sub)
open Elab using (Read; emit; over; done; heed; going; told; Batching; bstep; batchˢ; both; beginsOf; begins)

open Found
open Ans
open At

data IsEmit {A : Set} : Read A → Set where
  is-emit : ∀ {e} → IsEmit (emit e)

widen-at : ∀ {A : Set} {d : Den A} {C C′ : Pos → Set} {P : A → Set} {p} → (∀ {u} → C u → C′ u) → At d C P p → At d C′ P p
widen-at w g .reads lt = widen w (g .reads lt)

------------------------------------------------------------------------
-- A connect

-- Excused too: whoever is told by the connect's subscription.
Or : (Pos → Set) → Pos → Pos → Set
Or C p u = C u ⊎ shutAt u ≼ p

-- What a connect's body may know of its source's rows `t`, read at `r`.
record Src {A : Set} (H : Pos → Set) (s : Den A) (r : Pos) (C : Pos → Set) (P : A → Set) (t : EmissionSet A) : Set where
  field
    law     : Lawful t
    of-s    : ∀ {k e} → t k e → enter s r k e
    past-r  : ∀ {k e} → t k e → r ≺ k
    few     : ∀ {k e} → t k e → Visible e → Few t k
    says    : ∀ {u} → Ans C P u t

-- A connect's source, as its body reads it.
src-at : ∀ {A B : Set} {H p} {s : Den A} {F : Den A → Den B} (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) (ok : Ok H p)
       → ∀ {C} {Pₛ : A → Set} → At s C Pₛ (p ⊕ [ ix 1 ]) → Src H s (p ⊕ [ ix 1 ]) (Or C p) Pₛ (Proper (enter s (p ⊕ [ ix 1 ])))
src-at {p = p} {s} {F} Is IF ok {C} {Pₛ} g = record
  { law    = lawful {s = s} {F} Is IF p ok
  ; of-s   = proj₁
  ; past-r = λ x → past-sub Iσ (proj₁ x)
  ; few    = λ x v → let (ks , h) = few-of s r₀ (proj₁ x) v in ks , λ y → h (proj₁ y)
  ; says   = λ {w} → ans λ {y} x v a k → by (≼-or-≻ (shutAt w) p) {y} x v a k }
  where
    r₀ = p ⊕ [ ix 1 ]
    Iσ = Is r₀ (ok-step p ok)

    by : ∀ {w} → (shutAt w ≼ p) ⊎ (p ≺ shutAt w) → ∀ {y e} → Proper (enter s r₀) y e → Visible e → Asked w y → ¬ ¬ Got (Or C p) Pₛ w (Proper (enter s r₀))
    by     (inj₁ h) x v a k = k (excused (inj₂ h))
    by {w} (inj₂ l) {y} x v a k = g .reads (ahead {p} {w} [] own-ix l) .answers (proj₁ x) v a λ
      { (excused c) → k (excused (inj₁ c))
      ; (answer r)  → k (answer (found (r .row , λ {c} e → ≺→≼ {r .at} {c} (≺-≼-≺ {r .at} {y} {c} (sooner r a) (proj₂ x e))) (r .is) (r .from) (r .to))) }
