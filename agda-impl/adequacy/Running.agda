{-# OPTIONS --guardedness #-}

-- WHICH INPUTS ARE RUNNING, AND WHEN: between one instant and the next,
-- the inputs a run has started, not stopped, and not seen end are exactly
-- the ones the program says are running (`denotation.Running`).  One the
-- run had forgotten to stop is a leak; one it stopped early, a lost input.
module adequacy.Running where

open import Data.Bool using (T)
open import Data.List using (List; []; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

open import Tree using (cold)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (enter; ⟦_⟧)
open import denotation.Position using (Pos; Instant; instant; root; _<ⁱ_)
open import denotation.Running using (Running; By; Over)
open import operation.Key using (Key; at; after; never)
open import operation.driver.Pure using (PureObs; module Machine)
open import adequacy.Path using (Path; []; tau; val; fin)
open import adequacy.Stops using (spots)
open import adequacy.Weight using (Clock)
open Machine using (Conf; load; moved; starting)

-- In an instant after `i`, if ever.
Later : Instant → Key → Set
Later i (at p)    = T (i <ⁱ instant p)
Later i (after p) = T (i <ⁱ instant p)
Later i never     = ⊤

-- `k` has run everything due by the end of instant `i`, and nothing since.
Between : ∀ {R} → Instant → Conf R → Set
Between i k = By i (Conf.pos k) × Later i (Clock k)

-- A step taken somewhere along a run.
data Took {R : Set} (P : Conf R → Set₁) : ∀ {k rs k′} → Path k rs k′ → Set₁ where
  here  : ∀ {k k′ k″ t rs e} {c : Path k′ rs k″} → P k → Took P (tau {k = k} {t = t} e c)
  tau   : ∀ {k k′ k″ t rs e} {c : Path k′ rs k″} → Took P c → Took P (tau {k = k} {t = t} e c)
  val   : ∀ {k k′ k″ t p a rs e} {c : Path k′ rs k″} → Took P c → Took P (val {k = k} {t = t} {p = p} {a = a} e c)
  fin   : ∀ {s p k″ rs} {c : Path _ rs k″} → Took P c → Took P (fin {s = s} {p} c)

-- The run has subscribed to the input `x`, at `u`, …
Started : ∀ {R X} → Timeline X → Pos → ∀ {k k′ : Conf R} {rs} → Path k rs k′ → Set₁
Started {R} x u = Took λ k → Σ (_ → Conf R) λ f → Machine.step k ≡ starting x u f

-- … and has unsubscribed from the one at `u`.
Stopped : ∀ {R} → Pos → ∀ {k k′ : Conf R} {rs} → Path k rs k′ → Set₁
Stopped u = Took λ k → Σ _ λ k′ → Σ _ λ sh → Σ _ λ t → Machine.step k ≡ moved k′ sh t × u ∈ spots t

-- Running where the run has got to.
On : ∀ {R X} → Instant → Timeline X → Pos → ∀ {k k′ : Conf R} {rs} → Path k rs k′ → Set₁
On i x u pth = Started x u pth × ¬ Stopped u pth × ¬ Over i (enter (⟦ cold x ⟧ []ᴬ) u)

-- No input leaks, and none is lost.
Leakless : ∀ {R} → PureObs [] R → Set₁
Leakless o = ∀ {rs k i X} {x : Timeline X} {u} (pth : Path (load o) rs k) → Between i k
           → (On i x u pth → Running i []ᴬ o root x u) × (Running i []ᴬ o root x u → On i x u pth)

postulate
  leakless : ∀ {R} (o : PureObs [] R) → Leakless o
