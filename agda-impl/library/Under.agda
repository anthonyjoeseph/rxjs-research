{-# OPTIONS --safe --guardedness #-}

-- WHAT A SUBSCRIPTION REACHES LIES UNDER IT, OR IN A LATER TICK: an
-- author's program hangs its rows below where it is subscribed, and its
-- timers fire later.  None of them waits for an instant's end, as only the
-- batcher does.
module library.Under where

open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (zero; suc; _<_)
open import Data.Nat.Properties using (≤-refl; <-trans; ≤-<-trans; <-≤-trans; ≤-reflexive)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym)

open import Tree using (LaterOf; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.EmissionSet using (Den; DenEnv; approx; enter; from; ⟦_⟧)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺)
open import denotation.Position using (Pos; tick; fired; _▸_; _⊕_)
open import denotation.Simultaneity using (effect-tick)
open import library.Keeps using (Own; module Keep; Keep; of-keep; empty-keep; spin-keep; cold-keep; map-keep; scan-keep; take-keep; defer-keep; connect-keep; flat-keep)
open import library.Programs using (when; steady; Unbatched; plain; fixedˢ)

module _ (p₀ : Pos) where
  private
    Q : Pos → Set
    Q y = p₀ ⊑ y ⊎ tick p₀ < tick y

    down : ∀ {q l} → Own l → Q q → Q (q ⊕ (l ∷ []))
    down {q}     _ (inj₁ u) = inj₁ (⊑-trans u (⊑-snoc⁺ q))
    down {q} {l} _ (inj₂ h) = inj₂ (<-≤-trans h (≤-reflexive (sym (effect-tick q (l ∷ [])))))

    timer : ∀ {p t e l} → Q p → tick p < t → Own l → Q (fired t e ▸ l)
    timer (inj₁ (ys , refl)) lt _ = inj₂ (≤-<-trans (≤-reflexive (sym (effect-tick p₀ ys))) lt)
    timer (inj₂ h)           lt _ = inj₂ (<-trans h lt)

    K : ∀ {A} → Den A → Set
    K = Keep {Q} (λ {q} {l} → down {q} {l})

    D : ∀ {q l} → Own l → Q q → Q (q ⊕ (l ∷ []))
    D {q} {l} = down {q} {l}

    KEnv : ∀ {Γ} → DenEnv Γ → Set₁
    KEnv {Γ} ρ = ∀ {X} (j : X ∈ Γ) → K (lookup ρ j)

    cons : ∀ {Γ X} {ρ : DenEnv Γ} {h : Den X} → K h → KEnv ρ → KEnv (h ∷ ρ)
    cons kh k (here refl) = kh
    cons kh k (there j)   = k j

    approx-keep : ∀ n {Γ A} (o : Unbatched steady Γ A) (ρ : DenEnv Γ) → KEnv ρ → K (approx n (plain o) ρ)
    approx-keep n (cold (fixedˢ m)) ρ k = cold-keep D (λ {p} {t} {e} {l} → timer {p} {t} {e} {l}) (λ p → m (when _ (tick p)))
    approx-keep n empty             ρ k = empty-keep D
    approx-keep n (of xs)           ρ k = of-keep D xs
    approx-keep n (map f s)         ρ k = map-keep D f (approx-keep n s ρ k)
    approx-keep n (scan f z s)      ρ k = scan-keep D f z (approx-keep n s ρ k)
    approx-keep n (takeWhile i c s) ρ k = take-keep D i c (approx-keep n s ρ k)
    approx-keep n (flatMap op f s)  ρ k = flat-keep D op {λ a → approx n (plain (f a)) ρ} (λ a → approx-keep n (f a) ρ k) (approx-keep n s ρ k)
    approx-keep n (connect s b)     ρ k = connect-keep D {F = λ h → approx n (plain b) (h ∷ ρ)} (approx-keep n s ρ k) (λ {h} kh → approx-keep n b (h ∷ ρ) (cons kh k))
    approx-keep n (connected i)     ρ k = k i
    approx-keep zero    (defer l)   ρ k = spin-keep D
    approx-keep (suc n) (defer l)   ρ k = defer-keep D (approx-keep n (LaterOf.force l) ρ k)

    plain-keep : ∀ {Γ A} (o : Unbatched steady Γ A) (ρ : DenEnv Γ) → KEnv ρ → K (⟦ plain o ⟧ ρ)
    plain-keep (cold (fixedˢ m)) ρ k = cold-keep D (λ {p} {t} {e} {l} → timer {p} {t} {e} {l}) (λ p → m (when _ (tick p)))
    plain-keep empty             ρ k = empty-keep D
    plain-keep (of xs)           ρ k = of-keep D xs
    plain-keep (map f s)         ρ k = map-keep D f (plain-keep s ρ k)
    plain-keep (scan f z s)      ρ k = scan-keep D f z (plain-keep s ρ k)
    plain-keep (takeWhile i c s) ρ k = take-keep D i c (plain-keep s ρ k)
    plain-keep (flatMap op f s)  ρ k = flat-keep D op {λ a → ⟦ plain (f a) ⟧ ρ} (λ a → plain-keep (f a) ρ k) (plain-keep s ρ k)
    plain-keep (connect s b)     ρ k = connect-keep D {F = λ h → ⟦ plain b ⟧ (h ∷ ρ)} (plain-keep s ρ k) (λ {h} kh → plain-keep b (h ∷ ρ) (cons kh k))
    plain-keep (connected i)     ρ k = k i
    plain-keep (defer l)         ρ k .Keep.keeps p qp (from N f , _) = approx-keep N (defer l) ρ k .Keep.keeps p qp (f N ≤-refl)

  under : ∀ {A} (s : Unbatched steady [] A) → ∀ {y e} → enter (⟦ plain s ⟧ []) p₀ y e → p₀ ⊑ y ⊎ tick p₀ < tick y
  under s x = plain-keep s [] (λ ()) .Keep.keeps p₀ (inj₁ (⊑-refl p₀)) x

here-or-later : ∀ {A} (s : Unbatched steady [] A) {p y e} → enter (⟦ plain s ⟧ []) p y e → p ⊑ y ⊎ tick p < tick y
here-or-later s {p} = under p s
