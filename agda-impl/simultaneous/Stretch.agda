{-# OPTIONS --safe --guardedness #-}

-- A RUN STRETCHES TO A WAIT, classically: two runs from one cursor agree
-- row by row, so the run that meets the latest visible row before the
-- wait extends the run in hand, and every row it leaves lies past the
-- wait.
module simultaneous.Stretch where

open import Data.List using ([]; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Den; Ev; enter; Few; _≺_; _≼_)
open import denotation.Read using (Run; _∷_; Visible; After; cursor)
open import denotation.Laws.Worlds using (InvAt)
open import denotation.Laws.Modulus using (≼-antisym; ≺-irrefl; ≼-≺-≺)
open import denotation.Laws.Fold using (latest)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using (cursor-snoc; after-≺)
open import simultaneous.Reach using (module Reached)
open import simultaneous.LiveRuns using (run-below; upto-last)

module Stretched {A : Set} {H : Pos → Set} (d : Den A) (p : Pos) (IS : InvAt H p (enter d p)) where
  open Reached d p IS using (S; reach)

  -- Two runs from one cursor: one is a prefix of the other.
  run-cmp : ∀ {c xs ys} → Run S c xs → Run S c ys → (Σ _ λ zs → xs ++ zs ≡ ys) ⊎ (Σ _ λ zs → ys ++ zs ≡ xs)
  run-cmp {xs = []} {ys} _ _ = inj₁ (ys , refl)
  run-cmp {xs = x ∷ xs} {[]} _ _ = inj₂ (x ∷ xs , refl)
  run-cmp {xs = (q₁ , e₁) ∷ xs} {(q₂ , e₂) ∷ ys} ((((s₁ , _) , _) , v₁ , a₁ , l₁) ∷ r₁) ((((s₂ , _) , _) , v₂ , a₂ , l₂) ∷ r₂)
    with ≼-antisym {q₁} {q₂} (l₁ s₂ v₂ a₂) (l₂ s₁ v₁ a₁)
  ... | refl with InvAt.func IS s₁ s₂
  ...   | refl with run-cmp r₁ r₂
  ...     | inj₁ (zs , eq) = inj₁ (zs , cong ((q₁ , e₁) ∷_) eq)
  ...     | inj₂ (zs , eq) = inj₂ (zs , cong ((q₁ , e₁) ∷_) eq)

  -- A visible row past a run is met past it, classically.
  reach-past : ∀ {rx v e} → Met S rx → S v e → Visible e → After (cursor nothing rx) v
             → ¬ ¬ Σ _ λ zs → Σ _ λ rs → Met S (rx ++ zs) × rx ++ zs ≡ rs ++ [ (v , e) ]
  reach-past {rx} {v} {e} mx sv vi av no = reach sv vi λ (rs , mr) → at rs mr (run-cmp mx mr)
    where
      at : ∀ rs → Met S (rs ++ [ (v , e) ]) → (Σ _ λ zs → rx ++ zs ≡ rs ++ [ (v , e) ]) ⊎ (Σ _ λ zs → (rs ++ [ (v , e) ]) ++ zs ≡ rx) → ⊥
      at rs mr (inj₁ (zs , eq)) = no (zs , rs , subst (Met S) (sym eq) mr , eq)
      at rs mr (inj₂ (zs , eq)) =
        ≺-irrefl {v} (run-below mx av (subst ((v , e) ∈_) eq (∈-++⁺ˡ (∈-++⁺ʳ rs (here refl)))))

  -- THE RUN STRETCHED TO A WAIT with few rows before it: every row it
  -- adds lies before the wait, and every visible row past it lies past.
  stretch : ∀ {rx w} → Met S rx → Few S w
          → ¬ ¬ Σ _ λ zs → Met S (rx ++ zs) × (∀ {k e} → (k , e) ∈ zs → k ≺ w)
                × (∀ {q e} → S q e → Visible e → After (cursor nothing (rx ++ zs)) q → w ≼ q)
  stretch {rx} {w} mx (ks , h) no = latest P w ks λ
    { (inj₁ none) → no ([] , subst (Met S) (sym (++-identityʳ rx)) mx , (λ ()) ,
                        λ {q} {e} sq vq aq qw → none (h sq qw) (e , sq , vq , subst (λ c → After c q) (cong (cursor nothing) (++-identityʳ rx)) aq) qw)
    ; (inj₂ (v , (e , sv , vv , av) , vw , mx′)) → reach-past mx sv vv av λ (zs , rs , mz , eq) →
        no (zs , mz ,
            (λ {k} ki → ≼-≺-≺ {k} {v} {w} (upto-last rs (subst (Met S) eq mz) (subst ((k , _) ∈_) eq (∈-++⁺ʳ rx ki))) vw) ,
            λ {q} {e′} sq vq aq qw →
              let vq′ = subst (λ c → After c q) (trans (cong (cursor nothing) eq) (cursor-snoc nothing rs)) aq
              in mx′ (h sq qw) (e′ , sq , vq , after-≺ (cursor nothing rx) av vq′) qw vq′) }
    where
      P : Pos → Set
      P k = Σ (Ev A) λ e → S k e × Visible e × After (cursor nothing rx) k
