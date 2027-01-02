{-# OPTIONS --safe --guardedness #-}

-- PROGRAMS OVER WITHIN THE CALL THAT SUBSCRIBES THEM: the same rows at the
-- same positions, lanes of such programs apart, and what a live program
-- shows by a tick wherever it is subscribed.
module library.SyncRows where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat using (ℕ; _≤_; _+_)
open import Data.Nat.Properties using (≤-trans; <-irrefl; m≤n+m; ≤-reflexive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Tree using (of; map)
open import denotation.Position using (Pos; frame; cascade; _∙_; ix; last; _⊕_; root; tick)
open import denotation.EmissionSet using (out; end; EmissionSet; _≺_; Truncate; enter; ⟦_⟧)
open import denotation.Laws.Worlds using (InvAt; Ok; W; W⁼; step; timer; join; here; inW; ⊕-assoc; world-after) renaming (_⊑_ to _⊑ᵖ_; ⊑-refl to ⊑ᵖ-refl; ⊑-trans to ⊑ᵖ-trans; ⊑-snoc⁺ to ⊑ᵖ-snoc)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end-row)
open import library.Layers using (module EachLayer; inv-at)
open import library.Readings using (instantOf)
open import library.Programs using (steady; events; Unbatched; plain)
open import library.Disjoint using (module Lanes)
open import library.Merged using (module Merged)
open import library.Reading using (module Total; carries; at-root)
open import library.Runs using (_⊑_; _≈_; Live)
open import library.SyncShapes using (Sync; SyncAt)
open import library.Shifted using (Moved; module Image; elsewhere; delayed; under)
open import library.Under using (here-or-later)
open import library.Transfer using (back; module Shift; EvR; flip; _⁻)

------------------------------------------------------------------------
-- The same rows at the same positions

same-rows : ∀ {A} (s t : Unbatched steady [] A) → (∀ {q e} → events s q e → events t q e) → (∀ {q e} → events t q e → events s q e) → s ≈ t
same-rows s t to fro = carries s t (cong tick) T.there-on , carries t s (λ m → sym (cong tick m)) T.back-on
  where module T = Total {M = _≡_} (λ x _ → _ , refl , to x) (λ y _ → _ , refl , fro y) (λ { refl refl → id , id })

truncated : ∀ {A} {t u : EmissionSet A} → (∀ {q e} → t q e → u q e) → (∀ {q e} → u q e → t q e) → ∀ {q e} → Truncate t q e → Truncate u q e
truncated to fro (x , ks , h) = to x , ks , λ y → h (fro y)

------------------------------------------------------------------------
-- Lanes over in the call that subscribes them

tick-of : ∀ {p q} → instantOf p ≡ instantOf q → tick p ≡ tick q
tick-of {frame ∙ _}         {frame ∙ _}         refl = refl
tick-of {cascade _ _ _ ∙ _} {cascade _ _ _ ∙ _} refl = refl

sync-apart : ∀ {A B} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) → (∀ {q a} → events s q (out a) → SyncAt (f a) (q ⊕ [ ix 1 ])) → Lanes.Apart f s
sync-apart f s sy {q} {a} x with sy x
... | c , y , same = inj₁ (c , (y , after) , before)
  where
    open Merged f s at-root using (lane-inv)

    lies : (q ⊕ [ ix 1 ]) ⊑ᵖ c
    lies with here-or-later (f a) y
    ... | inj₁ u  = u
    ... | inj₂ lt = ⊥-elim (<-irrefl (sym (tick-of {c} {q ⊕ [ ix 1 ]} same)) lt)

    after : (q ⊕ [ ix 1 ]) ≺ c
    after = world-after (InvAt.world (lane-inv x a) y) (InvAt.real (lane-inv x a) y)

    before : ∀ {q′ e} → events s q′ e → q ≺ q′ → c ≺ q′
    before {q′} x′ lt = subst (_≺ q′) (sym (trans (proj₂ lies) (⊕-assoc q [ ix 1 ] (proj₁ lies))))
      (EachLayer.past-under {Y = ⊥} (λ _ → []) (⟦ plain s ⟧ []) root (inv-at (plain s)) x x′ lt (ix 1 ∷ proj₁ lies))

of-sync : ∀ {A} (xs : List A) → Sync (of xs)
of-sync xs p = p ⊕ [ last ] , (of-end-row p 0 xs , of-reach p 0 xs {e = end}) , below p
  where
    below : ∀ p → instantOf (p ⊕ [ last ]) ≡ instantOf p
    below (_ ∙ _) = refl

⊑-trans : ∀ {A} (s t u : Unbatched steady [] A) → s ⊑ t → t ⊑ u → s ⊑ u
⊑-trans s t u f g m = let (_ , m′ , e) = f m ; (rs , m″ , e′) = g m′ in rs , m″ , trans e e′

≈-trans : ∀ {A} (s t u : Unbatched steady [] A) → s ≈ t → t ≈ u → s ≈ u
≈-trans s t u (a , b) (c , d) = ⊑-trans s t u a c , ⊑-trans u t s d b

------------------------------------------------------------------------
-- What a live program shows by a tick, wherever it is subscribed

live-at : ∀ {A} (s : Unbatched steady [] A) → Live s → ∀ {p} → Ok (λ _ → ⊥) p → ∀ T → Σ (List Pos) λ ks → ∀ {k e} → enter (⟦ plain s ⟧ []) p k e → tick k ≤ T → k ∈ ks
live-at s lv {p} o T = L.map (Image.image root p) (proj₁ (lv T)) , λ x le → go (back (elsewhere s at-root o) x) le
  where
    go : ∀ {k e} → Σ Pos (λ q → Σ _ λ e′ → Moved root p q k × EvR (flip (under root p)) (_≡_ ⁻) e e′ × events s q e′) → tick k ≤ T → k ∈ L.map (Image.image root p) (proj₁ (lv T))
    go {k} (q , e′ , m , _ , x) le = Shift.img-in (under root p) m (proj₂ (lv T) x (early (delayed m)))
      where
        early : (Σ ℕ λ u → tick q ≡ u × tick k ≡ tick p + u) → tick q ≤ T
        early (u , a , b) = ≤-trans (≤-reflexive a) (≤-trans (≤-trans (m≤n+m u (tick p)) (≤-reflexive (sym b))) le)
