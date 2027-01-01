{-# OPTIONS --safe --guardedness #-}

-- A VISIBLE ROW BEFORE EVERY END IS MET AT THE END OF A RUN.  Wherever
-- finitely many rows precede and they are listed, the last visible one
-- before the row is reached first, by well-founded induction on `Few`.
module library.MetAtEnd where

open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Bool.Properties using (T?)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (Dec; yes; no)
open import denotation.Position using (Pos; _<ᵖ_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; Few; _≺_; _≼_)
open import denotation.Read using (Run; Visible; _∷_; [])
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≼-trans; ≺-trans; few-ind)
open import library.Stamps using (Met)
open import library.Listing using (Listing)
open import library.Layers using (run-++; cursor-snoc)
open import library.Attribution using (Live)

visible-unpinned : ∀ {A} {e : Ev A} → Visible e → Unpinned e
visible-unpinned {e = out _} _ = tt
visible-unpinned {e = end}   _ = tt

module Reaching {X : Set} {t : EmissionSet X} (func : ∀ {y e e′} → t y e → t y e′ → e ≡ e′)
                (few : ∀ {q e} → t q e → Visible e → Few t q) (listing : Listing t) where
  private
    vis? : (e : Ev X) → Dec (Visible e)
    vis? (out _) = yes tt
    vis? end     = yes tt
    vis? skip    = no λ ()
    vis? (pin _) = no λ ()

    Latest : List Pos → Set
    Latest ks = (∀ {k e} → k ∈ ks → t k e → Visible e → ⊥)
              ⊎ Σ Pos λ v → Σ (Ev X) λ ev → v ∈ ks × t v ev × Visible ev × (∀ {k e} → k ∈ ks → t k e → Visible e → k ≼ v)

    -- The last visible row of a listing, if any.
    latest : (ks : List Pos) → (∀ {k} → k ∈ ks → Σ (Ev X) (t k)) → Latest ks
    latest []       _ = inj₁ λ ()
    latest (k ∷ ks) s with latest ks (λ m → s (there m)) | s (here refl)
    ... | r | e₁ , x₁ with vis? e₁
    ...   | no nv with r
    ...     | inj₁ none = inj₁ λ { (here refl) x v → nv (subst Visible (sym (func x₁ x)) v) ; (there m) x v → none m x v }
    ...     | inj₂ (v , ev , m , xv , vv , all) =
      inj₂ (v , ev , there m , xv , vv , λ { (here refl) x vi → ⊥-elim (nv (subst Visible (sym (func x₁ x)) vi)) ; (there m′) x vi → all m′ x vi })
    latest (k ∷ ks) s | inj₁ none | e₁ , x₁ | yes v₁ =
      inj₂ (k , e₁ , here refl , x₁ , v₁ , λ { (here refl) _ _ → ≼-refl {k} ; (there m) x vi → ⊥-elim (none m x vi) })
    latest (k ∷ ks) s | inj₂ (v , ev , m , xv , vv , all) | e₁ , x₁ | yes v₁ with T? (v <ᵖ k)
    ... | yes vk = inj₂ (k , e₁ , here refl , x₁ , v₁ , λ { (here refl) _ _ → ≼-refl {k} ; {k′} (there m′) x vi → ≼-trans {k′} {v} {k} (all m′ x vi) (≺→≼ {v} {k} vk) })
    ... | no kv  = inj₂ (v , ev , there m , xv , vv , λ { (here refl) _ _ → kv ; (there m′) x vi → all m′ x vi })

    Reaches : Pos → Set
    Reaches w = ∀ {e} → t w e → Live t w → Visible e → Σ _ λ rs → Met t (rs ++ [ (w , e) ])

    step : ∀ {w} → Few t w → (∀ {u e} → t u e → u ≺ w → Reaches u) → Reaches w
    step {w} F ih {e} x lw vi with listing F
    ... | ks , cover , sound with latest ks (λ m → proj₂ (sound m))
    ...   | inj₁ none = [] , (((x , lw) , F) , vi , tt , λ y vy _ yw → none (cover y yw) y vy) ∷ []
    ...   | inj₂ (u , eu , m , xu , vu , all) with ih xu (proj₁ (sound m)) xu (λ {c} ce cu → lw ce (≺-trans {c} {u} {w} cu (proj₁ (sound m)))) vu
    ...     | rs , run = rs ++ [ (u , eu) ] ,
      run-++ run (subst (λ c → Run t c [ (w , e) ]) (sym (cursor-snoc nothing rs))
        ((((x , lw) , F) , vi , proj₁ (sound m) , λ y vy uy yw → all (cover y yw) y vy uy) ∷ []))

  -- A visible row before every end is met at the end of a run.
  reach : ∀ {w e} → t w e → Live t w → Visible e → Σ _ λ rs → Met t (rs ++ [ (w , e) ])
  reach x lw vi = few-ind Reaches step (few x vi) x lw vi
