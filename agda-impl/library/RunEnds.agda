{-# OPTIONS --safe --guardedness #-}

-- HOW A RUN ENDS: two runs that stop at the same row are one, a run still
-- open stops at the last value it told, and another program telling the
-- same stops alike.
module library.RunEnds where

import Data.List as L
open import denotation.EmissionSet using (Ev; out; skip; end; pin; enter; EmissionSet; _≺_; _≼_; Few; Truncate; Ended; ⟦_⟧;
  module Joining; module Bounded; module Values) renaming (After to Past)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Merged using (reached; val-end) renaming (whole to few-all)
import Data.List.Relation.Binary.Prefix.Heterogeneous as Prefix
import Data.List.Relation.Binary.Prefix.Heterogeneous.Properties as Prefix
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.Unique.Propositional.Properties as Unique
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
open import Data.List.Properties using (map-++; ∷ʳ-injective)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; tick)
open import denotation.Read using ([]; Run; _∷_)
open import library.Layers using (at-func; snoc-view)
open import library.Stamps using (Met; Ends)
open import library.Programs using (steady; events; Unbatched; plain)
open import library.SameList using ([]; at; Over)
open import library.LaidOut using (through)
open import library.Reading using ([])
open import library.Runs using (timed; heard; _⊑_)
open import Data.Maybe using (nothing)
open import Tree using (map)
open import denotation.EmissionSet using (out; EmissionSet)
open import library.KeptLists using ([]; _∷_)
open import library.KeptRows using (saying; told-open; heard-timed)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)

prefix-anti : ∀ {X : Set} {xs ys : List X} → Prefix _≡_ xs ys → Prefix _≡_ ys xs → xs ≡ ys
prefix-anti []         []         = refl
prefix-anti (refl ∷ p) (_ ∷ q)    = cong (_ ∷_) (prefix-anti p q)

same-run : ∀ {X} (s : Unbatched steady [] X) xs ys {r} → Met (events s) (xs ++ [ r ]) → Met (events s) (ys ++ [ r ]) → xs ++ [ r ] ≡ ys ++ [ r ]
same-run s xs ys m m′ = prefix-anti (through (at-func (plain s)) xs m m′ (∈-++⁺ʳ ys (here refl))) (through (at-func (plain s)) ys m′ m (∈-++⁺ʳ xs (here refl)))

-- A list's last item, read off its image.
unsnoc : ∀ {X Y : Set} (g : X → Y) xs {ys y} → L.map g xs ≡ ys ∷ʳ y → Σ (List X) λ zs → Σ X λ z → xs ≡ zs ∷ʳ z × L.map g zs ≡ ys × g z ≡ y
unsnoc g xs {ys} eq with snoc-view xs
unsnoc g _ {[]}    () | inj₁ refl
unsnoc g _ {_ ∷ _} () | inj₁ refl
unsnoc g _ {ys} eq | inj₂ (zs , z , refl) = let (a , b) = ∷ʳ-injective (L.map g zs) ys (trans (sym (map-++ g zs [ z ])) eq) in zs , z , refl , a , b

-- A run still open ends with the last value told.
last-open : ∀ {A : Set} {t : EmissionSet A} {rs xs u b} → Run t nothing rs → ¬ Ends rs → timed rs ≡ xs ∷ʳ (u , b)
          → Σ _ λ zs → Σ Pos λ k → rs ≡ zs ∷ʳ (k , out b) × tick k ≡ u
last-open {rs = rs} {xs} m n eq = go (unsnoc _ rs (trans (told-open m n) (trans (cong saying eq) (map-++ _ xs _))))
  where
    go : (Σ _ λ zs → Σ _ λ z → rs ≡ zs ∷ʳ z × _ × (tick (proj₁ z) , proj₂ z) ≡ _) → Σ _ λ zs → Σ Pos λ k → rs ≡ zs ∷ʳ (k , out _) × tick k ≡ _
    go (zs , (k , _) , eq , _ , refl) = zs , k , eq , refl

-- A run to one event is told by another program's run to the same.
carry : ∀ {A} (s t : Unbatched steady [] A) → s ⊑ t → ∀ r {k e} → Met (events s) (r ++ [ (k , e) ])
      → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
carry s t le r {k} {e} m = go (le m)
  where
    go : (Σ _ λ rs → Met (events t) rs × heard (r ++ [ (k , e) ]) ≡ heard rs) → Σ _ λ r′ → Σ Pos λ k′ → _
    go (rs , m′ , eq) = split (unsnoc _ rs (trans (sym eq) (map-++ _ r [ (k , e) ]))) m′ eq
      where
        split : (Σ _ λ zs → Σ _ λ z → rs ≡ zs ∷ʳ z × _ × (tick (proj₁ z) , proj₂ z) ≡ (tick k , e)) → Met (events t) rs → heard (r ++ [ (k , e) ]) ≡ heard rs
              → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
        split (zs , (k′ , _) , refl , _ , same) m′ eq = as (cong proj₁ same) (cong proj₂ same) m′ eq
          where
            as : ∀ {e′} → tick k′ ≡ tick k → e′ ≡ e → Met (events t) (zs ++ [ (k′ , e′) ]) → heard (r ++ [ (k , e) ]) ≡ heard (zs ++ [ (k′ , e′) ])
               → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
            as at refl m′ eq = zs , k′ , m′ , at , heard-timed (zs ++ [ (k′ , e) ]) (r ++ [ (k , e) ]) (sym eq)

over-⊑ : ∀ {A} (s t : Unbatched steady [] A) → s ⊑ t → ∀ {vs d} → Over s vs d → Over t vs d
over-⊑ s t le (xs , c , m , told , at) = let (ys , c′ , m′ , at′ , told′) = carry s t le xs m in ys , c′ , m′ , trans told′ told , trans at′ at
