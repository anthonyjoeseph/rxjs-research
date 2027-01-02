{-# OPTIONS --safe --guardedness #-}

-- A CHAIN OF ONE-SOURCE OPERATORS AS A LIST FUNCTION (`pipeRows`), and two
-- programs whose whole runs tell the same being one (`whole-⊑`).
module library.ThroughRows where

import Data.List as L
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁺ to all-++)
import Data.List.Relation.Unary.Linked as Linked
open import Data.Bool using (false; if_then_else_)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Binary.Sublist.Propositional using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Linked using (Linked; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Tree using (map)
open import denotation.EmissionSet using (out; skip; end; pin)
open import denotation.Read using ([]; _∷_)
open import library.Layers using (scanRows; eachRows)
open import library.Stamps using (Met; outs)
open import library.Programs using (steady; events; Unbatched)
open import library.LayoutRows using (Rows)
open import library.LaidOut using (scanRows-pre; mapRows; mapRows-pre; eachRows-pre; takeRows; takeRows-pre; pre-map; begins)
open import library.Runs using (heard; _⊑_)
open import library.SyncShapes using (Pipeline; done; mapᵖ; filterᵖ; scanᵖ; takeWhileᵖ)
open import library.PrefixRows using (done; _∷_)

pipeRows : ∀ {A B} → Pipeline A B → Rows A → Rows B
pipeRows done             rx = rx
pipeRows (mapᵖ f p)       rx = pipeRows p (mapRows f rx)
pipeRows (filterᵖ q p)    rx = pipeRows p (eachRows (λ a → if q a then a ∷ [] else []) rx)
pipeRows (scanᵖ f z p)    rx = pipeRows p (scanRows f z rx)
pipeRows (takeWhileᵖ q p) rx = pipeRows p (takeRows false q rx)

pipeRows-pre : ∀ {A B} (p : Pipeline A B) {xs ys} → Prefix _≡_ xs ys → Prefix _≡_ (pipeRows p xs) (pipeRows p ys)
pipeRows-pre done             pr = pr
pipeRows-pre (mapᵖ f p)       pr = pipeRows-pre p (mapRows-pre f pr)
pipeRows-pre (filterᵖ q p)    pr = pipeRows-pre p (eachRows-pre _ pr)
pipeRows-pre (scanᵖ f z p)    pr = pipeRows-pre p (scanRows-pre f z pr)
pipeRows-pre (takeWhileᵖ q p) pr = pipeRows-pre p (takeRows-pre false q pr)

-- Two programs whose whole runs tell the same are one.
whole-⊑ : ∀ {A} {s t : Unbatched steady [] A} {rs₀ rt₀} → (∀ {rs} → Met (events s) rs → Prefix _≡_ rs rs₀) → Met (events t) rt₀ → heard rs₀ ≡ heard rt₀ → s ⊑ t
whole-⊑ most run eq m = let (ws , q , eq′) = pre-map _ _ (most m) eq in ws , begins q run , eq′

-- The beginning of a map's rows is a beginning's.
mapRows-cut : ∀ {A B : Set} (f : A → B) {rs} rx → Prefix _≡_ rs (mapRows f rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × outs rs ≡ L.map (λ r → proj₁ r , f (proj₂ r)) (outs rx′)
mapRows-cut f []                 []         = [] , [] , refl
mapRows-cut f ((q , out a) ∷ rx) []         = [] , [] , refl
mapRows-cut f ((q , end) ∷ rx)   []         = [] , [] , refl
mapRows-cut f ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , out a) ∷ rx′ , refl ∷ p′ , cong (_ ∷_) eq
mapRows-cut f ((q , end) ∷ rx)   (refl ∷ []) = (q , end) ∷ [] , refl ∷ [] , refl
mapRows-cut f ((q , skip) ∷ rx)  p          = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , skip) ∷ rx′ , refl ∷ p′ , eq
mapRows-cut f ((q , pin r) ∷ rx) p          = let (rx′ , p′ , eq) = mapRows-cut f rx p in (q , pin r) ∷ rx′ , refl ∷ p′ , eq
