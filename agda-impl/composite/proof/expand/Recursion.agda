{-# OPTIONS --safe --guardedness #-}

-- EXPAND OVER A FINITE TREE.  Each `defer` unfolds one node, so a tree of
-- results is walked by induction on the tree: every kid at once walks it
-- depth first, one at a time row by row.
module composite.proof.expand.Recursion where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; [_]; concatMap)
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-mono-≤; ≤-refl; ≤-reflexive; ≤-trans; ≤-pred; n≤1+n)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (of; map; Later; LaterOf; defer; empty)
open import library.Programs using (steady; Unbatched; Fixed)
open import library.Stepped using (stepped)
open import library.Deferred using (unfolds; live-defer)
open import library.BagOf using (Shows; concatMap-↭)
open import composite.proof.expand.Gathered using (gathered)
open import library.Living using (live-of)
open import library.NowRuns using (Now; finishes-⊑; now-of; now-empty; now-map; now-defer; now-≈)
open import composite.proof.common.Now using (now-merge; now-concat; now-machine; now-both; now-then)
open import composite.implementation.Operators using (expand; expandEach; expandLane; expandˡ; expandOne; expandNext; expandOneˡ; level; notices; kept; machine)
open import library.Runs using (_≈_; Live; Finishes)
open import composite.proof.Shapes using (Rose; rose; kids; preorder; preorders; size; sizes; rowsOf; levelorder)

module _ {A : Set} where
  private
    -- A node's program: its kids.
    down : Rose A → Unbatched steady [] (Rose A)
    down u = of (kids u)

  ------------------------------------------------------------------------
  -- Depth first

    under : Rose A → Bool → List (Rose A)
    under t true  = [ t ]
    under t false = preorders (kids t)

    flat : ∀ (ts : List (Rose A)) → concatMap preorder ts ≡ preorders ts
    flat []       = refl
    flat (t ∷ ts) = cong (preorder t ++_) (flat ts)

    mutual
      node : ∀ t → Now (expandEach down t) (preorder t)
      node (rose a ts) = subst (Now (expandEach down (rose a ts))) (cong (rose a ts ∷_) (++-identityʳ (preorders ts)))
        (now-merge (expandLane down (rose a ts)) (under (rose a ts)) (of (true ∷ false ∷ [])) (now-of _)
          (now-of _ ∷ now-defer (expandˡ down (rose a ts)) (walked ts (nodes ts)) ∷ []))

      nodes : ∀ ts → All (λ t → Now (expandEach down t) (preorder t)) ts
      nodes []       = []
      nodes (t ∷ ts) = node t ∷ nodes ts

      walked : ∀ ts → All (λ t → Now (expandEach down t) (preorder t)) ts → Now (expand down (of ts)) (preorders ts)
      walked ts ns = subst (Now (expand down (of ts))) (flat ts) (now-merge (expandEach down) preorder (of ts) (now-of ts) ns)

  expand-depth : (t : Rose A) → expand (λ u → of (kids u)) (of [ t ]) ≈ of (preorder t)
  expand-depth t = now-≈ (expand down (of [ t ])) (of (preorder t)) (subst (Now (expand down (of [ t ]))) (++-identityʳ (preorder t)) (walked [ t ] (nodes [ t ]))) (now-of (preorder t))

  ------------------------------------------------------------------------
  -- Row by row

  private
    sizes-++ : ∀ (ts us : List (Rose A)) → sizes (ts ++ us) ≡ sizes ts + sizes us
    sizes-++ []       us = refl
    sizes-++ (t ∷ ts) us = trans (cong (size t +_) (sizes-++ ts us)) (sym (+-assoc (size t) (sizes ts) (sizes us)))

    -- A row's kids are fewer than the row holds.
    fewer : ∀ (ts : List (Rose A)) → sizes (concatMap kids ts) ≤ sizes ts
    fewer []              = z≤n
    fewer (rose _ us ∷ ts) = ≤-trans (≤-reflexive (sizes-++ us (concatMap kids ts))) (≤-trans (+-mono-≤ (≤-refl {sizes us}) (fewer ts)) (n≤1+n _))

    fewer-< : ∀ (t : Rose A) ts → sizes (concatMap kids (t ∷ ts)) < sizes (t ∷ ts)
    fewer-< (rose _ us) ts = s≤s (≤-trans (≤-reflexive (sizes-++ us (concatMap kids ts))) (+-mono-≤ (≤-refl {sizes us}) (fewer ts)))

    no-row : ∀ n → rowsOf n [] ≡ ([] {A = Rose A})
    no-row zero    = refl
    no-row (suc n) = no-row n

    -- What a level shows of a node.
    met : Rose A → List (Rose A ⊎ Rose A)
    met t = inj₁ t ∷ L.map inj₂ (kids t)

    levelled : ∀ ts → Now (level down ts) (concatMap met ts)
    levelled ts = now-concat _ met (of ts) (now-of ts) (all ts)
      where
        all : ∀ ts → All (λ t → Now _ (met t)) ts
        all []       = []
        all (t ∷ ts) = now-both (now-of [ inj₁ t ]) (now-map inj₂ (down t) (now-of (kids t))) ∷ all ts

    -- The nodes pass, and their kids are kept for the next row.
    keeps : ∀ us (ts : List (Rose A)) → stepped kept us (L.map just (concatMap met ts) ++ [ nothing ]) ≡ L.map inj₁ ts ++ [ inj₂ (us ++ concatMap kids ts) ]
    keeps us []       = cong (λ w → [ inj₂ w ]) (sym (++-identityʳ us))
    keeps us (t ∷ ts) = cong (inj₁ t ∷_) (among us (kids t))
      where
        among : ∀ us vs → stepped kept us (L.map just (L.map inj₂ vs ++ concatMap met ts) ++ [ nothing ]) ≡ L.map inj₁ ts ++ [ inj₂ (us ++ vs ++ concatMap kids ts) ]
        among us []       = keeps us ts
        among us (v ∷ vs) = trans (among (us ++ [ v ]) vs) (cong (λ w → L.map inj₁ ts ++ [ inj₂ w ]) (++-assoc us [ v ] (vs ++ concatMap kids ts)))

    shown : ℕ → Rose A ⊎ List (Rose A) → List (Rose A)
    shown n (inj₁ t)  = [ t ]
    shown n (inj₂ ts) = rowsOf n ts

    joined : ∀ n ts us → concatMap (shown n) (L.map inj₁ ts ++ [ inj₂ us ]) ≡ ts ++ rowsOf n us
    joined n []       us = ++-identityʳ (rowsOf n us)
    joined n (t ∷ ts) us = cong (t ∷_) (joined n ts us)

    mutual
      row : ∀ n ts → sizes (concatMap kids ts) ≤ n → Now (expandOne down ts) (rowsOf (suc n) ts)
      row n ts le = subst (Now (expandOne down ts)) (joined n ts (concatMap kids ts))
        (now-merge (expandNext down) (shown n) (machine kept [] (notices (level down ts)))
          (subst (Now (machine kept [] (notices (level down ts)))) (keeps [] ts) (now-machine kept [] (notices (level down ts)) (now-then (now-map just (level down ts) (levelled ts)) (now-of [ nothing ]))))
          (++⁺ (singles ts) (next n (concatMap kids ts) le ∷ [])))

      singles : ∀ {n} ts → All (λ x → Now (expandNext down x) (shown n x)) (L.map inj₁ ts)
      singles []       = []
      singles (t ∷ ts) = now-of [ t ] ∷ singles ts

      next : ∀ n us → sizes us ≤ n → Now (expandNext down (inj₂ us)) (rowsOf n us)
      next n       []            _  = subst (Now empty) (sym (no-row n)) now-empty
      next zero    (rose _ _ ∷ _) ()
      next (suc n) (u ∷ us)      le = now-defer (expandOneˡ down (u ∷ us)) (row n (u ∷ us) (≤-pred (≤-trans (fewer-< u us) le)))

  expandOne-breadth : (t : Rose A) → expandOne (λ u → of (kids u)) [ t ] ≈ of (levelorder t)
  expandOne-breadth t@(rose _ ts) = now-≈ (expandOne down [ t ]) (of (levelorder t)) (row (sizes ts) [ t ] (≤-reflexive (cong sizes (++-identityʳ ts)))) (now-of (levelorder t))

  ------------------------------------------------------------------------
  -- Each node's program its own, in its own time

  module _ (f : Rose A → Unbatched steady [] (Rose A)) (lvf : ∀ t → Live (f t)) (kf : ∀ t → Σ _ λ us → Finishes (f t) us × us ↭ kids t) where
    private
      at-once : ∀ (xs : List (Rose A)) → Shows (of xs) xs
      at-once xs = live-of xs , xs , Now.fin (now-of xs) , ↭-refl

      deferred : ∀ (l : Later (Fixed steady) [] (Rose A)) {ts} → Shows (LaterOf.force l) ts → Shows (defer l) ts
      deferred l (lv , us , fin , p) = live-defer l lv , us , finishes-⊑ (LaterOf.force l) (defer l) (proj₂ (unfolds l)) fin , p

      mutual
        grown : ∀ t → Shows (expandEach f t) (preorder t)
        grown (rose a ts) = subst (Shows (expandEach f (rose a ts))) (cong (rose a ts ∷_) (++-identityʳ (preorders ts)))
          (gathered (expandLane f (rose a ts)) (under (rose a ts)) (of (true ∷ false ∷ [])) (live-of _) (Now.fin (now-of _))
            (at-once _ ∷ deferred (expandˡ f (rose a ts)) (results (kf (rose a ts))) ∷ []))
          where
            results : (Σ _ λ us → Finishes (f (rose a ts)) us × us ↭ ts) → Shows (expand f (f (rose a ts))) (preorders ts)
            results (us , fin , p) = let (lv , vs , fin′ , q) = gathered (expandEach f) preorder (f (rose a ts)) (lvf (rose a ts)) fin (All-resp-↭ (↭-sym p) (all-grown ts)) in
              lv , vs , fin′ , ↭-trans q (↭-trans (concatMap-↭ preorder p) (↭-reflexive (flat ts)))

        all-grown : ∀ ts → All (λ t → Shows (expandEach f t) (preorder t)) ts
        all-grown []       = []
        all-grown (t ∷ ts) = grown t ∷ all-grown ts

    expand-finishes : ∀ t → Σ _ λ us → Finishes (expand f (of [ t ])) us × us ↭ preorder t
    expand-finishes t = subst (λ w → Σ _ λ us → Finishes (expand f (of [ t ])) us × us ↭ w) (++-identityʳ (preorder t))
      (proj₂ (gathered (expandEach f) preorder (of [ t ]) (live-of _) (Now.fin (now-of _)) (grown t ∷ [])))
