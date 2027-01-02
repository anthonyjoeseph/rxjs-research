{-# OPTIONS --safe --guardedness #-}

-- WHAT A DELIVERY CAN OWE.  A value pushed at `q` runs at `q` and below,
-- never as the instant ends; what it makes the machine owe is keyed
-- there too, no later than `q`'s after (`Fresh`).  A timeline begun below
-- owes its first frame there, and its next step past `q`'s after.
module adequacy.Pushed.Under where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (true; false)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (∷ʳ-injective; ∷-injectiveˡ; ++-identityʳ-unique)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (1+n≢n)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)

open import denotation.Position using (Pos; Label; _∙_; _⊕_; ix; sub; last; shut; shutAt; round; path; instant; _<ᵖ_)
open import denotation.Events using (<ᵖ-below; <ᵖ-trans)
open import denotation.Laws.Worlds using (⊕-assoc; ⊕-identityʳ; shut-after)
open import operation.Key using (Key; at; after; never; _<ᴷ_; NoShut; at-after; after-in; after-lt; root-shut; at-after-≮;
  <ᴷ-asym; <ᴷ-irrefl; ≮ᴷ-trans)

------------------------------------------------------------------------
-- Under a position

-- At `q` or below it, not as its instant ends.
Under : Pos → Pos → Set
Under q r = Σ (List Label) λ ys → NoShut ys × r ≡ q ⊕ ys

noshut-++ : ∀ xs {ys} → NoShut xs → NoShut ys → NoShut (xs ++ ys)
noshut-++ []            _ h = h
noshut-++ (ix _ ∷ _)    _ _ = tt
noshut-++ (sub _ ∷ _)   _ _ = tt
noshut-++ (last ∷ _)    _ _ = tt

-- Strictly below it.
Below : Pos → Pos → Set
Below q r = Σ Label λ l → Σ (List Label) λ ys → NoShut (l ∷ ys) × r ≡ q ⊕ (l ∷ ys)

below-under : ∀ {q r} → Below q r → Under q r
below-under (l , ys , n , e) = l ∷ ys , n , e

under-refl : ∀ q → Under q q
under-refl q = [] , tt , sym (⊕-identityʳ q)

under-trans : ∀ {q r s} → Under q r → Under r s → Under q s
under-trans {q} (xs , nx , refl) (ys , ny , refl) = xs ++ ys , noshut-++ xs nx ny , ⊕-assoc q xs ys

below-down : ∀ {q r s} → Below q r → Under r s → Below q s
below-down {q} (l , xs , n , refl) (ys , ny , refl) = l , xs ++ ys , noshut-++ (l ∷ xs) {ys} n ny , ⊕-assoc q (l ∷ xs) ys

below-not : ∀ {q} → Below q q → ⊥
below-not {i ∙ q} (l , ys , _ , e) with ++-identityʳ-unique q (cong path e)
... | ()

instant-under : ∀ {q r} → Under q r → instant r ≡ instant q
instant-under {i ∙ q} (_ , _ , refl) = refl

step-down : ∀ r l → {NoShut [ l ]} → Under r (r ⊕ [ l ])
step-down r l {n} = [ l ] , n , refl

down : ∀ {q r} l → {NoShut [ l ]} → Under q r → Under q (r ⊕ [ l ])
down {r = r} l {n} u = under-trans u (step-down r l {n})

------------------------------------------------------------------------
-- Keys made under a position

-- What a mark made under `q` is keyed: a step of a position under it, or
-- a position's after.
Fresh : Pos → Key → Set
Fresh q (at y)    = Σ Pos λ r → Σ Label λ l → Under q r × NoShut [ l ] × y ≡ r ⊕ [ l ]
Fresh q (after y) = Under q y
Fresh q never     = ⊥

fresh-at : ∀ {q r} l → {NoShut [ l ]} → Under q r → Fresh q (at (r ⊕ [ l ]))
fresh-at l {n} u = _ , l , u , n , refl

-- A key under a position under `q`.
fresh-under : ∀ {q r} κ → Under q r → Fresh r κ → Fresh q κ
fresh-under (at y)    u (s , l , v , n , e) = s , l , under-trans u v , n , e
fresh-under (after y) u v                   = under-trans u v

-- Where a fresh step sits.
fresh-pos : ∀ {q y} → Fresh q (at y) → Under q y
fresh-pos (r , l , u , n , refl) = down l {n} u

-- A fresh step's own root.
fresh-root : ∀ {q} p l → Fresh q (at (p ⊕ [ l ])) → Under q p
fresh-root (i ∙ p) l ((j ∙ r) , l′ , u , _ , e) with cong instant e | proj₁ (∷ʳ-injective p r (cong path e))
... | refl | refl = u

-- No fresh key is past the whole of `q`.
fresh-≤ : ∀ {q} κ → Fresh q κ → after q <ᴷ κ ≡ false
fresh-≤ {q} (at y) f with fresh-pos f
... | ys , n , refl = <ᴷ-asym (at (q ⊕ ys)) (after q) (at-after q ys {n})
fresh-≤ {q} (after y) ([] , _ , refl)     = subst (λ z → after q <ᴷ after z ≡ false) (sym (⊕-identityʳ q)) (<ᴷ-irrefl (after q))
fresh-≤ {q} (after y) (l ∷ ys , n , refl) = <ᴷ-asym (after (q ⊕ (l ∷ ys))) (after q) (after-in q l ys {n})

-- A step past the whole of `q` is past every key fresh there.
fresh-< : ∀ {q} κ y → Fresh q κ → at y <ᴷ after q ≡ false → κ <ᴷ at y ≡ true
fresh-< {q} κ y f h with κ <ᴷ at y in e
... | true  = refl
... | false = ⊥-elim (at-after-≮ y q h (≮ᴷ-trans (after q) κ (at y) (fresh-≤ κ f) e))

-- What is past the whole of `q` is past the whole of a position under it.
past-down : ∀ {q p} κ → Under q p → κ <ᴷ after q ≡ false → κ <ᴷ after p ≡ false
past-down {q} {p} κ u h = ≮ᴷ-trans κ (after q) (after p) h (fresh-≤ (after p) u)

------------------------------------------------------------------------
-- A timeline's later steps

-- A step of a later instant, past the whole of `q`.
later-past : ∀ q y → q <ᵖ y ≡ true → (instant q ≡ instant y → ⊥) → at y <ᴷ after q ≡ false
later-past q@(i ∙ _) y h ne = <ᴷ-asym (after q) (at y) (after-lt q y h λ { z refl → ne refl })

private
  level : Label → ℕ
  level (shut n _) = n
  level _          = 0

  -- An instant's end is no label its own position starts with.
  apart : ∀ {i} a {as} → shut (round (i ∙ (a ∷ as))) (i ∙ (a ∷ as)) ≡ a → ⊥
  apart (ix _)     ()
  apart (sub _)    ()
  apart last       ()
  apart (shut n _) e = 1+n≢n (cong level e)

  -- An instant's end comes after all it ends.
  ends : ∀ p ys → p <ᵖ (shutAt p ⊕ ys) ≡ true
  ends p []       = subst (λ z → p <ᵖ z ≡ true) (sym (⊕-identityʳ (shutAt p))) (Equivalence.to T-≡ (shut-after p))
  ends p (l ∷ ys) = <ᵖ-trans p (shutAt p) (shutAt p ⊕ (l ∷ ys)) (Equivalence.to T-≡ (shut-after p)) (<ᵖ-below (shutAt p) {l} ys)

  ends-up : ∀ q zs ys → q <ᵖ (shutAt (q ⊕ zs) ⊕ ys) ≡ true
  ends-up q []       ys rewrite ⊕-identityʳ q = ends q ys
  ends-up q (z ∷ zs) ys = <ᵖ-trans q (q ⊕ (z ∷ zs)) (shutAt (q ⊕ (z ∷ zs)) ⊕ ys) (<ᵖ-below q zs) (ends (q ⊕ (z ∷ zs)) ys)

-- What is told as an instant ends is past the whole of every position the
-- instant's subscriptions sit under.
shut-past : ∀ {q p} ys → Under q p → at (shutAt p ⊕ ys) <ᴷ after q ≡ false
shut-past {i ∙ []}      {p} ys (zs , _ , refl) = <ᴷ-asym (after (i ∙ [])) (at (shutAt p ⊕ ys)) (root-shut i (round p) p ys)
shut-past {i ∙ (a ∷ q)} {p} ys (zs , _ , refl) =
  <ᴷ-asym (after (i ∙ (a ∷ q))) (at (shutAt p ⊕ ys))
    (after-lt (i ∙ (a ∷ q)) (shutAt p ⊕ ys) (ends-up (i ∙ (a ∷ q)) zs ys) λ z e → apart {i} a {q ++ zs} (∷-injectiveˡ (cong path e)))
