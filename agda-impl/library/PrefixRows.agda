{-# OPTIONS --safe --guardedness #-}

-- WHAT A SUBSCRIBER TO THE SIMPLEST PROGRAMS MEETS, and its prefixes: an
-- `of`'s rows in the subscribe frame, a scan's rows cut at a prefix, and
-- rules that hold of every prefix of a list where they hold of the list.
module library.PrefixRows where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length)
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷_; _∷ʳ_; minimum)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁺ to all-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
import Data.List.Relation.Unary.Linked as Linked
open import Data.Nat using (ℕ; suc; _≤_; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Tree using (of; map)
open import denotation.Position using (Pos; Instant; root; tick; ix; last; _⊕_)
open import denotation.EmissionSet using (out; skip; end; pin; _≺_; _≼_; at-out; at-end; on-out; InE)
open import denotation.Events using (ofᴱ; <ᵖ-part; ix-<)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl)
open import denotation.Laws.Worlds.Leaves using (of-idx; of-reach)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import denotation.Simultaneity using (effect-tick)
open import library.Layers using (at-func; seen-at; after-≺; to≺; run-det; prefix-end; scanRows; laneRows; eachRows)
open import library.Readings using (instantOf)
open import library.Prefixes using (prefix-refl)
open import library.Stamps using (Met; outs; values; Ends)
open import library.Programs using (steady; events; plain)
open import library.LayoutRows using (Rows)
open import library.Runs using (heard)
open import library.SyncShapes using (done)

------------------------------------------------------------------------
-- Every output obeys a rule

linked-pre : ∀ {A : Set} {R : A → A → Set} {xs ys} → Prefix _≡_ xs ys → Linked R ys → Linked R xs
linked-pre []                  _       = []
linked-pre (refl ∷ [])         _       = [-]
linked-pre (refl ∷ (refl ∷ p)) (r ∷ l) = r ∷ linked-pre (refl ∷ p) l

all-pre : ∀ {A : Set} {P : A → Set} {xs ys} → Prefix _≡_ xs ys → All P ys → All P xs
all-pre []         _        = []
all-pre (refl ∷ p) (h ∷ hs) = h ∷ all-pre p hs

machineRows : ∀ {S A B : Set} → (S → A → S × List B) → S × List B → Rows A → Rows B
machineRows f z rx = eachRows proj₂ (scanRows (λ st a → f (proj₁ st) a) z rx)

lane-values : ∀ {Y : Set} q i (ys : List Y) rs → values (laneRows q i ys ++ rs) ≡ ys ++ values rs
lane-values q i []       rs = refl
lane-values q i (y ∷ ys) rs = cong (y ∷_) (lane-values q (suc i) ys rs)

length-pre : ∀ {A : Set} {xs ys : List A} → Prefix _≡_ xs ys → length xs ≤ length ys
length-pre []         = z≤n
length-pre (refl ∷ p) = s≤s (length-pre p)

------------------------------------------------------------------------
-- Two programs are the same program

lane-heard : ∀ {Y : Set} q i (ys : List Y) rs → heard (laneRows q i ys ++ rs) ≡ L.map (λ y → tick q , out y) ys ++ heard rs
lane-heard q i []       rs = refl
lane-heard q i (y ∷ ys) rs =
  cong₂ _∷_ (cong (_, out y) (trans (effect-tick (q ⊕ [ ix 1 ]) _) (effect-tick q _))) (lane-heard q (suc i) ys rs)

------------------------------------------------------------------------
-- A pipeline of a list

-- Values shown in the subscribe frame, then the end.
data Flat {A : Set} : Rows A → List A → Set where
  done : ∀ {q} → tick q ≡ 0 → Flat ((q , end) ∷ []) []
  _∷_  : ∀ {q a rx xs} → tick q ≡ 0 → Flat rx xs → Flat ((q , out a) ∷ rx) (a ∷ xs)

flat-heard : ∀ {A} {rx ry : Rows A} {xs} → Flat rx xs → Flat ry xs → heard rx ≡ heard ry
flat-heard (done t) (done u) = cong (λ w → (w , end) ∷ []) (trans t (sym u))
flat-heard (t ∷ a)  (u ∷ b)  = cong₂ _∷_ (cong (_, _) (trans t (sym u))) (flat-heard a b)

-- What a subscriber to `of xs` meets, all of it.
ofRows : ∀ {A : Set} → ℕ → List A → Rows A
ofRows i []       = (root ⊕ [ last ] , end) ∷ []
ofRows i (x ∷ xs) = (root ⊕ [ ix i ] , out x) ∷ ofRows (suc i) xs

of-flat : ∀ {A : Set} i (xs : List A) → Flat (ofRows i xs) xs
of-flat i []       = done refl
of-flat i (x ∷ xs) = refl ∷ of-flat (suc i) xs

of-ends : ∀ {A : Set} i (xs : List A) → Ends (ofRows i xs)
of-ends i []       = here refl
of-ends i (x ∷ xs) = there (of-ends (suc i) xs)

module _ {A : Set} (all : List A) where
  private
    E = events {steady} (of all)

    later : ∀ i (xs : List A) {k e} → InE (ofᴱ root (suc i) xs) k e → (root ⊕ [ ix i ]) ≺ k
    later i xs y with of-idx root (suc i) xs y
    ... | inj₁ (j , le , refl) = to≺ (root ⊕ [ ix i ]) (root ⊕ [ ix j ]) (<ᵖ-part root {ix i} {ix j} [] [] (ix-< le))
    ... | inj₂ refl            = tt

    go : ∀ {c} i (xs : List A) → (∀ {k e} → InE (ofᴱ root i xs) k e → InE (ofᴱ root 0 all) k e)
       → (∀ {k e} → E k e → After c k → InE (ofᴱ root i xs) k e) → (∀ {k e} → InE (ofᴱ root i xs) k e → After c k) → Run E c (ofRows i xs)
    go {c} i []       emb cov aft = (seen-at (plain {steady} (of all)) (emb at-end , of-reach root 0 all {root ⊕ [ last ]} {end}) tt , tt , aft at-end , least) ∷ []
      where
        least : ∀ {k e} → E k e → Visible e → After c k → (root ⊕ [ last ]) ≼ k
        least y _ ak with cov y ak
        ... | at-end = λ ()
    go {c} i (x ∷ xs) emb cov aft = (seen-at (plain {steady} (of all)) (emb at-out , of-reach root 0 all {root ⊕ [ ix i ]} {out x}) tt , tt , aft at-out , least) ∷ go (suc i) xs (λ y → emb (on-out y)) cov′ (later i xs)
      where
        q = root ⊕ [ ix i ]
        least : ∀ {k e} → E k e → Visible e → After c k → q ≼ k
        least {k} y _ ak with cov y ak
        ... | at-out    = ≼-refl {q}
        ... | on-out y′ = ≺→≼ {q} {k} (later i xs y′)
        cov′ : ∀ {k e} → E k e → q ≺ k → InE (ofᴱ root (suc i) xs) k e
        cov′ y lt with cov y (after-≺ c (aft at-out) lt)
        ... | at-out    = ⊥-elim (≺-irrefl {q} lt)
        ... | on-out y′ = y′

  of-run : Met E (ofRows 0 all)
  of-run = go 0 all (λ y → y) (λ y _ → proj₁ y) (λ _ → tt)

  of-most : ∀ {rs} → Met E rs → Prefix _≡_ rs (ofRows 0 all)
  of-most m with run-det (λ x _ x′ _ → at-func (plain {steady} (of all)) x x′) m of-run
  ... | inj₁ p = p
  ... | inj₂ p = subst (λ w → Prefix _≡_ w (ofRows 0 all)) (prefix-end m p (of-ends 0 all)) (prefix-refl _)

scanRows-cut : ∀ {A B : Set} (f : B → A → B) z {rs} rx → Prefix _≡_ rs (scanRows f z rx) → Σ _ λ rx′ → Prefix _≡_ rx′ rx × L.map proj₁ (outs rs) ≡ L.map proj₁ (outs rx′)
scanRows-cut f z []                 []         = [] , [] , refl
scanRows-cut f z ((q , out a) ∷ rx) []         = [] , [] , refl
scanRows-cut f z ((q , end) ∷ rx)   []         = [] , [] , refl
scanRows-cut f z ((q , out a) ∷ rx) (refl ∷ p) = let (rx′ , p′ , eq) = scanRows-cut f (f z a) rx p in (q , out a) ∷ rx′ , refl ∷ p′ , cong (q ∷_) eq
scanRows-cut f z ((q , end) ∷ rx)   (refl ∷ []) = (q , end) ∷ [] , refl ∷ [] , refl
scanRows-cut f z ((q , skip) ∷ rx)  p          = let (rx′ , p′ , eq) = scanRows-cut f z rx p in (q , skip) ∷ rx′ , refl ∷ p′ , eq
scanRows-cut f z ((q , pin r) ∷ rx) p          = let (rx′ , p′ , eq) = scanRows-cut f z rx p in (q , pin r) ∷ rx′ , refl ∷ p′ , eq

-- Each row at its instant.
at-instant : ∀ {A : Set} → List (Pos × A) → List (Instant × A)
at-instant = L.map (λ r → instantOf (proj₁ r) , proj₂ r)

outs-pre : ∀ {A : Set} {xs ys : Rows A} → Prefix _≡_ xs ys → Prefix _≡_ (outs xs) (outs ys)
outs-pre []                          = []
outs-pre (_∷_ {a = _ , out _} refl p) = refl ∷ outs-pre p
outs-pre (_∷_ {a = _ , skip}  refl p) = outs-pre p
outs-pre (_∷_ {a = _ , end}   refl p) = outs-pre p
outs-pre (_∷_ {a = _ , pin _} refl p) = outs-pre p

pre-⊆ : ∀ {A B : Set} (f : A → B) {xs ys zs} → Prefix _≡_ xs ys → L.map f ys ⊆ zs → L.map f xs ⊆ zs
pre-⊆ f {zs = zs} [] _ = minimum zs
pre-⊆ f (refl ∷ p) (eq ∷ h)  = eq ∷ pre-⊆ f p h
pre-⊆ f (refl ∷ p) (z ∷ʳ h)  = z ∷ʳ pre-⊆ f (refl ∷ p) h

