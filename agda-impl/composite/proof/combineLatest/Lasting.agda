{-# OPTIONS --safe --guardedness #-}

-- THE LAST VALUE OF A BATCH: what holds of every value its instant shows
-- nothing after holds of the last of every batch shown.
module composite.proof.combineLatest.Lasting where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≟_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
open import Function.Bundles using (Equivalence; mk⇔)
open import Relation.Nullary using (Dec; yes; no)

open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (≼-split)
open import denotation.Read using (Run; []; _∷_)
open import denotation.Simultaneity using (between)
open import library.Readings using (instantOf; closed)
open import sobs.proof.common.Layers using (run-past-end; from≺)
open import sobs.proof.assembly.Ranks using (instant-rank; carry-before)
open import library.Stamps using (Met; ranked; Rank; Before; stampedᴰ; Left; Settles)
open import sobs.proof.Relations using (events; batched; stampedᴮ; grouped)
import sobs.proof.Spec as Grouping
open import sobs.implementation.SObs using (Unbatched)
open import sobs.proof.Statement using (module Spec; spec)

open Grouping _≟_ using (batchFrom)

-- The last of a list, if any, is `Q`.
EndsIn : ∀ {A : Set} → (A → Set) → List A → Set
EndsIn Q []           = ⊤
EndsIn Q (a ∷ [])     = Q a
EndsIn Q (_ ∷ b ∷ bs) = EndsIn Q (b ∷ bs)

ends-snoc : ∀ {A : Set} {Q : A → Set} vs {v} → Q v → EndsIn Q (vs ∷ʳ v)
ends-snoc []           q = q
ends-snoc (_ ∷ [])     q = q
ends-snoc (_ ∷ w ∷ vs) q = ends-snoc (w ∷ vs) q

module _ {A : Set} (Q : A → Set) where
  private
    Good : List (ℕ × List A) → Set
    Good = All (λ g → EndsIn Q (proj₂ g))

    within : ∀ {xs ys} → Prefix _≡_ xs ys → Good ys → Good xs
    within []         _        = []
    within (refl ∷ p) (g ∷ gs) = g ∷ within p gs

    -- A batch closed by the next.
    closed-on : ∀ ov g n (vs : List A) xs → closed ov (g ∷ batchFrom n vs xs) ≡ g ∷ closed ov (batchFrom n vs xs)
    closed-on true  g n vs xs             = refl
    closed-on false g n vs []             = refl
    closed-on false g n vs ((j , v) ∷ xs) with n ≟ j
    ... | yes _ = closed-on false g n (vs ∷ʳ v) xs
    ... | no _  = refl

  module _ {t : EmissionSet A} (last-good : ∀ {q v} → t q (out v) → Left [_] t q → Q v) where
    private
      same-before : ∀ {q q′ i} → instantOf q ≡ instantOf q′ → Before t q i → Before t q′ i
      same-before = carry-before (λ {k} {e} r _ → k , e , r , refl)

      -- A rank is its instant's.
      same-rank : ∀ {q k n} → Rank t q n → instantOf k ≡ instantOf q → Rank t k n
      same-rank (is , s , l , iff) same = is , s , l , mk⇔ (λ i → same-before (sym same) (Equivalence.to iff i)) (λ b → Equivalence.from iff (same-before same b))

      -- Another instant next, so nothing left of this one.
      moved-on : ∀ {q n q′ n′ v rs} → Rank t q n → n ≢ n′ → Run (ranked t) (just q) ((q′ , out (n′ , v)) ∷ rs) → Left [_] t q
      moved-on {q} {n} {q′} rk ne ((((( _ , rk′) , _) , _) , _ , qq′ , lst) ∷ _) {k} {a} x qk same =
        ⊥-elim (ne (instant-rank rk rk′ (sym (by (≼-split {q′} {k} (lst {e = out (n , a)} (x , same-rank rk same) tt qk))))))
        where
          by : q′ ≺ k ⊎ q′ ≡ k → instantOf q′ ≡ instantOf q
          by (inj₁ lt)   = between {q} {q′} {k} (from≺ q q′ qq′) (from≺ q′ k lt) (sym same)
          by (inj₂ refl) = same

      from-value : ∀ ov {q n v} vs {rs} → t q (out v) → Rank t q n → Run (ranked t) (just q) rs → Settles [_] t ((q , out (n , v)) ∷ rs) ov
                 → Good (closed ov (batchFrom n (vs ∷ʳ v) (stampedᴰ rs)))
      from-value true  vs x rk []  left = ends-snoc vs (last-good x left) ∷ []
      from-value false vs x rk []  _    = []
      from-value ov {q} {n} {v} vs {(q′ , out (n′ , v′)) ∷ rs} x rk run@(((((x′ , rk′) , _) , _) , _) ∷ run′) st = go (n ≟ n′) st
        where
          onward : ∀ us ov → Settles [_] t ((q , out (n , v)) ∷ (q′ , out (n′ , v′)) ∷ rs) ov → Good (closed ov (batchFrom n′ (us ∷ʳ v′) (stampedᴰ rs)))
          onward us true  st = from-value true us x′ rk′ run′ st
          onward us false _  = from-value false us x′ rk′ run′ tt

          go : Dec (n ≡ n′) → Settles [_] t ((q , out (n , v)) ∷ (q′ , out (n′ , v′)) ∷ rs) ov → Good (closed ov (batchFrom n (vs ∷ʳ v) ((n′ , v′) ∷ stampedᴰ rs)))
          go d st with n ≟ n′
          ... | yes refl = onward (vs ∷ʳ v) ov st
          ... | no ne    = subst Good (sym (closed-on ov (n , vs ∷ʳ v) n′ (v′ ∷ []) (stampedᴰ rs))) (ends-snoc vs (last-good x (moved-on rk ne run)) ∷ onward [] ov st)
      from-value ov vs {(_ , end) ∷ rs} x rk ((((y , _) , _) , _) ∷ run) st = over ov (run-past-end {t = ranked t} y run) st x
        where
          over : ∀ ov {q n v vs rs} → rs ≡ [] → Settles [_] t ((q , out (n , v)) ∷ (_ , end) ∷ rs) ov → t q (out v) → Good (closed ov (batchFrom n (vs ∷ʳ v) (stampedᴰ rs)))
          over true  {vs = vs} refl left x = ends-snoc vs (last-good x left) ∷ []
          over false           refl _    _ = []
      from-value ov vs {(_ , skip) ∷ _}  _ _ ((_ , () , _) ∷ _) _
      from-value ov vs {(_ , pin _) ∷ _} _ _ ((_ , () , _) ∷ _) _

    grouped-last : ∀ ov {rs} → Met (ranked t) rs → Settles [_] t rs ov → Good (grouped ov (stampedᴰ rs))
    grouped-last true  [] _ = []
    grouped-last false [] _ = []
    grouped-last ov {(_ , out _) ∷ _} ((((( x , rk) , _) , _) , _) ∷ run) st = from-value ov [] x rk run st
    grouped-last ov {(_ , end) ∷ _} ((((y , _) , _) , _) ∷ run) _ = none ov (run-past-end {t = ranked t} y run)
      where
        none : ∀ ov {rs} → rs ≡ [] → Good (grouped ov (stampedᴰ rs))
        none true  refl = []
        none false refl = []
    grouped-last ov {(_ , skip) ∷ _}  ((_ , () , _) ∷ _) _
    grouped-last ov {(_ , pin _) ∷ _} ((_ , () , _) ∷ _) _

  batches-last : (s : Unbatched [] A) → (∀ {q v} → events s q (out v) → Left [_] (events s) q → Q v)
               → ∀ {rs} → Met (ranked (batched s)) rs → Good (stampedᴮ rs)
  batches-last s last-good {rs} m = go (proj₁ (spec .Spec.over-plain s) m)
    where
      go : (Σ _ λ rs′ → Σ Bool λ ov → Met (ranked (events s)) rs′ × Settles [_] (events s) rs′ ov × Prefix _≡_ (stampedᴮ rs) (grouped ov (stampedᴰ rs′))) → Good (stampedᴮ rs)
      go (_ , ov , m′ , st , p) = within p (grouped-last last-good ov m′ st)
