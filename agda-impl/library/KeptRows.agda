{-# OPTIONS --safe --guardedness #-}

-- WHAT A RUN IN TURN TELLS, from its values and its end: two programs
-- over alike, and a chain's rows counted from a later or an earlier tick.
module library.KeptRows where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (map-++; map-∘; map-cong)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _+_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-cancelˡ-≡; ≤-trans; ≤-reflexive; m≤n+m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Pos; tick)
open import denotation.EmissionSet using (Ev; EmissionSet; out; skip; end; pin)
open import denotation.Read using (Run; []; _∷_)
open import library.Layers using (run-past-end)
open import library.Stamps using (outs; outs-++; Ends)
open import library.Programs using (steady; Unbatched)
open import library.SameList using (Over; later)
open import library.Runs using (heard; timed)
open import library.ClearOf using (Clear)
open import library.KeptLists using (Kept; []; _∷_; nonempty)

------------------------------------------------------------------------
-- What is told, from the values and the end

saying : ∀ {A : Set} → List (ℕ × A) → List (ℕ × Ev A)
saying = L.map (λ r → proj₁ r , out (proj₂ r))

told-open : ∀ {A : Set} {t : EmissionSet A} {c rs} → Run t c rs → ¬ Ends rs → heard rs ≡ saying (timed rs)
told-open []                                 _ = refl
told-open (_∷_ {q = q} {out a} _ run)        n = cong ((tick q , out a) ∷_) (told-open run (λ i → n (there i)))
told-open (_∷_ {e = end} _ _)                n = ⊥-elim (n (here refl))
told-open (_∷_ {e = skip} (_ , () , _) _)
told-open (_∷_ {e = pin _} (_ , () , _) _)

told-over : ∀ {A : Set} {t : EmissionSet A} {c k} rs → Run t c (rs ++ [ (k , end) ]) → heard (rs ++ [ (k , end) ]) ≡ saying (timed (rs ++ [ (k , end) ])) ∷ʳ (tick k , end)
told-over []                  _         = refl
told-over ((q , out a) ∷ rs)  (_ ∷ run) = cong ((tick q , out a) ∷_) (told-over rs run)
told-over ((_ , end) ∷ rs)    ((((x , _) , _) , _) ∷ run) = ⊥-elim (nonempty rs (run-past-end x run))
told-over ((_ , skip) ∷ _)    ((_ , () , _) ∷ _)
told-over ((_ , pin _) ∷ _)   ((_ , () , _) ∷ _)

heard-timed : ∀ {A : Set} (rs ss : List (Pos × Ev A)) → heard rs ≡ heard ss → timed rs ≡ timed ss
heard-timed rs ss eq = trans (picked rs) (trans (cong said eq) (sym (picked ss)))
  where
    said : ∀ {A : Set} → List (ℕ × Ev A) → List (ℕ × A)
    said []                = []
    said ((t , out a) ∷ hs) = (t , a) ∷ said hs
    said (_ ∷ hs)           = said hs

    picked : ∀ {A : Set} (rs : List (Pos × Ev A)) → timed rs ≡ said (heard rs)
    picked []                 = refl
    picked ((q , out a) ∷ rs) = cong ((tick q , a) ∷_) (picked rs)
    picked ((_ , end) ∷ rs)   = picked rs
    picked ((_ , skip) ∷ rs)  = picked rs
    picked ((_ , pin _) ∷ rs) = picked rs

same-open : ∀ {A : Set} {t u : EmissionSet A} {rs ss} → Run t nothing rs → ¬ Ends rs → Run u nothing ss → ¬ Ends ss → timed rs ≡ timed ss → heard rs ≡ heard ss
same-open m n m′ n′ eq = trans (told-open m n) (trans (cong saying eq) (sym (told-open m′ n′)))

timed-snoc : ∀ {A : Set} (rs : List (Pos × Ev A)) {k a} → timed (rs ++ [ (k , out a) ]) ≡ timed rs ∷ʳ (tick k , a)
timed-snoc rs {k} {a} = trans (cong (L.map _) (outs-++ rs [ (k , out a) ])) (map-++ _ (outs rs) [ (k , a) ])

-- Two programs over alike.
same-over : ∀ {A : Set} {t u : EmissionSet A} rs ss {k l} → Run t nothing (rs ++ [ (k , end) ]) → Run u nothing (ss ++ [ (l , end) ])
          → timed (rs ++ [ (k , end) ]) ≡ timed (ss ++ [ (l , end) ]) → tick k ≡ tick l → heard (rs ++ [ (k , end) ]) ≡ heard (ss ++ [ (l , end) ])
same-over rs ss m m′ eq at = trans (told-over rs m) (trans (cong₂ (λ vs t → saying vs ∷ʳ (t , end)) eq at) (sym (told-over ss m′)))

------------------------------------------------------------------------
-- Counting from later

later-++ : ∀ {X : Set} e (xs ys : List (ℕ × X)) → later e (xs ++ ys) ≡ later e xs ++ later e ys
later-++ e xs ys = map-++ _ xs ys

later-later : ∀ {X : Set} e u (xs : List (ℕ × X)) → later e (later u xs) ≡ later (e + u) xs
later-later e u xs = trans (sym (map-∘ xs)) (map-cong (λ r → cong (_, proj₂ r) (sym (+-assoc e u (proj₁ r)))) xs)

-- A chain's rows, counted from `e` earlier.
later-chain : ∀ {X : Set} e u (bs xs : List (ℕ × X)) → later e (bs ++ later u xs) ≡ later e bs ++ later (e + u) xs
later-chain e u bs xs = trans (later-++ e bs (later u xs)) (cong (later e bs ++_) (later-later e u xs))

kept-later : ∀ {A B : Set} {f : A → Unbatched steady [] B} {K v ts bs u} e → Kept f K v ts bs u → Kept f (e + K) (e + v) ts (later e bs) (e + u)
kept-later e [] = []
kept-later {f = f} {K} e (_∷_ {v} {a} {as} {vs} {d} {bs} {w} (ov , cl) ps) =
  subst (λ z → Kept f _ _ _ z _) (sym (trans (later-++ e (later v vs) bs) (cong (_++ later e bs) (later-later e v vs))))
    ((ov , moved cl) ∷ subst (λ t → Kept f (e + K) t as (later e bs) (e + w)) (sym (+-assoc e v d)) (kept-later e ps))
  where
    moved : Clear (f a) (v + d) K → Clear (f a) ((e + v) + d) (e + K)
    moved (inj₁ sp)         = inj₁ sp
    moved (inj₂ (pos , eq)) = inj₂ (≤-trans pos (≤-trans (m≤n+m (v + d) e) (≤-reflexive (sym (+-assoc e v d)))) , trans (cong (e +_) eq) (sym (+-assoc e v d)))

-- Back again, where every program takes `e`.
kept-earlier : ∀ {A B : Set} {s : Unbatched steady [] B} {K e} v {ts : List A} {bs u} → (∀ {vs d} → Over s vs d → d ≡ e) → Kept (λ _ → s) K (e + v) ts bs u
             → Σ _ λ bs′ → Σ ℕ λ u′ → bs ≡ later e bs′ × u ≡ e + u′ × (∀ {K′} → K ≡ e + K′ → Kept (λ _ → s) K′ v ts bs′ u′)
kept-earlier v same [] = [] , v , refl , refl , λ _ → []
kept-earlier {s = s} {K} {e} v {_ ∷ ts} same (_∷_ {vs = vs} {d} {bs} {w} (ov , cl) ps) =
  go (kept-earlier (v + d) same (subst (λ t → Kept (λ _ → s) K t ts bs w) (+-assoc e v d) ps))
  where
    back : ∀ {K′} → d ≡ e → K ≡ e + K′ → Clear s ((e + v) + d) K → Clear s (v + d) K′
    back _    _  (inj₁ sp)          = inj₁ sp
    back refl eq (inj₂ (pos , eq′)) = inj₂ (positive d pos , +-cancelˡ-≡ e _ _ (trans (sym eq) (trans eq′ (+-assoc e v d))))
      where
        positive : ∀ d → 0 < (d + v) + d → 0 < v + d
        positive zero    h = h
        positive (suc d) _ = ≤-trans (s≤s z≤n) (m≤n+m (suc d) v)

    go : (Σ _ λ bs′ → Σ ℕ λ u′ → bs ≡ later e bs′ × w ≡ e + u′ × (∀ {K′} → K ≡ e + K′ → Kept (λ _ → s) K′ (v + d) ts bs′ u′)) → _
    go (bs′ , u′ , refl , eq , ks) = later v vs ++ bs′ , u′ , sym (trans (later-++ e (later v vs) bs′) (cong (_++ later e bs′) (later-later e v vs))) , eq ,
      λ {K′} at → (ov , back {K′} (same ov) at cl) ∷ ks at
