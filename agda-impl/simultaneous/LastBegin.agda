{-# OPTIONS --safe --guardedness #-}

-- THE LAST BEGIN OF A HELD COUNT IS KEPT TO ITS ROW.  Where a run's count
-- holds a route of `N` just short of a row, the last begin of `N` met is
-- kept to that row: a count shut past it reaches `N` again only through a
-- later begin of `N` (`cnt-begin`), and none is met (`kept-last`).  Runs
-- to one row are one run (`snoc-eq`).
module simultaneous.LastBegin where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-assoc; ∷-injective; ∷ʳ-injectiveˡ)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (suc)
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; _≟ᵖ_; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; skip; pin; end)
open import denotation.Read using (Run; Visible)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Shut using (r₀)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (cnt)
open import simultaneous.Layers using (run-det; prefix-split)
open import simultaneous.ColdRuns using (run-order)
open import simultaneous.HeldJoin using (cnt-begin; cnt-++; begin?; is-begin)
open import simultaneous.HeldBase using (KeptTo)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- A list ending in a row ends any list it is split into.
last-in : ∀ {B : Set} (as bs : List B) {c cs z} → as ++ [ z ] ≡ bs ++ c ∷ cs → z ∈ c ∷ cs
last-in as       []       eq = subst (_ ∈_) eq (∈-++⁺ʳ as (here refl))
last-in []       (b ∷ bs) eq = ⊥-elim (none bs (proj₂ (∷-injective eq)))
  where
    none : ∀ bs {c cs} → [] ≡ bs ++ c ∷ cs → ⊥
    none []      ()
    none (_ ∷ _) ()
last-in (a ∷ as) (b ∷ bs) eq = last-in as bs (proj₂ (∷-injective eq))

-- A run to a row runs to no longer list ending in it.
snoc-side : ∀ {A} {t : EmissionSet A} {c} xs ys {k e} → Run t c (ys ++ [ (k , e) ])
          → (xs ++ [ (k , e) ]) ≡ (ys ++ [ (k , e) ])
            ⊎ Σ (Pos × Ev A) (λ z → Σ (List (Pos × Ev A)) λ zs → ys ++ [ (k , e) ] ≡ (xs ++ [ (k , e) ]) ++ z ∷ zs)
          → xs ≡ ys
snoc-side xs ys ry (inj₁ eq) = ∷ʳ-injectiveˡ xs ys eq
snoc-side {t = t} {c} xs ys {k} {e} ry (inj₂ (w , ws , eq)) =
  ⊥-elim (≺-irrefl {k} (run-order (xs ++ [ (k , e) ]) (subst (Run t c) eq ry) (∈-++⁺ʳ xs (here refl)) (last-in ys (xs ++ [ (k , e) ]) eq)))

-- Two runs to one row are one run.
snoc-eq : ∀ {A} {t : EmissionSet A} → (∀ {y e e′} → t y e → Visible e → t y e′ → Visible e′ → e ≡ e′)
        → ∀ {c} xs ys {k e} → Run t c (xs ++ [ (k , e) ]) → Run t c (ys ++ [ (k , e) ]) → xs ≡ ys
snoc-eq fu xs ys rx ry with run-det fu rx ry
... | inj₁ p = snoc-side xs ys ry (prefix-split p)
... | inj₂ p = sym (snoc-side ys xs rx (prefix-split p))

BeginOf : ∀ {A} → Pos → Pos × Ev (IE A) → Set
BeginOf N x = proj₂ x ≡ out (instEmit (mark begin) N)

beg? : ∀ {A} N (x : Pos × Ev (IE A)) → Dec (BeginOf N x)
beg? N (q , out x) with begin? x
beg? N (q , out (instEmit (mark begin) n)) | inj₁ is-begin with n ≟ᵖ N
... | yes refl = yes refl
... | no ne    = no λ { refl → ne refl }
beg? N (q , out x) | inj₂ nb = no λ { refl → nb is-begin }
beg? N (q , skip)  = no λ ()
beg? N (q , pin _) = no λ ()
beg? N (q , end)   = no λ ()

-- The last begin of a name in a list.
last-of : ∀ {A} N (rs : List (Pos × Ev (IE A))) → Any (BeginOf N) rs
        → Σ (List (Pos × Ev (IE A))) λ pre → Σ Pos λ yb → Σ (List (Pos × Ev (IE A))) λ post
          → rs ≡ pre ++ (yb , out (instEmit (mark begin) N)) ∷ post × All (λ x → ¬ BeginOf N x) post
last-of N (x ∷ xs) a with any? (beg? N) xs | a
... | yes a′ | _ with last-of N xs a′
...   | pre , yb , post , eq , al = x ∷ pre , yb , post , cong (x ∷_) eq , al
last-of N ((q , _) ∷ xs) a | no na | here refl = [] , q , xs , refl , ¬Any⇒All¬ xs na
last-of N (x ∷ xs) a       | no na | there a′  = ⊥-elim (na a′)

-- THE LAST BEGIN OF A HELD COUNT IS KEPT TO THE NEXT ROW.
kept-last : ∀ {A} {t : EmissionSet (IE A)} → (∀ {y e e′} → t y e → Visible e → t y e′ → Visible e′ → e ≡ e′)
          → ∀ {rs y e N k} → Met t (rs ++ [ (y , e) ]) → cnt rs ≡ (N , suc k)
          → Σ Pos λ yb → (yb , out (instEmit (mark begin) N)) ∈ rs × KeptTo t yb y e
kept-last {A} {t} fu {rs} {y} {e} {N} {k} m c with cnt-begin r₀ rs (cong proj₂ c)
... | inj₂ (_ , _ , ())
... | inj₁ (q , i) with last-of N rs (Any.map (λ { refl → refl }) (subst (λ n → (q , out (instEmit (mark begin) n)) ∈ rs) (cong proj₁ c) i))
...   | pre , yb , post , refl , al = yb , ∈-++⁺ʳ pre (here refl) , kept
  where
    kept : KeptTo t yb y e
    kept rs₁ rs₂ m′ z mb with snoc-eq fu (rs₁ ++ rs₂) _ m′ m
    ... | eq′ with cnt-begin (cnt rs₁) rs₂ (trans (cong proj₂ (sym (cnt-++ rs₁ rs₂))) (trans (cong (λ r → proj₂ (cnt r)) eq′) (cong proj₂ c)))
    ...   | inj₂ (_ , j , z′) = 0≢1+n (trans (sym z) z′)
    ...   | inj₁ (q′ , i₂) with ∈-++⁻ pre (subst (λ r → (q′ , out (instEmit (mark begin) N)) ∈ r) eq′
                               (∈-++⁺ʳ rs₁ (subst (λ n → (q′ , out (instEmit (mark begin) n)) ∈ rs₂)
                                 (trans (cong proj₁ (sym (cnt-++ rs₁ rs₂))) (trans (cong (λ r → proj₁ (cnt r)) eq′) (cong proj₁ c))) i₂)))
    ...     | inj₁ ip          = ≺-absurd {yb} {q′} (run-order rs₁ (subst (Met t) (++-assoc rs₁ rs₂ [ (y , e) ]) m′) mb (∈-++⁺ˡ i₂))
                                   (run-order pre (subst (Met t) (++-assoc pre _ [ (y , e) ]) m) ip (here refl))
    ...     | inj₂ (here refl) = ≺-irrefl {yb} (run-order rs₁ (subst (Met t) (++-assoc rs₁ rs₂ [ (y , e) ]) m′) mb (∈-++⁺ˡ i₂))
    ...     | inj₂ (there j)   = All.lookup al j refl
