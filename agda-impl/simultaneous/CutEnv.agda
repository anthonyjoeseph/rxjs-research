{-# OPTIONS --safe --guardedness #-}

-- A PROGRAM CUT, READ IN A GOOD ENVIRONMENT, IS LAWFUL AND FINITE.  The
-- cut's listing is never cut short and holds exactly its rows
-- (`simultaneous.Listing`).  A binder is good where its rows are lawful
-- and listed in full, as a cut program's reading is; so a reading of a
-- good environment is good, one binder at a time.
module simultaneous.CutEnv where

open import Data.List using (List; []; _∷_; [_]; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import denotation.Position using (Pos; ix; last; sub; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; hot; enter; Proper; Few; Truncate; Rejoin; shown; heard; ended; late)
open import denotation.Laws using (inv-cons)
open import denotation.Laws.Connect using () renaming (ok₀ to body-ok)
open import denotation.Laws.Cut using (cutev; inv-cutev; capprox-ev)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Reads using (Reads; cutev-reads)
open import denotation.Laws.Worlds using (InvAt; InvD; InvEnv; Lawful; proper-law; Hots; Ok; _∪ʰ_)
open import denotation.Laws.Instants using (Finite)
open import adequacy.Cursor using (JoinF)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (Exact; complete; bind⁻)
open import quickcheck.Tabled.Exact using (truncate-exact; proper-exact; rejoin-exact; EnvRel; []; _∷_)
open import simultaneous.Listing using (listC; listC-is; LStep; JList; join-exact; listC-exact; listC-ok; Uncut; UncutEnv)

-- A program cut at `K` rows a leaf and `n` `defer`s deep.  Every fact of
-- `Held` is proved of the cuts, whose rows can be listed, and read off
-- them for the program.
data Cutoff : Set where
  upto : ℕ → ℕ → Cutoff

ev : Cutoff → ∀ {Γ A} → Obs Timeline Γ A → DenEnv Γ → Den A
ev (upto K n) o ρ = cutev K n o ρ

-- It reads each former by its operator.
ev-reads : ∀ m → Reads (ev m)
ev-reads (upto K n) = cutev-reads K n

------------------------------------------------------------------------
-- Finite readings

few : ∀ {A} {t : EmissionSet A} → Finite t → ∀ {v} → Few t v
few (ks , h) = ks , λ x _ → h x

-- Some of a finite reading's rows are finitely many.
fin-sub : ∀ {A B} {t : EmissionSet A} {u : EmissionSet B} → (∀ {k e} → u k e → Σ _ (t k)) → Finite t → Finite u
fin-sub f (ks , h) = ks , λ x → h (proj₂ (f x))

fin-tr : ∀ {A} {t : EmissionSet A} → Finite t → Finite (Truncate t)
fin-tr = fin-sub λ x → _ , proj₁ x

-- A hot's rows, rejoined: one sub label under each, or a last child.
fin-hot : ∀ {A} p (t : EmissionSet A) → Finite t → Finite (enter (hot t) p)
fin-hot p t (ks , h) = (p ⊕ [ last ]) ∷ map (_⊕ [ sub p ]) ks , λ x → go (proj₁ x)
  where
    go : ∀ {k e} → Rejoin p t k e → k ∈ ((p ⊕ [ last ]) ∷ map (_⊕ [ sub p ]) ks)
    go (shown x _ _) = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (heard x _)   = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (ended x _)   = there (∈-map⁺ (_⊕ [ sub p ]) (h x))
    go (late _ _)    = here refl

------------------------------------------------------------------------
-- Good environments

-- A reading listed in full.
InFull : ∀ {A} → EmissionSet A → Set
InFull {A} t = Σ (Tb.Listed A) λ l → Uncut l × Exact l t

in-full-fin : ∀ {A} {t : EmissionSet A} → InFull t → Finite t
in-full-fin (l , _ , ex) = map proj₁ (Tb.rows l) , λ x → ∈-map⁺ proj₁ (complete ex x)

ListedEnv : ∀ {Γ} → DenEnv Γ → Set₁
ListedEnv {Γ} ρ = Σ (All Tb.Listed Γ) λ ρL → EnvRel ρL ρ × UncutEnv ρL

GoodEnv : ∀ {Γ} → DenEnv Γ → Set₁
GoodEnv ρ = InvEnv (Hots ρ) ρ × ListedEnv ρ

GoodHot : ∀ {A} → EmissionSet A → Set
GoodHot t = Lawful t × InFull t

good-[] : GoodEnv []
good-[] = (λ ()) , [] , [] , tt

good-cons : ∀ {Γ A} {t : EmissionSet A} {ρ : DenEnv Γ} → GoodHot t → GoodEnv ρ → GoodEnv (hot t ∷ ρ)
good-cons (L , l , u , ex) (g , ρL , rel , un) =
  inv-cons L g , l ∷ ρL , ((λ p → truncate-exact (rejoin-exact (λ _ → ex) p)) ∷ rel) , u , un

------------------------------------------------------------------------
-- A cut program in one

inv-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → InvD (Hots ρ) (ev m o ρ)
inv-ev (upto K n) o ρ g = inv-cutev K n o ρ (proj₁ g)

-- under one more hot, whether listed or not,
inv-under : ∀ m {Γ A B} {t : EmissionSet A} (o : Obs Timeline (A ∷ Γ) B) (ρ : DenEnv Γ) → GoodEnv ρ → Lawful t → InvD (Hots ρ ∪ʰ t) (ev m o (hot t ∷ ρ))
inv-under (upto K n) {t = t} o ρ g L = inv-cutev K n o (hot t ∷ ρ) (inv-cons L (proj₁ g))

full-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → InFull (enter (ev m o ρ) p)
full-ev (upto K n) o ρ (_ , ρL , rel , un) p with listC-ok K n o un p
... | l , e , u = l , u , subst (λ d → Exact l (enter d p)) (capprox-ev K n o ρ) (listC-exact K n o rel p e u)

fin-ev : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → Finite (enter (ev m o ρ) p)
fin-ev m o ρ g p = in-full-fin (full-ev m o ρ g p)

-- What a reading keeps before its end is good to share.
good-proper : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → Ok (Hots ρ) p → GoodHot (Proper (enter (ev m o ρ) p))
good-proper m o ρ g p ok = proper-law (inv-ev m o ρ g p ok) , (let (l , u , ex) = full-ev m o ρ g p in Tb.hotOf l , u , proper-exact (λ _ → ex) u)

-- Where a connect reads its body, once its source is shared.
ok-body : ∀ m {Γ A} (o : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ → ∀ p → Ok (Hots ρ) p → Ok (Hots ρ ∪ʰ Proper (enter (ev m o ρ) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ])
ok-body m o ρ g p ok = body-ok {s = ev m o ρ} {F = λ h → h} (inv-ev m o ρ g) lawful-hot p ok

-- A joiner of cut programs is finite before it is truncated.
fin-join : ∀ m op {Γ A B} (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (ρ : DenEnv Γ) → GoodEnv ρ
         → ∀ p → Finite (JoinF op (λ a → ev m (f a) ρ) (enter (ev m s ρ) p))
fin-join (upto K n) op f s env (_ , ρL , rel , un) p with listC-ok K n (flatMap op f s) un p
... | l , e , u with bind⁻ {m = listC K n s ρL p} (trans (sym (step op)) e)
  where
    step : ∀ op → listC K n (flatMap op f s) ρL p ≡ Tb.bind (listC K n s ρL p) (JList op (λ a → listC K n (f a) ρL))
    step (mergeᶠ nothing)  = listC-is K n (flatMap (mergeᶠ nothing) f s) ρL p
    step (mergeᶠ (just k)) = listC-is K n (flatMap (mergeᶠ (just k)) f s) ρL p
    step switchᶠ           = listC-is K n (flatMap switchᶠ f s) ρL p
    step exhaustᶠ          = listC-is K n (flatMap exhaustᶠ f s) ρL p
...   | o , eo , e₁ = map proj₁ (Tb.rows l) , λ x → ∈-map⁺ proj₁ (complete ex x)
  where
    ex : Exact l (JoinF op (λ a → cutev K n (f a) env) (enter (cutev K n s env) p))
    ex = join-exact op (λ a → cutev K n (f a) env) (λ a → listC K n (f a) ρL)
           (λ us → subst (λ d → Exact o (enter d p)) (capprox-ev K n s env) (listC-exact K n s rel p eo us))
           (λ a s′ {l′} el ul → subst (λ d → Exact l′ (enter d s′)) (capprox-ev K n (f a) env) (listC-exact K n (f a) rel s′ el ul)) e₁ u
