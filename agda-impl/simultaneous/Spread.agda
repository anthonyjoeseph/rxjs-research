{-# OPTIONS --safe --guardedness #-}

-- ROWS SPREAD FROM ROWS: every row of `u` lies at one of finitely many
-- places fixed by a row of `t` at or before it, in its instant, or at one
-- of finitely many places given beforehand.  So where few rows of `t`
-- lie, few of `u` do, and `u` runs only in `t`'s instants and those
-- places'.
module simultaneous.Spread where

open import Data.List using (List; []; _∷_; [_]; _++_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import denotation.Position using (Pos; frame; ix; last; instant; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; Few; Truncate; enter; _≺_; _≼_; module Joining; module Merge; module TakeWhile)
open import denotation.Laws.Modulus using (≺-ext; ≺→≼; ≼-refl; ≼-trans; ≼-≺-≺; ≺-≼-≺)
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import simultaneous.TakeCut using (inst-⊕)

-- At or after `q`, in its instant.
By : Pos → Pos → Set
By q k = q ≼ k × instant k ≡ instant q

by-refl : ∀ q → By q q
by-refl q = ≼-refl {q} , refl

by-ext : ∀ q zs → By q (q ⊕ zs)
by-ext q []       = subst (By q) (sym (⊕-identityʳ q)) (by-refl q)
by-ext q (l ∷ zs) = ≺→≼ {q} {q ⊕ (l ∷ zs)} (≺-ext q zs) , inst-⊕ q (l ∷ zs)

by-trans : ∀ {a b c} → By a b → By b c → By a c
by-trans {a} {b} {c} (l , i) (l′ , i′) = ≼-trans {a} {b} {c} l l′ , trans i′ i

Spread : ∀ {A B} → EmissionSet A → EmissionSet B → List Pos → (Pos → List Pos) → Set
Spread {A} t u base at = ∀ {k e} → u k e → k ∈ base ⊎ Σ Pos λ q → Σ (Ev A) λ e′ → t q e′ × k ∈ at q × By q k

in-at : ∀ {at : Pos → List Pos} {q k ks} → q ∈ ks → k ∈ at q → k ∈ concatMap at ks
in-at (here refl) i                = ∈-++⁺ˡ i
in-at {at} {ks = z ∷ _} (there m) i = ∈-++⁺ʳ (at z) (in-at {at} m i)

few-spread : ∀ {A B} {t : EmissionSet A} {u : EmissionSet B} {base at} → Spread t u base at → ∀ {w} → Few t w → Few u w
few-spread {base = base} {at} sp {w} (ks , h) = base ++ concatMap at ks , λ {k} x lt → go {k} (sp x) lt
  where
    go : ∀ {k} → k ∈ base ⊎ _ → k ≺ w → k ∈ base ++ concatMap at ks
    go (inj₁ m) _ = ∈-++⁺ˡ m
    go {k} (inj₂ (q , _ , x , m , le , _)) lt = ∈-++⁺ʳ base (in-at {at} (h x (≼-≺-≺ {q} {k} {w} le lt)) m)

few-down : ∀ {A} {t : EmissionSet A} {v w} → v ≼ w → Few t w → Few t v
few-down {v = v} {w} le (ks , h) = ks , λ {k} x lt → h x (≺-≼-≺ {k} {v} {w} lt le)

-- What a spread is used for, composable.
record Sp {A B : Set} (t : EmissionSet A) (u : EmissionSet B) : Set where
  field
    few  : ∀ {w} → Few t w → Few u w
    home : ∀ {k e} → u k e → instant k ≡ frame ⊎ Σ Pos λ q → Σ (Ev A) λ e′ → t q e′ × instant q ≡ instant k

sp-of : ∀ {A B} {t : EmissionSet A} {u : EmissionSet B} {base at} → Spread t u base at → (∀ {k} → k ∈ base → instant k ≡ frame) → Sp t u
sp-of {t = t} {u} sp fr = record { few = few-spread sp ; home = λ x → go (sp x) }
  where
    go : ∀ {k} → k ∈ _ ⊎ _ → instant k ≡ frame ⊎ _
    go (inj₁ m)                         = inj₁ (fr m)
    go (inj₂ (q , e , x , _ , _ , same)) = inj₂ (q , e , x , sym same)

sp-trans : ∀ {A B C} {t : EmissionSet A} {u : EmissionSet B} {v : EmissionSet C} → Sp t u → Sp u v → Sp t v
sp-trans {t = t} {u} {v} a b = record { few = λ F → Sp.few b (Sp.few a F) ; home = λ {k} x → go {k} (Sp.home b x) }
  where
    go : ∀ {k} → instant k ≡ frame ⊎ (Σ Pos λ q → Σ _ λ e′ → u q e′ × instant q ≡ instant k) → instant k ≡ frame ⊎ _
    go (inj₁ f) = inj₁ f
    go (inj₂ (q , _ , x , same)) with Sp.home a x
    ... | inj₁ f                  = inj₁ (trans (sym same) f)
    ... | inj₂ (p , e , y , same′) = inj₂ (p , e , y , trans same′ same)

sp-cut : ∀ {A B} {t : EmissionSet A} {u : EmissionSet B} → Sp t u → Sp t (Truncate u)
sp-cut a = record { few = λ F → let (ks , h) = Sp.few a F in ks , λ x → h (proj₁ x) ; home = λ x → Sp.home a (proj₁ x) }

-- A row with few before it is reached.
reached : ∀ {A} {t : EmissionSet A} {k e} → t k e → Few t k → Truncate t k e
reached x (ks , h) = x , ks , λ y lt _ → h y lt

------------------------------------------------------------------------
-- A merge whose lanes have one shape

module _ {A B : Set} (f : A → Den B) (o : EmissionSet A) (shape : Pos → List Pos)
         (in-shape : ∀ a s {k e} → enter (f a) s k e → k ∈ shape s × By s k) where

  merge-at : Pos → List Pos
  merge-at q = q ∷ (q ⊕ [ ix 0 ]) ∷ shape (q ⊕ [ ix 1 ])

  private
    in-lane : ∀ {q a k e} → o q (out a) → enter (f a) (q ⊕ [ ix 1 ]) k e → k ∈ [] ⊎ Σ Pos λ q → Σ (Ev A) λ e′ → o q e′ × k ∈ merge-at q × By q k
    in-lane {q} {a} {k} x y with in-shape a (q ⊕ [ ix 1 ]) y
    ... | m , by = inj₂ (q , _ , x , there (there m) , by-trans {q} {q ⊕ [ ix 1 ]} {k} (by-ext q [ ix 1 ]) by)

  merge-spread : Spread o (Merge.JoinT f o) [] merge-at
  merge-spread (Joining.val {q} x)                    = inj₂ (q , _ , x , there (here refl) , by-ext q [ ix 0 ])
  merge-spread (Joining.step {q} x)                   = inj₂ (q , _ , x , here refl , by-refl q)
  merge-spread (Joining.opin {q} x)                   = inj₂ (q , _ , x , here refl , by-refl q)
  merge-spread (Joining.oend {q} x _)                 = inj₂ (q , _ , x , here refl , by-refl q)
  merge-spread (Joining.opass {q} x _)                = inj₂ (q , _ , x , here refl , by-refl q)
  merge-spread (Joining.lane {q} {a} {k} x _ (y , _) _ _)    = in-lane x y
  merge-spread (Joining.lend {q} {a} {k} x _ (y , _) _ _ _)  = in-lane x y
  merge-spread (Joining.lpass {q} {a} {k} x _ (y , _) _ _ _) = in-lane x y
  merge-spread (Joining.left {q} {a} {k} x _ (y , _) _ _)    = in-lane x y
  merge-spread (Joining.hand _ _ _ _ ())
  merge-spread (Joining.run () _)
  merge-spread (Joining.rend () _ _)
  merge-spread (Joining.rpass () _ _)
  merge-spread (Joining.rhand () _)

------------------------------------------------------------------------
-- A takeWhile

take-at : Pos → List Pos
take-at q = q ∷ (q ⊕ [ ix 0 ]) ∷ (q ⊕ [ last ]) ∷ []

take-spread : ∀ {A i keep} {t : EmissionSet A} → Spread t (TakeWhile.TakeT i keep t) [] take-at
take-spread (TakeWhile.pass {q} x _ _)   = inj₂ (q , _ , x , here refl , by-refl q)
take-spread (TakeWhile.fail {q} x _ _ _) = inj₂ (q , _ , x , there (here refl) , by-ext q [ ix 0 ])
take-spread (TakeWhile.stop {q} x _ _)   = inj₂ (q , _ , x , there (there (here refl)) , by-ext q [ last ])
take-spread (TakeWhile.step {q} x _)     = inj₂ (q , _ , x , here refl , by-refl q)
take-spread (TakeWhile.tend {q} x _)     = inj₂ (q , _ , x , here refl , by-refl q)
take-spread (TakeWhile.left {q} x _ _)   = inj₂ (q , _ , x , here refl , by-refl q)
