{-# OPTIONS --safe --guardedness #-}

-- ROWS SPREAD FROM ROWS: every row of `u` lies at one of finitely many
-- places fixed by a row of `t` at or before it, in its instant, or at one
-- of finitely many places given beforehand.  So where few rows of `t`
-- lie, few of `u` do, and `u` runs only in `t`'s instants and those
-- places'.
module simultaneous.Spread where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import denotation.Position using (Pos; Instant; ix; last; instant; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; end; Few; Truncate; enter; _≺_; _≼_; module Joining; module Joiner; module TakeWhile)
open import denotation.Events using (<ᵖ-between; <ᵖ-part)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺→≼; ≺-irrefl; ≺-absurd; ≼-refl; ≼-trans; ≼-split; ≼-or-≻; ≼-≺-≺; ≺-≼-≺; entered-few)
open import denotation.Laws.Worlds using (InvAt; ⊕-identityʳ; world-after)
open import simultaneous.TakeCut using (inst-⊕)

-- What a connect's body subscribes in place precedes its source's rows.
before-source : ∀ p zs → (p ⊕ (ix 0 ∷ zs)) ≺ (p ⊕ [ ix 1 ])
before-source p zs = Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} zs [] refl)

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
record Sp {A B : Set} (i : Instant) (t : EmissionSet A) (u : EmissionSet B) : Set where
  field
    few  : ∀ {w} → Few t w → Few u w
    home : ∀ {k e} → u k e → instant k ≡ i ⊎ Σ Pos λ q → Σ (Ev A) λ e′ → t q e′ × instant q ≡ instant k

sp-of : ∀ {A B i} {t : EmissionSet A} {u : EmissionSet B} {base at} → Spread t u base at → (∀ {k} → k ∈ base → instant k ≡ i) → Sp i t u
sp-of {t = t} {u} sp fr = record { few = few-spread sp ; home = λ x → go (sp x) }
  where
    go : ∀ {k} → k ∈ _ ⊎ _ → instant k ≡ _ ⊎ _
    go (inj₁ m)                         = inj₁ (fr m)
    go (inj₂ (q , e , x , _ , _ , same)) = inj₂ (q , e , x , sym same)

sp-trans : ∀ {A B C i} {t : EmissionSet A} {u : EmissionSet B} {v : EmissionSet C} → Sp i t u → Sp i u v → Sp i t v
sp-trans {i = i} {t = t} {u} {v} a b = record { few = λ F → Sp.few b (Sp.few a F) ; home = λ {k} x → go {k} (Sp.home b x) }
  where
    go : ∀ {k} → instant k ≡ i ⊎ (Σ Pos λ q → Σ _ λ e′ → u q e′ × instant q ≡ instant k) → instant k ≡ i ⊎ _
    go (inj₁ f) = inj₁ f
    go (inj₂ (q , _ , x , same)) with Sp.home a x
    ... | inj₁ f                  = inj₁ (trans (sym same) f)
    ... | inj₂ (p , e , y , same′) = inj₂ (p , e , y , trans same′ same)

sp-cut : ∀ {A B i} {t : EmissionSet A} {u : EmissionSet B} → Sp i t u → Sp i t (Truncate u)
sp-cut a = record { few = λ F → let (ks , h) = Sp.few a F in ks , λ x → h (proj₁ x) ; home = λ x → Sp.home a (proj₁ x) }

-- A row with few before it is reached.
reached : ∀ {A} {t : EmissionSet A} {k e} → t k e → Few t k → Truncate t k e
reached x (ks , h) = x , ks , λ y lt _ → h y lt

------------------------------------------------------------------------
-- A reading's own rows

-- They come after its subscription.
past-sub : ∀ {A H p} {X : EmissionSet A} → InvAt H p X → ∀ {q e} → X q e → p ≺ q
past-sub I x = world-after (InvAt.world I x) (InvAt.real I x)

-- What lies under an earlier row of a flat reading comes before a later
-- row, and before all under it.
under-≺ : ∀ {A} {X : EmissionSet A} → (∀ {y e l ys e′} → X y e → X (y ⊕ (l ∷ ys)) e′ → ⊥)
        → ∀ {g q e e′} zs → X g e → X q e′ → g ≺ q → (g ⊕ zs) ≺ q
under-≺ {X = X} fl {g} {q} {e} {e′} zs x x′ gq with ≼-or-≻ q (g ⊕ zs)
... | inj₂ lt = lt
... | inj₁ le with ≼-split {q} {g ⊕ zs} le
...   | inj₂ refl = ⊥-elim (lead zs refl)
  where
    lead : ∀ ws → q ≡ g ⊕ ws → ⊥
    lead []       eq = ≺-irrefl {g} (subst (g ≺_) (trans eq (⊕-identityʳ g)) gq)
    lead (l ∷ ws) eq = fl x (subst (λ z → X z e′) eq x′)
...   | inj₁ lt with <ᵖ-between g q zs (Equivalence.to T-≡ gq) (Equivalence.to T-≡ lt)
...     | [] , eq       = ⊥-elim (≺-irrefl {g} (subst (g ≺_) (trans eq (⊕-identityʳ g)) gq))
...     | (l ∷ ws) , eq = ⊥-elim (fl x (subst (λ z → X z e′) eq x′))

-- Few rows at one of a flat reading, few at all under it.
few-beneath : ∀ {A} {X : EmissionSet A} → (∀ {y e l ys e′} → X y e → X (y ⊕ (l ∷ ys)) e′ → ⊥) → ∀ {q e} zs → X q e → Few X q → Few X (q ⊕ zs)
few-beneath {X = X} fl {q} {e} zs x (ks , h) = q ∷ ks , go
  where
    go : ∀ {k e′} → X k e′ → k ≺ (q ⊕ zs) → k ∈ q ∷ ks
    go {k} y lt with ≼-or-≻ q k
    ... | inj₂ kq = there (h y kq)
    ... | inj₁ le with ≼-split {q} {k} le
    ...   | inj₂ refl = here refl
    ...   | inj₁ qk   = ⊥-elim (≺-absurd {q ⊕ zs} {k} (under-≺ {X = X} fl {q} {k} zs x y qk) lt)

-- Few rows come before one shown.
few-of : ∀ {A} (d : Den A) p {q e} → enter d p q e → Visible e → Few (enter d p) q
few-of d p {e = out _} x v = entered-few d p tt x
few-of d p {e = end}   x v = entered-few d p tt x

------------------------------------------------------------------------
-- A joiner whose lanes have one shape

module _ {A B : Set} (f : A → Den B) (o : EmissionSet A) (Runs : Pos → Set) (Cut : Pos → Pos → Set) (shape : Pos → List Pos)
         (in-shape : ∀ {q a} → o q (out a) → ∀ s {k e} → enter (f a) s k e → k ∈ shape s × By s k) where

  join-at : Pos → List Pos
  join-at q = q ∷ (q ⊕ [ ix 0 ]) ∷ shape (q ⊕ [ ix 1 ])

  private
    in-lane : ∀ {q a k e} → o q (out a) → enter (f a) (q ⊕ [ ix 1 ]) k e → k ∈ [] ⊎ Σ Pos λ q → Σ (Ev A) λ e′ → o q e′ × k ∈ join-at q × By q k
    in-lane {q} {a} {k} x y with in-shape x (q ⊕ [ ix 1 ]) y
    ... | m , by = inj₂ (q , _ , x , there (there m) , by-trans {q} {q ⊕ [ ix 1 ]} {k} (by-ext q [ ix 1 ]) by)

  join-spread : Spread o (Joiner.JoinT f o Runs Cut) [] join-at
  join-spread (Joining.val {q} x)                    = inj₂ (q , _ , x , there (here refl) , by-ext q [ ix 0 ])
  join-spread (Joining.step {q} x)                   = inj₂ (q , _ , x , here refl , by-refl q)
  join-spread (Joining.opin {q} x)                   = inj₂ (q , _ , x , here refl , by-refl q)
  join-spread (Joining.oend {q} x _)                 = inj₂ (q , _ , x , here refl , by-refl q)
  join-spread (Joining.opass {q} x _)                = inj₂ (q , _ , x , here refl , by-refl q)
  join-spread (Joining.lane {q} {a} {k} x _ (y , _) _ _)    = in-lane x y
  join-spread (Joining.lend {q} {a} {k} x _ (y , _) _ _ _)  = in-lane x y
  join-spread (Joining.lpass {q} {a} {k} x _ (y , _) _ _ _) = in-lane x y
  join-spread (Joining.left {q} {a} {k} x _ (y , _) _ _)    = in-lane x y
  join-spread (Joining.hand _ _ _ _ ())
  join-spread (Joining.run () _)
  join-spread (Joining.rend () _ _)
  join-spread (Joining.rpass () _ _)
  join-spread (Joining.rhand () _)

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
