{-# OPTIONS --safe --guardedness #-}

-- ONE APPROXIMANT AGAINST THE NEXT (`Truth`): the next unfolds the cuts
-- of this one.  A cut spins silent in one instant; every row clean of
-- the cuts (`Clean`) is the next's, and every row of the next clean here
-- is this one's.
--
-- A spin row shows wherever few rows precede the next one, and the first
-- always.  Not every one: inside a spin row another cut may spin forever,
-- a connect's body under the join of its source's spin row, and past it
-- nothing shows.  So wherever finitely many rows precede a row shown,
-- the two agree (`truth-lies`), and with finitely many rows in all they
-- are the same (`truth-finite`).
module denotation.Laws.Truth where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; n≮n; m≤n⇒m<n∨m≡n)
open import Data.Unit using (tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import Data.Bool using (Bool; true; false; not) renaming (T to Tr)
open import Tree using (map; defer)
open import denotation.Position using (Pos; _∙_; ix; sub; last; shut; instant; inside; _⊕_)
open import denotation.Events using (ix-<; <ᵖ-part; <ᵖ-below; <ᵖ-apart)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; Few; Dep; Reach; Truncate; Silent; hush; Spin;
  spin; DeferT; guard; body; _≺_; _≼_; enter; module Op)
open import denotation.Read using (Visible; loud)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; ≺→≼; ≼-refl; ≼-trans; ≺-≼-≺; ≼-≺-≺; ≼-or-≻; ≼-split; ≺-irrefl; ≺-trans;
  ticks)
open import denotation.Laws.Count using (Cov; ⊑?; cov-down; dep-trans)
open import denotation.Laws.Worlds using (W⁼; here; Ok; InvD; _⊑_; ⊑-refl; ⊑-≼; ⊕-assoc; ⊕-identityʳ; inside-⊑; ⊑-trans; ⊑-cmp; ⊑-snoc; conv)
open import denotation.Laws.Cut using (module SpinB; spinIx; ix-back)
open import denotation.Laws.Shows using (few-down; cov-few)
open import denotation.Laws using (from; aft)

-- `x` opens its instant: no row of it lies before.
Opens : ∀ {A} → EmissionSet A → Pos → Set
Opens t x = ∀ {k e} → t k e → instant k ≡ instant x → x ≼ k

-- Finitely many rows in all.
Finite : ∀ {A} → EmissionSet A → Set
Finite t = Σ (List Pos) λ ks → ∀ {k e} → t k e → k ∈ ks

-- Finitely many before, under an agreement: the same ones.
few-ag : ∀ {A Q} {t t′ : EmissionSet A} {q} → AgreeTo Q t t′ → q ≼ Q → Few t q → Few t′ q
few-ag {Q = Q} {q = q} ag qQ (ks , h) = ks , λ {k} x kq → h (proj₂ (upto ag {k} (≺→≼ {k} {Q} (≺-≼-≺ {k} {q} {Q} kq qQ))) x) kq

-- A row shown, or an instant's first.
Safe : ∀ {A} → EmissionSet A → Pos → Set
Safe {A} t x = Opens t x ⊎ Σ (Ev A) λ e → t x e × Visible e

-- Safe, under an agreement: safe there too.
safe-ag : ∀ {A} {t t′ : EmissionSet A} {x} → AgreeTo x t t′ → Safe t x → Safe t′ x
safe-ag {t′ = t′} {x = x} ag (inj₁ op) = inj₁ λ {k} {e} tk eq → back (≼-or-≻ x k) tk eq
  where
    back : ∀ {k e} → x ≼ k ⊎ k ≺ x → t′ k e → instant k ≡ instant x → x ≼ k
    back (inj₁ xk) _ _ = xk
    back {k} (inj₂ kx) tk eq = ⊥-elim (op (proj₂ (upto ag {k} (≺→≼ {k} {x} kx)) tk) eq kx)
safe-ag {x = x} ag (inj₂ (e , tx , v)) = inj₂ (e , proj₁ (upto ag {x} (≼-refl {x})) tx , v)

------------------------------------------------------------------------
-- A spin's rows

-- Under a spin subscribed at `s`: under one of its rows `s ⊕ [ ix i ]`.
Spun : Pos → Pos → Set
Spun s y = Σ ℕ λ i → (s ⊕ [ ix i ]) ⊑ y

-- Under one past its first.
Lies : Pos → Pos → Set
Lies s y = Σ ℕ λ i → (s ⊕ [ ix (suc i) ]) ⊑ y

-- Finitely many pins of `r` before `v`.
Pins : ∀ {A} → EmissionSet A → Pos → Pos → Set
Pins t r v = Σ (List Pos) λ ks → ∀ {k} → t k (pin r) → k ≺ v → k ∈ ks

-- Few rows before, few pins.
few-pins : ∀ {A} {t : EmissionSet A} {r v} → Few t v → Pins t r v
few-pins (ks , h) = ks , h

-- Each pin on a pin of the other: few there, few here.
pins-via : ∀ {A B} {Y : EmissionSet A} {Z : EmissionSet B} {r v} → (∀ {k} → Y k (pin r) → k ≺ v → Z k (pin r)) → Pins Z r v → Pins Y r v
pins-via f (ks , h) = ks , λ y kv → h (f y kv) kv

instant-⊑ : ∀ {w y} → w ⊑ y → instant y ≡ instant w
instant-⊑ {i ∙ _} (_ , refl) = refl

-- A step below a position stays in its instant.
instant-⊕ : ∀ s ys → instant (s ⊕ ys) ≡ instant s
instant-⊕ (i ∙ _) _ = refl

-- Under the first row, before every row under a later one.
first-before : ∀ s {i z y} → (s ⊕ [ ix 0 ]) ⊑ z → (s ⊕ [ ix (suc i) ]) ⊑ y → z ≺ y
first-before s {i} (u , refl) (v , refl) rewrite ⊕-assoc s [ ix 0 ] u | ⊕-assoc s [ ix (suc i) ] v =
  Equivalence.from T-≡ (<ᵖ-part s u v (ix-< {0} {suc i} (s≤s z≤n)))

-- Past every row of the spin.
past : ∀ s i → (s ⊕ [ ix i ]) ≺ (s ⊕ [ last ])
past s i = Equivalence.from T-≡ (<ᵖ-part s [] [] refl)

-- Under one spin row, before every later one.
below-next : ∀ s {a b z} → (s ⊕ [ ix a ]) ⊑ z → a < b → z ≺ (s ⊕ [ ix b ])
below-next s {a} {b} (zs , refl) lt rewrite ⊕-assoc s [ ix a ] zs = Equivalence.from T-≡ (<ᵖ-part s zs [] (ix-< lt))

-- Past a cut's first, at or past its second.
lies-≼ : ∀ {s y} → Lies s y → (s ⊕ [ ix 1 ]) ≼ y
lies-≼ (zero , l)      = ⊑-≼ l
lies-≼ {s} {y} (suc i , l) =
  ≺→≼ {s ⊕ [ ix 1 ]} {y} (≺-≼-≺ {s ⊕ [ ix 1 ]} {s ⊕ [ ix (suc (suc i)) ]} {y} (below-next s (⊑-refl _) (s≤s (s≤s z≤n))) (⊑-≼ l))

-- Before the spin, under it, or past all of it.
where? : ∀ s x → x ≺ (s ⊕ [ ix 0 ]) ⊎ Spun s x ⊎ (∀ i → (s ⊕ [ ix i ]) ≺ x)
where? s x with ≼-or-≻ (s ⊕ [ ix 0 ]) x
... | inj₂ xs = inj₁ xs
... | inj₁ sx with ⊑? s x
...   | no ns = inj₂ (inj₂ λ i → Equivalence.from T-≡ (<ᵖ-apart s x [ ix i ] (Equivalence.to T-≡ (≺-≼-≺ {s} {s ⊕ [ ix 0 ]} {x} (Equivalence.from T-≡ (<ᵖ-below s [])) sx)) λ ys eq → ns (ys , eq)))
...   | yes ([] , refl) = ⊥-elim (sx (subst (λ a → a ≺ (s ⊕ [ ix 0 ])) (sym (⊕-identityʳ s)) (Equivalence.from T-≡ (<ᵖ-below s []))))
...   | yes (ix j ∷ r , refl) = inj₂ (inj₁ (j , r , sym (⊕-assoc s [ ix j ] r)))
...   | yes (sub q ∷ r , refl) = inj₂ (inj₂ λ i → Equivalence.from T-≡ (<ᵖ-part s [] r refl))
...   | yes (last ∷ r , refl) = inj₂ (inj₂ λ i → Equivalence.from T-≡ (<ᵖ-part s [] r refl))
...   | yes (shut _ _ ∷ r , refl) = inj₂ (inj₂ λ i → Equivalence.from T-≡ (<ᵖ-part s [] r refl))

-- Past a row under a spin row past the first, and under none such: past
-- the whole spin.
past-spin : ∀ s {i w y} → (s ⊕ [ ix (suc i) ]) ⊑ w → w ≺ y → ¬ Lies s y → ∀ j → (s ⊕ [ ix j ]) ≺ y
past-spin s {i} {w} {y} sw wy nl j with where? s y
... | inj₁ ys = ⊥-elim (≺-irrefl {y} (≺-trans {y} {s ⊕ [ ix 0 ]} {y} ys
                  (≺-trans {s ⊕ [ ix 0 ]} {w} {y} (≺-≼-≺ {s ⊕ [ ix 0 ]} {s ⊕ [ ix (suc i) ]} {w} (below-next s (⊑-refl _) (s≤s z≤n)) (⊑-≼ sw)) wy)))
... | inj₂ (inj₁ (zero , sy)) = ⊥-elim (≺-irrefl {y} (≺-trans {y} {s ⊕ [ ix (suc i) ]} {y} (below-next s sy (s≤s z≤n))
                                  (≼-≺-≺ {s ⊕ [ ix (suc i) ]} {w} {y} (⊑-≼ sw) wy)))
... | inj₂ (inj₁ (suc k , sy)) = ⊥-elim (nl (k , sy))
... | inj₂ (inj₂ far) = far j

-- Past a row of a subtree, and not in it: past all of it.
past-sub : ∀ {s w y z} → s ⊑ w → w ≺ y → ¬ s ⊑ y → s ⊑ z → z ≺ y
past-sub {s} {w} {y} {z} sw wy ny sz with ≼-or-≻ y z
... | inj₂ zy = zy
... | inj₁ yz with ≼-split {y} {z} yz
...   | inj₁ lt   = ⊥-elim (ny (conv sw (≺→≼ {w} {y} wy) lt sz))
...   | inj₂ refl = ⊥-elim (ny sz)


------------------------------------------------------------------------
-- One approximant against the next

-- Under a row past the first of a cut's spin.
Lie : (Pos → Set) → Pos → Set
Lie C y = Σ Pos λ s → C s × Lies s y

-- CLEAN: not past a cut's first row, nor is anything it waits on, and
-- finitely many positions cover what it waits on.
Clean : ∀ {A} → (Pos → Set) → EmissionSet A → Pos → Ev A → Set
Clean C t q e = ¬ Lie C q × Σ (List Pos) λ ks → ∀ {k e′} → t k e′ → k ≺ q → Dep q e k e′ → Cov q ks k × ¬ Lie C k

-- Finitely many positions cover the pins of `r` under the spin of `s`,
-- none past a cut's first.
Hidden : ∀ {A} → (Pos → Set) → EmissionSet A → Pos → Pos → Set
Hidden C t s r = Σ (List Pos) λ ks → ∀ {k} → t k (pin r) → Spun s k → Any (k ⊑_) ks × ¬ Lie C k

-- Each pin on a pin of the other, past a cut here only where past one
-- there: hidden there, hidden here.
hid-via : ∀ {A B} {C D : Pos → Set} {Y : EmissionSet A} {Z : EmissionSet B} {s r}
        → (∀ {k} → Y k (pin r) → Spun s k → Z k (pin r) × (¬ Lie D k → ¬ Lie C k)) → Hidden D Z s r → Hidden C Y s r
hid-via f (ks , h) = ks , λ y sp → proj₁ (h (proj₁ (f y sp)) sp) , proj₂ (f y sp) (proj₂ (h (proj₁ (f y sp)) sp))

-- Covered by `ks` before `q`: by `q` and `ks`.
cov-any : ∀ {q ks k} → Cov q ks k → Any (k ⊑_) (q ∷ ks)
cov-any (inj₁ kq) = here kq
cov-any (inj₂ a)  = there a

-- Clean before `r`: finitely many positions cover the rows before it,
-- none past a cut's first.
Before : ∀ {A} → (Pos → Set) → EmissionSet A → Pos → Set
Before C t r = Σ (List Pos) λ ks → ∀ {k e′} → t k e′ → k ≺ r → Cov r ks k × ¬ Lie C k

-- Past a cut's first, so is what lies under.
lie-up : ∀ {C y z} → Lie C y → y ⊑ z → Lie C z
lie-up (c , cc , j , l) yz = c , cc , j , ⊑-trans l yz

-- Clean before, clean before what comes earlier.
before-down : ∀ {A C} {u : EmissionSet A} {b g} → Before C u b → g ≼ b → Before C u g
before-down {b = b} {g} (ks , h) gb = ks , λ {k} x kg → let a = h x (≺-≼-≺ {k} {g} {b} kg gb) in cov-down (proj₁ a) kg gb , proj₂ a

-- Clean before and not past a cut's first: clean.
clean-of : ∀ {A C} {u : EmissionSet A} {g e} → Before C u g → ¬ Lie C g → Clean C u g e
clean-of (ks , h) nl = nl , ks , λ x kg _ → h x kg

-- Clean, clean before what it waits on all of.
before-of : ∀ {A C} {u : EmissionSet A} {q e b} → Clean C u q e → b ≼ q → (∀ {k e₀} → k ≺ b → Dep q e k e₀) → Before C u b
before-of {q = q} {b = b} (_ , ks , h) bq dp = ks , λ {k} x kb → let a = h x (≺-≼-≺ {k} {b} {q} kb bq) (dp kb) in cov-down (proj₁ a) kb bq , proj₂ a

-- THE NEXT APPROXIMANT, past the cuts.  Each cut `defer` (`Cut`) spins
-- at its subscription: every row under its spin is silent, its first row
-- shows, and so does each later one few rows precede the next of.  A pin
-- past its first, of a connect leading the cut, recurs under each with
-- few pins of that connect before the next; where the next shows one
-- there, clean before its connect and its connect past no cut's first,
-- this one's pins of it under the spin are not hidden (`Hidden`): past
-- one cut, a cut inside it may spin endlessly many.  Wherever a row is clean, the next has it too, and
-- nothing else there.
record Truth {A : Set} (t t′ : EmissionSet A) : Set₁ where
  field
    Cut     : Pos → Set
    silent  : ∀ {s y e} → Cut s → Spun s y → t y e → Silent e
    first   : ∀ {s} → Cut s → Σ Pos λ z → Σ (Ev A) λ e → (s ⊕ [ ix 0 ]) ⊑ z × t z e
    shows   : ∀ {s} → Cut s → ∀ i → Few t (s ⊕ [ ix (suc i) ]) → Σ Pos λ z → Σ (Ev A) λ e → (s ⊕ [ ix i ]) ⊑ z × t z e
    again   : ∀ {s w r} → Cut s → t w (pin r) → Lies s w → r ⊑ s → ∀ i → Pins t r (s ⊕ [ ix (suc i) ])
            → Σ Pos λ z → (s ⊕ [ ix i ]) ⊑ z × t z (pin r)
    shadow  : ∀ {s w r} → Cut s → t′ w (pin r) → Lies s w → r ⊑ s → Before Cut t r → ¬ Lie Cut r → ¬ Hidden Cut t s r
    agree   : ∀ q e → Clean Cut t q e → (t q e → t′ q e) × (t′ q e → t q e)

-- A row under every spin row before `x`: endlessly many before it.
spin-few : ∀ {X} {t : EmissionSet X} {s x} → (∀ i → Σ Pos λ z → Σ (Ev X) λ e → (s ⊕ [ ix i ]) ⊑ z × t z e × z ≺ x) → Few t x → ⊥
spin-few {X} {s = s} sh (ks , h) = n≮n (length ks) (SpinB.bound {X} s (spin (suc (length ks))) (suc (length ks)) ks ≤-refl cov)
  where
    cov : ∀ {k e} (y : Spin s k e) → spinIx y < suc (length ks) → Any (k ⊑_) ks
    cov (spin j) _ with sh j
    ... | z , _ , sz , tz , zx = Any.map (λ { refl → sz }) (h tz zx)

module _ {A : Set} {t t′ : EmissionSet A} (tr : Truth t t′) where
  open Truth tr

  private
    -- Past the whole spin, endlessly many rows before.
    blocked : ∀ {s x} → Cut s → (∀ i → (s ⊕ [ ix i ]) ≺ x) → Few t x → ⊥
    blocked {s} {x} c after F = spin-few (λ i → let (z , e , sz , tz) = shows c i (few-down F (≺→≼ {s ⊕ [ ix (suc i) ]} {x} (after (suc i)))) in
      z , e , sz , tz , ≺-trans {z} {s ⊕ [ ix (suc i) ]} {x} (below-next s sz ≤-refl) (after (suc i))) F

    -- With finitely many rows, nothing lies past a cut's first.
    none : Finite t → ∀ {y} → ¬ Lie Cut y
    none (ks , h) (s , c , _) = blocked c (past s) (ks , λ tk _ → h tk)

  -- Nothing at or before a safe few-bounded row lies past a cut's first.
  clear : ∀ {x} → Few t x → Safe t x → ∀ {y} → y ≼ x → ¬ Lie Cut y
  clear {x} F safe {y} yx (s , c , i , l) = at safe (where? s x) (first c)
    where
      at : Safe t x → x ≺ (s ⊕ [ ix 0 ]) ⊎ Spun s x ⊎ (∀ j → (s ⊕ [ ix j ]) ≺ x)
         → (Σ Pos λ z → Σ (Ev A) λ e′ → (s ⊕ [ ix 0 ]) ⊑ z × t z e′) → ⊥
      at _ (inj₁ xs) _ =
        ≺→≼ {s ⊕ [ ix 0 ]} {s ⊕ [ ix (suc i) ]} (Equivalence.from T-≡ (<ᵖ-part s [] [] (ix-< {0} {suc i} (s≤s z≤n))))
          (≼-≺-≺ {s ⊕ [ ix (suc i) ]} {x} {s ⊕ [ ix 0 ]} (≼-trans {s ⊕ [ ix (suc i) ]} {y} {x} (⊑-≼ {s ⊕ [ ix (suc i) ]} {y} l) yx) xs)
      at _ (inj₂ (inj₂ after)) _ = blocked c after F
      at (inj₂ (e₀ , tx , v)) (inj₂ (inj₁ (j , sx))) _ = loud v (silent c (j , sx) tx)
      at (inj₁ opens) (inj₂ (inj₁ (j , sx))) (z , e′ , z0 , tz) =
        opens tz (trans (trans (instant-⊑ z0) (instant-⊕ s [ ix 0 ])) (sym (trans (instant-⊑ sx) (instant-⊕ s [ ix j ]))))
          (≺-≼-≺ {z} {y} {x} (first-before s z0 l) yx)

  -- SAFE, THE NEXT: a few-bounded safe row's past is the next's.
  truth-lies : ∀ {x} → Few t x → Safe t x → AgreeTo x t t′
  truth-lies {x} F@(ks , h) safe = ⟨ (λ {y} {e} yx → agree y e (clear F safe yx , ks , λ {k} tk ky _ →
    inj₂ (Any.map (λ { refl → ⊑-refl _ }) (h tk (≺-≼-≺ {k} {y} {x} ky yx))) , clear F safe (≼-trans {k} {y} {x} (≺→≼ {k} {y} ky) yx))) ⟩

  -- FINITE, THE NEXT: finitely many rows reach no cut.
  truth-finite : Finite t → ∀ {y e} → (t y e → t′ y e) × (t′ y e → t y e)
  truth-finite fin@(ks , h) {y} {e} =
    agree y e (none fin , ks , λ tk _ _ → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (h tk)) , none fin)

  -- Clean, so is what it waits on, if it does not lie.
  clean-down : ∀ {q e w e′} → Clean Cut t q e → w ≺ q → Dep q e w e′ → ¬ Lie Cut w → Clean Cut t w e′
  clean-down {q} {e} {w} {e′} (_ , ks , h) wq d nw = nw , ks , down
    where
      down : ∀ {k e″} → t k e″ → k ≺ w → Dep w e′ k e″ → Cov w ks k × ¬ Lie Cut k
      down {k} y kw d′ with h y (≺-trans {k} {w} {q} kw wq) (dep-trans {k = k} kw wq d d′)
      ... | cv , nk = cov-down cv kw (≺→≼ {w} {q} wq) , nk

  private
    -- No clean row waits on a row of the next past a cut's first.
    dirty : ∀ {q e w e′} → Clean Cut t q e → Lie Cut w → t′ w e′ → w ≺ q → Dep q e w e′ → ⊥
    dirty {q} {e} {w} {e′} (nq , ks , h) (s , c , i , sw) x wq d = go e e′ h x d
      where
        S : Pos
        S = s ⊕ [ ix (suc i) ]

        nSq : ¬ S ⊑ q
        nSq l = nq (s , c , i , l)

        before : ∀ {a z y} → a ≤ suc i → (s ⊕ [ ix a ]) ⊑ z → w ≺ y → ¬ S ⊑ y → z ≺ y
        before {a} {z} {y} le za wy ny with m≤n⇒m<n∨m≡n le
        ... | inj₂ refl = past-sub sw wy ny za
        ... | inj₁ lt   = ≺-trans {z} {w} {y} (≺-≼-≺ {z} {S} {w} (below-next s za lt) (⊑-≼ {S} {w} sw)) wy

        -- The spin's second row, before whatever lies past `w` and out of `S`.
        one : Few t (s ⊕ [ ix 2 ]) → Σ Pos λ z → Σ (Ev A) λ e″ → Lie Cut z × t z e″ × (∀ {y} → w ≺ y → ¬ S ⊑ y → z ≺ y)
        one F with shows c 1 F
        ... | z , e″ , z1 , tz = z , e″ , (s , c , 0 , z1) , tz , λ wy ny → before (s≤s z≤n) z1 wy ny

        -- Few before a position past `w` and not lying past the cut: few
        -- before its third row.
        third : ∀ {y} → w ≺ y → ¬ Lies s y → Few t y → Few t (s ⊕ [ ix 2 ])
        third {y} wy nl F = few-down F (≺→≼ {s ⊕ [ ix 2 ]} {y} (past-spin s sw wy nl 2))

        nlq : ¬ Lies s q
        nlq l = nq (s , c , l)

        -- Everything before `q` waited on: few before its third row.
        all-q : (∀ {k e″} → t k e″ → k ≺ q → Cov q ks k) → Few t (s ⊕ [ ix 2 ])
        all-q cv = third wq nlq (cov-few cv)

        -- Under the spin: before `q`.
        spun-q : ∀ {k} → Spun s k → k ≺ q
        spun-q {k} (j , l) = ≺-trans {k} {s ⊕ [ ix (suc j) ]} {q} (below-next s l ≤-refl) (past-spin s sw wq nlq (suc j))

        go : ∀ e e′ → (∀ {k e″} → t k e″ → k ≺ q → Dep q e k e″ → Cov q ks k × ¬ Lie Cut k) → t′ w e′ → Dep q e w e′ → ⊥
        go (out _) _ h _ _ = let (z , _ , lz , tz , u) = one (all-q λ y kq → proj₁ (h y kq tt)) in proj₂ (h tz (u wq nSq) tt) lz
        go skip    _ h _ _ = let (z , _ , lz , tz , u) = one (all-q λ y kq → proj₁ (h y kq tt)) in proj₂ (h tz (u wq nSq) tt) lz
        go end     _ h _ _ = let (z , _ , lz , tz , u) = one (all-q λ y kq → proj₁ (h y kq tt)) in proj₂ (h tz (u wq nSq) tt) lz
        go (pin r) e′ h x d with T? (inside r q)
        ... | no ni = let (z , _ , lz , tz , u) = one (all-q λ y kq → proj₁ (h y kq λ ins → ⊥-elim (ni ins))) in
                      proj₂ (h tz (u wq nSq) λ ins → ⊥-elim (ni ins)) lz
        ... | yes ins = by (d ins) x
          where
            rq : r ⊑ q
            rq = inside-⊑ r q ins

            nSr : ¬ S ⊑ r
            nSr l = nSq (⊑-trans l rq)

            bf : Before Cut t r
            bf = ks , λ {k} y kr → let a = h y (≺-≼-≺ {k} {r} {q} kr (⊑-≼ rq)) (λ _ → inj₁ kr) in cov-down (proj₁ a) kr (⊑-≼ rq) , proj₂ a

            early : w ≺ r → ⊥
            early wr = let (z , _ , lz , tz , u) = one (third wr (λ { (j , l) → nlq (j , ⊑-trans l rq) }) (cov-few λ y kr → proj₁ (proj₂ bf y kr))) in
                       proj₂ (h tz (u wq nSq) λ _ → inj₁ (u wr nSr)) lz

            by : w ≺ r ⊎ e′ ≡ pin r → t′ w e′ → ⊥
            by (inj₁ wr)   _ = early wr
            by (inj₂ refl) x with ≼-or-≻ r w
            ... | inj₂ wr = early wr
            ... | inj₁ rw with ⊑-cmp r S (conv (⊑-refl r) rw wq rq) sw
            ...   | inj₂ Sr = ⊥-elim (nSr Sr)
            ...   | inj₁ rS with ⊑-snoc s rS
            ...     | inj₂ refl = ⊥-elim (nSr (⊑-refl _))
            ...     | inj₁ rs = shadow c x (i , sw) rs bf (λ l → nq (lie-up l rq))
                          (q ∷ ks , λ tk sp → let a = h tk (spun-q sp) (λ _ → inj₂ refl) in cov-any (proj₁ a) , proj₂ a)

  -- WHAT A CLEAN ROW WAITS ON IN THE NEXT, THIS ONE HAS.
  pull : ∀ {q e w e′} → Clean Cut t q e → t′ w e′ → w ≺ q → Dep q e w e′ → t w e′
  pull {q} {e} {w} {e′} cl@(nq , ks , h) x wq d = proj₂ (agree w e′ (clean-down cl wq d nw)) x
    where
      nw : ¬ Lie Cut w
      nw lw = dirty cl lw x wq d

-- Nothing cut: the same rows.
truth-refl : ∀ {A} {t : EmissionSet A} → Truth t t
truth-refl = record
  { Cut     = λ _ → ⊥
  ; silent  = λ ()
  ; first   = λ ()
  ; shows   = λ ()
  ; again   = λ ()
  ; shadow  = λ ()
  ; agree   = λ _ _ _ → (λ a → a) , (λ a → a)
  }

-- PLACED: a truth whose every cut is subscribed in the world of the
-- reading at `p`.
record Placed {A : Set} (H : Pos → Set) (p : Pos) (t t′ : EmissionSet A) : Set₁ where
  constructor placing
  field
    tr     : Truth t t′
    placed : ∀ {s} → Truth.Cut tr s → W⁼ H p s

-- Nothing cut, placed anywhere.
placed-refl : ∀ {A H p} {t : EmissionSet A} → Placed H p t t
placed-refl = placing truth-refl λ ()

-- Every admissible subscription of `d′` is that of `d`, past its cuts.
Rel : ∀ {A} → (Pos → Set) → Den A → Den A → Set₁
Rel H d d′ = ∀ p → Ok H p → Placed H p (enter d p) (enter d′ p)

------------------------------------------------------------------------
-- A cut against its unfolding

private
  -- The spin's rows before its `i`-th.
  spins : Pos → ℕ → List Pos
  spins p zero    = []
  spins p (suc i) = (p ⊕ [ ix i ]) ∷ spins p i

  spins-∈ : ∀ p {i j} → j < i → (p ⊕ [ ix j ]) ∈ spins p i
  spins-∈ p {suc i} {j} (s≤s le) with m≤n⇒m<n∨m≡n le
  ... | inj₁ lt   = there (spins-∈ p lt)
  ... | inj₂ refl = here refl

  spin-reach : ∀ {A} p i → Reach (Spin {A} p) (p ⊕ [ ix i ]) skip
  spin-reach p i = spins p i , λ { (spin j) lt _ → spins-∈ p (ix-back p lt) }

-- The guard waits on nothing: the body lies past it.
guarded : ∀ {A H} (d : Den A) → InvD H d → ∀ p → Ok H p → Reach (DeferT d p) (p ⊕ [ ix 0 ]) skip
guarded d inv p ok = [] , λ { guard lt _ → ⊥-elim (≺-irrefl {p ⊕ [ ix 0 ]} lt)
                            ; (body {y} x) lt _ → ⊥-elim (proj₁ (aft d inv p ok x) (≺-trans {y} {p ⊕ [ ix 0 ]} {p ⊕ [ ix 1 ]} lt (ticks p 0))) }

-- A CUT IS ITS SPIN: the unfolding's guard is the spin's first row, and
-- its body lies at or past the second, which every row past it waits on.
spin-truth : ∀ {A H} {d : Den A} → InvD H d → Rel H Op.⊥ (Op.defer d)
spin-truth {A} {H} {d} inv p ok = placing (record
  { Cut     = _≡ p
  ; silent  = λ { refl _ (spin _ , _) → hush }
  ; first   = λ { refl → p ⊕ [ ix 0 ] , skip , ⊑-refl _ , spin 0 , spin-reach p 0 }
  ; shows   = λ { refl i _ → p ⊕ [ ix i ] , skip , ⊑-refl _ , spin i , spin-reach p i }
  ; again   = λ { refl (() , _) }
  ; shadow  = λ { refl (body x , _) _ rp _ _ _ → ⊥-elim (proj₂ (aft d inv p ok x) refl (≼-≺-≺ {_} {p} {b₀} (⊑-≼ rp) (Equivalence.from T-≡ (<ᵖ-below p [])))) }
  ; agree   = λ q e c → to c , back c
  }) (λ { refl → here })
  where
    b₀ : Pos
    b₀ = p ⊕ [ ix 1 ]

    to : ∀ {q e} → Clean (_≡ p) (Truncate (Spin p)) q e → Truncate (Spin p) q e → Truncate (DeferT d p) q e
    to _        (spin zero , _)    = guard , guarded d inv p ok
    to (nl , _) (spin (suc j) , _) = ⊥-elim (nl (p , refl , j , ⊑-refl _))

    back : ∀ {q e} → Clean (_≡ p) (Truncate (Spin p)) q e → Truncate (DeferT d p) q e → Truncate (Spin p) q e
    back _ (guard , _) = spin 0 , spin-reach p 0
    back {q} {e} (nl , ks , h) (body x , _) = waits (aft d inv p ok x)
      where
        under : b₀ ⊑ q → ⊥
        under l = nl (p , refl , 0 , l)

        dep : ∀ {e′} → (∀ {r} → e′ ≡ pin r → b₀ ≼ r) → Dep q e′ b₀ skip
        dep {e′ = out _} _ = tt
        dep {e′ = skip}  _ = tt
        dep {e′ = end}   _ = tt
        dep {e′ = pin r} br i with ≼-split {b₀} {r} (br refl)
        ... | inj₁ lt   = inj₁ lt
        ... | inj₂ refl = ⊥-elim (under (inside-⊑ b₀ q i))

        waits : b₀ ≼ q × (∀ {r} → e ≡ pin r → b₀ ≼ r) → Truncate (Spin p) q e
        waits (bq , br) with ≼-split {b₀} {q} bq
        ... | inj₂ refl = ⊥-elim (under (⊑-refl _))
        ... | inj₁ lt   = ⊥-elim (proj₂ (h (spin 1 , spin-reach p 1) lt (dep br)) (p , refl , 0 , ⊑-refl _))
