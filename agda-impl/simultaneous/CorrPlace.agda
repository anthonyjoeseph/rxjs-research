{-# OPTIONS --guardedness #-}

-- A CORRESPONDENCE'S PLACE, FROM ITS LEAST ROW OF AN INSTANT: a plain
-- row whose image shares `m`'s instant places `m`.  The least unpinned
-- plain row of that instant leads it, and is imaged in it, or is put,
-- homed only in the subscription's instant, which the image then shares.
-- With it, the least row of a listed table, and a listed table's end,
-- decided.
module simultaneous.CorrPlace where

open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Unit using (tt)
open import Function using (_⇔_; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)

open import denotation.Position using (Pos; root; _≟ᵖ_; _≟ⁱ_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Unpinned; EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-refl; ≼-trans; ≺→≼; ≼-or-≻)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TableKit using (TR; M)
open import simultaneous.TableCorr using (Corr)
open import simultaneous.Attribution using (Shown; One; Live)
open import simultaneous.InstEmit using (valuesOf)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- THE LEAST ROW OF A TABLE among those a decidable test keeps.
module Least {E : Set} (Q : Pos → E → Set) (Q? : ∀ k e → Dec (Q k e)) (xs : List (Pos × E)) where
  Rest′ : List (Pos × E) → Pos → Set
  Rest′ ys b = ∀ {k′ e′} → (k′ , e′) ∈ xs → Q k′ e′ → (k′ , e′) ∈ ys ⊎ b ≼ k′

  drop-no : ∀ {x ex ys b} → ¬ Q x ex → Rest′ ((x , ex) ∷ ys) b → Rest′ ys b
  drop-no nq h m q with h m q
  ... | inj₁ (here refl) = ⊥-elim (nq q)
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ le

  drop-past : ∀ {x ex ys b} → b ≺ x → Rest′ ((x , ex) ∷ ys) b → Rest′ ys b
  drop-past {x} {b = b} bx h m q with h m q
  ... | inj₁ (here refl) = inj₂ (≺→≼ {b} {x} bx)
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ le

  take-at : ∀ {x ex ys b} → x ≼ b → Rest′ ((x , ex) ∷ ys) b → Rest′ ys x
  take-at {x} {b = b} xb h {k′} m q with h m q
  ... | inj₁ (here refl) = inj₂ (≼-refl {x})
  ... | inj₁ (there i)   = inj₁ i
  ... | inj₂ le          = inj₂ (≼-trans {x} {b} {k′} xb le)

  Low : Set
  Low = Σ Pos λ m → Σ E λ em → (m , em) ∈ xs × Q m em × (∀ {k′ e′} → (k′ , e′) ∈ xs → Q k′ e′ → m ≼ k′)

  go : ∀ ys b eb → (b , eb) ∈ xs → Q b eb → Rest′ ys b → (∀ {y} → y ∈ ys → y ∈ xs) → Low
  go [] b eb mb qb h _ = b , eb , mb , qb , λ m q → [ (λ ()) , (λ le → le) ]′ (h m q)
  go ((x , ex) ∷ ys) b eb mb qb h sb with Q? x ex
  ... | no nq = go ys b eb mb qb (drop-no nq h) (λ i → sb (there i))
  ... | yes qx with ≼-or-≻ x b
  ...   | inj₁ xb = go ys x ex (sb (here refl)) qx (take-at xb h) (λ i → sb (there i))
  ...   | inj₂ bx = go ys b eb mb qb (drop-past bx h) (λ i → sb (there i))

  least : ∀ {k e} → (k , e) ∈ xs → Q k e → Low
  least {k} {e} m q = go xs k e m q (λ m′ _ → inj₁ m′) (λ i → i)

least-tr : ∀ {E : Set} (t : Maybe (Tb.Listed E)) (Q : Pos → Ev E → Set) → (∀ k e → Dec (Q k e)) → ∀ {k e} → TR t k e → Q k e
         → Σ Pos λ m → Σ (Ev E) λ em → TR t m em × Q m em × (∀ {k′ e′} → TR t k′ e′ → Q k′ e′ → m ≼ k′)
least-tr nothing _ _ (_ , () , _) _
least-tr (just L) Q Q? (_ , refl , r) q with Least.least Q Q? (Tb.rows L) r q
... | m , em , mm , qm , lo = m , em , (L , refl , mm) , qm , λ { (_ , refl , r′) q′ → lo r′ q′ }

-- Unpinned, of a given instant: decidable.
InInst : ∀ {E : Set} → Pos → Pos → Ev E → Set
InInst k₀ k e = Unpinned e × instantOf k ≡ instantOf k₀

in-inst? : ∀ {E : Set} k₀ k (e : Ev E) → Dec (InInst k₀ k e)
in-inst? k₀ k (pin _) = no (λ { (() , _) })
in-inst? k₀ k (out _) with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))
in-inst? k₀ k skip with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))
in-inst? k₀ k end with instantOf k ≟ⁱ instantOf k₀
... | yes eq = yes (tt , eq)
... | no ne  = no (λ z → ne (proj₂ z))


-- A listed table's end, decided.
module _ where
  -- An end row among rows, at or before `c`, holding `P`.
  endRows? : ∀ {X : Set} (P : Pos → Set) → (∀ k → Dec (P k)) → (rs : List (Tb.Row X)) → ∀ c
           → Dec (Σ Pos λ c₀ → (c₀ , end) ∈ rs × P c₀ × c₀ ≼ c)
  endRows? P P? [] c = no (λ { (_ , () , _) })
  endRows? {X} P P? ((k , e) ∷ rs) c with endRows? P P? rs c
  ... | yes (c₀ , m , pc , le) = yes (c₀ , there m , pc , le)
  ... | no nr = hd e (P? k) (T? (c <ᵖ k))
    where
      hd : ∀ (e′ : Ev X) → Dec (P k) → Dec (c ≺ k) → Dec (Σ Pos λ c₀ → (c₀ , end) ∈ ((k , e′) ∷ rs) × P c₀ × c₀ ≼ c)
      hd end (yes pk) (no nck) = yes (k , here refl , pk , nck)
      hd end (no npk) _ = no (λ { (_ , here refl , pk , _) → npk pk ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd end (yes _) (yes ck) = no (λ { (_ , here refl , _ , le) → le ck ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd (out _) _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd skip    _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })
      hd (pin _) _ _ = no (λ { (_ , here () , _) ; (c₀ , there m , pc , le) → nr (c₀ , m , pc , le) })

  -- An end of a listed table, at or before `c`, holding `P`.
  endedP? : ∀ {X : Set} (m : Maybe (Tb.Listed X)) (P : Pos → Set) → (∀ k → Dec (P k)) → ∀ c
          → Dec (Σ Pos λ c₀ → (TR m c₀ end × P c₀) × c₀ ≼ c)
  endedP? nothing  P P? c = no (λ { (_ , ((_ , () , _) , _) , _) })
  endedP? (just L) P P? c with endRows? P P? (Tb.rows L) c
  ... | yes (c₀ , m , pc , le) = yes (c₀ , ((L , refl , m) , pc) , le)
  ... | no nr = no (λ { (c₀ , ((_ , refl , m) , pc) , le) → nr (c₀ , m , pc , le) })


module PlaceBy {A : Set} (s s* : Pos) (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late : Pos → Set)
               (t : Maybe (Tb.Listed A)) (L* : EmissionSet (IE A)) where
  Imaged : Pos → Ev A → Set
  Imaged k e = Σ (Ev (IE A)) λ e′ → L* (φ k) e′ × M e e′

  Homed : Pos → Set
  Homed k = instantOf k ≡ instantOf s ⊎ Σ Pos λ k₀ → Σ (Ev A) λ e₀ → TR t k₀ e₀ × Unpinned e₀ × ¬ Late k₀ × Imaged k₀ e₀ × k₀ ≺ k × instantOf k₀ ≡ instantOf k

  PutAt : Pos → Set
  PutAt k = (Σ Pos λ l → Σ (Ev (IE A)) λ e′ → L* l e′ × Put k l) × Homed k

  Leads : Pos → Set
  Leads k = ∀ {k′ e′} → TR t k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′

  Place : Pos → Set
  Place m = instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR t k e × Unpinned e × ¬ Late k × Imaged k e × (φ k ≼ m ⊎ Leads k) × instantOf (φ k) ≡ instantOf m

  place-by : (∀ {k e} → TR t k e → Unpinned e → (Imaged k e × ¬ Late k) ⊎ (e ≡ skip × PutAt k))
           → (∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′
              → (instantOf (φ k) ≡ instantOf (φ k′) ⇔ instantOf k ≡ instantOf k′))
           → (∀ {k e} → TR t k e → Unpinned e → ¬ Late k → (instantOf (φ k) ≡ instantOf s* ⇔ instantOf k ≡ instantOf s))
           → ∀ {k e m} → TR t k e → Unpinned e → ¬ Late k → instantOf (φ k) ≡ instantOf m → Place m
  place-by row→ inst home {k} {m = m} x₁ un₁ nl₁ ik = from-low (least-tr t (InInst k) (in-inst? k) x₁ (un₁ , refl))
    where
      Low : Set
      Low = Σ Pos λ m₀ → Σ (Ev A) λ e₀ → TR t m₀ e₀ × InInst k m₀ e₀ × (∀ {k′ e′} → TR t k′ e′ → InInst k k′ e′ → m₀ ≼ k′)

      at : ∀ {m₀ e₀} → TR t m₀ e₀ → Unpinned e₀ → instantOf m₀ ≡ instantOf k → (∀ {k′ e′} → TR t k′ e′ → InInst k k′ e′ → m₀ ≼ k′)
         → (Imaged m₀ e₀ × ¬ Late m₀) ⊎ (e₀ ≡ skip × PutAt m₀) → Place m
      at {m₀} {e₀} x₀ un₀ i₀ lo (inj₁ (im₀ , nl₀)) =
        inj₂ (m₀ , e₀ , x₀ , un₀ , nl₀ , im₀ , inj₂ (λ x′ un′ i′ → lo x′ (un′ , trans i′ i₀))
             , trans (Equivalence.from (inst x₀ x₁ un₀ un₁ nl₀ nl₁) i₀) ik)
      at x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₁ ip)) =
        inj₁ (trans (sym ik) (Equivalence.from (home x₁ un₁ nl₁) (trans (sym i₀) ip)))
      at x₀ un₀ i₀ lo (inj₂ (_ , _ , inj₂ (_ , _ , x′ , un′ , _ , _ , lt , i′))) = ⊥-elim (lo x′ (un′ , trans i′ i₀) lt)

      from-low : Low → Place m
      from-low (_ , _ , x₀ , (un₀ , i₀) , lo) = at x₀ un₀ i₀ lo (row→ x₀ un₀)

  -- Where every live image row lies: in the subscription's instant, or in
  -- some imaged row's image's.
  Reach : Set
  Reach = ∀ {m e′} → L* m e′ → Live L* m
        → instantOf m ≡ instantOf s* ⊎ Σ Pos λ k → Σ (Ev A) λ e → TR t k e × Unpinned e × ¬ Late k × instantOf (φ k) ≡ instantOf m

  -- A pin put on an elaborated pin, its connect's past the plain one's.
  PinAt : Pos → Pos → Set
  PinAt k r = (Σ Pos λ l → Σ Pos λ p′ → L* l (pin p′) × Put k l
                × (∀ {k₀ a} → TR t k₀ (out a) → φ k₀ ≺ p′ → k₀ ≺ r))
            × Homed k

  -- A CORRESPONDENCE FROM ITS FIELDS, ITS PLACE FROM ITS REACH: every
  -- joiner's place is the least row of an instant's (`place-by`).
  corr-by : (row→ : ∀ {k e} → TR t k e → Unpinned e → (Imaged k e × ¬ Late k) ⊎ (e ≡ skip × PutAt k))
          → (∀ {k e} → Late k → TR t k e → e ≡ skip × PutAt k)
          → (∀ {k r} → TR t k (pin r) → PinAt k r)
          → (∀ {k l k′ e′} → TR t k skip → Put k l → TR t k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′)
          → (∀ {k r l k′ e′} → TR t k (pin r) → Put k l → TR t k′ e′ → Unpinned e′ → ¬ Late k′ → k ≺ k′ → l ≼ φ k′)
          → (∀ {l e′} → L* l e′ → Shown (One valuesOf) e′ → Σ Pos λ k → Σ (Ev A) λ e → l ≡ φ k × TR t k e × Unpinned e × ¬ Late k × M e e′)
          → Reach
          → (∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′ → k ≺ k′ → φ k ≺ φ k′)
          → (inst : ∀ {k k′ e e′} → TR t k e → TR t k′ e′ → Unpinned e → Unpinned e′ → ¬ Late k → ¬ Late k′
                  → (instantOf (φ k) ≡ instantOf (φ k′) ⇔ instantOf k ≡ instantOf k′))
          → (home : ∀ {k e} → TR t k e → Unpinned e → ¬ Late k → (instantOf (φ k) ≡ instantOf s* ⇔ instantOf k ≡ instantOf s))
          → Corr s s* φ Put Late (TR t) L*
  corr-by row→ late-put pin→ put-before pin-before shown← reach mono inst home = record
    { row→ = row→ ; late-put = late-put ; pin→ = pin→ ; put-before = put-before ; pin-before = pin-before
    ; shown← = shown← ; mono = mono ; inst = inst ; home = home
    ; place = λ {m} y lv → [ inj₁ , (λ { (k , e , x , un , nl , ik) → place-by row→ inst home {m = m} x un nl ik }) ]′ (reach y lv) }
