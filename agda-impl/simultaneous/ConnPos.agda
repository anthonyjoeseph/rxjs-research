{-# OPTIONS --guardedness #-}

-- THE CONNECT'S POSITIONS AND CASES: where its body's and its source's
-- subscriptions lie, and a case on a test, each branch by the test's
-- value.
module simultaneous.ConnPos where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Bool.Properties using (T-≡; ∨-zeroʳ)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (¬_; does)

open import denotation.EmissionSet using (Ev; out; skip; end; pin; _≺_; _≼_)
open import denotation.Events using (<ᵖ-part)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-irrefl; ≼-refl; ≼-or-≻)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-assoc; ⊑-snoc; ⊕-injʳ)
open import denotation.Position using (Pos; ix; _⊕_; _∙_; _≟ᵖ_)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (anyᵇ)
open import quickcheck.Tabled.Exact.Base using (≟-refl)
open import simultaneous.TableCorr using (keys)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Lvl; _⊕ˡ_; ⊑ˡ-up)

-- A position at or past `p* ⊕ [ix 1] ⊕ [ix 1]` is past `p* ⊕ [ix 0]`,
-- the first label before the second.
src-past : ∀ {p* y*} → (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ≼ y* → (p* ⊕ [ ix 0 ]) ≺ y*
src-past {p*} {y*} le = ≺-≼-≺ {p* ⊕ [ ix 0 ]} {p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]} {y*} lt le
  where
    lt : (p* ⊕ [ ix 0 ]) ≺ (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    lt = subst ((p* ⊕ [ ix 0 ]) ≺_) (sym (⊕-assoc p* [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p* [] [ ix 1 ] refl))

-- No position lies under its own child.
child-⊑ : ∀ x {l} → ¬ (x ⊕ [ l ]) ⊑ x
child-⊑ x le = ≺-irrefl {x} (≺-≼-≺ {x} {x ⊕ [ _ ]} {x} (≺-ext x []) (⊑-≼ le))

-- Nor under any descendant.
child-off : ∀ x {l ls} → ¬ (x ⊕ˡ (l ∷ ls)) ⊑ x
child-off x {l} {ls} le = child-⊑ x (⊑ˡ-up {x ⊕ [ l ]} {x} ls le)

-- THE BODY CUTS ITS SOURCE ALIKE.  Subscribed first, at the first label,
-- the body is before both sources' subscriptions, in their instant, and
-- under neither.
cut-body : ∀ p p* → Lvl (p ⊕ [ ix 0 ]) (p* ⊕ [ ix 0 ]) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])
cut-body (i ∙ ps) (i* ∙ ps*) = (λ _ → src-past {i* ∙ ps*} {(i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]} (≼-refl {(i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]})) , (λ _ → lt)
                             , mk⇔ (λ _ → refl) (λ _ → refl) , nu₀ , nu₀* , nuo
  where
    lt : ((i ∙ ps) ⊕ [ ix 0 ]) ≺ ((i ∙ ps) ⊕ [ ix 1 ])
    lt = Equivalence.from T-≡ (<ᵖ-part (i ∙ ps) [] [] refl)

    nu₀ : ¬ ((i ∙ ps) ⊕ [ ix 0 ]) ⊑ ((i ∙ ps) ⊕ [ ix 1 ])
    nu₀ le with ⊑-snoc (i ∙ ps) le
    ... | inj₁ le′ = child-⊑ (i ∙ ps) le′
    ... | inj₂ e with ⊕-injʳ (i ∙ ps) (i ∙ ps) e
    ...   | ()

    nu₀* : ¬ ((i* ∙ ps*) ⊕ [ ix 0 ]) ⊑ ((i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ])
    nu₀* le with ⊑-snoc ((i* ∙ ps*) ⊕ [ ix 1 ]) le
    ... | inj₂ e with ⊕-injʳ (i* ∙ ps*) ((i* ∙ ps*) ⊕ [ ix 1 ]) e
    ...   | ()
    nu₀* le | inj₁ le′ with ⊑-snoc (i* ∙ ps*) le′
    ... | inj₁ le″ = child-⊑ (i* ∙ ps*) le″
    ... | inj₂ e with ⊕-injʳ (i* ∙ ps*) (i* ∙ ps*) e
    ...   | ()

    nuo : ((i* ∙ ps*) ⊕ [ ix 1 ] ⊕ [ ix 1 ]) ⊑ ((i* ∙ ps*) ⊕ [ ix 0 ]) → ((i ∙ ps) ⊕ [ ix 1 ]) ⊑ ((i ∙ ps) ⊕ [ ix 0 ])
    nuo le = ⊥-elim (≺-irrefl {(i* ∙ ps*) ⊕ [ ix 0 ]} (src-past {i* ∙ ps*} {(i* ∙ ps*) ⊕ [ ix 0 ]} (⊑-≼ le)))

-- A case on a test, each branch by its own function.
if-case : ∀ (c : Bool) {X Y Z : Set} → (X → Z) → (Y → Z) → (if c then X else Y) → Z
if-case true  f _ x = f x
if-case false _ g y = g y

-- A test known true or false picks its branch.
if-t : ∀ {X : Set} {c : Bool} {x y : X} → c ≡ true → (if c then x else y) ≡ x
if-t refl = refl

if-f : ∀ {X : Set} {c : Bool} {x y : X} → c ≡ false → (if c then x else y) ≡ y
if-f refl = refl

if-t→ : ∀ {c : Bool} {X Y : Set} → c ≡ true → (if c then X else Y) → X
if-t→ refl x = x

if-t← : ∀ {c : Bool} {X Y : Set} → c ≡ true → X → (if c then X else Y)
if-t← refl x = x

if-f→ : ∀ {c : Bool} {X Y : Set} → c ≡ false → (if c then X else Y) → Y
if-f→ refl y = y

if-f← : ∀ {c : Bool} {X Y : Set} → c ≡ false → Y → (if c then X else Y)
if-f← refl y = y

-- A position a list holds is found by the test.
any-in : ∀ {xs k} → k ∈ xs → anyᵇ (λ k′ → does (k′ ≟ᵖ k)) xs ≡ true
any-in {k = k} (here refl) rewrite ≟-refl k = refl
any-in {x ∷ _} (there m) rewrite any-in m = ∨-zeroʳ (does (x ≟ᵖ _))

-- A table's end at or before a position, or all past it.
end-by : ∀ {X : Set} (m : Maybe (Tb.Listed X)) z → (Σ Pos λ c → TR m c end × c ≼ z) ⊎ (∀ {c} → TR m c end → z ≺ c)
end-by nothing z = inj₂ λ { (_ , () , _) }
end-by {X} (just L) z = [ (λ (c , i , cz) → inj₁ (c , (L , refl , i) , cz)) , (λ n → inj₂ λ { (_ , refl , i) → n i }) ]′ (go (Tb.rows L))
  where
    go : ∀ (xs : L.List (Pos × Ev X)) → (Σ Pos λ c → (c , end) ∈ xs × c ≼ z) ⊎ (∀ {c} → (c , end) ∈ xs → z ≺ c)
    go L.[] = inj₂ λ ()
    go ((c , e) L.∷ xs) with go xs
    ... | inj₁ (c₀ , i , cz) = inj₁ (c₀ , there i , cz)
    go ((c , out _) L.∷ xs) | inj₂ n = inj₂ λ { (there i) → n i }
    go ((c , skip) L.∷ xs)  | inj₂ n = inj₂ λ { (there i) → n i }
    go ((c , pin _) L.∷ xs) | inj₂ n = inj₂ λ { (there i) → n i }
    go ((c , end) L.∷ xs)   | inj₂ n with ≼-or-≻ c z
    ... | inj₁ cz = inj₁ (c , here refl , cz)
    ... | inj₂ zc = inj₂ λ { (here refl) → zc ; (there i) → n i }

-- A key of a table is one of its rows.
key-row : ∀ {X : Set} {m : Maybe (Tb.Listed X)} {k} → k ∈ keys m → Σ (Ev X) (TR m k)
key-row {m = just L} km with ∈-map⁻ proj₁ km
... | (k′ , e) , r , refl = e , L , refl , r
