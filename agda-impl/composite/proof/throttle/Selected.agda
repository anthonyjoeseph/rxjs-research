{-# OPTIONS --safe --guardedness #-}

-- VALUES CHOSEN FROM A PROGRAM'S: a set of rows whose values are each a
-- value the program shows, at the same tick and in the same order, shows
-- in every run a sublist of what some run of the program shows.
module composite.proof.throttle.Selected where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_; []; _∷_; _∷ʳ_; minimum)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂; subst)

open import denotation.Position using (Pos; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-irrefl)
open import denotation.Read using (Run; []; _∷_)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.common.Layers using (at-func; seen-at; run-row; run-has; run-after; snoc-view)
open import library.Stamps using (Met; outs)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.Runs using (timed)

outs-has : ∀ {A : Set} {rs : List (Pos × Ev A)} {k a} → (k , a) ∈ outs rs → (k , out a) ∈ rs
outs-has {rs = (_ , out _) ∷ _} (here refl) = here refl
outs-has {rs = (_ , out _) ∷ _} (there i)   = there (outs-has i)
outs-has {rs = (_ , skip)  ∷ _} i           = there (outs-has i)
outs-has {rs = (_ , end)   ∷ _} i           = there (outs-has i)
outs-has {rs = (_ , pin _) ∷ _} i           = there (outs-has i)

has-outs : ∀ {A : Set} {rs : List (Pos × Ev A)} {k a} → (k , out a) ∈ rs → (k , a) ∈ outs rs
has-outs {rs = (_ , out _) ∷ _} (here refl) = here refl
has-outs {rs = (_ , out _) ∷ _} (there i)   = there (has-outs i)
has-outs {rs = (_ , skip)  ∷ _} (there i)   = has-outs i
has-outs {rs = (_ , end)   ∷ _} (there i)   = has-outs i
has-outs {rs = (_ , pin _) ∷ _} (there i)   = has-outs i

-- Values are met in order.
Rising : ∀ {A : Set} → List (Pos × A) → Set
Rising = AllPairs λ x y → proj₁ x ≺ proj₁ y

rising : ∀ {A} {t : EmissionSet A} {c rs} → Run t c rs → Rising (outs rs)
rising [] = []
rising (_∷_ {e = out _} _ run) = All.tabulate (λ i → run-after run (outs-has i)) ∷ rising run
rising (_∷_ {e = skip}  _ run) = rising run
rising (_∷_ {e = end}   _ run) = rising run
rising (_∷_ {e = pin _} _ run) = rising run

-- The last of them after every other.
last-after : ∀ {A : Set} ys {x z : Pos × A} → Rising (ys ++ [ z ]) → x ∈ ys → proj₁ x ≺ proj₁ z
last-after (_ ∷ ys) (lt ∷ _) (here refl) = All.lookup lt (∈-++⁺ʳ ys (here refl))
last-after (_ ∷ ys) (_ ∷ r)  (there i)   = last-after ys r i

module _ {A : Set} (M : Pos → Pos → Set)
         (on-time : ∀ {k k′} → M k k′ → tick k ≡ tick k′)
         (mono : ∀ {k k′ l l′} → M k k′ → M l l′ → k ≺ l → k′ ≺ l′) where

  private
    dated : List (Pos × A) → List (ℕ × A)
    dated = L.map λ r → tick (proj₁ r) , proj₂ r

    Partner : List (Pos × A) → Pos × A → Set
    Partner ps (k , a) = Σ Pos λ k′ → M k k′ × (k′ , a) ∈ ps

    thin : ∀ {os} ps → Rising os → Rising ps → (∀ {o} → o ∈ os → Partner ps o) → dated os ⊆ dated ps
    thin {[]}     ps _ _ _ = minimum (dated ps)
    thin {o ∷ os} [] _ _ h = ⊥-elim (none (h (here refl)))
      where
        none : Partner [] o → _
        none (_ , _ , ())
    thin {o ∷ os} (p ∷ ps) (lo ∷ ro) (lp ∷ rp) h = go (h (here refl))
      where
        go : Partner (p ∷ ps) o → dated (o ∷ os) ⊆ dated (p ∷ ps)
        go (k′ , m , here refl) = cong₂ _,_ (on-time m) refl ∷ thin ps ro rp λ i → tail i (h (there i))
          where
            tail : ∀ {x} → x ∈ os → Partner (p ∷ ps) x → Partner ps x
            tail i (l′ , ml , here refl) = ⊥-elim (≺-irrefl {l′} (mono m ml (All.lookup lo i)))
            tail i (l′ , ml , there j)   = l′ , ml , j
        go (k′ , m , there j) = _ ∷ʳ thin ps (lo ∷ ro) rp all
          where
            tail : ∀ {x} → x ∈ os → Partner (p ∷ ps) x → Partner ps x
            tail i (l′ , ml , here refl) = ⊥-elim (≺-irrefl {l′} (≺-trans {l′} {k′} {l′} (All.lookup lp j) (mono m ml (All.lookup lo i))))
            tail i (l′ , ml , there j′)  = l′ , ml , j′

            all : ∀ {x} → x ∈ o ∷ os → Partner ps x
            all (here refl) = k′ , m , j
            all (there i)   = tail i (h (there i))

  chosen : ∀ {X : EmissionSet A} (s : Unbatched [] A) → (∀ {k a} → X k (out a) → Σ Pos λ k′ → M k k′ × events s k′ (out a))
         → ∀ {rs} → Met X rs → Σ _ λ rs′ → Met (events s) rs′ × timed rs ⊆ timed rs′
  chosen {X} s fwd {rs} m = go (snoc-view (outs rs))
    where
      Goal = Σ _ λ rs′ → Met (events s) rs′ × timed rs ⊆ timed rs′

      go : outs rs ≡ [] ⊎ (Σ _ λ ys → Σ _ λ y → outs rs ≡ ys ++ [ y ]) → Goal
      go (inj₁ eq) = [] , [] , subst (λ z → dated z ⊆ []) (sym eq) []
      go (inj₂ (ys , (z , b) , eq)) = upto (fwd (proj₁ (run-row m (outs-has (in-outs (∈-++⁺ʳ ys (here refl)))))))
        where
          in-outs : ∀ {x} → x ∈ ys ++ [ (z , b) ] → x ∈ outs rs
          in-outs = subst (_ ∈_) (sym eq)

          upto : (Σ Pos λ z′ → M z z′ × events s z′ (out b)) → Goal
          upto (z′ , mz , y) = to (reach (plain s) (simulated (plain s)) [] (seen-at (plain s) y tt) tt tt)
            where
              to : (Σ _ λ rx → Met (events s) (rx ++ [ (z′ , out b) ])) → Goal
              to (rx , mx) = rx ++ [ (z′ , out b) ] , mx , thin (outs (rx ++ [ (z′ , out b) ])) (rising m) (rising mx) λ i → at (∈-++⁻ ys (subst (_ ∈_) eq i)) (proj₁ (run-row m (outs-has i)))
                where
                  at : ∀ {k a} → (k , a) ∈ ys ⊎ (k , a) ∈ [ (z , b) ] → X k (out a) → Partner (outs (rx ++ [ (z′ , out b) ])) (k , a)
                  at (inj₂ (here refl)) _ = z′ , mz , has-outs (∈-++⁺ʳ rx (here refl))
                  at {k} (inj₁ i) x = met (fwd x)
                    where
                      met : ∀ {a} → (Σ Pos λ k′ → M k k′ × events s k′ (out a)) → Partner (outs (rx ++ [ (z′ , out b) ])) (k , a)
                      met (k′ , mk , yk) = k′ , mk , has-outs (run-has (at-func (plain s)) mx yk tt tt (≺→≼ {k′} {z′} (mono mk mz before)) (∈-++⁺ʳ rx (here refl)))
                        where
                          before : k ≺ z
                          before = last-after ys (subst Rising eq (rising m)) i
