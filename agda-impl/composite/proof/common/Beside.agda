{-# OPTIONS --safe --guardedness #-}

-- ONE LANE OF A MERGE.  Where a value says which program it is from, a
-- run of the merge read past the other's values is a run of the one, on
-- time; and where the merge has ended, so has the run read.
module composite.proof.common.Beside where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; filterᵇ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (merge)
open import denotation.Position using (Pos; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Ended; _≺_; _≼_)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd; ≺→≼; ≺-≼-≺)
open import denotation.Read using (Run; []; _∷_; Visible)
open import sobs.proof.common.Layers using (inv-at)
open import library.Stamps using (Met; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (val-end; reached; few-visible)
open import composite.proof.merge.Pair using (module Slots)
open import composite.proof.common.Reading using (closed; read-off; Match; Read; []; keep; drop; at-root; module Elsewhere)
open import composite.proof.Runs using (timed)
open import composite.proof.common.Shifted using (Moved; delayed; under)
open import composite.proof.common.Transfer using (module Shift)

module _ {A : Set} (mine : A → Bool) (s t : Unbatched [] A)
         (ours : ∀ {q a} → events s q (out a) → mine a ≡ true)
         (theirs : ∀ {q a} → events t q (out a) → mine a ≡ false) where
  private
    module Sl = Slots s t
    open Sl using (S; T; p₀; p₁; ok₀; ok₁; JoinT)

    X : EmissionSet A
    X = events (merge s t)

    shown : Ev A → Maybe (Ev A)
    shown (out a) = if mine a then just (out a) else nothing
    shown e       = just e

    data At : Pos → Pos → Set where
      value : ∀ {k k′ a} → X k (out a) → events s k′ (out a) → Moved root p₀ k′ k → At k k′
      ends  : ∀ {k k′} → X k end → events s k′ end → At k k′

    -- Of a merge's values, those of the left lane are the ones named.
    left : ∀ {k a} → JoinT k (out a) → mine a ≡ true → Σ Pos λ k′ → Moved root p₀ k′ k × events s k′ (out a)
    left {k} {a} x h = go (Sl.from-slot x)
      where
        go : S k (out a) ⊎ T k (out a) → Σ Pos λ k′ → Moved root p₀ k′ k × events s k′ (out a)
        go (inj₁ y) = Elsewhere.from-there s at-root ok₀ y tt
        go (inj₂ y) = ⊥-elim (absurd (Elsewhere.from-there t at-root ok₁ y tt))
          where
            absurd : (Σ Pos λ k′ → Moved root p₁ k′ k × events t k′ (out a)) → ⊥
            absurd (_ , _ , y′) with trans (sym h) (theirs y′)
            ... | ()

    over : ∀ {k} → JoinT k end → Σ Pos λ d → S d end × d ≼ k
    over {k} z = near (Sl.parts (Sl.end-done z))
      where
        near : Ended S k × Ended T k → Σ Pos λ d → S d end × d ≼ k
        near ((d , y , le) , _) = d , y , le

    over′ : ∀ {k} → JoinT k end → Σ Pos λ d₀ → Σ Pos λ d → Moved root p₀ d₀ d × events s d₀ end × d ≼ k
    over′ {k} z = go (over {k} z)
      where
        go : (Σ Pos λ d → S d end × d ≼ k) → Σ Pos λ d₀ → Σ Pos λ d → Moved root p₀ d₀ d × events s d₀ end × d ≼ k
        go (d , y , le) = let (d₀ , m , y₀) = Elsewhere.from-there s at-root ok₀ y tt in d₀ , d , m , y₀ , le

    fwd : ∀ {q e e′} → X q e → Visible e → shown e ≡ just e′ → Σ Pos λ q′ → At q q′ × events s q′ e′ × Visible e′
    fwd {e = out a} x _ h with mine a in eq
    fwd {e = out a} x _ refl | true = let (k′ , m , y) = left (proj₁ x) eq in k′ , value x y m , y , tt
    fwd {e = out a} x _ ()   | false
    fwd {e = end} x _ refl   = let (d , _ , _ , y , _) = over′ (proj₁ x) in d , ends x y , y , tt
    fwd {e = skip} _ ()
    fwd {e = pin _} _ ()

    keeps : ∀ {a} → mine a ≡ true → shown (out a) ≡ just (out a)
    keeps h rewrite h = refl

    -- A value of the left lane before a row met is met.
    mate : ∀ {q e k′ a} → X q e → Visible e → events s k′ (out a) → (∀ {k} → Moved root p₀ k′ k → k ≺ q)
         → Σ Pos λ k → Σ (Ev A) λ f → At k k′ × X k f × Visible f × shown f ≡ just (out a)
    mate {q} {k′ = k′} {a} x vi y before = go (Elsewhere.to-there s at-root ok₀ y tt)
      where
        go : (Σ Pos λ k → Moved root p₀ k′ k × S k (out a)) → Σ Pos λ k → Σ (Ev A) λ f → At k k′ × X k f × Visible f × shown f ≡ just (out a)
        go (k , m , z) = k , out a , value x′ y m , x′ , tt , keeps (ours y)
          where
            x′ : X k (out a)
            x′ = reached (few-visible x vi) (≺→≼ {k} {q} (before m)) (Sl.of-left z)

    cmp : ∀ {k k′ l l′} → Moved root p₀ k k′ → Moved root p₀ l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    cmp = Shift.cmp (under root p₀)

    s-first : ∀ {k c a} → events s k (out a) → events s c end → k ≺ c
    s-first = val-end (inv-at (plain s))
    x-first : ∀ {k c a} → X k (out a) → X c end → k ≺ c
    x-first = val-end (inv-at (plain (merge s t)))

    bwd : ∀ {q q′ e e′ k′ f′} → X q e → Visible e → shown e ≡ just e′ → At q q′ → events s k′ f′ → Visible f′ → k′ ≺ q′
        → Σ Pos λ k → Σ (Ev A) λ f → At k k′ × X k f × Visible f × shown f ≡ just f′
    bwd {f′ = out _} x vi _ (value _ _ m) y _ lt = mate x vi y (λ n → proj₁ (cmp n m) lt)
    bwd {f′ = out _} x vi _ (ends z _)    y _ _  = mate x vi y (λ n → past n y (over′ (proj₁ z)))
      where
        past : ∀ {k k′ q a} → Moved root p₀ k′ k → events s k′ (out a) → (Σ Pos λ d₀ → Σ Pos λ d → Moved root p₀ d₀ d × events s d₀ end × d ≼ q) → k ≺ q
        past {k} {k′} {q} n y (d₀ , d , m , y₀ , le) = ≺-≼-≺ {k} {d} {q} (proj₁ (cmp n m) (s-first y y₀)) le
    bwd {q′ = q′} {k′ = k′} {f′ = end} _ _ _ (value _ y′ _) y _ lt = ⊥-elim (≺-absurd {k′} {q′} lt (s-first y′ y))
    bwd {q′ = q′} {k′ = k′} {f′ = end} _ _ _ (ends _ y′)    y _ lt = ⊥-elim (≺-irrefl {k′} (subst (k′ ≺_) (end-uniq (inv-at (plain s)) y′ y) lt))
    bwd {f′ = skip} _ _ _ _ _ ()
    bwd {f′ = pin _} _ _ _ _ _ ()

    ord : ∀ {k k′ l l′} → At k k′ → At l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ord (value _ _ m) (value _ _ n) = proj₂ (cmp m n) , proj₁ (cmp m n)
    ord (value x y _) (ends z w)    = (λ _ → s-first y w) , (λ _ → x-first x z)
    ord {k} {k′} {l} {l′} (ends z w) (value x y _) = (λ lt → ⊥-elim (≺-absurd {k} {l} lt (x-first x z))) , (λ lt → ⊥-elim (≺-absurd {k′} {l′} lt (s-first y w)))
    ord {k} {k′} (ends z w) (ends z′ w′) = (λ lt → ⊥-elim (≺-irrefl {k} (subst (k ≺_) (end-uniq (inv-at (plain (merge s t))) z′ z) lt)))
                                         , (λ lt → ⊥-elim (≺-irrefl {k′} (subst (k′ ≺_) (end-uniq (inv-at (plain s)) w′ w) lt)))

    -- A value keeps its tick.
    on-time : ∀ {k k′ a b} → At k k′ → X k (out a) → events s k′ (out b) → tick k ≡ tick k′
    on-time (value _ _ m) _ _ = let (_ , a , b) = delayed m in trans b (sym a)
    on-time {k} (ends z _) x _ = ⊥-elim (≺-irrefl {k} (x-first x z))

    onto-left : Match shown At X (events s)
    onto-left = record { fwd = fwd ; bwd = bwd ; ord = ord }

  -- The run of the left program a run of the merge has in it.
  left-read : ∀ {rs} → Met X rs → Σ _ λ r₁ → Met (events s) r₁ × timed r₁ ≡ filterᵇ (λ r → mine (proj₂ r)) (timed rs) × (Ends rs → Ends r₁)
  left-read {rs} m = go (read-off (closed (merge s t)) (closed s) onto-left m)
    where
      told : ∀ {c c′ rs r₁} → Run X c rs → Run (events s) c′ r₁ → Read shown At rs r₁ → timed r₁ ≡ filterᵇ (λ r → mine (proj₂ r)) (timed rs)
      told [] [] [] = refl
      told (_∷_ {q = q} {e = out a} {rs = rs} (((x , _) , _) , _) run) (((((y , _) , _) , _) ∷ run′)) (keep mk h r) with mine a | h
      ... | true  | refl = trans (cong ((_ , a) ∷_) (told run run′ r)) (cong (λ u → (u , a) ∷ filterᵇ (λ r → mine (proj₂ r)) (timed rs)) (sym (on-time mk x y)))
      ... | false | ()
      told (_∷_ {e = out a} _ run) run′ (drop h r) with mine a | h
      ... | false | _ = told run run′ r
      ... | true  | ()
      told (_∷_ {e = end} _ run) (_ ∷ run′) (keep _ refl r) = told run run′ r
      told (_∷_ {e = skip} (_ , () , _) _)
      told (_∷_ {e = pin _} (_ , () , _) _)

      ended : ∀ {rs r₁} → Read shown At rs r₁ → Ends rs → Ends r₁
      ended (keep _ refl _) (here refl) = here refl
      ended (keep _ _ r)    (there i)   = there (ended r i)
      ended (drop _ r)      (there i)   = ended r i
      ended (drop () _)     (here refl)

      go : (Σ _ λ r₁ → Met (events s) r₁ × Read shown At rs r₁) → Σ _ λ r₁ → Met (events s) r₁ × timed r₁ ≡ filterᵇ (λ r → mine (proj₂ r)) (timed rs) × (Ends rs → Ends r₁)
      go (r₁ , m₁ , r) = r₁ , m₁ , told m m₁ r , ended r
