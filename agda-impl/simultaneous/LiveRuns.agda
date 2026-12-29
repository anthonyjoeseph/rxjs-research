{-# OPTIONS --safe --guardedness #-}

-- A RUN BEFORE ITS END: what tracks a body's runs that have not ended
-- tracks all of them, for an end is met last and nothing it bounds lies
-- past it that does not lie past the run before it.
module simultaneous.LiveRuns where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open import denotation.Position using (Pos; _≟ᵖ_; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (_≼_; _≺_; EmissionSet; Ev; out; end)
open import denotation.Read using (Run; []; _∷_; After; cursor)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Relations using (Met)
open import simultaneous.Layers using (run-tail; cursor-snoc; run-past-end)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- No end is met before a run's last row.
pre-noend : ∀ {A} {t : EmissionSet A} pre {w e c} → Run t nothing (pre ++ [ (w , e) ]) → (c , end) ∈ pre → ⊥
pre-noend {t = t} pre {w} {e} {c} run i with ∈-∃++ i
... | as , bs , refl with run-tail as (subst (Run t nothing) (++-assoc as ((c , end) ∷ bs) [ (w , e) ]) run)
...   | (((ce , _) , _) , _) ∷ rest = nonempty bs (run-past-end ce rest)
  where nonempty : ∀ (zs : List (Pos × Ev _)) → zs ++ [ (w , e) ] ≡ [] → ⊥
        nonempty []      ()
        nonempty (_ ∷ _) ()

-- Past the end, past the run before it.
past-end : ∀ {A} {t : EmissionSet A} ys {c} → Met t (ys ++ [ (c , end) ]) → ∀ {y} → After (cursor nothing (ys ++ [ (c , end) ])) y
         → After (cursor nothing ys) y
past-end {t = t} ys {c} m {y} a with run-tail ys m
... | (_ , _ , ac , _) ∷ _ = go (cursor nothing ys) ac (subst (λ w → After w y) (cursor-snoc nothing ys) a)
  where
    go : ∀ w → After w c → After (just c) y → After w y
    go nothing    _  _  = tt
    go (just c₀) c₀c cy = ≺-trans {c₀} {c} {y} c₀c cy

-- A value met before the end is met before it.
before-end : ∀ {A} (ys : List (Pos × Ev A)) {c q a} → (q , out a) ∈ ys ++ [ (c , end) ] → (q , out a) ∈ ys
before-end ys i with ∈-++⁻ ys i
... | inj₁ i′ = i′
... | inj₂ (here ())
... | inj₂ (there ())

module _ {X : Set} {t : EmissionSet X} where

  -- Each row met lies past the cursor it was met from.
  run-past : ∀ {q rs} → Run t (just q) rs → ∀ {k e} → (k , e) ∈ rs → q ≺ k
  run-past ((_ , _ , af , _) ∷ _)  (here refl) = af
  run-past {q} ((_ , _ , af , _) ∷ rn) {k} (there m) = ≺-trans {q} {_} {k} af (run-past rn m)

  -- What lies past where a run stands lies past each row it met.
  cursor-past : ∀ {q rs w} → Run t (just q) rs → After (cursor (just q) rs) w → q ≺ w
  cursor-past []                           a = a
  cursor-past {q} {w = w} ((_ , _ , af , _) ∷ rn) a = ≺-trans {q} {_} {w} af (cursor-past rn a)

  run-below : ∀ {c rs w} → Run t c rs → After (cursor c rs) w → ∀ {k e} → (k , e) ∈ rs → k ≺ w
  run-below (_ ∷ rn) a (here refl) = cursor-past rn a
  run-below (_ ∷ rn) a (there m)   = run-below rn a m

  -- A run ending at `y` lies no later than `y`.
  upto-last : ∀ {c} r₁ {y e} → Run t c (r₁ ++ [ (y , e) ]) → ∀ {k e′} → (k , e′) ∈ r₁ ++ [ (y , e) ] → k ≼ y
  upto-last []      {y} _  (here refl) = ≼-refl {y}
  upto-last []      _        (there ())
  upto-last (_ ∷ r₁) {y} (_ ∷ rn) (here refl) = ≺→≼ {_} {y} (run-past rn (∈-++⁺ʳ r₁ (here refl)))
  upto-last (_ ∷ r₁) (_ ∷ rn) (there m)   = upto-last r₁ rn m
