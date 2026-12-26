{-# OPTIONS --safe --guardedness #-}

-- A HOT'S BOUNDARIES ARE ITS SOURCE'S, AND ITS BURST'S AGAIN, HELD BY
-- THE SOURCE'S SUBSCRIPTION.  An elaborated source is annotated, and the annotation is
-- a connect, holding its source's burst itself (`ConnBd.CBd.burstB`): so
-- a scan watching the hot from inside the burst watches until the source
-- is subscribed, while the annotation's body reads every boundary with
-- its source's own tag.  The plain source has no such connect, so the plain
-- reading of a hot says so (`HotW`), and the two readings of one hot tag
-- its boundaries alike.  Only a hot's reader reads these tags, and it
-- asks of the hot only that it settle (`Cuts.Settles`), which no tag
-- bears on.
module simultaneous.HotTag where

open import Data.Bool using (Bool; true; false; T)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; [_])
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; ix; _⊕_; inside)
open import denotation.EmissionSet using (EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-ext; ≺-trans; ≺-≼-≺)
open import denotation.Laws.Worlds using (Real; here; inside-⊑; ⊑-≼)
open import simultaneous.Horizon using (Tag; held; module Cuts)
open import simultaneous.Placed using (module Placing)

-- The source's, and those in its burst held by its subscription `r`.
data HotW (r : Pos) (B : ℕ → Pos → Tag → Set) (N : ℕ) : Pos → Tag → Set where
  burstH : ∀ {b g} → B N b g → T (inside r b) → HotW r B N b (held r)
  keepH  : ∀ {b g} → B N b g → HotW r B N b g

-- The plain reading's tagged so; the elaborated source's already are.
hot-bd : Bool → Pos → (ℕ → Pos → Tag → Set) → ℕ → Pos → Tag → Set
hot-bd false r B = B
hot-bd true  r B = HotW r B

-- Each is one of its source's, and each of its source's is one.
hot-src : ∀ m {r B N b g} → hot-bd m r B N b g → Σ Tag (B N b)
hot-src false x            = _ , x
hot-src true  (burstH x _) = _ , x
hot-src true  (keepH x)    = _ , x

hot-of : ∀ m {r B N b g} → B N b g → hot-bd m r B N b g
hot-of false x = x
hot-of true  x = keepH x

-- It hangs where its source does.
hot-settles : ∀ m {A : Set} {c : ℕ → EmissionSet A} {p B} → (∀ {N b g} → B N b g → b ≺ p ⊎ (p ⊕ [ ix 1 ]) ≺ b)
            → Cuts.Settles c B → Cuts.Settles c (hot-bd m (p ⊕ [ ix 1 ]) B)
hot-settles false out S = S
hot-settles true {p = p} {B} out S = record
  { gap = λ { (burstH x _) → S.gap x ; (keepH x) → S.gap x }
  ; held-in = hin ; held-under = hun
  ; fwd = λ {N} {k} cl → S.fwd {N} {k} (λ x → cl (hot-of true x)) }
  where
    module S = Cuts.Settles S
    r = p ⊕ [ ix 1 ]

    hin : ∀ {N b q} → HotW r B N b (held q) → q ≺ b
    hin {b = b} (burstH x ins) with out x
    ... | inj₂ rb = rb
    ... | inj₁ bp = ⊥-elim (≺-irrefl {p} (≺-trans {p} {b} {p} (≺-≼-≺ {p} {r} {b} (≺-ext p []) (⊑-≼ (inside-⊑ r b ins))) bp))
    hin {N} {b} {q} (keepH x) = S.held-in {N} {b} {q} x

    hun : ∀ {N b q} → HotW r B N b (held q) → _
    hun {b = b} (burstH _ ins)  = inside-⊑ r b ins
    hun {N} {b} {q} (keepH x) = S.held-under {N} {b} {q} x

-- Each holds before its ends, every row past the subscription.
hot-ends : ∀ m {A : Set} {c : ℕ → EmissionSet A} {r B} → (∀ {N y e} → c N y e → r ≼ y) → Cuts.Ends c B → Cuts.Ends c (hot-bd m r B)
hot-ends false after E             = E
hot-ends true  after E (burstH _ _) y = after y
hot-ends true  after E (keepH x)    y = E x y

-- And lies where its source's does, the subscription in its own world.
hot-placed : ∀ m {A : Set} {H : ℕ → Pos → Set} {Env : ℕ → Pos → Tag → Set} {r} {c : ℕ → EmissionSet A} {B} → Real r
           → (∀ {N b g} → Env N b g → ¬ T (inside r b))
           → Placing.Placed H Env r c B → Placing.Placed H Env r c (hot-bd m r B)
hot-placed false rr off P             = P
hot-placed true  rr off P (keepH x)      = P x
hot-placed true  rr off P (burstH x ins) with P x
... | inj₂ env = ⊥-elim (off env ins)
... | inj₁ own = inj₁ record { world = O.world ; real = O.real ; under = O.under ; holder = λ { refl → here , rr } }
  where module O = Placing.Own own
