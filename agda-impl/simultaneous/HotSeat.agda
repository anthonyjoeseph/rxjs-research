{-# OPTIONS --safe --guardedness #-}

-- A HOT'S LISTED ROWS, READ AS ITS SOURCE'S (`HotFacts`): the source's
-- proper rows, so every one of them but a pin past the end; past where the
-- source is subscribed, one end among them, and each at or before it at
-- any one label down (`Seat`).
module simultaneous.HotSeat where

open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Unpinned; end; _≺_; _≼_)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-trans; ≼-or-≻; ≼-split; ≺-irrefl)
open import denotation.Laws.Worlds using (_⊑_; InvAt; world-after; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact.Base using (sound; complete)
open import simultaneous.HorizonTree using (Cut; srcL)
open import simultaneous.HotRows using (hot-ex)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.TableDen using (DenOf; Admits; tab-at)
open import simultaneous.TableKit using (Rows)
open import simultaneous.TablePos using (_⊕ˡ_; ord-ext)

-- A hot past every position under `q`, one end, every row at or before it
-- one label down.
record Seat {X : Set} (q : Pos) (H : EmissionSet X) : Set where
  no-eta-equality
  field
    stat : ∀ {k e} → H k e → ∀ zs → (q ⊕ˡ zs) ≺ k
    one  : ∀ {c c′} → H c end → H c′ end → c ≡ c′
    ord  : ∀ {l c e} → H l e → H c end → ∀ y → (l ⊕ [ y ]) ≼ (c ⊕ [ y ])

module HotFacts {Γ X} n (s : Obs Timeline Γ X) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
  (p : Pos) (ad : Admits D (p ⊕ [ ix 1 ])) (N : ℕ) {t : Tb.Listed X} (eq : t ≡ hotOf (srcL n s uρ p N)) where

  σ : EmissionSet X
  σ = Cut n s ρ (p ⊕ [ ix 1 ]) N

  I : InvAt _ (p ⊕ [ ix 1 ]) σ
  I = tab-at n s uρ D ad N

  row : ∀ {k e} → Rows t k e → σ k e
  row y = proj₁ (sound (hot-ex n s uρ p N) (subst (λ u → Rows u _ _) eq y))

  -- At or before every end.
  by-end : ∀ {k e c} → Rows t k e → σ c end → k ≼ c
  by-end y x = proj₂ (sound (hot-ex n s uρ p N) (subst (λ u → Rows u _ _) eq y)) x

  -- An unpinned row of the source is the hot's.
  hears : ∀ {k e} → σ k e → Unpinned e → Rows t k e
  hears {k} {e} x un = subst (λ u → Rows u _ _) (sym eq) (complete (hot-ex n s uρ p N) (x , λ {c} → le {c}))
    where
      le : ∀ {c} → σ c end → k ≼ c
      le {c} xc with ≼-or-≻ k c
      ... | inj₁ h  = h
      ... | inj₂ lt with InvAt.quiet I xc x lt
      ...   | (_ , refl , _) = ⊥-elim un

  past : ∀ {k e} → Rows t k e → (p ⊕ [ ix 1 ]) ≺ k
  past y = world-after (InvAt.world I (row y)) (InvAt.real I (row y))

  seat : ∀ {q} → (∀ zs → (q ⊕ˡ zs) ≺ (p ⊕ [ ix 1 ])) → Seat q (Rows t)
  seat {q} lt = record
    { stat = λ {k} y zs → ≺-trans {q ⊕ˡ zs} {p ⊕ [ ix 1 ]} {k} (lt zs) (past y)
    ; one  = λ y y′ → end-uniq I (row y) (row y′)
    ; ord  = λ {l} {c} y y′ z → go y y′ z (≼-split {l} {c} (by-end y (row y′)))
    }
    where
      go : ∀ {l c e} → Rows t l e → Rows t c end → ∀ z → _ → (l ⊕ [ z ]) ≼ (c ⊕ [ z ])
      go {l} {c} y y′ z (inj₂ refl) = ≼-refl {l ⊕ [ z ]}
      go {l} {c} y y′ z (inj₁ h) = ≺→≼ {l ⊕ [ z ]} {c ⊕ [ z ]} (ord-ext (z ∷ []) (z ∷ []) off h)
        where
          off : ¬ l ⊑ c
          off ([] , q′)     = ≺-irrefl {l} (subst (l ≺_) (trans q′ (⊕-identityʳ l)) h)
          off (w ∷ ws , q′) = InvAt.flat I (row y) (subst (λ v → σ v end) q′ (row y′))
