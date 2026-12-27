{-# OPTIONS --safe --guardedness #-}

-- A COLD OWES THE NEXT-ROW ROUTE NOTHING IT CANNOT PAY: every fact
-- `scratch.NextRow`, `scratch.TakeNext` and `scratch.DeferNext` ask of a
-- part, of `simultaneous.TableCold`'s plain cuts.  They are one stream's
-- rows, a cut listing more of it: its hang is the stream's next row
-- (`next`), and no row of the stream lies under another, whichever cuts
-- list them (`xflat`, `xgap`, `off-row`).  It has no pin and puts nothing
-- late, so the facts of pins and placements hold of nothing.
module scratch.ColdNext where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_)
open import Data.Nat.Properties using (+-monoʳ-≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _⊕_)
open import denotation.Events using (From; fixed; start)
open import denotation.EmissionSet using (Ev; out; pin; InE; _≺_)
open import denotation.Laws.ColdInv using (depth; cold-asc; cold-inv; cold-reach)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Worlds using (Real; _⊑_; ⊑-refl; ⊕-identityʳ; module InvAt)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.Horizon using (Tag; free)
open import simultaneous.HorizonTree using (cold-bd)
open import simultaneous.Listing using (walkN-exact; UncutEnv)
open import simultaneous.TableCold using (module ColdTab)
open import simultaneous.TableDen using (DenOf; Admits)
open import simultaneous.TableKit using (TR)
open import scratch.NextRow using (Next)

module ColdNext {A : Set} (m : From A 0) (n : ℕ) {Δ : List Set} (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (D* : DenOf ρ*) (p p* : Pos) (a* : Admits D* p*) (rp : Real p) where

  open ColdTab m n ρ* uρ* D* p p* a*

  H : ℕ → Pos → Tag → Set
  H = cold-bd (fixed m) p

  Ine : Pos → Ev A → Set
  Ine = InE (start p m)

  ev : ∀ {N k e} → TR (P N) k e → Σ (Ine k e) λ x → depth x < 3 + N
  ev {N} (_ , refl , r) = in-ev {N} r

  row : ∀ {N k e} (x : Ine k e) → depth x < 3 + N → TR (P N) k e
  row {N} x lt = _ , refl , complete (walkN-exact (3 + N) (start p m)) (x , lt)

  -- No row of the stream under another.
  ine-flat : ∀ {y e l ys e′} → Ine y e → Ine (y ⊕ (l ∷ ys)) e′ → ⊥
  ine-flat x x′ = InvAt.flat (cold-inv {H = λ _ → ⊥} (fixed m) p (rp , λ ())) (x , cold-reach p m rp x) (x′ , cold-reach p m rp x′)

  -- A HANG IS THE NEXT ROW.
  next : Next (λ M → TR (P M)) H
  next {N} {N′} {b} lt (refl , e , x , d) =
    b , e , (row x (subst (λ j → suc j ≤ 3 + N′) (sym d) (+-monoʳ-≤ 3 lt)) , fresh) , inj₁ (⊑-refl b)
    where
      fresh : ∀ {e′} → ¬ TR (P N) b e′
      fresh r = let (x′ , lt₀) = ev r in ≺-irrefl {b} (cold-asc p m rp x′ x (subst (suc (depth x′) ≤_) (sym d) lt₀))

  -- It has no pin, and puts nothing late.
  off-pin : ∀ {N N′ b g y r} → H N b g → TR (P N′) y (pin r) → ¬ b ⊑ r
  off-pin {N′ = N′} _ (_ , refl , r) = ⊥-elim (walk-pin {N′} r)

  put-same : ∀ {N N′ k e l} → TR (P N′) k e → Put′ N′ k l → TR (P N) k e
  put-same _ ()

  put-after : ∀ N {k e l v a} → TR (P N) k e → Put′ N k l → TR (P N) v (out a) → v ≺ k → φ′ N v ≺ l
  put-after _ _ ()

  -- The shape across cuts.
  xflat : ∀ {N N′ y e l ys e′} → TR (P N) y e → TR (P N′) (y ⊕ (l ∷ ys)) e′ → ⊥
  xflat x x′ = ine-flat (proj₁ (ev x)) (proj₁ (ev x′))

  xgap : ∀ {N N′ b g y e l ys} → H N b g → TR (P N′) y e → b ≡ y ⊕ (l ∷ ys) → ⊥
  xgap (_ , e₀ , x , _) x′ eq = ine-flat (proj₁ (ev x′)) (subst (λ w → Ine w e₀) eq x)

  off-row : ∀ {N b g y e} → H N b g → TR (P N) y e → ¬ b ⊑ y
  off-row {b = b} {y = y} (_ , _ , x , d) r ([] , eq) =
    let (x′ , lt₀) = ev r in ≺-irrefl {b} (subst (_≺ b) (trans eq (⊕-identityʳ b)) (cold-asc p m rp x′ x (subst (suc (depth x′) ≤_) (sym d) lt₀)))
  off-row {e = e} (_ , _ , x , _) r (l ∷ ys , eq) = ine-flat x (subst (λ w → Ine w e) eq (proj₁ (ev r)))
