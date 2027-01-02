{-# OPTIONS --guardedness #-}

-- ADEQUACY, TESTED.  The denotation (its emission set, listed) and the
-- pure semantics must give the same trace for every program;
-- `quickcheck k` returns the seeds below k whose program they disagree
-- on.  A trace cut by the step budget only has to be a prefix of the
-- other side's.
module quickcheck.Quickcheck where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; upTo; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; is-nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _%_; _/_; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import quickcheck.Ty using (boolᵗ; natᵗ; ⟦_⟧ᵀ; eqᵀ)
open import quickcheck.Tm using (Tm; var; nat; plus; less; digits)
open import quickcheck.Code using (Script; scripted; Code; cold; ending; empty; of; map; scan; takeWhile; flatMap; connect; connected; μ; var; defer; batch; Prog; Batched; Ending)
open import quickcheck.Trace using (Event; _▸_; tick; val; End; completed; silent; cut; Trace)
open import quickcheck.Oracle using (denoteTrace; pureTrace)

------------------------------------------------------------------------
-- The property

private
  eqEvent : ∀ t → Event ⟦ t ⟧ᵀ → Event ⟦ t ⟧ᵀ → Bool
  eqEvent t (tick j) (tick k) = j ≡ᵇ k
  eqEvent t (val a)  (val b)  = eqᵀ t a b
  eqEvent t _        _        = false

  eqEnd : End → End → Bool
  eqEnd completed completed = true
  eqEnd silent    silent    = true
  eqEnd cut       cut       = true
  eqEnd _         _         = false

  -- the left is a prefix of the right
  prefix : ∀ t → List (Event ⟦ t ⟧ᵀ) → List (Event ⟦ t ⟧ᵀ) → Bool
  prefix t []       _        = true
  prefix t (x ∷ xs) []       = false
  prefix t (x ∷ xs) (y ∷ ys) = eqEvent t x y ∧ prefix t xs ys

agrees : ∀ t → Trace ⟦ t ⟧ᵀ → Trace ⟦ t ⟧ᵀ → Bool
agrees t (xs ▸ cut) (ys ▸ cut) = prefix t xs ys ∨ prefix t ys xs
agrees t (xs ▸ cut) (ys ▸ _)   = prefix t xs ys
agrees t (xs ▸ _)   (ys ▸ cut) = prefix t ys xs
agrees t (xs ▸ x)   (ys ▸ y)   = prefix t xs ys ∧ prefix t ys xs ∧ eqEnd x y

-- Each `μ` unfolds at most 3 times; the pure trace is read for 500 steps.
prop : ∀ t → Prog t → Bool
prop t p = agrees t (denoteTrace 3 p) (pureTrace 3 500 p)

------------------------------------------------------------------------
-- Generating: programs over ℕ, every context a list of `natᵗ`s

private
  Gen : Set → Set
  Gen A = ℕ → A × ℕ

  pure : ∀ {A} → A → Gen A
  pure a s = a , s

  _>>=_ : ∀ {A B} → Gen A → (A → Gen B) → Gen B
  (g >>= f) s with g s
  ... | a , s′ = f a s′

  -- a number in 0 … k, off the high bits of a linear congruential step
  roll : ℕ → Gen ℕ
  roll k s = let s′ = (s * 1103515245 + 12345) % 2147483648 in (s′ / 65536) % suc k , s′

  -- the k-th `natᵗ` in a context, if it has one
  pick : ∀ Γ → ℕ → Maybe (natᵗ ∈ Γ)
  pick []           k       = nothing
  pick (natᵗ ∷ Γ)   zero    = just (here refl)
  pick (natᵗ ∷ Γ)   (suc k) = Data.Maybe.map there (pick Γ k)
  pick (_ ∷ Γ)      k       = Data.Maybe.map there (pick Γ k)

  genNat : ℕ → ∀ Θ → Gen (Tm Θ natᵗ)
  genNat d Θ = do
    k ← roll 3
    leaf k d
    where
      leaf : ℕ → ℕ → Gen (Tm Θ natᵗ)
      leaf (suc (suc _)) (suc d) = do
        a ← genNat d Θ
        b ← genNat d Θ
        pure (plus a b)
      leaf k _ with pick Θ k
      ... | just i  = pure (var i)
      ... | nothing = do n ← roll 5 ; pure (nat n)

  genBool : ∀ Θ → Gen (Tm Θ boolᵗ)
  genBool Θ = do
    a ← genNat 1 Θ
    b ← genNat 1 Θ
    pure (less a b)

  genOp : Gen FlatOp
  genOp = do
    k ← roll 5
    pure (op k)
    where
      op : ℕ → FlatOp
      op 0 = mergeᶠ nothing
      op 1 = mergeᶠ (just 1)
      op 2 = mergeᶠ (just 2)
      op 3 = mergeᶠ (just 3)
      op 4 = switchᶠ
      op _ = exhaustᶠ

  genValues : ℕ → Gen (List ℕ)
  genValues zero    = pure []
  genValues (suc n) = do
    k ← roll 3
    more k
    where
      more : ℕ → Gen (List ℕ)
      more zero    = pure []
      more (suc _) = do x ← roll 4 ; xs ← genValues n ; pure (x ∷ xs)

  -- each frame's gap after the one before
  genFrames : ℕ → Gen (List (ℕ × List ℕ))
  genFrames zero    = pure []
  genFrames (suc n) = do
    k ← roll 2
    xs ← genValues 3
    fs ← genFrames n
    pure ((k , xs) ∷ fs)

  -- a script that plays forever only where one may
  genScript : Bool → Gen (Script natᵗ)
  genScript loops = do
    n ← roll 3
    fs ← genFrames n
    c ← roll 1
    l ← roll 3
    w ← roll 2
    pure (scripted (w ≡ᵇ 0) fs (c ≡ᵇ 0) (loops ∧ (l ≡ᵇ 0)))

  -- where one may tell a value as an instant ends, one leaf in three does
  genLeaf : ∀ {B E} → Maybe E → Bool → ∀ Γ Δᵍ Δ Θ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
  genLeaf {B} {E} ends loops Γ Δᵍ Δ Θ = perhaps ends
    where
      -- a `connect` in scope, when there is one
      handle : ℕ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      handle j with pick Γ (j % suc (length Γ)) | pick Γ 0
      ... | just i | _      = pure (connected i)
      ... | _      | just i = pure (connected i)
      ... | _      | _      = do s ← genScript loops ; pure (cold s)

      leaf : ℕ → ℕ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      leaf 0 _ = pure empty
      leaf 1 _ = do a ← genNat 1 Θ ; b ← genNat 1 Θ ; pure (of (a ∷ b ∷ []))
      leaf 2 j = handle j
      leaf 3 j with pick Δ j
      ... | just i  = pure (var i)
      ... | nothing = handle j
      leaf _ _ = do s ← genScript loops ; pure (cold s)

      plain : Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      plain = do k ← roll 4 ; j ← roll 2 ; leaf k j

      either : E → ℕ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      either e 0 = do x ← genNat 1 Θ ; pure (ending {allowed = e} x)
      either e _ = plain

      perhaps : Maybe E → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      perhaps nothing  = plain
      perhaps (just e) = do j ← roll 2 ; either e j

  -- where batches are allowed, one former in three is one, its lists read
  -- back as naturals
  gen : ∀ {B E} → Maybe B → Maybe E → ℕ → ∀ Γ Δᵍ Δ Θ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
  gen             may ends zero    Γ Δᵍ Δ Θ = genLeaf ends (is-nothing may ∧ is-nothing ends) Γ Δᵍ Δ Θ
  gen {B} {E}     may ends (suc d) Γ Δᵍ Δ Θ = perhaps may
    where
      node : ℕ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      node 0 = do f ← genNat 2 (natᵗ ∷ Θ) ; s ← gen may ends d Γ Δᵍ Δ Θ ; pure (map f s)
      node 1 = do
        f ← genNat 2 (natᵗ ∷ natᵗ ∷ Θ)
        z ← genNat 1 Θ
        s ← gen may ends d Γ Δᵍ Δ Θ
        pure (scan f z s)
      node 2 = do i ← roll 1 ; p ← genBool (natᵗ ∷ Θ) ; s ← gen may ends d Γ Δᵍ Δ Θ ; pure (takeWhile (i ≡ᵇ 0) p s)
      node 3 = do
        op ← genOp
        l ← gen may ends d Γ Δᵍ Δ (natᵗ ∷ Θ)
        s ← gen may ends d Γ Δᵍ Δ Θ
        pure (flatMap op l s)
      node 4 = do s ← gen may ends d Γ Δᵍ Δ Θ ; b ← gen may ends d (natᵗ ∷ Γ) Δᵍ Δ Θ ; pure (connect s b)
      node 5 = do c ← gen may ends d Γ (natᵗ ∷ Δᵍ) Δ Θ ; pure (μ c)
      node 6 = do c ← gen may ends d Γ [] (Δᵍ ++ Δ) Θ ; pure (defer c)
      node 7 = do s ← gen may ends d Γ Δᵍ Δ Θ ; b ← gen may ends d (natᵗ ∷ Γ) Δᵍ Δ Θ ; pure (connect s b)
      node _ = genLeaf ends (is-nothing may ∧ is-nothing ends) Γ Δᵍ Δ Θ

      either : B → ℕ → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      either b 0 = do s ← gen may ends d Γ Δᵍ Δ Θ ; pure (map (digits (var (here refl))) (batch {allowed = b} s))
      either b _ = do k ← roll 8 ; node k

      perhaps : Maybe B → Gen (Code B E Γ Δᵍ Δ Θ natᵗ)
      perhaps nothing  = do k ← roll 8 ; node k
      perhaps (just b) = do j ← roll 2 ; either b j

-- The program a seed names.
program : ℕ → Prog natᵗ
program seed with gen nothing nothing 4 [] [] [] [] seed
... | p , _ = p

-- And the one it names where batches may stand inside batches: a level
-- shallower, and over inputs that end, since the enumerator reads a
-- batch's source again at every value and each batch below multiplies it.
nested : ℕ → Batched natᵗ
nested seed with gen (just tt) nothing 3 [] [] [] [] seed
... | p , _ = p

-- And the one it names where inputs may be told as an instant ends.
ended : ℕ → Ending natᵗ
ended seed with gen nothing (just tt) 3 [] [] [] [] seed
... | p , _ = p

-- The seeds below k on which the two semantics disagree.
quickcheck : ℕ → List ℕ
quickcheck k = filterᵇ (λ seed → not (prop natᵗ (program seed))) (upTo k)
