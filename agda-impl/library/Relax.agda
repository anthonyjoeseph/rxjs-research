{-# OPTIONS --safe --guardedness #-}

-- A JOINER'S ROW, READ AS THE MERGE'S: every joiner's rows are the
-- merge's, a completion or none where the merge completes.
module library.Relax where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_; Dec) renaming (yes to yesᵈ; no to noᵈ)
open import denotation.Position using (Pos)
open import denotation.EmissionSet using (Ev; out; skip; end; EmissionSet; module Joining)
open import denotation.Laws.Worlds using (step)
open import library.HorizonJoin using (module MergeJ; module JoinJ; module JoinBd)
import quickcheck.Tabled as Tb

open JoinBd using (laneB; laneH)

-- A JOINER'S ROW, READ AS THE MERGE'S: every joiner's rows are the
-- merge's, a completion or none where the merge completes.
module Relax {A B : Set} (o : ℕ → EmissionSet A) (L : A → Pos → ℕ → EmissionSet B) (Runs : ℕ → Pos → Set) (Off : ℕ → Pos → Pos → Set) where
  module RJ = JoinJ o L Runs Off
  module MJ₀ = MergeJ o L

  oend₀ : ∀ {N c} → o N c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  oend₀ x (yesᵈ d) = end , Joining.oend x d
  oend₀ x (noᵈ nd) = skip , Joining.opass x nd

  lend₀ : ∀ {N q a c} → o N q (out a) → RJ.Lane N q a c end → Dec (MJ₀.J.Done N c) → Σ (Ev B) (MJ₀.Jc N c)
  lend₀ x y (yesᵈ d) = end , Joining.lend x tt y (λ ()) (λ ()) d
  lend₀ x y (noᵈ nd) = skip , Joining.lpass x tt y (λ ()) (λ ()) nd

  relax : ∀ {N y e} → (∀ c → Dec (MJ₀.J.Done N c)) → RJ.Jc N y e → Σ (Ev B) (MJ₀.Jc N y)
  relax d (Joining.val x)                  = skip , Joining.val x
  relax d (Joining.step x)                 = skip , Joining.step x
  relax d (Joining.opin x)                 = _ , Joining.opin x
  relax d (Joining.oend {c} x _)           = oend₀ x (d c)
  relax d (Joining.opass {c} x _)          = oend₀ x (d c)
  relax d (Joining.lane x _ y _ w)         = _ , Joining.lane x tt y (λ ()) w
  relax d (Joining.lend {c = c} x _ y _ _ _)  = lend₀ x y (d c)
  relax d (Joining.lpass {c = c} x _ y _ _ _) = lend₀ x y (d c)
  relax d (Joining.hand _ _ _ _ ())
  relax d (Joining.left x _ y _ ins)       = _ , Joining.left x tt y (λ ()) ins
  relax d (Joining.run () _)
  relax d (Joining.rend () _ _)
  relax d (Joining.rpass () _ _)
  relax d (Joining.rhand () _)
