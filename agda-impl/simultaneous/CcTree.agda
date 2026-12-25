{-# OPTIONS --guardedness #-}

-- A CONCURRENCY-BOUNDED MERGE OF TREES, ITS SCHEDULE ACROSS CUTS.  Before
-- a position its hangs clear, a cut and every deeper one list one outer
-- (`outer-ag`), subscribe one lane at each position (`sub-down`), and end
-- and hand off alike (`done-ag`, `queued-ag`).
module simultaneous.CcTree where

open import Data.Bool using (false)
open import Data.Empty using (⊥)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; flatMap; mergeᶠ)
open import denotation.Position using (Pos)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Ended; out; end; _≺_; _≼_)
import denotation.Laws.Join as LJ
open import denotation.Laws.Modulus using (AgreeTo; AgreeTo-sym; ≼-refl)
open import denotation.Laws.Worlds using (Hots)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag; module Cuts)
open import simultaneous.HorizonCc using (module CcB)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (bd; Cut; EnvB)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (ent)
open import simultaneous.TableDen using (DenOf; Admits; dbd; den; den-ex; den-ok; admits-at; admits-row; tab-at; tab-inv)
open import simultaneous.TablePos using (pin-ok; pin-after-ok)
open import simultaneous.TreeBounded using (tree-placed; tree-bounded; env-lead)

module _ {Γ A B} n (g : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
  {p : Pos} (a : Admits D p) (k : ℕ) where

  module CT = CcB k (Cut n s ρ p) (bd n s ρ uρ (dbd D) p) (tree-bounded false n s ρ uρ D p a)
    (λ v q → Cut n (g v) ρ q) (λ v q → bd n (g v) ρ uρ (dbd D) q) (Admits D)
    (λ {v} {q} ad → tree-bounded false n (g v) ρ uρ D q ad)
    (λ {M} {v} {q} x → proj₂ (ent (3 + M) n (g v) (uρ M) q x))
    (λ {M} {v} {q} l → pin-after-ok (3 + M) n (g v) {ρ M} q l)
    (λ {M} {v} {q} l → pin-ok (3 + M) n (g v) {ρ M} q l)
    (λ M → Hots (den D M)) (EnvB (dbd D)) p (λ M → admits-at D a M) (λ M → tab-at n s uρ D a M)
    (λ M v q oks → tab-inv (3 + M) n (g v) (den-ex D M) (den-ok D M) (uρ M) q oks)
    (λ {M} x → admits-row n s uρ D a x) (λ {M} {v} {q} ad x → admits-row n (g v) uρ D ad x)
    (λ {M} {b} {t} → tree-placed false n s ρ uρ D p a {M} {b} {t})
    (λ {v} {q} ad {M} {b} {t} → tree-placed false n (g v) ρ uρ D q ad {M} {b} {t})
    (λ {M} {b} {t} env {w} → env-lead D a {M} {b} {t} env {w})

  -- Before the merge's hangs at a cut.
  CcClear : ℕ → Pos → Set
  CcClear N z = ∀ {b t} → bd n (flatMap (mergeᶠ (just k)) g s) ρ uρ (dbd D) p N b t → z ≺ b

  -- A value's lane's rows, where its queue subscribes it.
  CcLane : ℕ → Pos → A → EmissionSet B
  CcLane N q v y e = Σ ℕ λ i → Σ Pos λ r → CT.BN.Sub N i q r v × Cut n (g v) ρ r N y e × r ≺ y

  -- The merge ends at `c` or before: its outer, and every lane begun.
  CcDone : ℕ → Pos → Set
  CcDone N c = Ended (Cut n s ρ p N) c
    × (∀ {q v} → Cut n s ρ p N q (out v) → CT.BN.Indexed N q → q ≺ c → ¬ ⊥ → Ended (CcLane N q v) c)

  module _ {N N′ z} (le : N ≤ N′) (cl : CcClear N z) where
    private
      module BJ = LJ.Join.BoundedJ {A} {B} z k

    outer-ag : AgreeTo z (Cut n s ρ p N) (Cut n s ρ p N′)
    outer-ag = Cuts.Bounded.fwd (tree-bounded false n s ρ uρ D p a) {N} {z} (λ b₀ → cl (JoinBd.outerB b₀)) le

    lns : BJ.Lanes (Cut n s ρ p N) (CT.fD N) (CT.fD N′)
    lns = CT.lanes-ag {N} {N′} {z} (λ {b} {t} → cl {b} {t}) le

    sub-down : ∀ {i q r v} → r ≼ z → CT.BN.Sub N′ i q r v → CT.BN.Sub N i q r v
    sub-down {r = r} rz sb = BJ.sub-from outer-ag lns (BJ.stem-≼ r rz) sb

    queued-ag : (CT.BN.Queued N z → CT.BN.Queued N′ z) × (CT.BN.Queued N′ z → CT.BN.Queued N z)
    queued-ag = BJ.queued-to outer-ag lns z (≼-refl {z}) , BJ.queued-to (AgreeTo-sym outer-ag) (BJ.lanes-sym outer-ag lns) z (≼-refl {z})

    private
      -- The law's end reads a lane's rows with their reach.
      LawDone : ℕ → Set
      LawDone M = Ended (Cut n s ρ p M) z × (∀ {q v} → Cut n s ρ p M q (out v) → CT.BN.Indexed M q → q ≺ z → ¬ ⊥ → Ended (CT.BN.Lane M q v) z)

      to-law : ∀ M → CcDone M z → LawDone M
      to-law M (o , h) = o , λ x r lt nc → fat (h x r lt nc)
        where
          fat : ∀ {q v} → Ended (CcLane M q v) z → Ended (CT.BN.Lane M q v) z
          fat {v = v} (c , (i , r , sb , y , lt) , cz) = c , (i , r , sb , ((y , proj₂ (ent (3 + M) n (g v) (uρ M) r y)) , lt)) , cz

      of-law : ∀ M → LawDone M → CcDone M z
      of-law M (o , h) = o , λ x r lt nc → thin (h x r lt nc)
        where
          thin : ∀ {q v} → Ended (CT.BN.Lane M q v) z → Ended (CcLane M q v) z
          thin (c , (i , r , sb , ((y , _) , lt)) , cz) = c , (i , r , sb , y , lt) , cz

    done-ag : (CcDone N z → CcDone N′ z) × (CcDone N′ z → CcDone N z)
    done-ag =
      (λ d → of-law N′ (BJ.done-to outer-ag lns z (≼-refl {z}) (to-law N d)))
      , (λ d → of-law N (BJ.done-to (AgreeTo-sym outer-ag) (BJ.lanes-sym outer-ag lns) z (≼-refl {z}) (to-law N′ d)))
