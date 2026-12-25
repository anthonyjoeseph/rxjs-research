{-# OPTIONS --guardedness #-}

-- NO HANG OF A FLATMAP LIES UNDER ITS SUBSCRIPTION, where no row or hang
-- of its source does (`flat-hang-off`).  A lane is subscribed past the
-- subscription and off it, below a source row or below an end reached
-- from one, so a hang of its own, in its world, is too; a hang of a hot in
-- scope lies under no position of the flatMap's.
module simultaneous.HangOff where

open import Data.Bool using (false)
open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ; _+_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; out; _≺_)
open import denotation.Laws.Worlds using (_⊑_; Hots; W; W⁼; here; inW; step; nest; plain-ix; InvAt)
import quickcheck.Tabled as Tb
open import simultaneous.Horizon using (Tag)
open import simultaneous.HorizonCc using (module CcB)
open import simultaneous.HorizonJoin using (module JoinBd)
open import simultaneous.HorizonTree using (bd; Cut; EnvB)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.ListTR using (ent)
open import simultaneous.Placed using (module Placing)
open import simultaneous.RowOff using (module Off)
open import simultaneous.TableDen using (DenOf; Admits; dbd; den; den-ex; den-ok; admits-at; admits-row; tab-at; tab-inv)
open import simultaneous.TablePos using (pin-ok; pin-after-ok)
open import simultaneous.TreeBounded using (tree-placed; tree-bounded; env-lead)

module _ {Γ A B} n (g : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρ : ℕ → All Tb.Listed Γ} (uρ : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ)
  {p : Pos} (a : Admits D p) {N : ℕ} (hot-off : ∀ {h} → Hots (den D N) h → ¬ p ⊑ h)
  (row-past : ∀ {q} {e : Ev A} → Cut n s ρ p N q e → p ≺ q × ¬ p ⊑ q)
  (src-off : ∀ {b t} → bd n s ρ uρ (dbd D) p N b t → ¬ p ⊑ b) where

  private
    module O = Off (Hots (den D N)) p (admits-at D a N) hot-off

    -- A lane's hang, the lane subscribed past `p` and off it.
    lane-off : ∀ {v q} → Admits D q → W⁼ (Hots (den D N)) p q → O.Past q → ∀ {b t} → bd n (g v) ρ uρ (dbd D) q N b t → ¬ p ⊑ b
    lane-off {v} {q} aq w ps x with tree-placed false n (g v) ρ uρ D q aq x
    ... | inj₂ env = env-lead D a env here
    ... | inj₁ own = proj₂ (O.world-off (λ h → h) ps (proj₁ (proj₁ aq)) (Placing.Own.world own) (Placing.Own.real own))

    -- At a value's second child.
    at-row : ∀ {v q e} → Cut n s ρ p N q e → ∀ {b t} → bd n (g v) ρ uρ (dbd D) (q ⊕ [ ix 1 ]) N b t → ¬ p ⊑ b
    at-row {v} {q} x = lane-off {v} (admits-row n s uρ D a x) here-of (O.off-snoc (row-past x))
      where
        here-of : W⁼ (Hots (den D N)) p (q ⊕ [ ix 1 ])
        here-of = inW (step (inW (InvAt.world (tab-at n s uρ D a N) x)) plain-ix)

  flat-hang-off : ∀ op {b t} → bd n (flatMap op g s) ρ uρ (dbd D) p N b t → ¬ p ⊑ b
  flat-hang-off (mergeᶠ nothing)  (JoinBd.outerB x)      = src-off x
  flat-hang-off (mergeᶠ nothing)  (JoinBd.laneB x _ y _) = at-row x y
  flat-hang-off (mergeᶠ nothing)  (JoinBd.laneH x _ y _) = at-row x y
  flat-hang-off switchᶠ           (JoinBd.outerB x)      = src-off x
  flat-hang-off switchᶠ           (JoinBd.laneB x _ y _) = at-row x y
  flat-hang-off switchᶠ           (JoinBd.laneH x _ y _) = at-row x y
  flat-hang-off exhaustᶠ          (JoinBd.outerB x)      = src-off x
  flat-hang-off exhaustᶠ          (JoinBd.laneB x _ y _) = at-row x y
  flat-hang-off exhaustᶠ          (JoinBd.laneH x _ y _) = at-row x y
  flat-hang-off (mergeᶠ (just k)) = go
    where
      module C = CcB k (Cut n s ρ p) (bd n s ρ uρ (dbd D) p) (tree-bounded false n s ρ uρ D p a)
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

      -- A scheduled lane's, reached from a value's second child.
      lane : ∀ {i q r v} → C.BN.Sub N i q r v → ∀ {b t} → bd n (g v) ρ uρ (dbd D) r N b t → ¬ p ⊑ b
      lane {r = r} {v} sb = lane-off {v} ar (inW-row (C.At.root N sb)) (past (C.At.root N sb))
        where
          ar : Admits D r
          ar = C.At.adm N sb

          Root : Set _
          Root = Σ Pos λ r₀ → Σ A λ b₀ → Cut n s ρ p N r₀ (out b₀) × W⁼ (Hots (den D N)) (r₀ ⊕ [ ix 1 ]) r

          child : ∀ {r₀ e} → Cut n s ρ p N r₀ e → W (Hots (den D N)) p (r₀ ⊕ [ ix 1 ])
          child x = step (inW (InvAt.world (tab-at n s uρ D a N) x)) plain-ix

          inW-row : Root → W⁼ (Hots (den D N)) p r
          inW-row (_ , _ , x , here)  = inW (child x)
          inW-row (_ , _ , x , inW w) = inW (nest (inW (child x)) w)

          past : Root → O.Past r
          past (r₀ , _ , x , w) = O.world-off⁼ (λ h → h) (O.off-snoc (row-past x)) (proj₁ (proj₁ (admits-row n s uρ D a x))) w (proj₁ (proj₁ ar))

      go : ∀ {b t} → bd n (flatMap (mergeᶠ (just k)) g s) ρ uρ (dbd D) p N b t → ¬ p ⊑ b
      go (JoinBd.outerB x)                      = src-off x
      go (JoinBd.laneB _ _ (_ , _ , sb , y) _)  = lane sb y
      go (JoinBd.laneH _ _ (_ , _ , sb , y) _)  = lane sb y
