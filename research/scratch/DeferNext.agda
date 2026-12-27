{-# OPTIONS --safe --guardedness #-}

-- A DEFER'S ROWS SETTLE ACROSS CUTS, WITH NO HANG MATCHED TO ANOTHER:
-- `simultaneous.TableDefer`'s `defer-stable` again, from its child's
-- `stable` alone.  Every cut holds the guard; a child's row is pulled as
-- the child pulls it.
--
-- What `scratch.NextRow` asks of a program a defer hands on unchanged: a
-- pulled placement keeps its event (`put-same`); a deeper cut adds a row at
-- each hang (`next′`), the child's, which is not the guard; none over a
-- pin's connect (`off-pin′`); and a value before a placed row is imaged
-- before its placement (`put-after′`).
module scratch.DeferNext where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([_])
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; out; skip; pin; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-irrefl; ticks)
open import denotation.Laws.Worlds using (_⊑_)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Rel; module Rel; Stable; OkAt; PinPull)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableDefer using (Guard; tr-g→; tr-g←; tr-g0; module DeferTab)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import scratch.NextRow using (New; Next; NextAt; PutSame)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module DeferNext {A : Set} (p p* : Pos) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set}
  {Sp} (R : Rel Sp P Q H H* (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])) (G : Guard p p* R)
  (same : PutSame R)
  (next : Next (λ M → TR (P M)) H)
  (off-pin : ∀ {N N′ b g y r} → H N b g → TR (P N′) y (pin r) → ¬ b ⊑ r)
  (put-after : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l v a} → TR (P N) k e → Rel.Put R N k l → TR (P N) v (out a) → v ≺ k → Rel.φ R N v ≺ l)
  where
  open DeferTab p p* R G

  pull : ∀ {N N′ k e} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Unpinned e → ¬ Late′ N′ k
       → Cuts.Clear (λ M → TR (Q′ M)) R.Bd* N (φ′ N′ k) → TR (P′ N) k e × ¬ Late′ N k × φ′ N k ≡ φ′ N′ k
  pull {N} {N′} {k} le x un nl cl* with tr-g→ g (P N′) x
  ... | inj₁ (refl , refl) = tr-g0 g (P N) (R.got N) , nl-g {N} , trans (φ-g {N}) (sym (φ-g {N′}))
  ... | inj₂ x₁ with Stable.pull R.stable le x₁ un (nl-c x₁ nl) (λ {b} bd → subst (_≺ b) (φ-c {N′} {k} (ab N′ x₁)) (cl* bd))
  ...   | x₀ , nl₀ , eq = tr-g← g (P N) x₀ , (λ (_ , lt) → nl₀ lt) , trans (φ-c {N} {k} (ab N x₀)) (trans eq (sym (φ-c {N′} {k} (ab N′ x₁))))

  put-pull : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Put′ N′ k l → Cuts.Clear (λ M → TR (Q′ M)) R.Bd* N l
           → TR (P′ N) k e × Put′ N k l × (Late′ N′ k → Late′ N k)
  put-pull {N} {N′} le x (ok , pl) cl* with tr-g→ g (P N′) x
  ... | inj₁ (refl , _) = ⊥-elim (ok (ticks p 0))
  ... | inj₂ x₁ with Stable.put-pull R.stable le x₁ pl cl*
  ...   | _ , pl₀ , lt = tr-g← g (P N) (same le x₁ pl cl*) , (ok , pl₀) , (λ (o≼ , l) → o≼ , lt l)

  pin-pull : PinPull Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) Put′ R.Bd R.Bd*
  pin-pull {N} {N′} le x (ok , pl) y cl cl* hc with tr-g→ g (P N′) x | tr-g→ g* (Q N′) y
  ... | inj₁ (_ , ()) | _
  ... | inj₂ _        | inj₁ (_ , ())
  ... | inj₂ x₁       | inj₂ y₁ with Stable.pin-pull R.stable le x₁ pl y₁ cl cl* hc
  ...   | x₀ , pl₀ = tr-g← g (P N) x₀ , ok , pl₀

  stable : Stable Sp (λ N → TR (P′ N)) (λ N → TR (Q′ N)) φ′ Put′ Late′ R.Bd R.Bd*
  stable = record
    { pull = pull
    ; put-pull = λ le x pl cl → let (x₀ , r₀) = put-pull le x pl cl in (_ , x₀) , r₀
    ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} → pin-pull {N} {N′} {k} {r} {l} {r*} }

  put-same : ∀ {N N′ k e l} ⦃ _ : OkAt Sp N ⦄ ⦃ _ : OkAt Sp N′ ⦄ → N ≤ N′ → TR (P′ N′) k e → Put′ N′ k l → Cuts.Clear (λ M → TR (Q′ M)) R.Bd* N l → TR (P′ N) k e
  put-same le x pl cl = proj₁ (put-pull le x pl cl)

  -- A row the child adds, the defer adds: it is not the guard.
  new′ : ∀ {N N′ y e} → New (λ M → TR (P M)) N N′ y e → New (λ M → TR (P′ M)) N N′ y e
  new′ {N} {N′} {y} (x , nx) = tr-g← g (P N′) x , λ x′ → at (tr-g→ g (P N) x′)
    where
      at : ∀ {e′} → (y ≡ g × e′ ≡ skip) ⊎ TR (P N) y e′ → ⊥
      at (inj₁ (refl , _)) = ≺-irrefl {g} (ab N′ x)
      at (inj₂ x₀) = nx x₀

  next′ : Next (λ M → TR (P′ M)) H
  next′ {g = free} lt bd = let (y , e , nw , at) = next lt bd in y , e , new′ nw , at
  next′ {g = held q} lt bd with next lt bd
  ... | inj₁ (y , q′ , le , nw , at) = inj₁ (y , q′ , le , new′ nw , at)
  ... | inj₂ (y , e , nw , bf) = inj₂ (y , e , new′ nw , bf)

  off-pin′ : ∀ {N N′ b t y r} → H N b t → TR (P′ N′) y (pin r) → ¬ b ⊑ r
  off-pin′ {N′ = N′} bd x with tr-g→ g (P N′) x
  ... | inj₁ (_ , ())
  ... | inj₂ x₁ = off-pin bd x₁

  put-after′ : ∀ N ⦃ _ : OkAt Sp N ⦄ {k e l v a} → TR (P′ N) k e → Put′ N k l → TR (P′ N) v (out a) → v ≺ k → φ′ N v ≺ l
  put-after′ N {k} {v = v} x (ok , pl) xv vk with tr-g→ g (P N) x | tr-g→ g (P N) xv
  ... | inj₁ (refl , _) | _ = ⊥-elim (ok (ticks p 0))
  ... | inj₂ _ | inj₁ (_ , ())
  ... | inj₂ x₁ | inj₂ xv₁ = subst (_≺ _) (sym (φ-c {N} {v} (ab N xv₁))) (put-after N x₁ pl xv₁ vk)
