{-# OPTIONS --safe --guardedness #-}

-- THE ROWS DO NOT SAY WHERE THE ELABORATED PROGRAM HANGS.  Two programs
-- that satisfy everything the next-row route reads (each cut's `Corr`,
-- `Stable`, both sides bounded, `Next` on both sides) and yet a plain row
-- before every plain hang whose image is past an elaborated one (`fails`).
--
-- The plain program is one end, never hanging.  The elaborated one hangs
-- before the end's image and, a cut deeper, shows a skip there.  A skip is
-- shown by nothing, so no field of `Corr` ties its arrival to a plain row,
-- and `Stable` speaks only of rows whose image is already before the
-- elaborated hangs.
--
-- So `simultaneous.RootSame.Same.clear→` needs a fact of its own: a deeper
-- cut adds no unshown row before the image of a row the plain cut settles.
module scratch.ExtraNeeded where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; frame; _∙_; ix)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; skip; end; pin; Unpinned; EmissionSet; _≺_)
open import denotation.Laws.Modulus using (⟨_⟩)
open import denotation.Laws.Worlds using (⊑-refl)
open import simultaneous.Attribution using (Every)
open import simultaneous.Horizon using (Tag; free; module Cuts; const-bounded)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Corr; Stable; PinPull)
open import simultaneous.TableKit using (M)
open import scratch.NextRow using (Next)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

lo hi : Pos
lo = frame ∙ [ ix 0 ]
hi = frame ∙ [ ix 1 ]

-- The plain program: an end, at every cut.
Pt : EmissionSet ⊤
Pt y e = y ≡ hi × e ≡ end

P : ℕ → EmissionSet ⊤
P _ = Pt

H : ℕ → Pos → Tag → Set
H _ _ _ = ⊥

-- The elaborated one: the end, a hang before it; then a skip there.
Q : ℕ → EmissionSet (IE ⊤)
Q zero    y e = y ≡ hi × e ≡ end
Q (suc _) y e = (y ≡ lo × e ≡ skip) ⊎ (y ≡ hi × e ≡ end)

H* : ℕ → Pos → Tag → Set
H* zero    b g = b ≡ lo × g ≡ free
H* (suc _) _ _ = ⊥

φ : ℕ → Pos → Pos
φ _ y = y

No₂ : ℕ → Pos → Pos → Set
No₂ _ _ _ = ⊥

No₁ : ℕ → Pos → Set
No₁ _ _ = ⊥

q-end : ∀ N → Q N hi end
q-end zero    = refl , refl
q-end (suc _) = inj₂ (refl , refl)

m-end : M {⊤} end end
m-end = (λ _ → refl) , (λ ns _ → ns tt)

corr : ∀ N → Corr root root (φ N) (No₂ N) (No₁ N) (No₁ N) (P N) (Q N)
corr N = record
  { row→ = λ { (refl , refl) _ → inj₁ ((end , q-end N , m-end) , λ ()) }
  ; late-put = λ ()
  ; pin→ = λ { (_ , ()) }
  ; put-before = λ { (_ , ()) }
  ; pin-before = λ { (_ , ()) }
  ; shown← = shown N
  ; place = λ y _ → inj₁ (inj₁ (home N y))
  ; mono = λ { (refl , _) (refl , _) _ _ _ _ () }
  ; inst = λ { (refl , _) (refl , _) _ _ _ _ → mk⇔ (λ _ → refl) (λ _ → refl) }
  ; home = λ { (refl , _) _ _ → mk⇔ (λ _ → refl) (λ _ → refl) }
  }
  where
    open import simultaneous.Attribution using (Shown; One)
    open import simultaneous.InstEmit using (valuesOf)
    open import simultaneous.Readings using (instantOf)
    open import Data.Product using (Σ)

    shown : ∀ N {l e′} → Q N l e′ → Shown (One valuesOf) e′
          → Σ Pos λ k → Σ (Ev ⊤) λ e → l ≡ k × Pt k e × Unpinned e × ¬ ⊥ × M e e′
    shown zero    (refl , refl) _ = hi , end , refl , (refl , refl) , tt , (λ ()) , m-end
    shown (suc _) (inj₁ (_ , refl)) ()
    shown (suc _) (inj₂ (refl , refl)) _ = hi , end , refl , (refl , refl) , tt , (λ ()) , m-end

    home : ∀ N {m e′} → Q N m e′ → instantOf m ≡ instantOf root
    home zero    (refl , _) = refl
    home (suc _) (inj₁ (refl , _)) = refl
    home (suc _) (inj₂ (refl , _)) = refl

pin-pull : PinPull Every P Q No₂ H H*
pin-pull _ (_ , ())

stable : Stable Every P Q φ No₂ No₁ H H*
stable = record { pull = λ _ x _ _ _ → x , (λ ()) , refl ; put-pull = λ _ _ () ; pin-pull = λ {N} {N′} {k} {r} {l} {r*} → pin-pull {N} {N′} {k} {r} {l} {r*} }

bounded : Cuts.Bounded P H
bounded = const-bounded Pt

bounded* : Cuts.Bounded Q H*
bounded* = record
  { gap = λ {N} → gap {N} ; held-in = λ {N} → hin {N} ; held-under = λ {N} → held′ {N}
  ; fwd = λ {N} {k} cl {N′} le → ⟨ (λ {y} {e} yk → to {N} {N′} {k} cl le yk , from {N} {N′} {k} cl le yk) ⟩
  ; fwd-pin = λ {N} _ _ {N′} _ _ → (λ y → ⊥-elim (no-pin N y)) , (λ y → ⊥-elim (no-pin N′ y)) }
  where
    open import denotation.Laws.Worlds using (_⊑_)
    open import denotation.EmissionSet using (_≼_)
    open import simultaneous.Horizon using (held)

    gap : ∀ {N b g y e} → H* N b g → Q N y e → ¬ y ⊑ b
    gap {zero} (refl , _) (refl , _) (_ , ())

    hin : ∀ {N b q} → H* N b (held q) → q ≺ b
    hin {zero} (_ , ())

    held′ : ∀ {N b q} → H* N b (held q) → q ⊑ b
    held′ {zero} (_ , ())

    no-pin : ∀ N {y q} → Q N y (pin q) → ⊥
    no-pin zero    (_ , ())
    no-pin (suc _) (inj₁ (_ , ()))
    no-pin (suc _) (inj₂ (_ , ()))

    to : ∀ {N N′ k} → Cuts.Clear Q H* N k → N ≤ N′ → ∀ {y e} → y ≼ k → Q N y e → Q N′ y e
    to {zero}  {zero}   _ _ _ y = y
    to {zero}  {suc _}  _ _ _ y = inj₂ y
    to {suc _} {suc _}  _ _ _ y = y

    from : ∀ {N N′ k} → Cuts.Clear Q H* N k → N ≤ N′ → ∀ {y e} → y ≼ k → Q N′ y e → Q N y e
    from {zero}  {zero}   _ _ _ y = y
    from {zero}  {suc _}  cl _ yk (inj₁ (refl , _)) = ⊥-elim (yk (cl (refl , refl)))
    from {zero}  {suc _}  _ _ _ (inj₂ y) = y
    from {suc _} {suc _}  _ _ _ y = y

-- A hang is the next row, on both sides.
next : Next P H
next _ ()

next* : Next Q H*
next* {zero} {suc _} _ (refl , refl) = lo , skip , (inj₁ (refl , refl) , λ { (() , _) }) , inj₁ (⊑-refl lo)

-- AND YET: the end is before every plain hang, its image past an
-- elaborated one.
fails : ¬ (∀ {N k e} → P N k e → Unpinned e → Cuts.Clear P H N k → Cuts.Clear Q H* N (φ N k))
fails f = f {zero} (refl , refl) tt (λ ()) {lo} {free} (refl , refl)
