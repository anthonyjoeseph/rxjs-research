{-# OPTIONS --safe --guardedness #-}

-- ROWS READ AGAIN by a later subscriber (`Rd`), and what a table shows
-- near a position: an end by it, or a row in its instant (`Near`).
module library.ReadRows where

import quickcheck.Tabled as Tb
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]) renaming (map₁ to ⊎-map₁)
import Data.List as L
open import Data.Empty using (⊥-elim; ⊥)
open import Data.List using ([_])
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂; _⊎_)
open import Data.Unit using (tt; ⊤)
open import Function using (_⇔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)
open import denotation.Position using (Pos; sub; _⊕_)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Rejoin; shown; heard; ended; late; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺→≼; ≺-irrefl; ≺-≼-≺; ≼-or-≻)
open import library.TableKit using (TR)
open import library.TableRows using (unpin)
open import Data.Maybe using (Maybe)
open import library.Readings using (instantOf)
open import library.Attribution using (Live)
open import library.LeastRow using (endedP?)

-- A row of `H`, read by a reader at `s`: one `sub` down, a pin a skip.
Rd : ∀ {X : Set} → EmissionSet X → Pos → EmissionSet X
Rd {X} H s k e = Σ Pos λ l → Σ (Ev X) λ e₀ → H l e₀ × k ≡ l ⊕ [ sub s ] × e ≡ unpin e₀

rj-to : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {k e} → Rejoin s H k e → Rd H s k e
rj-to         sp (shown {e = out _} h _ _) = _ , _ , h , refl , refl
rj-to         sp (shown {e = skip} h _ _)  = _ , _ , h , refl , refl
rj-to         sp (heard h _)    = _ , _ , h , refl , refl
rj-to         sp (ended h _)    = _ , _ , h , refl , refl
rj-to {s = s} sp (late {c} h le) = ⊥-elim (≺-irrefl {s} (≺-≼-≺ {s} {c} {s} (sp h) le))

rj-fr : ∀ {X : Set} {H : EmissionSet X} {s} → (∀ {k e} → H k e → s ≺ k) → ∀ {l} e₀ → H l e₀ → Rejoin s H (l ⊕ [ sub s ]) (unpin e₀)
rj-fr sp (out _) h = shown h tt (sp h)
rj-fr sp skip    h = shown h tt (sp h)
rj-fr sp (pin _) h = heard h (sp h)
rj-fr sp end     h = ended h (sp h)

pin-inj : ∀ {X : Set} {a b : Pos} → _≡_ {A = Ev X} (pin a) (pin b) → a ≡ b
pin-inj refl = refl

-- An end of a table by a position, or the position live in it.
ended? : ∀ {X : Set} (t : Maybe (Tb.Listed X)) l → (Σ Pos λ c → TR t c end × c ≼ l) ⊎ Live (TR t) l
ended? t l with endedP? t (λ _ → ⊤) (λ _ → yes tt) l
... | yes (c , (x , _) , le) = inj₁ (c , x , le)
... | no ne = inj₂ λ {c} x → at c x (≼-or-≻ l c)
  where
    at : ∀ c → TR t c end → _ → l ≼ c
    at c x (inj₁ le) = le
    at c x (inj₂ cl) = ⊥-elim (ne (c , (x , tt) , ≺→≼ {c} {l} cl))

-- What a run shows near a position: an end by it, or a row in its instant.
Near : ∀ {X : Set} → Maybe (Tb.Listed X) → Pos → Set
Near {X} t l = (Σ Pos λ c → TR t c end × c ≼ l) ⊎ Σ Pos λ l′ → Σ (Ev X) λ e′ → TR t l′ e′ × instantOf l′ ≡ instantOf l

-- A row that shows nothing and ends nothing.
Muted : ∀ {X : Set} → Ev X → Set
Muted e = e ≡ skip ⊎ Σ Pos λ r → e ≡ pin r

muted-out : ∀ {X : Set} {e : Ev X} {x} → Muted e → e ≡ out x → ⊥
muted-out (inj₁ refl) ()
muted-out (inj₂ (_ , refl)) ()

muted-end : ∀ {X : Set} {e : Ev X} → Muted e → e ≡ end → ⊥
muted-end (inj₁ refl) ()
muted-end (inj₂ (_ , refl)) ()

-- An equivalence of equations, its sides rewritten.
⇔-subst : ∀ {X : Set} {a a′ b b′ c c′ d d′ : X} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → (a ≡ b ⇔ c ≡ d) → (a′ ≡ b′ ⇔ c′ ≡ d′)
⇔-subst refl refl refl refl h = h

skip-out : ∀ {X : Set} {a : X} → _≡_ {A = Ev X} skip (out a) → ⊥
skip-out ()

pin-skip : ∀ {X : Set} {r} → _≡_ {A = Ev X} (pin r) skip → ⊥
pin-skip ()
