{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATED PROGRAM HOLDS (`simultaneous.Routed.Held`), where every
-- instant of the author's program is finite: up to any position the
-- program is one of its cuts, every cut holds (`simultaneous.Held`), and
-- what `Held` says reads no further than one position.
module simultaneous.HeldTop where

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᵉ)
open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_,_; proj₁)
open import Data.Sum using (inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; root; _≟ᵖ_; tick)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; Few; enter; ⟦_⟧)
open import denotation.Laws.Cut using (capprox-ev)
open import denotation.Laws.Modulus using (AgreeTo; AgreeTo-sym; upto; ≼-refl)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Relations using (elaborated)
open import simultaneous.Routed using (Shut; Held)
open import simultaneous.Sends using (Wrap; plain-sort)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.OverrunAgree using (cut-ag)
open import simultaneous.RootErasure using (later-over; module Erased)
open import simultaneous.TableErasure using (top)
open import simultaneous.TableTop using (core₀)
open import simultaneous.HeldBase using (EnvHeld)
open import simultaneous.HeldComb using (upto; ev)
open import simultaneous.HeldFirst using (IH)
open import simultaneous.HeldLim using (module LimHeld)
open import simultaneous.HeldScan using (held-scan-at)
open import simultaneous.HeldWrap using (held-wrapped; same-restamp)
open import simultaneous.Held using (held-cut)
open import simultaneous.TopRows using (core-of)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; marked; wrapped; restamp)

-- A closed program is read under no binder.
no-binders : EnvHeld {Γ = []} (λ i → i) []ᵉ []
no-binders = record { bound = λ () ; apart = λ () ; worlds = λ () ; outside = λ () ; src-worlds = λ () ; above = λ () ; sends = λ () ; first = λ () ; clear = λ () ; unlisted = λ () ; within = λ () ; owned = λ () }

module _ {A} (o : SObs [] A) (fin : FiniteInstants (plain o)) where
  private
    -- The depth no instant up to a position's overruns.
    deep : Pos → ℕ
    deep q = proj₁ (fin (tick q))

    core : EmissionSet (IE A)
    core = enter (⟦ core-of o ⟧ []ᵉ) core₀

    cut : Pos → EmissionSet (IE A)
    cut q = enter (ev (upto (3 + deep q) (deep q)) (core-of o) []ᵉ) core₀

    -- Up to a position, the core is its cut there.
    cut-is : ∀ q → AgreeTo q core (cut q)
    cut-is q = subst (λ d → AgreeTo q core (enter d core₀)) (capprox-ev (3 + deep q) (deep q) (core-of o) []ᵉ)
      (AgreeTo-sym (cut-ag (3 + deep q) (deep q) (core-of o) core₀ (tt , λ ()) (later-over fin (λ n → top n o) (tick q))))

    module At q = IH (held-cut (3 + deep q) (deep q) (λ i → i) (plain o))

    at : ∀ {y e} → core y e → cut y y e
    at {y} = proj₁ (upto (cut-is y) (≼-refl {y}))

  -- Few of the core's rows lie before any position.
  core-few : ∀ {w} → Few core w
  core-few = Erased.few (plain o) (core-of o) fin (λ n → top n o)

  -- It sends neither of the top's marks, and begins nothing in its burst.
  core-wrap : ∀ {y m n} → core y (out (instEmit (mark m) n)) → ¬ Wrap m
  core-wrap {y} x = At.sends y []ᵉ [] (λ ()) no-binders plain-sort core₀ (tt , λ ()) (tt , (λ ()) , tt , (tt , tt)) (λ ())
    (λ ()) (λ _ nw _ → nw) (λ _ → tt) (at x)

  core-begin : ∀ {y n} → core y (out (instEmit (mark begin) n)) → core₀ ⊑ y → ⊥
  core-begin {y} x = At.unlisted y []ᵉ [] (λ ()) no-binders core₀ (tt , λ ()) (tt , (λ ()) , tt , (tt , tt)) (λ ())
    (at x) (inj₂ (⊑-refl core₀ , λ ()))

  -- Opaque: a consumer projects its fields, and a `with` on one would
  -- otherwise unfold the whole induction.
  opaque
    -- THE BATCHER'S SOURCE HOLDS: the wrapped program, restamped.
    held : Held (elaborated o) (root ∷ [])
    held = held-scan-at restamp same-restamp (root , marked begin) (⟦ wrapped (core-of o) ⟧ []ᵉ) root
      (held-wrapped (core-of o) core-few
        (LimHeld.held core cut (core₀ ∷ []) cut-is λ q → At.holds q []ᵉ [] (λ ()) no-binders core₀ (tt , λ ()) (tt , (λ ()) , tt , (tt , tt)) (λ ())))

  -- The elaborated program's instants stay dead.
  shut : Shut (root ∷ []) (elaborated o)
  shut = Held.shut held
