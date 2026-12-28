{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE'S ROW FACTS: where every instant is finite, the elaborated
-- program's i-th value is the plain program's i-th, at one rank, its
-- instant over exactly when the other's is, and either side ends exactly
-- when the other does.  The program's elaboration, where the top
-- subscribes it (`core`), carries the plain run
-- (`simultaneous.TableErasure.erasing`), and a carried run is read index
-- for index (`simultaneous.Attributed`); the top's plumbing keeps what
-- the core shows (`simultaneous.CoreRows`).
module simultaneous.CoreErase where

open import Data.List using ([]; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; subst)

open import denotation.EmissionSet using (out; end; Unpinned; EmissionSet; enter; ⟦_⟧; module Values)
open import denotation.Events using (Timeline; fresh)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Modulus using (≼-or-≻)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (Hots; InvAt)
open import denotation.Position using (Pos; root; _≟ᵖ_)
open import simultaneous.Attributed using (Attribution; module Attributed)
open import simultaneous.Attribution using (Live; Single; V; vrow; Every; One; Reads)
open import simultaneous.CoreRows using (module Rows)
open import simultaneous.CutLimit using (listed; listed-at)
open import simultaneous.EnterFew using (enter-few)
open import simultaneous.InstEmit using (instEmit; value; mark; valuesOf)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.Reach using (module Reached)
open import simultaneous.Relations using (Rank; Over; Left; elaborated; events)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.TableErasure using (erasing)
open import simultaneous.TableTop using (core₀)
open import simultaneous.TopRows using (core-of)
open import simultaneous.HeldTop using (core-few; core-wrap; core-begin)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)
open Values using (Nth)
open Equivalence using (to; from)

-- One value or none off each elaborated emit.
single-values : ∀ {A} → Single {IE A} valuesOf
single-values (instEmit (value a) _) = inj₂ (a , refl)
single-values (instEmit (mark _) _)  = inj₁ refl

-- The elaborated program's values, the core's, and the plain program's.
VX : ∀ {A} → SObs [] A → EmissionSet A
VX o = V valuesOf (elaborated o)

core : ∀ {A} → SObs [] A → EmissionSet (IE A)
core o = enter (⟦ core-of o ⟧ []) core₀

VE : ∀ {A} → SObs [] A → EmissionSet A
VE o = V [_] (events o)

-- An unpinned row of a lawful run is at or before every end.
live-row : ∀ {A H p} {t : EmissionSet A} → InvAt H p t → ∀ {k e} → t k e → Unpinned e → Live t k
live-row I {k} tk up {c} tc with ≼-or-≻ k c
... | inj₁ le = le
... | inj₂ ck with InvAt.quiet I tc tk ck
...   | _ , refl , _ with () ← up

module _ {A : Set} (o : SObs [] A) (fin : FiniteInstants (plain o)) where
  private
    module T = Rows (core-of o) (core-few o fin) (core-wrap o fin) (core-begin o fin)

    IE₀ : InvAt (Hots []) root (events o)
    IE₀ = inv-⟦⟧ (plain o) [] (λ ()) root (tt , λ ())

    IC₀ : InvAt (Hots []) core₀ (core o)
    IC₀ = inv-⟦⟧ (core-of o) [] (λ ()) core₀ (tt , λ ())

    R : Attribution Every (One valuesOf) (Reads valuesOf) (events o) (core o) root root
    R = erasing o fin

    module Er = Attributed {A} {IE A} {valuesOf} single-values {events o} {core o}
      (λ {y} {e} {e′} → InvAt.func IE₀ {y} {e} {e′}) (λ {y} {e} {e′} → InvAt.func IC₀ {y} {e} {e′})
      (λ {k} {e} → Reached.seen (⟦ plain o ⟧ []) root IE₀ {k} {e}) (λ {k} {e} → Reached.seen (⟦ core-of o ⟧ []) core₀ IC₀ {k} {e})
      (λ {k} {e} → enter-few (⟦ plain o ⟧ []) root {k} {e}) (λ {k} {e} → live-row IE₀ {k} {e})
      (λ {q} → listed (plain o) {q}) (λ {q} → listed-at (core-of o) core₀ (tt , λ ()) {q}) R

    -- The core's row of a value of its.
    row : ∀ {i q a} → Nth T.VS i q a → _
    row n = T.v-row (T.NS.nth-val n)

    -- Two i-th values: the plain one is the core's carried.
    image : ∀ {i q k′ a b} → Nth (V valuesOf (core o)) i q a → Nth (VE o) i k′ b → Attribution.Img R k′ q
    image {q = q} n ne = let (_ , im , n′) = Er.nth-ut n in subst (λ k → Attribution.Img R k q) (Nths.nth-fun (VE o) n′ ne) im

    plain-row : ∀ {i k a} → Nth (VE o) i k a → events o k (out a)
    plain-row ne with Nths.nth-val (VE o) ne
    ... | vrow r refl = r

    core-row : ∀ {i q a} → Nth (V valuesOf (core o)) i q a → Σ (IE A) λ x → core o q (out x) × One valuesOf x
    core-row n with Nths.nth-val (V valuesOf (core o)) n
    ... | vrow r fx = _ , r , _ , fx

    core-over : ∀ {i q k′ a b} → Nth (V valuesOf (core o)) i q a → Nth (VE o) i k′ b → Over valuesOf (core o) (just q) ⇔ Over [_] (events o) (just k′)
    core-over n ne = let (_ , r , x) = core-row n in Er.over-ut (image n ne) r x (plain-row ne)

  opaque
    erase-x : ∀ {i k a} → Nth (VX o) i k a → Live (elaborated o) k → Σ Pos λ k′ → Nth (VE o) i k′ a × Live (events o) k′
    erase-x nx _ with T.nth-down nx
    ... | q , refl , n = Er.values-ut n

    erase-e : ∀ {i k′ a} → Nth (VE o) i k′ a → Live (events o) k′ → Σ Pos λ k → Nth (VX o) i k a × Live (elaborated o) k
    erase-e ne le with Er.values-tu ne le
    ... | q , n , lq with row n
    ...   | _ , sq = T.shift q , T.nth-up n , T.live-up sq lq

    erase-rank : ∀ {i k k′ a b n} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Rank (elaborated o) k n → Rank (events o) k′ n
    erase-rank nx _ ne le r with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = Er.rank-v n (image n ne) (T.rank-down sq r)

    erase-over : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Over valuesOf (elaborated o) (just k) ⇔ Over [_] (events o) (just k′)
    erase-over nx _ ne le with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = mk⇔ (λ ov → to (core-over n ne) (to (T.over-same sq) ov)) (λ ov → from (T.over-same sq) (from (core-over n ne) ov))

    erase-left : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Left valuesOf (elaborated o) k → Left [_] (events o) k′
    erase-left nx _ ne le lf with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = Er.left-ut (image n ne) (plain-row ne) (T.left-down sq lf)

    erase-end : (Σ Pos λ c → elaborated o c end × Live (elaborated o) c) ⇔ (Σ Pos λ c′ → events o c′ end × Live (events o) c′)
    erase-end = mk⇔ (λ e → to Er.ends (to T.end-same e)) (λ e → from T.end-same (from Er.ends e))
