{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE OF THE WHOLE ELABORATED PROGRAM: the core carries the plain
-- run (`simultaneous.Approximants`), and the top's plumbing keeps what
-- the core shows (`simultaneous.CoreRows`), so the i-th value of the one
-- is the i-th of the other, at one rank, its instant over together.
module simultaneous.CoreErase where

open import Data.List using ([]; [_])
open import Data.Maybe using (just)
open import Data.Product using (Σ; _×_; _,_)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import denotation.EmissionSet using (end; EmissionSet; module Values)
open import denotation.Position using (Pos)
open import simultaneous.Approximants using (VE; core-x; core-e; core-rank; core-over; core-left; core-end)
open import simultaneous.Attribution using (Live; V)
open import simultaneous.CoreRows using (module Rows)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Relations using (Rank; Over; Left; elaborated; events)
open import simultaneous.SObs using (SObs)
open import simultaneous.TopRows using (core-of; core-wrap; core-begin)

open Values using (Nth)
open Equivalence using (to; from)

-- An elaborated program's values.
VX : ∀ {A} → SObs [] A → EmissionSet A
VX o = V valuesOf (elaborated o)

module _ {A : Set} (o : SObs [] A) where
  private
    module T = Rows (core-of o) (core-wrap o) (core-begin o)

    -- The core's row of a value of its.
    row : ∀ {i q a} → Nth T.VS i q a → _
    row n = T.v-row (T.NS.nth-val n)

  opaque
    erase-x : ∀ {i k a} → Nth (VX o) i k a → Live (elaborated o) k → Σ Pos λ k′ → Nth (VE o) i k′ a × Live (events o) k′
    erase-x nx _ with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = core-x o n (T.live-value sq)

    erase-e : ∀ {i k′ a} → Nth (VE o) i k′ a → Live (events o) k′ → Σ Pos λ k → Nth (VX o) i k a × Live (elaborated o) k
    erase-e ne le with core-e o ne le
    ... | q , n , lq with row n
    ...   | _ , sq = T.shift q , T.nth-up n , T.live-up sq lq

    erase-rank : ∀ {i k k′ a b n} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Rank (elaborated o) k n → Rank (events o) k′ n
    erase-rank nx _ ne le r with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = core-rank o n (T.live-value sq) ne le (T.rank-down sq r)

    erase-over : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Over valuesOf (elaborated o) (just k) ⇔ Over [_] (events o) (just k′)
    erase-over nx _ ne le with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = mk⇔ (λ ov → to (core-over o n (T.live-value sq) ne le) (to (T.over-same sq) ov))
                         (λ ov → from (T.over-same sq) (from (core-over o n (T.live-value sq) ne le) ov))

    erase-left : ∀ {i k k′ a b} → Nth (VX o) i k a → Live (elaborated o) k → Nth (VE o) i k′ b → Live (events o) k′
               → Left valuesOf (elaborated o) k → Left [_] (events o) k′
    erase-left nx _ ne le lf with T.nth-down nx
    ... | q , refl , n with row n
    ...   | _ , sq = core-left o n (T.live-value sq) ne le (T.left-down sq lf)

    erase-end : (Σ Pos λ c → elaborated o c end × Live (elaborated o) c) ⇔ (Σ Pos λ c′ → events o c′ end × Live (events o) c′)
    erase-end = mk⇔ (λ e → to (core-end o) (to T.end-same e)) (λ e → from T.end-same (from (core-end o) e))
