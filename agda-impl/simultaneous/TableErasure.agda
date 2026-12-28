{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE, over the one record of the two programs' tables: the
-- program's elaboration where the top subscribes it
-- (`simultaneous.TableRel.rel`), carrying the plain run
-- (`simultaneous.RootErasure.Erased`).  What the top adds is read off its
-- rows (`simultaneous.CoreRows`).
module simultaneous.TableErasure where

open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (enter; ⟦_⟧)
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Attribution using (Every; One; Reads)
open import simultaneous.Attributed using (Attribution)
open import simultaneous.Overrun using (FiniteInstants)
open import simultaneous.TableCold using (link-tick)
open import simultaneous.TableCorr using (every) renaming (Every to Everyᶜ)
open import simultaneous.TablePos using (framed)
open import simultaneous.TableDen using (none; Maps)
open import simultaneous.TableFair using (seated; mkClears)
open import simultaneous.TableEnv using (Out; Heard; envR; module RestAt)
open import simultaneous.RootErasure using (module Erased)
open import simultaneous.TableRel using (rel)
open import simultaneous.TableTop using (Top; topOf; core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)

-- THE CUTS CORRESPOND at every depth, read off the program's
-- elaboration.
top : ∀ n {A : Set} (o : SObs [] A) → Top n (plain o) (elab (λ i → i) (plain o)) core₀
top n o = from-out (rel n o (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) (envR (λ ()) none none (λ ()) (λ ()) (λ _ ())) root core₀
                               ((tt , λ { (_ , ()) }) , tt) ((tt , λ { (_ , ()) }) , tt) {Everyᶜ} (λ ()) (λ _ → framed refl refl , (λ ()) , seated (mkClears (λ _ ()) (λ ())) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())))
  where
    P = plain o

    -- No hot in scope, nothing heard.
    from-out : ∀ {Ψ : Maps []} {p*} → Out n P (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) Ψ Everyᶜ none none root p* → Top n P (elab (λ i → i) P) p*
    from-out O = topOf (Out.rel O) (λ {N} {m} h → nowhere {N} {m} (Out.hears O h)) λ {N} x un nl → link-tick (RestAt.linked (Out.rest O) N ⦃ every ⦄ x un nl)
      where
        nowhere : ∀ {N m} → ¬ Heard {Γ = []} {[]} (λ i → i) (λ _ → []) N m
        nowhere (() , _)

-- THE ELABORATION CARRIES THE PLAIN RUN, where every instant is finite:
-- each unpinned plain row at or before the end is carried by the
-- elaborated row elaborating it, a value by its value and the end by the
-- end, in order, instant for instant.  The elaboration adds no instant
-- and holds no value; switch, exhaust and the bounded queue are the real
-- cases.
--
-- REFUTED: e10449e the ranks agreeing, with a rank counting only instants
--   holding rows: a run with no row in the subscribe frame ranks its
--   values one below its elaboration, whose subscribed mark lies there.
-- DEAD ROUTE: carrying every row, past the ends too.  A connect whose
--   body ends at once puts its source's burst pins past its end in the
--   subscribe frame, and the elaboration's end is that frame's last row:
--   no elaborated row lies past it to carry them in order.
-- DEAD ROUTE: carrying the pins in order.  Concat's elaboration
--   subscribes a queued lane under its own readers, so a pin of a later
--   lane's subscribe can fall past a value the plain run puts after it:
--   no elaborated row carries it in order.  A pin is carried only into
--   its instant, which is all a rank or an exit reads of it.
erasing : ∀ {A : Set} (o : SObs [] A) → FiniteInstants (plain o)
        → Attribution Every (One valuesOf) (Reads valuesOf) (enter (⟦ plain o ⟧ []) root) (enter (⟦ elab (λ i → i) (plain o) ⟧ []) core₀) root root
erasing o fin = Erased.erasing (plain o) (elab (λ i → i) (plain o)) fin (λ n → top n o)
