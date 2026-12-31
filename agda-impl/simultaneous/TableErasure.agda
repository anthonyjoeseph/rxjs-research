{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE, over the one record of the two programs' tables: the
-- program and its elaboration (`simultaneous.TableRel.rel`), read as an
-- attribution at each approximant (`simultaneous.RootErasure.Erased`).
module simultaneous.TableErasure where

open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Product using (_,_; proj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.Position using (root; ix)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (enter; approx)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.Relations using (core)
open import simultaneous.SObs using (Unbatched; plain; module Elaborate)
open import simultaneous.Attribution using (Every; One; Reads)
open import simultaneous.Attributed using (Attribution)
open import simultaneous.TableCorr using (Rel; module Rel) renaming (Every to Everyᶜ)
open import simultaneous.TablePos using (framed; inst-ˡ)
open import simultaneous.TableDen using (none; Maps)
open import simultaneous.TableFair using (seated; mkClears; fair-ord; module BdFair)
open import simultaneous.TableEnv using (Out; Heard; envR; module RestAt)
open import simultaneous.HorizonCorr using (module Inter)
open import simultaneous.RootErasure using (module Erased)
open import simultaneous.TableRel using (rel)
open import simultaneous.TableTop using (Top; topOf)

open Elaborate {C = Timeline} ending using (IE; elab)

-- THE CUTS CORRESPOND at every depth, read off the program's
-- elaboration.
top : ∀ n {A : Set} (o : Unbatched [] A) → Top n (plain o) (elab (λ i → i) (plain o))
top n o = from-out (rel n o (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) (envR (λ ()) none none (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())) root core
                               ((tt , λ { (_ , ()) }) , tt) ((tt , λ { (_ , ()) }) , tt) {Everyᶜ} (λ ()) (λ _ → framed refl refl , (λ ()) , seated (mkClears (λ _ ()) (λ ())) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())))
  where
    P = plain o

    -- No hot in scope, nothing heard.
    from-out : ∀ {Ψ : Maps []} → Out n P (elab (λ i → i) P) (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) Ψ Everyᶜ none none root core → Top n P (elab (λ i → i) P)
    from-out O = topOf (Out.rel O) (λ {N} {m} h → nowhere {N} {m} (Out.hears O h)) (λ {N} → partner {N})
      where
        nowhere : ∀ {N m} → ¬ Heard {Γ = []} {[]} (λ i → i) (λ _ → []) N m
        nowhere (() , _)

        partner : ∀ {N b g} → Rel.Bd (Out.rel O) N b g → _
        partner {N} bd with Inter.BCorrX.to (RestAt.bcorr-env (Out.rest O) N) bd
        ... | b* , g* , bd* , btw , _ , (_ , fair) , _ = b* , g* , bd* , λ {k} o →
          proj₂ (btw o) , λ ie →
            let (_ , i , _) = fair-ord (BdFair.below fair o (ix 0) [] (ix 0) [])
            in trans (Equivalence.from i (trans ie (sym (inst-ˡ (Rel.φ (Out.rel O) N k) (ix 0 ∷ []))))) (inst-ˡ k (ix 0 ∷ []))

erasingᵀ : ∀ n {A : Set} (o : Unbatched [] A)
         → Attribution Every (One valuesOf) (Reads valuesOf) (enter (approx n (plain o) []) root) (enter (approx n (elab (λ i → i) (plain o)) []) core) root root
erasingᵀ n o = Erased.erasing n (plain o) (elab (λ i → i) (plain o)) (top n o)
