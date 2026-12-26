{-# OPTIONS --safe --guardedness #-}

-- THE ERASURE, over the one record of the two programs' tables: the
-- program's elaboration where the top subscribes it
-- (`simultaneous.TableRel.rel`), read as an attribution at each
-- approximant (`simultaneous.RootErasure.Erased`).  What the top adds is
-- read off its rows (`simultaneous.CoreRows`).
module simultaneous.TableErasure where

open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Product using (_,_; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Relation.Nullary using (¬_)

open import denotation.Position using (root; _≟ᵖ_; ix)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (enter; approx)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.InstEmit using (valuesOf)
open import simultaneous.SObs using (SObs; plain; lone; module Elaborate)
open import simultaneous.Attribution using (Every; One; Reads)
open import simultaneous.Attributed using (Attribution)
open import simultaneous.TableCorr using (Corr; Rel; module Rel; keys; in-keys; rel-put-pull) renaming (Every to Everyᶜ)
open import simultaneous.TablePos using (framed; inst-ˡ)
open import simultaneous.TableDen using (none; Maps)
open import simultaneous.TableFair using (seated; mkClears; fair-ord; module BdFair)
open import simultaneous.TableEnv using (Out; Heard; envR; module RestAt; module SameBd)
open import simultaneous.HorizonCorr using (module Inter)
open import simultaneous.RootErasure using (module Erased)
open import simultaneous.TableRel using (rel)
open import simultaneous.TableTop using (Top; topOf; core₀)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab)

-- THE CUTS CORRESPOND at every depth, read off the program's
-- elaboration.
top : ∀ n {A : Set} (o : SObs [] A) → Top n (plain o) (elab (λ i → i) (plain o)) core₀
top n o = from-out (rel n o (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) (envR (λ ()) none none (λ ()) (λ ()) (λ ()) (λ _ ()) (λ ()) (λ ()) (λ ())) root core₀
                               ((tt , λ { (_ , ()) }) , tt) ((tt , λ { (_ , ()) }) , tt) {Everyᶜ} (λ ()) (λ _ → framed refl refl , (λ ()) , seated (mkClears (λ _ ()) (λ ())) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ()) (λ ())))
  where
    P = plain o

    -- No hot in scope, nothing heard.
    from-out : ∀ {Ψ : Maps []} {p*} → Out n P (λ _ → []) (λ _ → tt) (λ i → i) (λ _ → []) (λ _ → tt) Ψ Everyᶜ none none root p* → Top n P (elab (λ i → i) P) p*
    from-out O = topOf (Out.rel O) (λ {N} {m} h → nowhere {N} {m} (Out.hears O h)) (SameBd.to (Out.bd-pin O)) (SameBd.to (Out.bd-pin* O)) (λ {N} → partner {N})
      where
        nowhere : ∀ {N m} → ¬ Heard {Γ = []} {[]} (λ i → i) (λ _ → []) N m
        nowhere (() , _)

        partner : ∀ {N b g} → Rel.Bd (Out.rel O) N b g → _
        partner {N} bd with Inter.BCorrX.to (RestAt.bcorr-env (Out.rest O) N) bd
        ... | b* , g* , bd* , btw , _ , (_ , fair) , _ = b* , g* , bd* , λ {k} o →
          proj₂ (btw o) , λ ie →
            let (_ , i , _) = fair-ord (BdFair.below fair o (ix 0) [] (ix 0) [])
            in trans (Equivalence.from i (trans ie (sym (inst-ˡ (Rel.φ (Out.rel O) N k) (ix 0 ∷ []))))) (inst-ˡ k (ix 0 ∷ []))

erasingᵀ : ∀ n {A : Set} (o : SObs [] A)
         → Attribution Every (One valuesOf) (Reads valuesOf) (enter (approx n (plain o) []) root) (enter (approx n (elab (λ i → i) (plain o)) []) core₀) root root
erasingᵀ n o = Erased.erasing n (plain o) (elab (λ i → i) (plain o)) (top n o)
