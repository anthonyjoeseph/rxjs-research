{-# OPTIONS --safe --guardedness #-}

-- A MACHINE READ: what `machine` shows is a list function of its source's
-- values (`machine-read`), and it completes with its source
-- (`machine-finishes`).  Every operator with a state and a list out is one.
module composite.proof.common.Machine where

open import Data.List using (List; []; _∷_; _++_)
import Data.List as L
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Sum as Sum
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst)

open import denotation.EmissionSet using (out; skip; end; pin; EmissionSet)
open import denotation.Read using (Run; []; _∷_)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Layers using (run-past-end; prefix-end; prefix-values; laneRows)
open import library.Stamps using (Met; values; Ends)
open import library.Programs using (steady; events; Unbatched)
open import library.LaidOut using (from; onto)
open import composite.implementation.Operators using (machine)
open import library.Runs using (Finishes)
open import library.PrefixRows using (machineRows; lane-values)
open import library.Stepped using (stepped; lane-ends)
open import composite.proof.common.Layout using (spread-laid)
open import library.LaidOut using (Laid; laid-∘; scan-laid; eachRows-pre)

machine-laid : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched steady [] A) → Laid s (machine f z s) (machineRows f (z , []))
machine-laid f z s = laid-∘ (eachRows-pre proj₂) (scan-laid _ _ s) (spread-laid proj₂ _)

module _ {S A B : Set} (f : S → A → S × List B) where

  machine-values : ∀ {t : EmissionSet A} {c rx} z l → Run t c rx → values (machineRows f (z , l) rx) ≡ stepped f z (values rx)
  machine-values z l []                      = refl
  machine-values z l (_∷_ {q = q} {e = out a} {rs} _ run) =
    trans (lane-values q 0 (proj₂ (f z a)) (machineRows f (f z a) rs)) (cong (proj₂ (f z a) ++_) (machine-values (proj₁ (f z a)) (proj₂ (f z a)) run))
  machine-values z l (_∷_ {e = skip} _ run)  = machine-values z l run
  machine-values z l (_∷_ {e = pin _} _ run) = machine-values z l run
  machine-values z l (_∷_ {e = end} (((x , _) , _) , _) run) with run-past-end x run
  ... | refl = refl

  machine-ends : ∀ st rx → Ends (machineRows f st rx) → Ends rx
  machine-ends (z , l) ((q , out a) ∷ rx) e = there (machine-ends (f z a) rx (lane-ends q 0 (proj₂ (f z a)) e))
  machine-ends st      ((q , end) ∷ rx)   _ = here refl
  machine-ends st      ((q , skip) ∷ rx)  e = there (machine-ends st rx e)
  machine-ends st      ((q , pin _) ∷ rx) e = there (machine-ends st rx e)

  machine-read : ∀ z (s : Unbatched steady [] A) {rs} → Met (events (machine f z s)) rs
    → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (stepped f z (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped f z (values rx))
  machine-read z s {rs} m = laid (from (machine-laid f z s) m)
    where
      laid : (Σ _ λ rx → Met (events s) rx × Prefix _≡_ rs (machineRows f (z , []) rx))
           → Σ _ λ rx → Met (events s) rx × Prefix _≡_ (values rs) (stepped f z (values rx)) × (Ends rs → Ends rx × values rs ≡ stepped f z (values rx))
      laid (rx , mx , p) = rx , mx , subst (Prefix _≡_ (values rs)) (machine-values z [] mx) (prefix-values p) , ended
        where
          ended : Ends rs → Ends rx × values rs ≡ stepped f z (values rx)
          ended e = machine-ends _ rx (subst Ends eq e) , trans (cong values eq) (machine-values z [] mx)
            where eq = prefix-end (onto (machine-laid f z s) mx) p e

machine-finishes : ∀ {S A B} (f : S → A → S × List B) z (s : Unbatched steady [] A) {vs} → Finishes s vs → Finishes (machine f z s) (stepped f z vs)
machine-finishes f z s (rs , m , e , refl) = _ , onto (machine-laid f z s) m , ended (z , []) rs e , machine-values f z [] m
  where
    past : ∀ {B : Set} q i (ys : List B) {rs} → Ends rs → Ends (laneRows q i ys ++ rs)
    past q i []       e = e
    past q i (_ ∷ ys) e = there (past q (suc i) ys e)

    ended : ∀ st rx → Ends rx → Ends (machineRows f st rx)
    ended (z , l) ((q , out a) ∷ rx) (there e)  = past q 0 (proj₂ (f z a)) (ended (f z a) rx e)
    ended st      ((q , end) ∷ rx)   _          = here refl
    ended st      ((q , skip) ∷ rx)  (there e)  = ended st rx e
    ended st      ((q , pin _) ∷ rx) (there e)  = ended st rx e
