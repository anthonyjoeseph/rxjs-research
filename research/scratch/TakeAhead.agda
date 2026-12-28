{-# OPTIONS --safe --guardedness #-}

-- A TAKE HANDS ON THE ONE FACT THE TERMINATION ARGUMENT READS.  Where
-- every settled row of the child is imaged before each of the child's
-- elaborated hangs (`LeafSim.Terminates.Ahead`), every settled row of the
-- take is imaged before each hang the elaborated take keeps
-- (`take-ahead`).
--
-- A settled row of the take is its child's, settled there since no deeper
-- cut fails before it (`TakePair.Unfailed`), or lies under the first
-- failing value, settled there likewise, whose image is the shallower
-- cut's row and so not over a hang.  No plain hang is paired with an
-- elaborated one, no failure is carried across the two sides, and no
-- placement is read.
module scratch.TakeAhead where

open import Data.Bool using (Bool)
open import Data.List using ([]; [_])
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; _≟ᵖ_; root; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-refl; upto)
import quickcheck.Tabled as Tb
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Horizon using (Tag; module Cuts; past-child)
open import simultaneous.HorizonCorr using (Own)
open import simultaneous.TableCorr using (Rel; OkAt; Stable; off*)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableTake using (module TakeTab; module TakeRows)
open import scratch.LeafSim using (module Terminates)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

module TakeAhead {A : Set} (i : Bool) (q : A → Bool) {P : ℕ → Maybe (Tb.Listed A)} {Q : ℕ → Maybe (Tb.Listed (IE A))} {H H* : ℕ → Pos → Tag → Set} {s s* : Pos} {Sp}
  (R : Rel Sp P Q H H* s s*) {N N′ : ℕ} (le : N ≤ N′) ⦃ o₀ : OkAt Sp N ⦄ ⦃ o₁ : OkAt Sp N′ ⦄ where

  open TakeRows i q R
  open TakeTab i q R using (module TB; module TB*; module Fp; module K)
  module L = Terminates R le

  -- The take's own fact, at a position.
  Ahead′ : Pos → Set
  Ahead′ b* = ∀ {k e} → TR (P′ N′) k e → Unpinned e → ¬ K₀.Late′ N′ k → TB.Clear′ N k → φ′ N′ k ≺ b*

  take-ahead : (∀ {b* g*} → R.Bd* N b* g* → L.Ahead b*) → ∀ {b* g*} → TB*.Bd′ N b* g* → Ahead′ b*
  take-ahead ah {b*} (bd* , _) {k} x′ un nl′ cl with K₀.O.kind N′ (from x′) un
  ... | K₀.O.kept xk′ nF′ _ =
    let (_ , clc) = Fp.unfailed {N} {N′} {k} le cl nF′
        xk = proj₂ (upto (Cuts.Bounded.fwd R.bounded {N} {k} clc le) (≼-refl {k})) xk′
    in subst (_≺ b*) (sym (old N′ xk′)) (ah bd* xk xk′ un (K₀.nl-kept N′ xk′ nl′) clc)
  ... | K₀.O.made {o} {a} xo′ nk nFo′ (l , refl , m) =
    let (_ , clo) = Fp.unfailed {N} {N′} {o} le (λ {b} bd → ≺-trans {o} {o ⊕ [ l ]} {b} (≺-ext o []) (cl bd)) nFo′
        xo  = proj₂ (upto (Cuts.Bounded.fwd R.bounded {N} {o} clo le) (≼-refl {o})) xo′
        nlo = K.nl-out N′ xo′
        (xo₀ , nl₀ , eq) = Stable.pull R.stable le xo′ tt nlo (λ bd → ah bd xo xo′ tt nlo clo)
    in subst (_≺ b*) (sym (new N′ xo′ nk (Tp.made-lab m)))
         (past-child l (ah bd* xo xo′ tt nlo clo) (subst (λ w → ¬ w ⊑′ b*) eq (off* R {N} (out a , xo₀ , tt , nl₀) bd*)))
    where open import denotation.Laws.Worlds using () renaming (_⊑_ to _⊑′_)
