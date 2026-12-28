{-# OPTIONS --safe --guardedness #-}

-- THE OUTER'S ROWS THE SCAN'S SOURCE MEETS ARE A RUN OF THE OUTER
-- (`simultaneous.BranchSplit`): the outer is read by its hot, its value
-- through `opening`, then tagged.
module simultaneous.OuterSplit where

open import denotation.Laws.Instants using (Finite)
open import simultaneous.CutEnv using (mev; map-row; fin-hot; fin-map)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Empty using (⊥)
open import Data.Bool using (Bool; true; false)
open import Data.List using ([]; _∷_; [_])
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; sub; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; ended; EmissionSet; Den; hot; enter; _≺_; module Op)
open import denotation.Laws.Worlds using (Lawful)
open import simultaneous.SObs using (lone; module Elaborate; Branch; outerB)
open import simultaneous.FlatLanes using (Tg)
open import simultaneous.BranchSplit using (SrcOf; OwnOf; K; kout; kskip; kend; module BranchSplit)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Input; opening; count)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; over; stop; outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed)

-- The outer's row, as the source tags it.
Ou : ∀ {B} → IE B → Maybe (Input B)
Ou x = Tg outerB x

-- An outer row counts as its opening does: a value opens no route.
count-open : ∀ {A B} c (x : IE A) → count c (opening {A} {B} x) ≡ count c x
count-open c        (instEmit (value _) _)        = refl
count-open (cm , _) (instEmit (mark begin) n)     with does (n ≟ᵖ cm)
... | true  = refl
... | false = refl
count-open c        (instEmit (mark over) _)       = refl
count-open c        (instEmit (mark stop) _)       = refl
count-open c        (instEmit (mark outerOpen) _)  = refl
count-open c        (instEmit (mark outerClose) _) = refl
count-open c        (instEmit (mark laneStart) _)  = refl
count-open c        (instEmit (mark (laneDone _)) _)   = refl
count-open c        (instEmit (mark burstEnd) _)   = refl
count-open c        (instEmit (mark outerDone) _)  = refl
count-open c        (instEmit (mark subscribed) _) = refl
count-open c        (instEmit (mark completed) _)  = refl

module OuterSplit {A B : Set} (σ : EmissionSet (IE A)) (Lσ : Lawful σ) (P : Pos)
                  (F C : Bool → Den (Maybe (Input B))) (G : Branch → Den (Maybe (Input B)))
                  (eqF : F false ≡ Op.flatMap (mergeᶠ (just 1)) C (Op.of (true ∷ false ∷ [])))
                  (eqC : C true ≡ Op.flatMap (mergeᶠ nothing) G (Op.of OwnOf))
                  (eqG : G outerB ≡ Op.map Ou (Op.map (opening {A} {B}) (hot σ)))
                  (noF : ∀ {s k x} → enter (F true) s k (out (Ou x)) → ⊥)
                  (noC : ∀ {s k x} → enter (C false) s k (out (Ou x)) → ⊥)
                  (noG : ∀ {b s k x} → enter (G b) s k (out (Ou x)) → b ≡ outerB)
                  (funcM : ∀ {y e e′} → SrcOf F P y e → SrcOf F P y e′ → e ≡ e′)
                  (past : ∀ zs {k e} → σ k e → (P ⊕ zs) ≺ k) where
  open BranchSplit σ Lσ P outerB (opening {A} {B}) F C G (Op.map Ou (Op.map (opening {A} {B}) (hot σ))) eqF eqC eqG noF noC noG funcM past public

  open Up (s-map Ou {d = Op.map (opening {A} {B}) (hot σ)} (s-map (opening {A} {B}) {d = hot σ} s-hot)) public

  dpast : ∀ {k e} → T1 k e → J ≺ k
  dpast = map-past Ou {d = Op.map (opening {A} {B}) (hot σ)} (map-past (opening {A} {B}) {d = hot σ} hot-past)

  private
    top : ∀ {e₀} → K0 e₀ → K outerB (mev Ou (mev (opening {A} {B}) e₀))
    top (k0out x) = kout (opening x)
    top k0skip    = kskip
    top k0end     = kend

  private
    lift : Finite σ → ∀ {y e} → enter (hot σ) J y e → T1 y (mev Ou (mev (opening {A} {B}) e))
    lift F x = map-row Ou (Op.map (opening {A} {B}) (hot σ)) J (fin-map (opening {A} {B}) (hot σ) J F₀) (map-row (opening {A} {B}) (hot σ) J F₀ x)
      where F₀ = fin-hot J F

  -- A finite outer's row as its reader shows it, opened and tagged.
  dshow : Finite σ → ∀ {y e} → σ y e → Σ _ λ e₁ → T1 (y ⊕ [ sub J ]) e₁ × K outerB e₁ × (∀ {x} → e ≡ out x → e₁ ≡ out (g x))
  dshow F ry with rj ry
  ... | e₀ , r0 , k0 , o0 =
    mev Ou (mev (opening {A} {B}) e₀) , lift F (t0-of F r0) , top k0 , λ {_} eq → cong (λ z → mev Ou (mev (opening {A} {B}) z)) (o0 eq)

  -- The outer's end as its reader shows it.
  dend : Finite σ → ∀ {y} → σ y end → T1 (y ⊕ [ sub J ]) end
  dend F ry = lift F (t0-of F (ended ry (pastJ ry)))
