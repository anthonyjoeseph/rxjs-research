{-# OPTIONS --safe --guardedness #-}

-- A SHARE OVERRUNS WHERE ITS CHILD DOES (`share-over`).  The elaboration
-- shares a child through a connect whose source is a concat: a blocker,
-- then the child, queued where the blocker ends.  Everything but the
-- child is plumbing that never overruns, so an overrun of the shared
-- connect's source is the child's, at the one place it is subscribed.
module simultaneous.ShareOver where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; _+_; s≤s)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)

open import Tree using (Obs; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; at-out; on-out; _≺_; module Op; module Values; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (row-is)
open import quickcheck.Tabled using (Table; proper)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (tr-in; tr-out; laneD)
open import simultaneous.TableDen using (DenOf; Admits; den-ex)
open import simultaneous.LaneEndSched using (module Share)
open import simultaneous.Overrun using (Over; source; body; outer; lane)
open import simultaneous.OverStill using (Still; still)
open import simultaneous.Budget using (defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (blockˢ; shareˢ)

module ShareOver {Θ : List Set} {B : Set} n (F : Bool → Obs Timeline (⊤ ∷ Θ) B) (fb : F true ≡ blockˢ)
  {ρ : All Table Θ} (D : DenOf ρ) (c : Pos) (ac : Admits D c) where

  private
    module SS = Share n F fb D c ac

    K : ℕ
    K = 3 + leaves n

    O : EmissionSet Bool
    O = TR (listC K (defers n) (of (true ∷ false ∷ [])) SS.ℓ₁ SS.S)

    module Bq = Bounded 1 (laneD K (defers n) F SS.ℓ₁) O
    open Nths O using (nth-val; nth-inj)

    S0 S1 : Pos
    S0 = SS.S ⊕ [ ix 0 ]
    S1 = SS.S ⊕ [ ix 1 ]

    of-is : capprox K (defers n) (of (true ∷ false ∷ [])) SS.ρ₁ ≡ Op.of (true ∷ false ∷ [])
    of-is = capprox-is K (defers n) (of (true ∷ false ∷ [])) SS.ρ₁

    opaque
      o-in : ∀ {k e} → O k e → SS.Os k e
      o-in x = row-is of-is (tr-in K (defers n) (of (true ∷ false ∷ [])) (den-ex SS.D₁) SS.S x)

      cut-in : ∀ {k e} → SS.Os k e → O k e
      cut-in x = tr-out K (defers n) (of (true ∷ false ∷ [])) (den-ex SS.D₁) SS.S (row-is (sym of-is) x)

    os-val : ∀ {q a} → SS.Os q (out a) → (q ≡ S0 × a ≡ true) ⊎ (q ≡ S1 × a ≡ false)
    os-val (at-out , _)                 = inj₁ (refl , refl)
    os-val (on-out at-out , _)          = inj₂ (refl , refl)
    os-val (on-out (on-out ()) , _)

    -- The two values, first and second.
    nC₀ : Values.Nth O 0 S0 true
    nC₀ = Values.first (cut-in SS.os₀) λ x → SS.os-min (o-in x)

    nC₁ : Values.Nth O 1 S1 false
    nC₁ = Values.next nC₀ (cut-in SS.os₁) SS.S01 λ x lt → SS.os-nx (o-in x) lt

    -- The blocker ends at one place only.
    e₀-uniq : ∀ {c′} → Bq.Ends 0 [] c′ → c′ ≡ SS.T′
    e₀-uniq (q , a , _ , Values.first x mn , Bq.room _ , ((xe , _) , _)) with os-val (o-in x)
    ... | inj₁ (refl , refl) = end-uniq SS.Iblk (tr-in K (defers n) (F true) (den-ex SS.D₁) SS.bq xe) SS.blk-end
    ... | inj₂ (refl , refl) = ⊥-elim (≺-irrefl {S0} (≺-≼-≺ {S0} {S1} {S0} SS.S01 (mn (cut-in SS.os₀))))
    e₀-uniq (_ , _ , _ , _ , Bq.freed () _ , _)
    e₀-uniq (_ , _ , _ , _ , Bq.queued () _ _ _ _ , _)

    -- The child is subscribed there only.
    sub-at : ∀ {i q s′} → Bq.Sub i q s′ false → s′ ≡ SS.Xp
    sub-at (nq , st) with os-val (o-in (nth-val nq))
    ... | inj₁ (_ , ())
    ... | inj₂ (refl , refl) with nth-inj nq nC₁
    ...   | refl with st
    ...     | Bq.room (s≤s ())
    ...     | Bq.freed _ (inj₁ (c′ , ec , lt)) = ⊥-elim (≺-irrefl {SS.T′} (≺-trans {SS.T′} {S1} {SS.T′} (subst (_≺ S1) (e₀-uniq ec) lt) SS.S1-T))
    ...     | Bq.freed _ (inj₂ ())
    ...     | Bq.queued _ _ (inj₁ (c′ , ec , refl)) _ _ = cong (_⊕ [ ix 1 ]) (e₀-uniq ec)
    ...     | Bq.queued _ _ (inj₂ ()) _ _

    blk-still : Still (F true)
    blk-still = subst Still (sym fb) (tt , λ _ → tt)

    -- The concat's.
    concat-over : ∀ {b} → Over K (defers n) SS.Sh SS.ℓ₁ SS.S b → Over K (defers n) (F false) SS.ℓ₁ SS.Xp b
    concat-over (outer ())
    concat-over (lane {a = true} {s = q} _ v)     = ⊥-elim (still K (defers n) (F true) SS.ℓ₁ q blk-still v)
    concat-over {b} (lane {a = false} (i , sb) v) = subst (λ z → Over K (defers n) (F false) SS.ℓ₁ z b) (sub-at sb) v

  -- THE SHARE'S: the child's, or its body's, reading the child.
  share-over : ∀ {Y} (g : Obs Timeline (B ∷ ⊤ ∷ Θ) Y) {b} → Over K (defers n) (shareˢ F g) ρ c b
             → Over K (defers n) (F false) SS.ℓ₁ SS.Xp b
             ⊎ Over K (defers n) g (proper (listC K (defers n) SS.Sh SS.ℓ₁ SS.S) ∷ SS.ℓ₁) ((c ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) b
  share-over g (source ())
  share-over g (body (source w)) = inj₁ (concat-over w)
  share-over g (body (body w))   = inj₂ w
