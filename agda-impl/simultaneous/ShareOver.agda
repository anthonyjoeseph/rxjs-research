{-# OPTIONS --safe --guardedness #-}

-- A SHARE OVERRUNS WHERE ITS CHILD DOES (`share-over`).  The elaboration
-- shares a child through a connect whose source is a concat: a blocker,
-- then the child, queued where the blocker ends.  Everything but the
-- child is plumbing that never overruns, so an overrun of the shared
-- connect's source is the child's, at the one place it is subscribed.
module simultaneous.ShareOver where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of; empty; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; out; end; at-out; on-out; enter; _≺_; module Op; module Values; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (row-is)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (tr-in; tr-out; laneD)
open import simultaneous.TableDen using (DenOf; Admits; den-ex)
open import simultaneous.LaneEndSched using (module Share)
open import simultaneous.Overrun using (Over; source; body; outer; lane)
open import simultaneous.OverStill using (Still; still)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (blockˢ; shareˢ)

module ShareOver {Θ : List Set} {B : Set} n (F : Bool → Obs Timeline (⊤ ∷ Θ) B) (fb : F true ≡ blockˢ)
  {ρ : ℕ → All Tb.Listed Θ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (c : Pos) (ac : Admits D c) (N : ℕ) where

  private
    module SS = Share n F fb u D c ac N

    K : ℕ
    K = 3 + N

    O : EmissionSet Bool
    O = TR (listC K n (of (true ∷ false ∷ [])) (SS.ℓ₁ N) SS.S)

    module Bq = Bounded 1 (laneD K n F (SS.ℓ₁ N)) O
    open Nths O using (nth-val; nth-inj)

    S0 S1 : Pos
    S0 = SS.S ⊕ [ ix 0 ]
    S1 = SS.S ⊕ [ ix 1 ]

    of-is : capprox K n (of (true ∷ false ∷ [])) SS.ρ₁ ≡ Op.of (true ∷ false ∷ [])
    of-is = capprox-is K n (of (true ∷ false ∷ [])) SS.ρ₁

    opaque
      o-in : ∀ {k e} → O k e → SS.Os k e
      o-in x = row-is of-is (tr-in K n (of (true ∷ false ∷ [])) (den-ex SS.D₁ N) (SS.u₁ N) SS.S x)

      cut-in : ∀ {k e} → SS.Os k e → O k e
      cut-in x = tr-out K n (of (true ∷ false ∷ [])) (den-ex SS.D₁ N) (SS.u₁ N) SS.S (row-is (sym of-is) x)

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
    ... | inj₁ (refl , refl) = end-uniq SS.Iblk (tr-in K n (F true) (den-ex SS.D₁ N) (SS.u₁ N) SS.bq xe) SS.blk-end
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
    concat-over : ∀ {b} → Over K n SS.Sh (SS.ℓ₁ N) SS.S b → Over K n (F false) (SS.ℓ₁ N) SS.Xp b
    concat-over (outer ())
    concat-over (lane {a = true} {s = q} _ v)     = ⊥-elim (still K n (F true) (SS.ℓ₁ N) q (s≤s (s≤s (s≤s z≤n))) blk-still v)
    concat-over {b} (lane {a = false} (i , sb) v) = subst (λ z → Over K n (F false) (SS.ℓ₁ N) z b) (sub-at sb) v

    -- A listing is the one its totality finds.
    the : ∀ {X : Set} {m : Maybe X} {l l′ : X} → m ≡ just l → m ≡ just l′ → l′ ≡ l
    the e e′ = just-injective (trans (sym e′) e)

  -- THE SHARE'S: the child's, or its body's, reading the child.
  share-over : ∀ {Y} (g : Obs Timeline (B ∷ ⊤ ∷ Θ) Y) {b} → Over K n (shareˢ F g) (ρ N) c b
             → Over K n (F false) (SS.ℓ₁ N) SS.Xp b
             ⊎ Over K n g (hotOf (proj₁ (listC-ok K n SS.Sh (SS.u₁ N) SS.S)) ∷ SS.ℓ₁ N) ((c ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) b
  share-over g (source ())
  share-over g {b} (body eq v) with the eq (proj₁ (proj₂ (listC-ok K n (empty {A = ⊤}) (u N) SS.L₁)))
  ... | refl = inner v
    where
      inner : Over K n (connect SS.Sh g) (SS.ℓ₁ N) (c ⊕ [ ix 0 ]) b → _
      inner (source w)     = inj₁ (concat-over w)
      inner (body {l} e w) = inj₂ (subst (λ z → Over K n g (hotOf z ∷ SS.ℓ₁ N) ((c ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) b) (sym (the e (proj₁ (proj₂ (listC-ok K n SS.Sh (SS.u₁ N) SS.S))))) w)
