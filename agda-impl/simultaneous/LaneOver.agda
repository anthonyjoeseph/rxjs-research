{-# OPTIONS --safe --guardedness #-}

-- AN ELABORATED LANE OVERRUNS WHERE ITS CHILD DOES (`lane-over`): `laneˢ`
-- shares the lane's child in one part, whose body only reads, and shares
-- nothing in the other.
module simultaneous.LaneOver where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Nat using (ℕ; suc; _+_; s≤s; z≤n)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Tree using (Obs; empty; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; at-out; on-out)
open import denotation.Laws.Cut using (capprox-is)
open import denotation.Laws.Reads using (row-is)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import simultaneous.SObs using (lone; Part; lanePart; burstPart; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.ListTR using (tr-in)
open import simultaneous.TableDen using (DenOf; den; den-ex; Admits; admits-ix)
open import simultaneous.LaneEndSched using (laneL; laneX)
open import simultaneous.Overrun using (Over; outer; lane)
open import simultaneous.OverStill using (Still; still)
open import simultaneous.ShareOver using (module ShareOver)
open import simultaneous.TablePos using (Ren)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; elab; laneˢ; shareˢ; laneSrc; counted; framed; piece)

-- The frame around a share only reads it.
piece-still : ∀ {Θ B} k i → Still (piece {Θ = Θ} {B} k i)
piece-still lanePart  0                   = tt
piece-still burstPart 0                   = tt
piece-still lanePart  1                   = tt
piece-still burstPart 1                   = tt
piece-still lanePart  2                   = tt
piece-still burstPart 2                   = tt
piece-still lanePart  (suc (suc (suc _))) = tt
piece-still burstPart (suc (suc (suc _))) = tt

frame-still : ∀ {Θ B} k → Still (counted (framed {Θ} {B} k))
frame-still k = tt , piece-still k

lane-over : ∀ {Γ Δ B} n (ρι : Ren Γ (⊤ ∷ Δ)) (o : Obs Timeline Γ B) {ρ : ℕ → All Tb.Listed Δ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) st → Admits D st → ∀ N {b}
          → Over (3 + N) n (laneˢ (λ k c → laneSrc ρι o k c)) (ρ N) st b
          → Over (3 + N) n (elab ρι o) (hotOf (proj₁ (listC-ok (3 + N) n (empty {A = ⊤}) (u N) (laneL st ⊕ [ ix 1 ]))) ∷ ρ N) (laneX st) b
lane-over n ρι o {ρ} u D st ad N (outer ())
lane-over n ρι o {ρ} u D st ad N {b} (lane {a = k} (xq , refl) v) = at k (part-val xq) v
  where
    le = s≤s (s≤s (s≤s z≤n))

    -- The other part shares nothing.
    burst-still : ∀ c → Still (laneSrc ρι o burstPart c)
    burst-still true  = tt , λ _ → tt
    burst-still false = tt

    -- The parts: the lane's first.
    part-val : ∀ {q k} → TR (listC (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (ρ N) st) q (out k) → (q ≡ st ⊕ [ ix 0 ] × k ≡ lanePart) ⊎ k ≡ burstPart
    part-val xq with row-is (capprox-is (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den D N)) (tr-in (3 + N) n (of (lanePart ∷ burstPart ∷ [])) (den-ex D N) (u N) st xq)
    ... | at-out , _            = inj₁ (refl , refl)
    ... | on-out at-out , _     = inj₂ refl
    ... | on-out (on-out ()) , _

    at : ∀ {q} k → (q ≡ st ⊕ [ ix 0 ] × k ≡ lanePart) ⊎ k ≡ burstPart
       → Over (3 + N) n (shareˢ (λ c → laneSrc ρι o k c) (counted (framed k))) (ρ N) (q ⊕ [ ix 1 ]) b
       → Over (3 + N) n (elab ρι o) (hotOf (proj₁ (listC-ok (3 + N) n (empty {A = ⊤}) (u N) (laneL st ⊕ [ ix 1 ]))) ∷ ρ N) (laneX st) b
    at _ (inj₁ (refl , refl)) v with ShareOver.share-over n (λ c → laneSrc ρι o lanePart c) refl u D (laneL st) (admits-ix D 1 (admits-ix D 0 ad)) N (counted (framed lanePart)) v
    ... | inj₁ w = w
    ... | inj₂ w = ⊥-elim (still (3 + N) n (counted (framed lanePart)) _ _ le (frame-still lanePart) w)
    at _ (inj₂ refl) v = ⊥-elim (still (3 + N) n (shareˢ (λ c → laneSrc ρι o burstPart c) (counted (framed burstPart))) (ρ N) _ le (tt , (tt , burst-still) , frame-still burstPart) v)
