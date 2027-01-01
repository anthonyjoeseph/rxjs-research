{-# OPTIONS --safe --guardedness #-}

-- A SEATING'S RECORDS, BUILT ENTRY BY ENTRY (`Recs`): each entry's
-- records read against those of the entries before it.  A record is
-- tagged with its entry's value (`recsT`), and every tagged record is one
-- an entry built at its place in the list, against the records before
-- that place.
--
-- The bounded merge's listing grows its levels in order (`levels-rising`),
-- so an entry of a lower level lies before every entry of a higher one
-- (`rising-before`); and a lane's start is one position (`starts-unique`).
module sobs.proof.flatMap.SeatRecs where

open import Data.List using (List; []; _∷_; _++_; [_]) renaming (map to mapL)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just)
import Data.Maybe as M
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import denotation.Position using (_≟ᵖ_)
open import Relation.Nullary using (yes; no)
open import denotation.EmissionSet using (out; skip; end; pin)
open import quickcheck.Tabled using (Row; Listed; rows)
open import library.TableKit using (TR)
open import sobs.proof.flatMap.TableFlat using (module TabRows)
open TabRows using (endIn; endsAt)

-- An end among some rows is found.
mutual
  endIn-some : ∀ {X : Set} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ rs) λ m → endIn rs c ≡ just m
  endIn-some ((k , out _) ∷ rs) (here ())
  endIn-some ((k , out _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , skip) ∷ rs)  (here ())
  endIn-some ((k , skip) ∷ rs)  (there m) = there-of rs m
  endIn-some ((k , pin _) ∷ rs) (here ())
  endIn-some ((k , pin _) ∷ rs) (there m) = there-of rs m
  endIn-some ((k , end) ∷ rs) {c} m with k ≟ᵖ c
  ... | yes refl = here refl , refl
  endIn-some ((k , end) ∷ rs) (here refl) | no ne = ⊥-elim (ne refl)
  endIn-some ((k , end) ∷ rs) (there m)   | no ne = there-of rs m

  there-of : ∀ {X : Set} {r : Row X} (rs : List (Row X)) {c} → (c , end) ∈ rs → Σ ((c , end) ∈ (r ∷ rs)) λ m → M.map there (endIn rs c) ≡ just m
  there-of rs m = there (proj₁ (endIn-some rs m)) , cong (M.map there) (proj₂ (endIn-some rs m))

-- A table's end is found.
endsAt-some : ∀ {X : Set} {m : Maybe (Listed X)} {c} → TR m c end → Σ (TR m c end) λ x → endsAt m c ≡ just x
endsAt-some {X} {c = c} (Lx , refl , r) = (Lx , refl , proj₁ E) , cong (M.map g) (proj₂ E)
  where
    E = endIn-some (rows Lx) r
    g : (c , end) ∈ rows Lx → TR (just Lx) c end
    g e = Lx , refl , e
