{-# OPTIONS --safe --guardedness #-}

-- THE CONNECT'S RECORD, assembled (`ConnRec.ct-rel`): its rows' facts
-- (`ConnTable`), its rows' correspondence (`ConnCorr`), and its overruns.
-- The elaborated connect overruns where its elaborated source or body
-- does, the annotation around the source only reading it (`ann-over`); so
-- the plain connect does by then (`ct-over`).
module simultaneous.ConnRecord where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_+_)
open import Data.Product using (_,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (map; connect; connected; of)
open import denotation.Position using (root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import quickcheck.Tabled using (proper)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Overrun using (source; body)
open import simultaneous.OverStill using (still)
open import simultaneous.TablePos using (Run*)
open import simultaneous.TableCorr using (Rel; Overs)
open import simultaneous.TableEnv using (Heard)
open import simultaneous.TableHot using (module ConnEnv)
open import simultaneous.ConnCx using (ConnCx; module ConnCx)
open import simultaneous.ConnTable using (module Conn)
open import simultaneous.ConnCorr using (module ConnCor)
open import simultaneous.Budget using (Run; Tab; defers; leaves)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (elab; annotate; concatˢ)

module ConnRec {Γ A B} (cx : ConnCx Γ A B) where

  open ConnCx cx

  open ConnEnv n s ρ ρι ρ* env p p* a a*
  open Conn n s b ρ ρι ρ* env p p* a a* using (P; Q; isBody; module ConnTab)
  open ConnTab Rs Ob al lk
  open ConnCor cx using (ct-corr)

  -- AN ANNOTATED SOURCE OVERRUNS WHERE THE SOURCE DOES: the annotation's
  -- connect reads it, and nothing else in it overruns.
  ann-over : ∀ {b₀} → Run n (annotate (elab ρι s)) ρ* (p* ⊕ [ ix 1 ]) b₀ → Run* n ρι s ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ]) b₀
  ann-over (source v) = v
  ann-over (body v) =
    ⊥-elim (still (3 + leaves n) (defers n) (concatˢ (connected (here refl)) (of (nothing ∷ []))) (proper (Tab n (map just (elab ρι s)) ρ* (p* ⊕ [ ix 1 ] ⊕ [ ix 1 ])) ∷ ρ*) _ (tt , λ { true → tt ; false → tt }) v)

  -- AN OVERRUN OF THE ELABORATED CONNECT IS THE PLAIN ONE'S, by then.
  ct-over : Overs (Run n (connect s b) ρ p) (Run* n ρι (connect s b) ρ* p*)
  ct-over (source v) = let (b₀ , w , le) = Rel.over RS (ann-over v) in b₀ , source w , le
  ct-over (body v) = let (b₀ , w , le) = Rel.over Rb v in b₀ , body w , le

  ct-rel : Rel P Q (Run n (connect s b) ρ p) (Run* n ρι (connect s b) ρ* p*) p p*
  ct-rel = record
    { φ = φ′ ; Put = Put′ ; Late = Late′ ; Hd = Heard ρι ρ* ; corr = ct-corr ; side = ct-side ; side* = ct-side*
    ; after-φ = ct-after-φ ; over = ct-over }
