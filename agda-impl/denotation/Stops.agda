{-# OPTIONS --safe --guardedness #-}

-- THE ORDER INPUTS STOP IN.  Unsubscribing stops inputs one after
-- another, and an input whose stopping does something visible shows that
-- order.  This is the rule for it, read off the program alone: an input is
-- named by the position it was subscribed at, and `StopOrder o p ps` says
-- a program subscribed at `p` may stop the inputs `ps`, in that order, at
-- one go.
--
-- A connect stops its body before its source, and a flatMap its outer
-- before its lanes, the oldest lane first.  Any part may have nothing to
-- stop.  The rule is about order only: it does not say which inputs must
-- stop, or when.
module denotation.Stops where

open import Data.List using (List; []; [_]; _++_)

open import Tree using (Obs; LaterOf; cold; map; scan; takeWhile; flatMap; connect; defer)
open import denotation.EmissionSet using (_≺_)
open import denotation.Position using (Pos; ix; _⊕_)

module _ {C : Set → Set₁} where
  mutual
    data StopOrder : ∀ {Γ A} → Obs C Γ A → Pos → List Pos → Set₁ where
      none      : ∀ {Γ A p} {o : Obs C Γ A} → StopOrder o p []
      cold      : ∀ {Γ A p} {x : C A} → StopOrder {Γ} (cold x) p [ p ]
      map       : ∀ {Γ A B p ps} {f : A → B} {s : Obs C Γ A} → StopOrder s p ps → StopOrder (map f s) p ps
      scan      : ∀ {Γ A B p ps} {f : B → A → B} {z} {s : Obs C Γ A} → StopOrder s p ps → StopOrder (scan f z s) p ps
      takeWhile : ∀ {Γ A p ps i q} {s : Obs C Γ A} → StopOrder s p ps → StopOrder (takeWhile i q s) p ps
      flatMap   : ∀ {Γ A B p os ls op} {f : A → Obs C Γ B} {s : Obs C Γ A}
                → StopOrder s p os → Lanes f p ls → StopOrder (flatMap op f s) p (os ++ ls)
      -- the body, subscribed under `ix 0`, before the source, under `ix 1`
      connect   : ∀ {Γ A B p bs ss} {s : Obs C Γ A} {b : Obs C _ B}
                → StopOrder b (p ⊕ [ ix 0 ]) bs → StopOrder s (p ⊕ [ ix 1 ]) ss → StopOrder (connect s b) p (bs ++ ss)
      defer     : ∀ {Γ A p ps} {l : LaterOf _ C Γ A} → StopOrder (LaterOf.force l) (p ⊕ [ ix 1 ]) ps → StopOrder (defer l) p ps

    -- Lanes stopping, each subscribed after `q` and after the one before it.
    data Lanes {Γ A B} (f : A → Obs C Γ B) : Pos → List Pos → Set₁ where
      none : ∀ {q} → Lanes f q []
      lane : ∀ {q r a xs ls} → q ≺ r → StopOrder (f a) r xs → Lanes f r ls → Lanes f q (xs ++ ls)
