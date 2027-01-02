{-# OPTIONS --safe --guardedness #-}

-- THE MACHINE OVER OTHER LEAVES.  A state holds what the run keeps of its
-- started colds, and the machine never looks at it; so a state over one
-- kind of leaf reads as a state over another, each leaf its `v` and all
-- else the same.
module operation.Leaves where

open import Data.List using (List; []; _∷_)

import operation.Observable as O

module Read (C : Set → Set₁) {L L′ : Set → Set} (v : ∀ {A} → L A → L′ A) where
  private
    module S  = O.Shape C L
    module S′ = O.Shape C L′
  open S using (pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS)

  mutual
    st : ∀ {Γ A} → S.St Γ A → S′.St Γ A
    st (pend o q)                = S′.pend o q
    st (coldS b l)               = S′.coldS b (v l)
    st (ofS i p xs)              = S′.ofS i p xs
    st doneS                     = S′.doneS
    st (mapS f s)                = S′.mapS f (st s)
    st (scanS f z s)             = S′.scanS f z (st s)
    st (cutS l a s)              = S′.cutS l a (st s)
    st (lnS b s)                 = S′.lnS b (st s)
    st (takeS i q w s)           = S′.takeS i q w (st s)
    st (flatS op f ω d n q o ls) = S′.flatS op f ω d n q (st o) (sts ls)
    st (connS k o b)             = S′.connS k (st o) (st b)
    st (joinS j g x ib)          = S′.joinS j g x ib

    sts : ∀ {Γ A} → List (S.St Γ A) → List (S′.St Γ A)
    sts []       = []
    sts (s ∷ ls) = st s ∷ sts ls
