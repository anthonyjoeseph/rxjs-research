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
  open S using (pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody; ⟨_,_,_,_⟩)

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

  ctx : ∀ {R Γ A} → S.Ctx R Γ A → S′.Ctx R Γ A
  ctx top                                 = S′.top
  ctx (inMap f c)                         = S′.inMap f (ctx c)
  ctx (inScan f z c)                      = S′.inScan f z (ctx c)
  ctx (inCut l a c)                       = S′.inCut l a (ctx c)
  ctx (inLn b c)                          = S′.inLn b (ctx c)
  ctx (inTake i q w c)                    = S′.inTake i q w (ctx c)
  ctx (inOuter op f ω d n q ls c)         = S′.inOuter op f ω d n q (sts ls) (ctx c)
  ctx (inLanes op f ω d n q o pre post c) = S′.inLanes op f ω d n q (st o) (sts pre) (sts post) (ctx c)
  ctx (inSrc k b c)                       = S′.inSrc k (st b) (ctx c)
  ctx (inBody k o c)                      = S′.inBody k (st o) (ctx c)

  conf : ∀ {R} → S.Conf R → S′.Conf R
  conf ⟨ c , s , m , p ⟩ = S′.⟨ ctx c , st s , m , p ⟩
