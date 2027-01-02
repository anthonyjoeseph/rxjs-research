{-# OPTIONS --safe --guardedness #-}

-- THE MACHINE OVER OTHER LEAVES.  A state holds what the run keeps of its
-- started colds, and the machine never looks at it; so a state over one
-- kind of leaf reads as a state over another, each leaf its `v` and all
-- else the same.  Every step of the machine is then the same step
-- (`Steady.step-is`): a run over one kind of leaf is, read, a run over
-- the other.
module operation.Leaves where

open import Data.Bool using (Bool; true; false; not; _∨_; _∧_)
open import Data.List using (List; []; _∷_; _ʳ++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mapᴹ)
open import Data.Nat using (ℕ; zero; suc; pred; _<ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Tree using (Obs; FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; _<ᵖ_)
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
  ctx (inTake i p w c)                    = S′.inTake i p w (ctx c)
  ctx (inOuter op f ω d n q ls c)         = S′.inOuter op f ω d n q (sts ls) (ctx c)
  ctx (inLanes op f ω d n q o pre post c) = S′.inLanes op f ω d n q (st o) (sts pre) (sts post) (ctx c)
  ctx (inSrc k b c)                       = S′.inSrc k (st b) (ctx c)
  ctx (inBody k o c)                      = S′.inBody k (st o) (ctx c)

  conf : ∀ {R} → S.Conf R → S′.Conf R
  conf ⟨ c , s , m , p ⟩ = S′.⟨ ctx c , st s , m , p ⟩

------------------------------------------------------------------------
-- Every step is the same step

module Steady (C : Set → Set₁) {L L′ : Set → Set} (v : ∀ {A} → L A → L′ A) where
  private
    module S  = O.Shape C L
    module S′ = O.Shape C L′
  open S using (pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody; ⟨_,_,_,_⟩;
                CS; attAt; attached; free; cpAt; cutAt; overAt; Ev; nx; cp; subscribing; absorbed; rising;
                ofM; attM; bodyM; srcAttM; owedM; cpM; cutM; joinM; leafM)
  open Read C {L} {L′} (λ {A} → v {A}) public

  -- A tree, read.
  sts-rev : ∀ {Γ A} (pre : List (S.St Γ A)) {post} → sts (pre ʳ++ post) ≡ sts pre ʳ++ sts post
  sts-rev []        = refl
  sts-rev (s ∷ pre) = sts-rev pre

  sts-length : ∀ {Γ A} (ls : List (S.St Γ A)) → length (sts ls) ≡ length ls
  sts-length []       = refl
  sts-length (s ∷ ls) = cong suc (sts-length ls)

  plug-is : ∀ {R Γ A} (c : S.Ctx R Γ A) s → S′.plug (ctx c) (st s) ≡ st (S.plug c s)
  plug-is top                                 s = refl
  plug-is (inMap f c)                         s = plug-is c (mapS f s)
  plug-is (inScan f z c)                      s = plug-is c (scanS f z s)
  plug-is (inCut l a c)                       s = plug-is c (cutS l a s)
  plug-is (inLn b c)                          s = plug-is c (lnS b s)
  plug-is (inTake i p w c)                    s = plug-is c (takeS i p w s)
  plug-is (inOuter op f ω d n q ls c)         s = plug-is c (flatS op f ω d n q s ls)
  plug-is (inLanes op f ω d n q o pre post c) s =
    trans (cong (λ z → S′.plug (ctx c) (S′.flatS op f ω d n q (st o) z)) (sym (sts-rev pre {s ∷ post}))) (plug-is c (flatS op f ω d n q o (pre ʳ++ s ∷ post)))
  plug-is (inSrc k b c)                       s = plug-is c (connS k s b)
  plug-is (inBody k o c)                      s = plug-is c (connS k o s)

  dirs-is : ∀ {R Γ A} (c : S.Ctx R Γ A) → S′.dirs (ctx c) ≡ S.dirs c
  dirs-is top                                 = refl
  dirs-is (inMap f c)                         rewrite dirs-is c = refl
  dirs-is (inScan f z c)                      rewrite dirs-is c = refl
  dirs-is (inCut l a c)                       rewrite dirs-is c = refl
  dirs-is (inLn b c)                          rewrite dirs-is c = refl
  dirs-is (inTake i p w c)                    rewrite dirs-is c = refl
  dirs-is (inOuter op f ω d n q ls c)         rewrite dirs-is c = refl
  dirs-is (inLanes op f ω d n q o pre post c) rewrite dirs-is c | sts-length pre = refl
  dirs-is (inSrc k b c)                       rewrite dirs-is c = refl
  dirs-is (inBody k o c)                      rewrite dirs-is c = refl

  alive-is : ∀ {Γ A} (s : S.St Γ A) → S′.alive (st s) ≡ S.alive s
  alive-is (pend _ _)              = refl
  alive-is (coldS _ _)             = refl
  alive-is (ofS _ _ _)             = refl
  alive-is doneS                   = refl
  alive-is (mapS _ _)              = refl
  alive-is (scanS _ _ _)           = refl
  alive-is (cutS _ _ _)            = refl
  alive-is (lnS _ _)               = refl
  alive-is (takeS _ _ _ _)         = refl
  alive-is (flatS _ _ _ _ _ _ _ _) = refl
  alive-is (connS _ _ _)           = refl
  alive-is (joinS _ _ _ _)         = refl

  closed-is : ∀ {R Γ A} (c : S.Ctx R Γ A) → S′.closed (ctx c) ≡ S.closed c
  closed-is top                                 = refl
  closed-is (inMap f c)                         = closed-is c
  closed-is (inScan f z c)                      = closed-is c
  closed-is (inCut l a c)                       = cong (not l ∨_) (closed-is c)
  closed-is (inLn b c)                          = closed-is c
  closed-is (inTake i p free c)                 = closed-is c
  closed-is (inTake i p (cpAt _) c)             = refl
  closed-is (inTake i p (cutAt _) c)            = refl
  closed-is (inTake i p (overAt _) c)           = refl
  closed-is (inOuter op f ω d n q ls c)         = closed-is c
  closed-is (inLanes op f ω d n q o pre post c) = closed-is c
  closed-is (inSrc k b c)                       = cong (λ x → CS.closed k ∨ (CS.srcAtt k ∧ (not (CS.srcLive k) ∨ x))) (closed-is c)
  closed-is (inBody k o c)                      = cong (not (CS.srcLive k) ∨_) (closed-is c)

  private
    closedUp-is : ∀ {R Γ A X} (c : S.Ctx R Γ A) (x : X ∈ Γ) → S′.closedUp (ctx c) x ≡ S.closedUp c x
    closedUp-is top                                 ()
    closedUp-is (inMap f c)                         x = closedUp-is c x
    closedUp-is (inScan f z c)                      x = closedUp-is c x
    closedUp-is (inCut l a c)                       x = closedUp-is c x
    closedUp-is (inLn b c)                          x = closedUp-is c x
    closedUp-is (inTake i p w c)                    x = closedUp-is c x
    closedUp-is (inOuter op f ω d n q ls c)         x = closedUp-is c x
    closedUp-is (inLanes op f ω d n q o pre post c) x = closedUp-is c x
    closedUp-is (inSrc k b c)                       x = closedUp-is c x
    closedUp-is (inBody k o c)            (here refl) = refl
    closedUp-is (inBody k o c)            (there x)   = closedUp-is c x

    scopeOf-is : ∀ {R Γ A} (c : S.Ctx R Γ A) → S′.scopeOf (ctx c) ≡ S.scopeOf c
    scopeOf-is top                                 = refl
    scopeOf-is (inMap f c)                         = scopeOf-is c
    scopeOf-is (inScan f z c)                      = scopeOf-is c
    scopeOf-is (inCut l a c)                       = scopeOf-is c
    scopeOf-is (inLn b c)                          = scopeOf-is c
    scopeOf-is (inTake i p w c)                    = scopeOf-is c
    scopeOf-is (inOuter op f ω d n q ls c)         = scopeOf-is c
    scopeOf-is (inLanes op f ω d n q o pre post c) = scopeOf-is c
    scopeOf-is (inSrc k b c)                       = scopeOf-is c
    scopeOf-is (inBody k o c)                      = refl

    ----------------------------------------------------------------------
    -- Unsubscribing, and a feed

    mutual
      unsub-is : ∀ {Γ A} (s : S.St Γ A) → proj₁ (S′.unsub (st s)) ≡ st (proj₁ (S.unsub s))
      unsub-is (pend o q)                = refl
      unsub-is (coldS b l)               = refl
      unsub-is (ofS i p xs)              = refl
      unsub-is doneS                     = refl
      unsub-is (mapS f s)                = cong (S′.mapS f) (unsub-is s)
      unsub-is (scanS f z s)             = cong (S′.scanS f z) (unsub-is s)
      unsub-is (cutS l a s)              = refl
      unsub-is (lnS b s)                 = refl
      unsub-is (takeS i q w s)           = cong (S′.takeS i q w) (cut-is s)
      unsub-is (flatS op f ω d n q o ls) = cong₂ (S′.flatS op f ω d 0 q) (cut-is o) (killAll-is ls)
      unsub-is (connS k o b)             = cong₂ (S′.connS k) (unsubIf-is (CS.srcAtt k) o) (unsub-is b)
      unsub-is (joinS j g x ib)          = refl

      cut-is : ∀ {Γ A} (s : S.St Γ A) → proj₁ (S′.cut (st s)) ≡ st (proj₁ (S.cut s))
      cut-is (cutS l attached s)       = cong (S′.cutS false attached) (unsub-is s)
      cut-is (cutS l (attAt p) s)      = cong (S′.cutS false (attAt p)) (off-is s)
      cut-is (pend o q)                = refl
      cut-is (coldS b l)               = refl
      cut-is (ofS i p xs)              = refl
      cut-is doneS                     = refl
      cut-is (mapS f s)                = refl
      cut-is (scanS f z s)             = refl
      cut-is (lnS b s)                 = refl
      cut-is (takeS i q w s)           = refl
      cut-is (flatS op f ω d n q o ls) = refl
      cut-is (connS k o b)             = refl
      cut-is (joinS j g x ib)          = refl

      off-is : ∀ {Γ A} (s : S.St Γ A) → S′.off (st s) ≡ st (S.off s)
      off-is (pend o q)                = refl
      off-is (coldS b l)               = refl
      off-is (ofS i p xs)              = refl
      off-is doneS                     = refl
      off-is (mapS f s)                = cong (S′.mapS f) (off-is s)
      off-is (scanS f z s)             = cong (S′.scanS f z) (off-is s)
      off-is (cutS l a s)              = cong (S′.cutS l a) (off-is s)
      off-is (lnS b s)                 = cong (S′.lnS b) (off-is s)
      off-is (takeS i q w s)           = cong (S′.takeS i q w) (off-is s)
      off-is (flatS op f ω d n q o ls) = cong₂ (S′.flatS op f ω d n q) (off-is o) (offL-is ls)
      off-is (connS k o b)             = cong₂ (S′.connS k) (offIf-is (CS.srcAtt k) o) (off-is b)
      off-is (joinS j g x ib)          = refl

      offL-is : ∀ {Γ A} (ls : List (S.St Γ A)) → S′.offL (sts ls) ≡ sts (S.offL ls)
      offL-is []       = refl
      offL-is (s ∷ ls) = cong₂ _∷_ (off-is s) (offL-is ls)

      offIf-is : ∀ {Γ A} b (s : S.St Γ A) → S′.offIf b (st s) ≡ st (S.offIf b s)
      offIf-is true  s = off-is s
      offIf-is false s = refl

      killAll-is : ∀ {Γ B} (ls : List (S.St Γ B)) → proj₁ (S′.killAll (sts ls)) ≡ sts (proj₁ (S.killAll ls))
      killAll-is []                              = refl
      killAll-is (lnS true s ∷ ls)               = cong₂ (λ x y → S′.lnS false x ∷ y) (cut-is s) (killAll-is ls)
      killAll-is (lnS false s ∷ ls)              = cong (_ ∷_) (killAll-is ls)
      killAll-is (pend o q ∷ ls)                 = cong (_ ∷_) (killAll-is ls)
      killAll-is (coldS b l ∷ ls)                = cong (_ ∷_) (killAll-is ls)
      killAll-is (ofS i p xs ∷ ls)               = cong (_ ∷_) (killAll-is ls)
      killAll-is (doneS ∷ ls)                    = cong (_ ∷_) (killAll-is ls)
      killAll-is (mapS f s ∷ ls)                 = cong (_ ∷_) (killAll-is ls)
      killAll-is (scanS f z s ∷ ls)              = cong (_ ∷_) (killAll-is ls)
      killAll-is (cutS l a s ∷ ls)               = cong (_ ∷_) (killAll-is ls)
      killAll-is (takeS i q w s ∷ ls)            = cong (_ ∷_) (killAll-is ls)
      killAll-is (flatS op f ω d n q o ls′ ∷ ls) = cong (_ ∷_) (killAll-is ls)
      killAll-is (connS k o b ∷ ls)              = cong (_ ∷_) (killAll-is ls)
      killAll-is (joinS j g x ib ∷ ls)           = cong (_ ∷_) (killAll-is ls)

      unsubIf-is : ∀ {Γ A} b (s : S.St Γ A) → proj₁ (S′.unsubIf b (st s)) ≡ st (proj₁ (S.unsubIf b s))
      unsubIf-is true  s = unsub-is s
      unsubIf-is false s = refl

    same?-is : ∀ {Γ A B} (i : A ∈ Γ) (x : B ∈ Γ) → S′.same? i x ≡ S.same? i x
    same?-is (here refl) (here refl) = refl
    same?-is (here refl) (there _)   = refl
    same?-is (there _)   (here refl) = refl
    same?-is (there i)   (there x)   = same?-is i x

    inbox-is : ∀ {A} (e : Pos × Ev A) ib → S′.inbox e ib ≡ S.inbox e ib
    inbox-is e       []              = refl
    inbox-is (q , e) ((r , e′) ∷ ib) with r <ᵖ q
    ... | true  = cong ((r , e′) ∷_) (inbox-is (q , e) ib)
    ... | false = refl

    queued-is : ∀ {A} j p (e : Ev A) ib → S′.queued j p e ib ≡ S.queued j p e ib
    queued-is j p (nx a) ib with j <ᵖ p
    ... | true  = inbox-is _ ib
    ... | false = refl
    queued-is j p cp     ib = inbox-is _ ib

    mutual
      feed-is : ∀ {Γ X A} (i : X ∈ Γ) p e (s : S.St Γ A) → S′.feed i p e (st s) ≡ st (S.feed i p e s)
      feed-is i p e (pend o q)                = refl
      feed-is i p e (coldS b l)               = refl
      feed-is i p e (ofS _ _ _)               = refl
      feed-is i p e doneS                     = refl
      feed-is i p e (mapS f s)                = cong (S′.mapS f) (feed-is i p e s)
      feed-is i p e (scanS f z s)             = cong (S′.scanS f z) (feed-is i p e s)
      feed-is i p e (cutS l a s)              = cong (S′.cutS l a) (feed-is i p e s)
      feed-is i p e (lnS b s)                 = cong (S′.lnS b) (feed-is i p e s)
      feed-is i p e (takeS j q w s)           = cong (S′.takeS j q w) (feed-is i p e s)
      feed-is i p e (flatS op f ω d n q o ls) = cong₂ (S′.flatS op f ω d n q) (feed-is i p e o) (feedL-is i p e ls)
      feed-is i p e (connS k o b)             = cong₂ (S′.connS k) (feed-is i p e o) (feed-is (there i) p e b)
      feed-is i p e (joinS j false x ib)      = refl
      feed-is i p e (joinS j true x ib) with S′.same? i x | S.same? i x | same?-is i x
      ... | just refl | _ | refl = cong (S′.joinS j true x) (queued-is j p e ib)
      ... | nothing   | _ | refl = refl

      feedL-is : ∀ {Γ X A} (i : X ∈ Γ) p e (ls : List (S.St Γ A)) → S′.feedL i p e (sts ls) ≡ sts (S.feedL i p e ls)
      feedL-is i p e []       = refl
      feedL-is i p e (s ∷ ls) = cong₂ _∷_ (feed-is i p e s) (feedL-is i p e ls)


  ----------------------------------------------------------------------
  -- A path walked

  -- A focus, read.
  focus : ∀ {R} → S.Focus R → S′.Focus R
  focus (_ , _ , c , s) = _ , _ , ctx c , st s

  pickL-is : ∀ {Γ B} i (pre ls : List (S.St Γ B)) → S′.pickL i (sts pre) (sts ls) ≡ mapᴹ (λ (x , s , y) → sts x , st s , sts y) (S.pickL i pre ls)
  pickL-is i       pre []         = refl
  pickL-is zero    pre (s ∷ post) = refl
  pickL-is (suc i) pre (s ∷ post) = pickL-is i (s ∷ pre) post

  down-is : ∀ {R Γ A} i (c : S.Ctx R Γ A) s → S′.down i (ctx c) (st s) ≡ mapᴹ focus (S.down i c s)
  down-is zero          c (pend o q)                = refl
  down-is zero          c (coldS b l)               = refl
  down-is zero          c (ofS i p xs)              = refl
  down-is zero          c doneS                     = refl
  down-is zero          c (mapS f s)                = refl
  down-is zero          c (scanS f z s)             = refl
  down-is zero          c (cutS l a s)              = refl
  down-is zero          c (lnS b s)                 = refl
  down-is zero          c (takeS i p w s)           = refl
  down-is zero          c (flatS op f ω d n q o ls) = refl
  down-is zero          c (connS k o b)             = refl
  down-is zero          c (joinS j g x ib)          = refl
  down-is (suc zero)    c (connS k o b)             = refl
  down-is (suc (suc i)) c (connS k o b)             = refl
  down-is (suc zero)    c (flatS op f ω d n q o ls) with S′.pickL zero [] (sts ls) | S.pickL zero [] ls | pickL-is zero [] ls
  ... | _ | just (pre , s , post) | refl = refl
  ... | _ | nothing               | refl = refl
  down-is (suc (suc i)) c (flatS op f ω d n q o ls) with S′.pickL (suc i) [] (sts ls) | S.pickL (suc i) [] ls | pickL-is (suc i) [] ls
  ... | _ | just (pre , s , post) | refl = refl
  ... | _ | nothing               | refl = refl
  down-is (suc zero)    c (pend o q) = refl
  down-is (suc (suc i)) c (pend o q) = refl
  down-is (suc zero)    c (coldS b l) = refl
  down-is (suc (suc i)) c (coldS b l) = refl
  down-is (suc zero)    c (ofS _ p xs) = refl
  down-is (suc (suc i)) c (ofS _ p xs) = refl
  down-is (suc zero)    c (doneS) = refl
  down-is (suc (suc i)) c (doneS) = refl
  down-is (suc zero)    c (mapS f s) = refl
  down-is (suc (suc i)) c (mapS f s) = refl
  down-is (suc zero)    c (scanS f z s) = refl
  down-is (suc (suc i)) c (scanS f z s) = refl
  down-is (suc zero)    c (cutS l a s) = refl
  down-is (suc (suc i)) c (cutS l a s) = refl
  down-is (suc zero)    c (lnS b s) = refl
  down-is (suc (suc i)) c (lnS b s) = refl
  down-is (suc zero)    c (takeS _ p w s) = refl
  down-is (suc (suc i)) c (takeS _ p w s) = refl
  down-is (suc zero)    c (joinS j g x ib) = refl
  down-is (suc (suc i)) c (joinS j g x ib) = refl

  downs-is : ∀ {R Γ A} π (c : S.Ctx R Γ A) s → S′.downs π (ctx c) (st s) ≡ mapᴹ focus (S.downs π c s)
  downs-is []      c s = refl
  downs-is (i ∷ π) c s with S′.down i (ctx c) (st s) | S.down i c s | down-is i c s
  ... | _ | just (_ , _ , c′ , s′) | refl = downs-is π c′ s′
  ... | _ | nothing                | refl = refl

  ----------------------------------------------------------------------
  -- A step

  -- A step over the one kind of leaf and the other, the colds torn down
  -- aside.
  data Like {R : Set} : S′.Stepped R → S.Stepped R → Set₁ where
    moved    : ∀ {k r t t′} → Like (S′.moved (conf k) r t′) (S.moved k r t)
    starting : ∀ {A} {x : C A} {p κ κ′} → (∀ l → κ′ (v l) ≡ conf (κ l)) → Like (S′.starting x p κ′) (S.starting x p κ)
    turn     : ∀ {pk pk′} → Like (S′.turn pk′) (S.turn pk)
    quiet    : Like S′.quiet S.quiet

  private
    -- The same step but for how its conf is written.
    to : ∀ {R} {k′ : S′.Conf R} {k r t t′} → k′ ≡ conf k → Like (S′.moved k′ r t′) (S.moved k r t)
    to refl = moved

    at : ∀ {R Γ A} {c : S.Ctx R Γ A} {s s′ m p} → s′ ≡ st s → S′.⟨ ctx c , s′ , m , p ⟩ ≡ conf ⟨ c , s , m , p ⟩
    at refl = refl

  begin-is : ∀ {R Γ A} (c : S.Ctx R Γ A) (o : Obs C Γ A) p → Like (S′.begin (ctx c) o p) (S.begin c o p)
  begin-is c (cold x)          p = starting λ l → refl
  begin-is c empty             p = moved
  begin-is c (of xs)           p = moved
  begin-is c (map f s)         p = moved
  begin-is c (scan f z s)      p = moved
  begin-is c (takeWhile i q s) p = moved
  begin-is c (flatMap op f s)  p = moved
  begin-is c (connect s b)     p rewrite scopeOf-is c = moved
  begin-is c (connected x)     p with S′.closedUp (ctx c) x | S.closedUp c x | closedUp-is c x
  ... | _ | true  | refl = moved
  ... | _ | false | refl = moved
  begin-is c (defer l)         p = moved

  private
    start-is : ∀ {R Γ A B} (c : S.Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls a p
             → S′.start (ctx c) op f ω d n q (st o) (sts ls) a p ≡ conf (S.start c op f ω d n q o ls a p)
    start-is c op f ω d n q o ls a p with S′.closed (ctx c) | S.closed c | closed-is c
    ... | _ | true  | refl = refl
    ... | _ | false | refl rewrite sts-rev ls {[]} = refl

    dequeue-is : ∀ {R Γ A B} (c : S.Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls p
               → S′.dequeue (ctx c) op f ω d n q (st o) (sts ls) p ≡ conf (S.dequeue c op f ω d n q o ls p)
    dequeue-is c op f ω d n []      o ls p = refl
    dequeue-is c op f ω d n (a ∷ q) o ls p = start-is c op f ω d n q o ls a p

    admit-is : ∀ {R Γ A B} (c : S.Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o ls a p
             → Like (S′.admit (ctx c) op f ω d n q (st o) (sts ls) a p) (S.admit c op f ω d n q o ls a p)
    admit-is c (mergeᶠ nothing)  f ω d n q o ls a p = to (start-is c (mergeᶠ nothing) f ω d n q o ls a p)
    admit-is c (mergeᶠ (just m)) f ω d n q o ls a p with n <ᵇ m
    ... | true  = to (start-is c (mergeᶠ (just m)) f ω d n q o ls a p)
    ... | false = moved
    admit-is c switchᶠ           f ω d n q o ls a p with S′.killAll (sts ls) | S.killAll ls | killAll-is ls
    ... | _ | ls′ , t | refl = to (start-is c switchᶠ f ω d 0 q o ls′ a p)
    admit-is c exhaustᶠ          f ω d n q o ls a p with n ≡ᵇ 0
    ... | true  = to (start-is c exhaustᶠ f ω d n q o ls a p)
    ... | false = moved

    ended-is : ∀ {Γ B} (s : S.St Γ B) → S′.ended (st s) ≡ st (S.ended s)
    ended-is (lnS b (cutS l a s))      = refl
    ended-is (lnS b (pend o q))        = refl
    ended-is (lnS b (coldS _ l))       = refl
    ended-is (lnS b (ofS _ p xs))      = refl
    ended-is (lnS b doneS)             = refl
    ended-is (lnS b (mapS f s))        = refl
    ended-is (lnS b (scanS f z s))     = refl
    ended-is (lnS b (lnS _ s))         = refl
    ended-is (lnS b (takeS _ p w s))   = refl
    ended-is (lnS b (flatS _ _ _ _ _ _ _ _)) = refl
    ended-is (lnS b (connS _ _ _))     = refl
    ended-is (lnS b (joinS _ _ _ _))   = refl
    ended-is (pend o q) = refl
    ended-is (coldS b l) = refl
    ended-is (ofS _ p xs) = refl
    ended-is (doneS) = refl
    ended-is (mapS f s) = refl
    ended-is (scanS f z s) = refl
    ended-is (cutS l a s) = refl
    ended-is (takeS _ p w s) = refl
    ended-is (flatS _ _ _ _ _ _ _ _) = refl
    ended-is (connS _ _ _) = refl
    ended-is (joinS j g x ib) = refl

    lanes-is : ∀ {R Γ A B} (c : S.Ctx R Γ B) op (f : A → Obs C Γ B) ω d n q o pre s post {m p}
             → S′.⟨ ctx c , S′.flatS op f ω d n q (st o) (sts pre ʳ++ st s ∷ sts post) , m , p ⟩ ≡ conf ⟨ c , flatS op f ω d n q o (pre ʳ++ s ∷ post) , m , p ⟩
    lanes-is c op f ω d n q o pre s post rewrite sts-rev pre {s ∷ post} = refl

  rise-is : ∀ {R Γ A} (c : S.Ctx R Γ A) s (e : Ev A) p → Like (S′.rise (ctx c) (st s) e p) (S.rise c s e p)
  rise-is top s e p = moved
  rise-is (inMap f c) s e p = moved
  rise-is (inScan f z c) s (nx a) p = moved
  rise-is (inScan f z c) s cp     p = moved
  rise-is (inCut l a c) s e p = moved
  rise-is (inLn b c) s e p = moved
  rise-is (inTake i q free c) s (nx a) p with q a | i
  ... | true  | _     = moved
  ... | false | true  = moved
  ... | false | false = moved
  rise-is (inTake i q free c)       s cp p = moved
  rise-is (inTake i q (cpAt r) c)   s e p  = moved
  rise-is (inTake i q (cutAt r) c)  s e p  = moved
  rise-is (inTake i q (overAt r) c) s e p  = moved
  rise-is (inOuter op f ω d n q ls c) o (nx a) p = admit-is c op f ω d n q o ls a p
  rise-is (inOuter op f ω d n q ls c) o cp     p = moved
  rise-is (inLanes op f ω d n q o pre post c) s (nx b) p with S′.alive (st s) | S.alive s | alive-is s
  ... | _ | true  | refl = to (lanes-is c op f ω d n q o pre s post)
  ... | _ | false | refl = to (lanes-is c op f ω d n q o pre s post)
  rise-is (inLanes op f ω d n q o pre post c) s cp     p with S′.alive (st s) | S.alive s | alive-is s
  ... | _ | true  | refl = to (trans (cong (λ z → S′.dequeue (ctx c) op f ω d (pred n) q (st o) z p)
                                      (trans (cong (λ z → sts pre ʳ++ z ∷ sts post) (ended-is s)) (sym (sts-rev pre {S.ended s ∷ post}))))
                                     (dequeue-is c op f ω d (pred n) q o (pre ʳ++ S.ended s ∷ post) p))
  ... | _ | false | refl = to (lanes-is c op f ω d n q o pre s post)
  rise-is (inSrc k b c) s (nx a) p = to (at (cong (S′.connS k (st s)) (feed-is (here refl) p (nx a) b)))
  rise-is (inSrc k b c) s cp     p = to (at (cong (S′.connS (S′.shutAt p k) (st s)) (feed-is (here refl) p cp b)))
  rise-is (inBody k o c) s (nx b) p with CS.srcLive k
  ... | true  = moved
  ... | false = moved
  rise-is (inBody k o c) s cp     p with CS.srcLive k
  ... | true  = moved
  ... | false = moved

  run-is : ∀ {R Γ A} (c : S.Ctx R Γ A) s m r → Like (S′.run (ctx c) (st s) m r) (S.run c s m r)
  run-is c (ofS i p xs) ofM r with S′.closed (ctx c) | S.closed c | closed-is c | xs
  ... | _ | true  | refl | _     = moved
  ... | _ | false | refl | []    = moved
  ... | _ | false | refl | _ ∷ _ = moved
  run-is c (cutS l (attAt p) s) attM r with S′.unsubIf (not l) (st s) | S.unsubIf (not l) s | unsubIf-is (not l) s
  ... | _ | _ | refl = moved
  run-is c (takeS i q (cpAt p) s) cpM r rewrite closed-is c = moved
  run-is c (takeS i q (cutAt p) s) cutM r with S′.cut (st s) | S.cut s | cut-is s
  ... | _ | _ | refl = moved
  run-is c (connS k o b) bodyM r with CS.bodyAt k
  ... | just p  = moved
  ... | nothing = moved
  run-is c (connS k o b) srcAttM r rewrite closed-is c with CS.attSrc k | S′.unsubIf (not (CS.srcLive k) ∨ S.closed c) (st o) | S.unsubIf (not (CS.srcLive k) ∨ S.closed c) o
                                                       | unsubIf-is (not (CS.srcLive k) ∨ S.closed c) o
  ... | just p  | _ | _ | refl = moved
  ... | nothing | _ | _ | _    = moved
  run-is c (connS k o b) owedM r with CS.owedAt k | S′.unsubIf (CS.srcAtt k) (st o) | S.unsubIf (CS.srcAtt k) o | unsubIf-is (CS.srcAtt k) o
  ... | just p  | _ | _ | refl = moved
  ... | nothing | _ | _ | _    = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) joinM r rewrite closed-is c = moved
  run-is c (joinS j g x ((q , cp) ∷ ib))   joinM r rewrite closed-is c = moved
  run-is c (coldS b l) leafM r = turn
  -- no other mark is a node's
  run-is c (pend o q) m r = moved
  run-is c (doneS) m r = moved
  run-is c (mapS f s) m r = moved
  run-is c (scanS f z s) m r = moved
  run-is c (cutS l attached s) m r = moved
  run-is c (lnS b s) m r = moved
  run-is c (takeS i q free s) m r = moved
  run-is c (takeS i q (overAt p) s) m r = moved
  run-is c (flatS op f ω d n q o ls) m r = moved
  run-is c (joinS j g x []) m r = moved
  run-is c (coldS b l) ofM r = moved
  run-is c (coldS b l) attM r = moved
  run-is c (coldS b l) bodyM r = moved
  run-is c (coldS b l) srcAttM r = moved
  run-is c (coldS b l) owedM r = moved
  run-is c (coldS b l) cpM r = moved
  run-is c (coldS b l) cutM r = moved
  run-is c (coldS b l) joinM r = moved
  run-is c (ofS i p xs) attM r = moved
  run-is c (ofS i p xs) bodyM r = moved
  run-is c (ofS i p xs) srcAttM r = moved
  run-is c (ofS i p xs) owedM r = moved
  run-is c (ofS i p xs) cpM r = moved
  run-is c (ofS i p xs) cutM r = moved
  run-is c (ofS i p xs) joinM r = moved
  run-is c (ofS i p xs) leafM r = moved
  run-is c (cutS l (attAt p) s) ofM r = moved
  run-is c (cutS l (attAt p) s) bodyM r = moved
  run-is c (cutS l (attAt p) s) srcAttM r = moved
  run-is c (cutS l (attAt p) s) owedM r = moved
  run-is c (cutS l (attAt p) s) cpM r = moved
  run-is c (cutS l (attAt p) s) cutM r = moved
  run-is c (cutS l (attAt p) s) joinM r = moved
  run-is c (cutS l (attAt p) s) leafM r = moved
  run-is c (takeS i q (cpAt p) s) ofM r = moved
  run-is c (takeS i q (cpAt p) s) attM r = moved
  run-is c (takeS i q (cpAt p) s) bodyM r = moved
  run-is c (takeS i q (cpAt p) s) srcAttM r = moved
  run-is c (takeS i q (cpAt p) s) owedM r = moved
  run-is c (takeS i q (cpAt p) s) cutM r = moved
  run-is c (takeS i q (cpAt p) s) joinM r = moved
  run-is c (takeS i q (cpAt p) s) leafM r = moved
  run-is c (takeS i q (cutAt p) s) ofM r = moved
  run-is c (takeS i q (cutAt p) s) attM r = moved
  run-is c (takeS i q (cutAt p) s) bodyM r = moved
  run-is c (takeS i q (cutAt p) s) srcAttM r = moved
  run-is c (takeS i q (cutAt p) s) owedM r = moved
  run-is c (takeS i q (cutAt p) s) cpM r = moved
  run-is c (takeS i q (cutAt p) s) joinM r = moved
  run-is c (takeS i q (cutAt p) s) leafM r = moved
  run-is c (connS k o b) ofM r = moved
  run-is c (connS k o b) attM r = moved
  run-is c (connS k o b) cpM r = moved
  run-is c (connS k o b) cutM r = moved
  run-is c (connS k o b) joinM r = moved
  run-is c (connS k o b) leafM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) ofM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) attM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) bodyM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) srcAttM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) owedM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) cpM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) cutM r = moved
  run-is c (joinS j g x ((q , nx a) ∷ ib)) leafM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) ofM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) attM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) bodyM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) srcAttM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) owedM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) cpM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) cutM r = moved
  run-is c (joinS j g x ((q , cp) ∷ ib)) leafM r = moved
