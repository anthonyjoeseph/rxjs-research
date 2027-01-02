{-# OPTIONS --safe --guardedness #-}

-- A TREE READ AGAIN.  Its colds, read, are where they were; and two
-- readings that agree on a tree's colds read the tree alike.
module operation.Reread where

open import Data.List using (List; []; _∷_; _++_; [_]; _ʳ++_) renaming (map to mapᴸ)
open import Data.List.Properties using (map-++; ∷-injectiveˡ; ∷-injectiveʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Nat using (suc)
open import Data.Product using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

import operation.Observable as O
open import operation.Leaves using (module Read)
import operation.Places as Places

module _ (C : Set → Set₁) {L L′ : Set → Set} where
  open O.Shape C L using (St; Ctx; dirs; pend; coldS; ofS; doneS; mapS; scanS; cutS; lnS; takeS; flatS; connS; joinS;
                          top; inMap; inScan; inCut; inLn; inTake; inOuter; inLanes; inSrc; inBody)
  open Places C L using (Place; places; placesL; before; after)
  private
    module P′ = Places C L′

  module _ (v : ∀ {A} → L A → L′ A) where
    private
      module V = Read C {L} {L′} (λ {A} → v {A})

    place : Place → P′.Place
    place (π , A , l) = π , A , v l

    mutual
      places-read : ∀ {Γ A} π (s : St Γ A) → P′.places π (V.st s) ≡ mapᴸ place (places π s)
      places-read π (pend o q)                = refl
      places-read π (coldS b l)               = refl
      places-read π (ofS i p xs)              = refl
      places-read π doneS                     = refl
      places-read π (mapS f s)                = places-read _ s
      places-read π (scanS f z s)             = places-read _ s
      places-read π (cutS l a s)              = places-read _ s
      places-read π (lnS b s)                 = places-read _ s
      places-read π (takeS i q w s)           = places-read _ s
      places-read π (flatS op f ω d n q o ls) =
        trans (cong₂ _++_ (places-read (π ++ [ 0 ]) o) (lanes-read π 1 ls)) (sym (map-++ place (places (π ++ [ 0 ]) o) _))
      places-read π (connS k o b)             =
        trans (cong₂ _++_ (places-read (π ++ [ 0 ]) o) (places-read (π ++ [ 1 ]) b)) (sym (map-++ place (places (π ++ [ 0 ]) o) _))
      places-read π (joinS j g x ib)          = refl

      lanes-read : ∀ {Γ A} π i (ls : List (St Γ A)) → P′.placesL π i (V.sts ls) ≡ mapᴸ place (placesL π i ls)
      lanes-read π i []       = refl
      lanes-read π i (s ∷ ls) = trans (cong₂ _++_ (places-read (π ++ [ i ]) s) (lanes-read π (suc i) ls)) (sym (map-++ place (places (π ++ [ i ]) s) _))

  module _ (v v′ : ∀ {A} → L A → L′ A) where
    private
      module V  = Read C {L} {L′} (λ {A} → v {A})
      module V′ = Read C {L} {L′} (λ {A} → v′ {A})

    Agree : Place → Set
    Agree (_ , _ , l) = v l ≡ v′ l

    mutual
      st-again : ∀ {Γ A π} (s : St Γ A) → All Agree (places π s) → V.st s ≡ V′.st s
      st-again (pend o q)                h         = refl
      st-again (coldS {u = u} b l)       (e ∷ _)   = cong (O.Shape.coldS {u = u} b) e
      st-again (ofS i p xs)              h         = refl
      st-again doneS                     h         = refl
      st-again (mapS f s)                h         = cong (O.Shape.mapS f) (st-again s h)
      st-again (scanS f z s)             h         = cong (O.Shape.scanS f z) (st-again s h)
      st-again (cutS l a s)              h         = cong (O.Shape.cutS l a) (st-again s h)
      st-again (lnS b s)                 h         = cong (O.Shape.lnS b) (st-again s h)
      st-again (takeS i q w s)           h         = cong (O.Shape.takeS i q w) (st-again s h)
      st-again {π = π} (flatS op f ω d n q o ls) h = cong₂ (O.Shape.flatS op f ω d n q) (st-again o (++⁻ˡ (places (π ++ [ 0 ]) o) h)) (sts-again ls (++⁻ʳ (places (π ++ [ 0 ]) o) h))
      st-again {π = π} (connS k o b)     h         = cong₂ (O.Shape.connS k) (st-again o (++⁻ˡ (places (π ++ [ 0 ]) o) h)) (st-again b (++⁻ʳ (places (π ++ [ 0 ]) o) h))
      st-again (joinS j g x ib)          h         = refl

      sts-again : ∀ {Γ A π i} (ls : List (St Γ A)) → All Agree (placesL π i ls) → V.sts ls ≡ V′.sts ls
      sts-again []                     h = refl
      sts-again {π = π} {i} (s ∷ ls)   h = cong₂ _∷_ (st-again s (++⁻ˡ (places (π ++ [ i ]) s) h)) (sts-again ls (++⁻ʳ (places (π ++ [ i ]) s) h))

    -- Lanes kept nearest first, their places from the first.
    private
      pre-again : ∀ {Γ A} π i (pre ls : List (St Γ A)) → All Agree (placesL π i (pre ʳ++ ls)) → V.sts pre ≡ V′.sts pre × V.sts ls ≡ V′.sts ls
      pre-again π i []        ls h = refl , sts-again ls h
      pre-again π i (s ∷ pre) ls h with pre-again π i pre (s ∷ ls) h
      ... | e , e′ = cong₂ _∷_ (∷-injectiveˡ e′) e , ∷-injectiveʳ e′

    ctx-again : ∀ {R Γ A} (c : Ctx R Γ A) → All Agree (before c) → All Agree (after c) → V.ctx c ≡ V′.ctx c
    ctx-again top                                 h h′ = refl
    ctx-again (inMap f c)                         h h′ = cong (O.Shape.inMap f) (ctx-again c h h′)
    ctx-again (inScan f z c)                      h h′ = cong (O.Shape.inScan f z) (ctx-again c h h′)
    ctx-again (inCut l a c)                       h h′ = cong (O.Shape.inCut l a) (ctx-again c h h′)
    ctx-again (inLn b c)                          h h′ = cong (O.Shape.inLn b) (ctx-again c h h′)
    ctx-again (inTake i p w c)                    h h′ = cong (O.Shape.inTake i p w) (ctx-again c h h′)
    ctx-again (inOuter op f ω d n q ls c)         h h′ = cong₂ (O.Shape.inOuter op f ω d n q) (sts-again ls (++⁻ˡ (placesL (dirs c) 1 ls) h′)) (ctx-again c h (++⁻ʳ (placesL (dirs c) 1 ls) h′))
    ctx-again (inLanes op f ω d n q o pre post c) h h′
      rewrite st-again o (++⁻ˡ (places (dirs c ++ [ 0 ]) o) (++⁻ʳ (before c) h))
            | proj₁ (pre-again (dirs c) 1 pre [] (++⁻ʳ (places (dirs c ++ [ 0 ]) o) (++⁻ʳ (before c) h)))
            | sts-again post (++⁻ˡ (placesL (dirs c) _ post) h′)
            | ctx-again c (++⁻ˡ (before c) h) (++⁻ʳ (placesL (dirs c) _ post) h′) = refl
    ctx-again (inSrc k b c)                       h h′ = cong₂ (O.Shape.inSrc k) (st-again b (++⁻ˡ (places (dirs c ++ [ 1 ]) b) h′)) (ctx-again c h (++⁻ʳ (places (dirs c ++ [ 1 ]) b) h′))
    ctx-again (inBody k o c)                      h h′ = cong₂ (O.Shape.inBody k) (st-again o (++⁻ʳ (before c) h)) (ctx-again c (++⁻ˡ (before c) h) h′)
