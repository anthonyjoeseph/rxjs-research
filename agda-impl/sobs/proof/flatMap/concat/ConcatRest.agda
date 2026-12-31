{-# OPTIONS --safe --guardedness #-}

-- THE BOUNDED MERGE'S ORDER FACTS (`Rest.rests`): what the bounded
-- merge's seating owes the generic seated joiner's order
-- (`JoinGenRest.GenRest.Rests`), over its seating, order and pair: any
-- joiner's whose lanes chain, handing off one at a time (`Chaining.rests`).
-- Every name is applied in full: a module application here copies the
-- seated joiner's modules and exhausts the heap.
module sobs.proof.flatMap.concat.ConcatRest where

open import Data.List using ([_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Tree using (Obs)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (out; end)
import quickcheck.Tabled as Tb
open import library.Listing using (UncutEnv)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Aligned; Admits)
open import library.TableFair using (LinkedOn)
open import sobs.proof.common.TableEnv using (EnvR; maps; lw; lw*)
open import library.OkAt using (OkAt)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import sobs.proof.flatMap.concat.ConcatJoin using (module ConcatJoin)
open import sobs.proof.flatMap.concat.ConcatChain using (module ConcatChain)
open import sobs.proof.flatMap.concat.ConcatPair using (module ConcatPair)
open import sobs.proof.flatMap.concat.ConcatOrd using (module ConcatOrd)
open import sobs.proof.flatMap.SeatChain using (module SeatChain)
open import sobs.proof.flatMap.SeatChainRest using (module SeatChainRest)
open import sobs.proof.flatMap.MergeCorr using (module MergeCorr)
open import sobs.proof.flatMap.MergeParts using (module MergeParts)
open import sobs.proof.flatMap.JoinGen using (module JoinGen)
open import sobs.proof.flatMap.JoinGenRest using (module JoinGenRest)

module ConcatRest {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh)

  -- A JOINER WHOSE LANES CHAIN, each end handing off to one value's lane:
  -- its order facts, over any seating, joiner, order and pair.
  module Chaining {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
                  (Sg : MergeCorr.Joiners.Seating n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk) (J : MergeCorr.Joiners.Seated.Joiner n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg)
                  (SO : MergeParts.SeatOrdOf.SeatOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J) (Hd : JoinGen.GenBase.Hold n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO)
                  (H : JoinGen.GenBase.Pairs.Hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd) where
    open MergeCorr.Joiners n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk using (oM; module Seating)
    open MergeParts.SeatOrdOf n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J using (RT; RS; Hand)

    rests : (∀ N ⦃ _ : OkAt Sp N ⦄ {q a} (xo : oM N q (out a)) → SeatChain.Over.Chain n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk (Seating.plain Sg) N xo)
          → (∀ N {q a q′ a′ q₁ a₁ c} {xo : oM N q (out a)} {xo′ : oM N q′ (out a′)} {xo₁ : oM N q₁ (out a₁)}
             → RT N xo₁ c end → Hand N c → RS N xo ≡ c ⊕ [ ix 1 ] → RS N xo′ ≡ c ⊕ [ ix 1 ] → q ≡ q′)
          → JoinGenRest.GenRest.Rests n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J SO Hd H
    rests ch one = record
      { seat-fair = λ N ⦃ ok ⦄ {q} {a} xo {b} {u} {u*} → SeatChainRest.Over.chain-fair n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ (ch N ⦃ ok ⦄ xo) {b} {u} {u*}
      ; seat-seen = λ N ⦃ ok ⦄ {q} {q*} al′ ct qp xo → SeatChainRest.Over.chain-seen n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ {q} {q*} al′ ct qp (ch N ⦃ ok ⦄ xo)
      ; seat-world = λ N ⦃ ok ⦄ xo → SeatChainRest.Over.chain-world n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N (ch N ⦃ ok ⦄ xo)
      ; seat-back = λ N ⦃ ok ⦄ xo → SeatChainRest.Over.seat-back n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ (ch N ⦃ ok ⦄ xo)
      ; src-back = λ N ⦃ ok ⦄ xo → SeatChainRest.Over.src-back n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ (ch N ⦃ ok ⦄ xo)
      ; mark-back = λ N ⦃ ok ⦄ xo → SeatChainRest.Over.mark-back n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ (ch N ⦃ ok ⦄ xo)
      ; lanes-back = SeatChain.Over.Chained.lanes-back n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk (Seating.plain Sg) ch
          (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → one N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})
      ; pin-off = λ N ⦃ ok ⦄ xo → SeatChainRest.Over.chain-pin n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk Sg J N ⦃ ok ⦄ (ch N ⦃ ok ⦄ xo) }

  module Rest {Sp} (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*)
              (k : ℕ) where
    rests : JoinGenRest.GenRest.Rests n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk
                   (ConcatJoin.Join.ccSeat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatJoin.Join.ccJ n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatOrd.Ord.ccOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hold n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
                   (ConcatPair.Pair.hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
    rests = Chaining.rests Os Ls Lc al lk
      (ConcatJoin.Join.ccSeat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatJoin.Join.ccJ n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatOrd.Ord.ccOrd n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (ConcatPair.Pair.hold n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatPair.Pair.hangs n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k) (ConcatChain.Chains.cc-chain n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k)
      (λ N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁} → ConcatChain.Chains.cc-hand-one n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* Os Ls Lc al lk k N {q} {a} {q′} {a′} {q₁} {a₁} {c} {xo} {xo′} {xo₁})
