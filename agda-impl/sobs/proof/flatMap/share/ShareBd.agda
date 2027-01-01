{-# OPTIONS --safe --guardedness #-}

-- THE SHARE HANGS WHERE ITS CHILD DOES.  The shared concat's outer, an
-- `of`, and its first lane, the blocker, hang nowhere: the blocker reads
-- only the trigger, an `empty`.  Its second lane, the elaborated source,
-- is queued where the blocker ends, at `sp*`, so the share's boundaries
-- are the source's there.
module sobs.proof.flatMap.share.ShareBd where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; out; end; enter; at-out; on-out; _≺_; module Op; module Values; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≼-refl; ≺-≼-≺)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Cut using (capprox; capprox-is)
open import denotation.Laws.Reads using (row-is)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact.Base using (complete)
open import sobs.implementation.Operators using (module Operators)
open import sobs.implementation.InstEmit using (IE)
open import library.Listing using (listC-ok; listC-exact; UncutEnv)
open import library.Horizon using (free; held)
open import library.HorizonTree using (bd; Cut)
open import library.HorizonJoin using (module CcJ; module JoinBd)
open import library.ListTR using (ent)
open import sobs.proof.common.ElabTab using (Ren; FlatE)
open import library.TableDen using (Admits; dbd; den; den-ex)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*)
open import library.RawRows using (tr-in)
open import sobs.proof.flatMap.share.ShareSched using (module Share)
open import sobs.proof.flatMap.TableFlat using (module Flat)

open JoinBd using (outerB; laneB; laneH)

open Operators {C = Timeline} ending using (blockˢ)

module ShareBd {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (srcᵉ; src-block; shared; ρ*s; uρ*s; tt-tab; ttD; Ds; sp*)

  shp : Pos
  shp = p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]

  -- The concat's outer and its lanes, at every cut.
  O : ℕ → EmissionSet Bool
  O = Cut n (of (true ∷ false ∷ [])) ρ*s shp

  L : Bool → Pos → ℕ → EmissionSet (IE A)
  L a q = Cut n (srcᵉ a) ρ*s q

  module _ (N : ℕ) where
    private
      module SS = Share n srcᵉ src-block uρ* (lw* env) p* ad* N
      module B = Bounded 1 (CcJ.fD 1 O L N) (O N)
      open Nths (O N) using (nth-val; nth-inj)

      S0 S1 : Pos
      S0 = SS.S ⊕ [ ix 0 ]
      S1 = SS.S ⊕ [ ix 1 ]

    opaque
      unfolding tt-tab uρ*s ttD

      of-is : capprox (3 + N) n (of (true ∷ false ∷ [])) (den Ds N) ≡ Op.of (true ∷ false ∷ [])
      of-is = capprox-is (3 + N) n (of (true ∷ false ∷ [])) (den Ds N)

      -- A row of the program before truncation is a row of its cut.
      cut-in : ∀ {X} (o : Obs Timeline _ X) q {k e} → enter (capprox (3 + N) n o (den Ds N)) q k e → Cut n o ρ*s q N k e
      cut-in o q x with listC-ok (3 + N) n o (uρ*s N) q
      ... | l , eq , ul = l , eq , complete (listC-exact (3 + N) n o (den-ex Ds N) q eq ul) x

      o-in : ∀ {k e} → O N k e → SS.Os k e
      o-in x = row-is of-is (tr-in (3 + N) n (of (true ∷ false ∷ [])) (den-ex Ds N) (uρ*s N) shp x)

      os-val : ∀ {q a} → SS.Os q (out a) → (q ≡ S0 × a ≡ true) ⊎ (q ≡ S1 × a ≡ false)
      os-val (at-out , _)                 = inj₁ (refl , refl)
      os-val (on-out at-out , _)          = inj₂ (refl , refl)
      os-val (on-out (on-out ()) , _)

      -- The two values, first and second.
      o₀ : O N S0 (out true)
      o₀ = cut-in (of (true ∷ false ∷ [])) shp (row-is (sym of-is) SS.os₀)

      o₁ : O N S1 (out false)
      o₁ = cut-in (of (true ∷ false ∷ [])) shp (row-is (sym of-is) SS.os₁)

      nC₀ : Values.Nth (O N) 0 S0 true
      nC₀ = Values.first o₀ λ x → SS.os-min (o-in x)

      nC₁ : Values.Nth (O N) 1 S1 false
      nC₁ = Values.next nC₀ o₁ SS.S01 λ x lt → SS.os-nx (o-in x) lt

      -- The blocker ends at `T′`, there only.
      blk-end : enter (CcJ.fD 1 O L N true) SS.bq SS.T′ end
      blk-end = ent (3 + N) n (srcᵉ true) {ρ*s N} (uρ*s N) SS.bq (cut-in (srcᵉ true) SS.bq SS.blk-end)

      blk-uniq : ∀ {c} → L true SS.bq N c end → c ≡ SS.T′
      blk-uniq x = end-uniq SS.Iblk (tr-in (3 + N) n (srcᵉ true) (den-ex Ds N) (uρ*s N) SS.bq x) SS.blk-end

      e₀-uniq : ∀ {c} → B.Ends 0 [] c → c ≡ SS.T′
      e₀-uniq (q , a , _ , Values.first x mn , B.room _ , ((xe , _) , _)) with os-val (o-in x)
      ... | inj₁ (refl , refl) = blk-uniq xe
      ... | inj₂ (refl , refl) = ⊥-elim (≺-irrefl {S0} (≺-≼-≺ {S0} {S1} {S0} SS.S01 (mn o₀)))
      e₀-uniq (_ , _ , _ , _ , B.freed () _ , _)
      e₀-uniq (_ , _ , _ , _ , B.queued () _ _ _ _ , _)

      e₀ : B.Ends 0 [] SS.T′
      e₀ = S0 , true , SS.bq , nC₀ , B.room (s≤s z≤n) , (blk-end , SS.bq-T)

      -- The source's lane, queued where the blocker ends.
      sub-src : B.Sub 1 S1 sp* false
      sub-src = nC₁ , B.queued (s≤s z≤n) SS.S1-T (inj₁ (SS.T′ , e₀ , refl)) (inj₁ (SS.T′ , e₀ , ≼-refl {SS.T′})) nk
        where
          nk : ¬ B.Kth (_≺ SS.T′) (B.Sched 1) 0
          nk (inj₁ (c′ , ec , lt)) = ≺-irrefl {SS.T′} (subst (_≺ SS.T′) (e₀-uniq ec) lt)
          nk (inj₂ ())

      sub-at : ∀ {i q s′} → B.Sub i q s′ false → s′ ≡ sp*
      sub-at (nq , st) with os-val (o-in (nth-val nq))
      ... | inj₁ (_ , ())
      ... | inj₂ (refl , refl) with nth-inj nq nC₁
      ...   | refl with st
      ...     | B.room (s≤s ())
      ...     | B.freed _ (inj₁ (c , ec , lt)) = ⊥-elim (≺-irrefl {SS.T′} (≺-trans {SS.T′} {S1} {SS.T′} (subst (_≺ S1) (e₀-uniq ec) lt) SS.S1-T))
      ...     | B.freed _ (inj₂ ())
      ...     | B.queued _ _ (inj₁ (c , ec , refl)) _ _ = cong (_⊕ [ ix 1 ]) (e₀-uniq ec)
      ...     | B.queued _ _ (inj₂ ()) _ _

      -- The blocker hangs nowhere.
      blk-bd : ∀ {q b g} → bd n (srcᵉ true) ρ*s uρ*s (dbd Ds) q N b g → ⊥
      blk-bd {q} {b} {g} h = none (subst (λ o → bd n o ρ*s uρ*s (dbd Ds) q N b g) src-block h)
        where
          none : ∀ {q b g} → bd n (blockˢ {X = IE A}) ρ*s uρ*s (dbd Ds) q N b g → ⊥
          none (outerB ())
          none (laneB _ _ () _)
          none (laneH _ _ () _)

      share-bd→ : ∀ {b g} → bd n shared ρ*s uρ*s (dbd Ds) shp N b g → bd n (srcᵉ false) ρ*s uρ*s (dbd Ds) sp* N b g
      share-bd→ (outerB ())
      share-bd→ (laneB {a = true} _ _ (_ , _ , _ , y) _)  = ⊥-elim (blk-bd y)
      share-bd→ (laneB {a = false} {b = b} _ _ (_ , _ , sb , y) _) =
        subst (λ z → bd n (srcᵉ false) ρ*s uρ*s (dbd Ds) z N b free) (sub-at sb) y
      share-bd→ (laneH {a = true} _ _ (_ , _ , _ , y) _)  = ⊥-elim (blk-bd y)
      share-bd→ (laneH {a = false} {b = b} {r = r} _ _ (_ , _ , sb , y) _) =
        subst (λ z → bd n (srcᵉ false) ρ*s uρ*s (dbd Ds) z N b (held r)) (sub-at sb) y

      share-bd← : ∀ {b g} → bd n (srcᵉ false) ρ*s uρ*s (dbd Ds) sp* N b g → bd n shared ρ*s uρ*s (dbd Ds) shp N b g
      share-bd← {g = free}   y = laneB o₁ (1 , false , nC₁) (1 , sp* , sub-src , y) λ ()
      share-bd← {g = held r} y = laneH o₁ (1 , false , nC₁) (1 , sp* , sub-src , y) λ ()
