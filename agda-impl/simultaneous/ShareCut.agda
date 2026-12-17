{-# OPTIONS --guardedness #-}

-- A SHARE'S BOUNDARIES, READ OFF ITS CUTS.  `Share` places the concat's
-- two values and the blocker's end in the denotation; every cut lists
-- them, so the child, queued where the blocker ends, keeps its
-- boundaries in the share (`share-bd←`).
module simultaneous.ShareCut where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; _+_; s≤s; z≤n)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; out; end; enter; at-out; on-out; _≺_; module Values; module Bounded)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≼-refl; ≺-≼-≺)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Cut using (capprox)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (EnvRel)
open import quickcheck.Tabled.Exact.Base using (complete)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv)
open import simultaneous.TableKit using (TR)
open import simultaneous.HorizonTree using (BdEnv; bd; Cut)
open import simultaneous.HorizonJoin using (module CcJ; module JoinBd)
open JoinBd using (outerB; laneB; laneH)
open import simultaneous.Horizon using (free; held)
open import simultaneous.ListTR using (ent)
open import simultaneous.TableEnv using (DenOf; Admits; den-ex)
open import simultaneous.LaneEndSched using (tr-in; module Share)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (blockˢ)

-- A row is listed.
tr-out : ∀ {Γ X} K n (o : Obs Timeline Γ X) {ρL : All Tb.Listed Γ} {ρD : DenEnv Γ} → EnvRel ρL ρD → UncutEnv ρL
       → ∀ p {k e} → enter (capprox K n o ρD) p k e → TR (listC K n o ρL p) k e
tr-out K n o ex u p x with listC-ok K n o u p
... | l , eq , ul = l , eq , complete (listC-exact K n o ex p eq ul) x

module ShareCut {Θ : List Set} {B : Set} n (F : Bool → Obs Timeline (⊤ ∷ Θ) B) (fb : F true ≡ blockˢ)
  {ρ : ℕ → All Tb.Listed Θ} (u : ∀ N → UncutEnv (ρ N)) (D : DenOf ρ) (c : Pos) (ac : Admits D c) (N : ℕ) where

  private
    module SS = Share n F fb u D c ac N

  -- The concat's outer and its lanes, at every cut.
  O : ℕ → EmissionSet Bool
  O = Cut n (of (true ∷ false ∷ [])) SS.ℓ₁ SS.S

  Lc : Bool → Pos → ℕ → EmissionSet B
  Lc a q = Cut n (F a) SS.ℓ₁ q

  private
    module Bq = Bounded 1 (CcJ.fD 1 O Lc N) (O N)
    open Nths (O N) using (nth-val; nth-inj)

    S0 S1 : Pos
    S0 = SS.S ⊕ [ ix 0 ]
    S1 = SS.S ⊕ [ ix 1 ]

    cut-in : ∀ {X} (o : Obs Timeline _ X) q {k e} → enter (capprox (3 + N) n o SS.ρ₁) q k e → Cut n o SS.ℓ₁ q N k e
    cut-in o q = tr-out (3 + N) n o (den-ex SS.D₁ N) (SS.u₁ N) q

    o-in : ∀ {k e} → O N k e → SS.Os k e
    o-in = tr-in (3 + N) n (of (true ∷ false ∷ [])) (den-ex SS.D₁ N) (SS.u₁ N) SS.S

    os-val : ∀ {q a} → SS.Os q (out a) → (q ≡ S0 × a ≡ true) ⊎ (q ≡ S1 × a ≡ false)
    os-val (at-out , _)                 = inj₁ (refl , refl)
    os-val (on-out at-out , _)          = inj₂ (refl , refl)
    os-val (on-out (on-out ()) , _)

    -- The two values, first and second.
    o₀ : O N S0 (out true)
    o₀ = cut-in (of (true ∷ false ∷ [])) SS.S SS.os₀

    o₁ : O N S1 (out false)
    o₁ = cut-in (of (true ∷ false ∷ [])) SS.S SS.os₁

    nC₀ : Values.Nth (O N) 0 S0 true
    nC₀ = Values.first o₀ λ x → SS.os-min (o-in x)

    nC₁ : Values.Nth (O N) 1 S1 false
    nC₁ = Values.next nC₀ o₁ SS.S01 λ x lt → SS.os-nx (o-in x) lt

    -- The blocker ends at `T′`, there only.
    blk-end : enter (CcJ.fD 1 O Lc N true) SS.bq SS.T′ end
    blk-end = ent (3 + N) n (F true) {SS.ℓ₁ N} (SS.u₁ N) SS.bq (cut-in (F true) SS.bq SS.blk-end)

    blk-uniq : ∀ {c′} → Lc true SS.bq N c′ end → c′ ≡ SS.T′
    blk-uniq x = end-uniq SS.Iblk (tr-in (3 + N) n (F true) (den-ex SS.D₁ N) (SS.u₁ N) SS.bq x) SS.blk-end

    e₀-uniq : ∀ {c′} → Bq.Ends 0 [] c′ → c′ ≡ SS.T′
    e₀-uniq (q , a , _ , Values.first x mn , Bq.room _ , ((xe , _) , _)) with os-val (o-in x)
    ... | inj₁ (refl , refl) = blk-uniq xe
    ... | inj₂ (refl , refl) = ⊥-elim (≺-irrefl {S0} (≺-≼-≺ {S0} {S1} {S0} SS.S01 (mn o₀)))
    e₀-uniq (_ , _ , _ , _ , Bq.freed () _ , _)
    e₀-uniq (_ , _ , _ , _ , Bq.queued () _ _ _ _ , _)

    e₀ : Bq.Ends 0 [] SS.T′
    e₀ = S0 , true , SS.bq , nC₀ , Bq.room (s≤s z≤n) , (blk-end , SS.bq-T)

    -- The child, queued where the blocker ends.
    sub-src : Bq.Sub 1 S1 SS.Xp false
    sub-src = nC₁ , Bq.queued (s≤s z≤n) SS.S1-T (inj₁ (SS.T′ , e₀ , refl)) (inj₁ (SS.T′ , e₀ , ≼-refl {SS.T′})) nk
      where
        nk : ¬ Bq.Kth (_≺ SS.T′) (Bq.Sched 1) 0
        nk (inj₁ (c′ , ec , lt)) = ≺-irrefl {SS.T′} (subst (_≺ SS.T′) (e₀-uniq ec) lt)
        nk (inj₂ ())

    -- The child runs there only.
    sub-at : ∀ {i q s′} → Bq.Sub i q s′ false → s′ ≡ SS.Xp
    sub-at (nq , st) with os-val (o-in (nth-val nq))
    ... | inj₁ (_ , ())
    ... | inj₂ (refl , refl) with nth-inj nq nC₁
    ...   | refl with st
    ...     | Bq.room (s≤s ())
    ...     | Bq.freed _ (inj₁ (c′ , ec , lt)) = ⊥-elim (≺-irrefl {SS.T′} (≺-trans {SS.T′} {S1} {SS.T′} (subst (_≺ S1) (e₀-uniq ec) lt) SS.S1-T))
    ...     | Bq.freed _ (inj₂ ())
    ...     | Bq.queued _ _ (inj₁ (c′ , ec , refl)) _ _ = cong (_⊕ [ ix 1 ]) (e₀-uniq ec)
    ...     | Bq.queued _ _ (inj₂ ()) _ _

  -- THE CHILD'S BOUNDARIES ARE THE SHARE'S.
  share-bd← : ∀ {β : BdEnv (⊤ ∷ Θ)} {b g} → bd n (F false) SS.ℓ₁ SS.u₁ β SS.Xp N b g → bd n SS.Sh SS.ℓ₁ SS.u₁ β SS.S N b g
  share-bd← {g = free}   y = laneB o₁ (1 , false , nC₁) (1 , SS.Xp , sub-src , y) λ ()
  share-bd← {g = held r} y = laneH o₁ (1 , false , nC₁) (1 , SS.Xp , sub-src , y) λ ()

  -- AND THE SHARE'S ARE THE CHILD'S, where the blocker hangs nowhere.
  share-bd→ : ∀ {β : BdEnv (⊤ ∷ Θ)} {b g} → (∀ {q b′ g′} → bd n (F true) SS.ℓ₁ SS.u₁ β q N b′ g′ → ⊥)
            → bd n SS.Sh SS.ℓ₁ SS.u₁ β SS.S N b g → bd n (F false) SS.ℓ₁ SS.u₁ β SS.Xp N b g
  share-bd→ nb (outerB ())
  share-bd→ nb (laneB {a = true} _ _ (_ , _ , _ , y) _) = ⊥-elim (nb y)
  share-bd→ {β} {b} nb (laneB {a = false} _ _ (_ , _ , sb , y) _) = subst (λ z → bd n (F false) SS.ℓ₁ SS.u₁ β z N b free) (sub-at sb) y
  share-bd→ nb (laneH {a = true} _ _ (_ , _ , _ , y) _) = ⊥-elim (nb y)
  share-bd→ {β} {b} nb (laneH {a = false} {r = r} _ _ (_ , _ , sb , y) _) = subst (λ z → bd n (F false) SS.ℓ₁ SS.u₁ β z N b (held r)) (sub-at sb) y
