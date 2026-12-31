{-# OPTIONS --safe --guardedness #-}

-- A SOURCE PIN AGAINST THE FLATMAP'S IMAGES (`SharePin`): the share puts
-- a source pin one label under the source's put, apart from every image
-- of the lanes' flatMap's, the lanes seeing it there (`SrcSeen`).
module sobs.proof.flatMap.share.SharePin where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; _<ˡ_; ix; sub; last; shut; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Ev; Unpinned; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-trans; ≺→≼; ≺-ext; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; ⊕-assoc; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import library.Horizon using (sub-between)
open import library.Listing using (UncutEnv)
open import sobs.proof.flatMap.SrcSeen using (SrcSeen)
open import library.OkAt using (OkAt)
open import sobs.proof.common.RelRecord using (Rel)
open import library.TableDen using (Admits; Aligned)
open import sobs.proof.common.TableEnv using (EnvR; lw; lw*; maps; Out)
open import library.TableFair using (LinkedOn; Fair; fair-ord)
open import sobs.proof.flatMap.TableFlat using (module Flat)
open import library.TableKit using (TR)
open import sobs.proof.flatMap.TableLayers using (module Layers)
open import library.TablePos using (Ahead; Tab; asPut; _⊕ˡ_; ⊕-ˡ)
open import sobs.proof.common.ElabTab using (Ren; TabE; FlatE)
open import library.TableRows using (part-≺)

-- NOTHING LIES BETWEEN A POSITION AND ITS FIRST CHILD.
first-kid : ∀ {z x} → z ≺ (x ⊕ [ ix 0 ]) → z ≼ x
first-kid {z} {x} lt h = go (sub-between {x} {x ⊕ [ ix 0 ]} {z} ([ ix 0 ] , refl) (≺→≼ {x} {z} h) (≺→≼ {z} {x ⊕ [ ix 0 ]} lt))
  where
    past : ∀ {a} w → ix 0 <ˡ a ≡ true → z ≡ x ⊕ (a ∷ w) → ⊥
    past {a} w a< eq = ≺-absurd {z} {x ⊕ [ ix 0 ]} lt
      (subst ((x ⊕ [ ix 0 ]) ≺_) (trans (sym (⊕-ˡ x (a ∷ w))) (sym eq)) (part-≺ x {ix 0} {a} [] w a<))

    go : x ⊑ z → ⊥
    go ([] , eq)               = ≺-irrefl {x} (subst (x ≺_) (trans eq (⊕-identityʳ x)) h)
    go (ix zero ∷ w , eq)      = ⊑-≼ {x ⊕ [ ix 0 ]} {z} (w , trans eq (sym (⊕-assoc x [ ix 0 ] w))) lt
    go (ix (suc m) ∷ w , eq)   = past w refl eq
    go (sub q ∷ w , eq)        = past w refl eq
    go (last ∷ w , eq)         = past w refl eq
    go (shut _ _ ∷ w , eq)     = past w refl eq

module SharePin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ℓ : FlatE Δ A B) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*)
  {Sp} (op : FlatOp) where

  open Flat n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (srcᵉ; Pd; Src; Lanes; LanesCoh; ρ*s; sp*)
  open Layers n f s ρ uρ ρι ℓ ρ* uρ* env p p* ad ad* using (core-rel; core-src)

  module Of (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    private
      R  = core-rel op Os Ls Lc al lk
      RO = Out.rel Os
      SS = core-src op Os Ls Lc al lk

      FairAt : ℕ → _
      FairAt = Fair (maps env) ρ

      Pc : ℕ → Pos → Ev B → Set
      Pc N = TR (Pd op N)

      Ps : ℕ → Pos → Ev A → Set
      Ps N = TR (Tab n s ρ p N)

    -- A source pin's put is seen as another part's from under every other
    -- unpinned row of the flatMap's.
    src-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → ¬ k ≡ y
              → ∀ l ls l* ls* zs zs* → FairAt N (y ⊕ˡ (l ∷ ls)) (Rel.φ R N y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
    src-below N x un nl xs pu ne l ls l* ls* zs zs* = SrcSeen.below-pin SS N xs pu x un nl ne l ls l* ls* zs (ix 0 ∷ zs*)

    -- A row of the flatMap's cuts a source pin's connect as its image does.
    src-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′ p′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′
             → TR (TabE n (srcᵉ false) ρ*s sp* N) l′ (pin p′) → Rel.φ R N y ≺ p′ → y ≺ r
    src-past N x un nl xs pu y* = SrcSeen.pin-past SS N xs pu y* x un nl

    -- Before a later row, it lies before the row's image, over it never.
    private
      ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
            → (l′ ⊕ [ ix 0 ]) ≺ (Rel.φ R N y ⊕ [ ix 0 ]) × ¬ (l′ ⊕ [ ix 0 ]) ⊑ (Rel.φ R N y ⊕ [ ix 0 ])
      ahead N {y} {k = k} {l′ = l′} x un nl xs pu lt = Equivalence.to o (≺-trans {k} {y} {y ⊕ [ ix 0 ]} lt (≺-ext y [])) , na
        where
          F : Ahead k (l′ ⊕ [ ix 0 ]) (y ⊕ [ ix 0 ]) (Rel.φ R N y ⊕ [ ix 0 ])
          F = fair-ord (src-below N x un nl xs pu (λ { refl → ≺-irrefl {k} lt }) (ix 0) [] (ix 0) [] [] [])
          o  = proj₁ F
          na = proj₁ (proj₂ F)

    src-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
               → (l′ ⊕ [ ix 0 ]) ≼ Rel.φ R N y
    src-before N {y} {l′ = l′} x un nl xs pu lt = first-kid {l′ ⊕ [ ix 0 ]} {Rel.φ R N y} (proj₁ (ahead N x un nl xs pu lt))

    src-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
              → ¬ (l′ ⊕ [ ix 0 ]) ⊑ Rel.φ R N y
    src-apart N x un nl xs pu lt h = proj₂ (ahead N x un nl xs pu lt) (⊑-trans h ([ ix 0 ] , refl))
