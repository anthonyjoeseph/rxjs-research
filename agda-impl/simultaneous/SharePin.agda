{-# OPTIONS --safe --guardedness #-}

-- A SOURCE PIN AGAINST THE FLATMAP'S IMAGES (`SharePin`): the share puts
-- a source pin one label under the source's put, apart from every image
-- of the combined run's, whose end lies down the lanes' flatMap's end or
-- the source's (`CombEnd.end-walk`).
module simultaneous.SharePin where

open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; _<ˡ_; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (Unpinned; pin; _≺_; _≼_)
open import denotation.Laws.Modulus using (≺-trans; ≼-≺-≺; ≺→≼; ≺-ext; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-≼; ⊕-assoc; ⊕-identityʳ)
import quickcheck.Tabled as Tb
open import simultaneous.CombEnd using (module CombEnd)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.Listing using (UncutEnv)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableCorr using (OkAt; Rel)
open import simultaneous.TableDen using (Admits; Aligned)
open import simultaneous.TableEnv using (EnvR; lw; lw*; maps)
open import simultaneous.TableFair using (LinkedOn; fair-ord)
open import simultaneous.TableFlat using (module Flat; ≼-ˡ)
open import simultaneous.TableKit using (TR)
open import simultaneous.TablePos using (Ahead; Ren; Tab*; asPut; wk; _⊕ˡ_; ⊕-ˡ; ⊕ˡ-++)
open import simultaneous.TableRows using (part-≺)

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

module SharePin {Γ A B} n (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A)
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*)
  {Sp} (op : FlatOp) where

  open Flat n f s ρ uρ ρι ρ* uρ* env p p* ad ad* using (Src; Lanes; LanesCoh; ρ*s; sp*)

  module Of (Os : Src Sp) (Ls : Lanes) (Lc : LanesCoh Ls) (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where
    open CombEnd.Of n f s ρ uρ ρι ρ* uρ* env p p* ad ad* op Os Ls Lc al lk
    open CB using (R; rB; Rd)

    -- A source pin's put is seen as another part's from under every other
    -- unpinned row of the flatMap's.
    src-below : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → ¬ k ≡ y
              → ∀ l ls l* ls* zs zs* → FairAt N (y ⊕ˡ (l ∷ ls)) (CB.φ′ N y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
    src-below N {y} {k = k} {l′ = l′} x un nl xs pu ne l ls l* ls* zs zs* =
      byEnd N y Q
        (λ en → end-walk N x en Q
          (SrcSeen.below-pin SS N xs pu (end-of {N} x en) tt (end-nl N x en) ne l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*) zs (ix 0 ∷ zs*))
          (λ xs′ _ _ → proj₂ (SR.fair-below N xs′ tt (src-nl N xs′) l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*)) zs (ix 0 ∷ zs*) xs pu ne))
        (λ _ → subst (λ v → FairAt N (y ⊕ˡ (l ∷ ls)) v asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)) (⊕ˡ-++ (Rel.φ R N y) (CB.tail N y) (l* ∷ ls*))
          (SrcSeen.below-pin SS N xs pu x un nl ne l ls (hd N y) (tl N y ++ l* ∷ ls*) zs (ix 0 ∷ zs*)))
      where
        Q : Pos → Set₁
        Q v = FairAt N (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)

    -- A row of the flatMap's cuts a source pin's connect as its image does.
    src-past : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′ p′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′
             → TR (Tab* n (wk ρι) s ρ*s sp* N) l′ (pin p′) → CB.φ′ N y ≺ p′ → y ≺ r
    src-past N {y} {r = r} {p′ = p′} x un nl xs pu y* = byEnd N y (λ v → v ≺ p′ → y ≺ r)
        (λ en → end-walk N x en (λ v → v ≺ p′ → y ≺ r)
          (λ lt → SrcSeen.pin-past SS N xs pu y* (end-of {N} x en) tt (end-nl N x en) (up′ (Rel.φ R N y) (sub (rB 1) ∷ t) lt))
          (λ xs′ _ _ lt → SR.pin-own N xs′ tt (src-nl N xs′) xs pu y* (up′ (Rel.φ RO N y) (sub Rd ∷ t′) lt)))
        (λ _ lt → SrcSeen.pin-past SS N xs pu y* x un nl (up′ (Rel.φ R N y) (CB.tail N y) lt))
      where
        up′ : ∀ z zs → (z ⊕ˡ zs) ≺ p′ → z ≺ p′
        up′ z zs lt = ≼-≺-≺ {z} {z ⊕ˡ zs} {p′} (≼-ˡ z zs) lt

    -- Before a later row, it lies before the row's image, over it never.
    private
      ahead : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
            → (l′ ⊕ [ ix 0 ]) ≺ (CB.φ′ N y ⊕ [ ix 0 ]) × ¬ (l′ ⊕ [ ix 0 ]) ⊑ (CB.φ′ N y ⊕ [ ix 0 ])
      ahead N {y} {k = k} {l′ = l′} x un nl xs pu lt = Equivalence.to o (≺-trans {k} {y} {y ⊕ [ ix 0 ]} lt (≺-ext y [])) , na
        where
          F : Ahead k (l′ ⊕ [ ix 0 ]) (y ⊕ [ ix 0 ]) (CB.φ′ N y ⊕ [ ix 0 ])
          F = fair-ord (src-below N x un nl xs pu (λ { refl → ≺-irrefl {k} lt }) (ix 0) [] (ix 0) [] [] [])
          o  = proj₁ F
          na = proj₁ (proj₂ F)

    src-before : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
               → (l′ ⊕ [ ix 0 ]) ≼ CB.φ′ N y
    src-before N {y} {l′ = l′} x un nl xs pu lt = first-kid {l′ ⊕ [ ix 0 ]} {CB.φ′ N y} (proj₁ (ahead N x un nl xs pu lt))

    src-apart : ∀ N ⦃ _ : OkAt Sp N ⦄ {y e k r l′} → Pc N y e → Unpinned e → ¬ Rel.Late R N y → Ps N k (pin r) → Rel.Put RO N k l′ → k ≺ y
              → ¬ (l′ ⊕ [ ix 0 ]) ⊑ CB.φ′ N y
    src-apart N x un nl xs pu lt h = proj₂ (ahead N x un nl xs pu lt) (⊑-trans h ([ ix 0 ] , refl))
