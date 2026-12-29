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
open import Data.Nat using (zero; suc)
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
open import quickcheck.Tabled using (Table)
open import simultaneous.CombEnd using (module CombEnd)
open import simultaneous.PosUnder using (sub-between)
open import simultaneous.SrcSeen using (SrcSeen)
open import simultaneous.TableCorr using (Rel)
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
  (ρ : All Table Γ) {Δ} (ρι : Ren Γ Δ) (ρ* : All Table Δ)
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (ad : Admits (lw env) p) (ad* : Admits (lw* env) p*)
  (op : FlatOp) where

  open Flat n f s ρ ρι ρ* env p p* ad ad* using (Src; Lanes; ρ*s; sp*)

  module Of (Os : Src) (Ls : Lanes) (al : Aligned (maps env) ρ p p*) (lk : LinkedOn (maps env) ρ p p*) where
    open CombEnd.Of n f s ρ ρι ρ* env p p* ad ad* op Os Ls al lk
    open CB using (R; rB; Rd)

    -- A source pin's put is seen as another part's from under every other
    -- unpinned row of the flatMap's.
    src-below : ∀ {y e k r l′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Ps k (pin r) → Rel.Put RO k l′ → ¬ k ≡ y
              → ∀ l ls l* ls* zs zs* → FairAt (y ⊕ˡ (l ∷ ls)) (CB.φ′ y ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)
    src-below {y} {k = k} {l′ = l′} x un nl xs pu ne l ls l* ls* zs zs* =
      byEnd y Q
        (λ en → end-walk x en Q
          (SrcSeen.below-pin SS xs pu (end-of x en) tt (end-nl x en) ne l ls (sub (rB 1)) (ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*) zs (ix 0 ∷ zs*))
          (λ xs′ _ _ → proj₂ (SR.fair-below xs′ tt (src-nl xs′) l ls (sub Rd) (ix 1 ∷ last ∷ sub (rB 2) ∷ ix 1 ∷ ix 0 ∷ last ∷ l* ∷ ls*)) zs (ix 0 ∷ zs*) xs pu ne))
        (λ _ → subst (λ v → FairAt (y ⊕ˡ (l ∷ ls)) v asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)) (⊕ˡ-++ (Rel.φ R y) (CB.tail y) (l* ∷ ls*))
          (SrcSeen.below-pin SS xs pu x un nl ne l ls (hd y) (tl y ++ l* ∷ ls*) zs (ix 0 ∷ zs*)))
      where
        Q : Pos → Set₁
        Q v = FairAt (y ⊕ˡ (l ∷ ls)) (v ⊕ˡ (l* ∷ ls*)) asPut (k ⊕ˡ zs) ((l′ ⊕ [ ix 0 ]) ⊕ˡ zs*)

    -- A row of the flatMap's cuts a source pin's connect as its image does.
    src-past : ∀ {y e k r l′ p′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Ps k (pin r) → Rel.Put RO k l′
             → TR (Tab* n (wk ρι) s ρ*s sp*) l′ (pin p′) → CB.φ′ y ≺ p′ → y ≺ r
    src-past {y} {r = r} {p′ = p′} x un nl xs pu y* = byEnd y (λ v → v ≺ p′ → y ≺ r)
        (λ en → end-walk x en (λ v → v ≺ p′ → y ≺ r)
          (λ lt → SrcSeen.pin-past SS xs pu y* (end-of x en) tt (end-nl x en) (up′ (Rel.φ R y) (sub (rB 1) ∷ t) lt))
          (λ xs′ _ _ lt → SR.pin-own xs′ tt (src-nl xs′) xs pu y* (up′ (Rel.φ RO y) (sub Rd ∷ t′) lt)))
        (λ _ lt → SrcSeen.pin-past SS xs pu y* x un nl (up′ (Rel.φ R y) (CB.tail y) lt))
      where
        up′ : ∀ z zs → (z ⊕ˡ zs) ≺ p′ → z ≺ p′
        up′ z zs lt = ≼-≺-≺ {z} {z ⊕ˡ zs} {p′} (≼-ˡ z zs) lt

    -- Before a later row, it lies before the row's image, over it never.
    private
      ahead : ∀ {y e k r l′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Ps k (pin r) → Rel.Put RO k l′ → k ≺ y
            → (l′ ⊕ [ ix 0 ]) ≺ (CB.φ′ y ⊕ [ ix 0 ]) × ¬ (l′ ⊕ [ ix 0 ]) ⊑ (CB.φ′ y ⊕ [ ix 0 ])
      ahead {y} {k = k} {l′ = l′} x un nl xs pu lt = Equivalence.to o (≺-trans {k} {y} {y ⊕ [ ix 0 ]} lt (≺-ext y [])) , na
        where
          F : Ahead k (l′ ⊕ [ ix 0 ]) (y ⊕ [ ix 0 ]) (CB.φ′ y ⊕ [ ix 0 ])
          F = fair-ord (src-below x un nl xs pu (λ { refl → ≺-irrefl {k} lt }) (ix 0) [] (ix 0) [] [] [])
          o  = proj₁ F
          na = proj₁ (proj₂ F)

    src-before : ∀ {y e k r l′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Ps k (pin r) → Rel.Put RO k l′ → k ≺ y
               → (l′ ⊕ [ ix 0 ]) ≼ CB.φ′ y
    src-before {y} {l′ = l′} x un nl xs pu lt = first-kid {l′ ⊕ [ ix 0 ]} {CB.φ′ y} (proj₁ (ahead x un nl xs pu lt))

    src-apart : ∀ {y e k r l′} → Pc y e → Unpinned e → ¬ Rel.Late R y → Ps k (pin r) → Rel.Put RO k l′ → k ≺ y
              → ¬ (l′ ⊕ [ ix 0 ]) ⊑ CB.φ′ y
    src-apart x un nl xs pu lt h = proj₂ (ahead x un nl xs pu lt) (⊑-trans h ([ ix 0 ] , refl))
