{-# OPTIONS --safe --guardedness #-}

-- PAIRS SEEN FROM UNDER ROWS: what one subscription sees of a pair, carried
-- to another (`recast`), to a sibling under one value (`sibling`), and back
-- up a walk (`as-back`, `as-over`).
module library.FairRows where

import quickcheck.Tabled as Tb
import Data.List as L
import denotation.EmissionSet as ES
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All; lookup; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (mk⇔; Equivalence; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)
open import denotation.Position using (Label; _⊕_; sub; cascade; ix)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊕-identityʳ; ⊑-refl; here; ⊑-trans)
open import library.Readings using (instantOf; inst-⊕)
open import library.TableKit using (Rows)
open import library.TableDen using (Maps)
open import library.TablePos using (Linked; linked-l*; linked-r*; Order; Twin; ord-down; _⊕ˡ_; inst-ˡ; asRow; asPut; asRead;
  asRoot; ns-ix; NoSub; lane-up; ψ; Mode; lane-snoc; ⊕-ˡ; ord-ext; ord-back; Ahead)
open import library.PosDown using (Aside; lane-dn; two-off)
open import library.TakeKit using (Lab; snoc-≺)
open import library.TableFair using (Fair; fair; clears; Seated; seat-lanes; seat-at; roots; Live; LinkedOn; Cue; over;
  Abroad; mkAbroad; hangs; makers; readers; fair-wk; seat-wk)
open import library.PosPinch using (Inner)

-- A failing value's labels name no lane.
lab-ns : ∀ {l} → Lab l → NoSub [ l ]
lab-ns (inj₁ refl) = ns-ix
lab-ns (inj₂ refl) (here ())
lab-ns (inj₂ refl) (there ())

lab-sub : ∀ {l v} → Lab l → ¬ l ≡ sub v
lab-sub (inj₁ refl) ()
lab-sub (inj₂ refl) ()

-- TWO ROWS UNDER ONE VALUE, one seen from whatever subscribes under the
-- other: ordered by their labels on both sides, in one instant, under the
-- same lanes and creators, which each sees as the other does.
module _ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N : ℕ} where

  sib-twin : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Twin (o ⊕ [ l ]) (o* ⊕ [ l ]) (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sib-twin {o} {o*} {l} {l′} a b ne =
      mk⇔ (snoc-≺ {o} {o*} a b) (snoc-≺ {o*} {o} a b)
    , mk⇔ (λ _ → trans (inst-⊕ o* _) (sym (inst-⊕ o* _))) (λ _ → trans (inst-⊕ o _) (sym (inst-⊕ o _)))
    , two-off o ne , two-off o (λ e → ne (sym e)) , two-off o* ne , two-off o* (λ e → ne (sym e))

  sibling : ∀ {o o* l l′} → Lab l → Lab l′ → ¬ l ≡ l′ → Linked o o* → (∀ m ms m* ms* → Seated Ψ ρ N (o ⊕ˡ (m ∷ ms)) (o* ⊕ˡ (m* ∷ ms*)))
          → ∀ zs zs* → Fair Ψ ρ N ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRow (o ⊕ [ l′ ]) (o* ⊕ [ l′ ])
  sibling {o} {o*} {l} {l′} a b ne lk st zs zs* =
    fair (ord-down {asRow} {o ⊕ [ l′ ]} {o* ⊕ [ l′ ]} {o ⊕ [ l ]} {o* ⊕ [ l ]} zs zs* (sib-twin {o} {o*} b a (λ e → ne (sym e))))
      (linked-l* (linked-r* lk [ l′ ]) [ l′ ]) (clears s′) (seat-lanes s′) rf
      (λ {_} {_} {r} {r*} e e* → roots s (trans (inst-ˡ o (l ∷ zs)) (trans (sym (inst-⊕ o _)) e)) (trans (inst-ˡ o* (l ∷ zs*)) (trans (sym (inst-⊕ o* _)) e*)))
    where
      s  = st l zs l zs*
      s′ = st l′ [] l′ []

      rf : ∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → o ⊕ [ l′ ] ≡ h ⊕ˡ (sub x ∷ ys) → o* ⊕ [ l′ ] ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*)
         → Fair Ψ ρ N ((o ⊕ [ l ]) ⊕ˡ zs) ((o* ⊕ [ l ]) ⊕ˡ zs*) asRead x x*
      rf i {h} {x} {ys} {x*} {ys*} lv e e* with lane-up o [ l′ ] {h} {x} {ys} (lab-ns b) e | lane-up o* [ l′ ] {ψ (Ψ i N) h} {x*} {ys*} (lab-ns b) e*
      ... | ws , w | ws* , w* = seat-at s i {h} {x} {ws ++ (l ∷ zs)} {x*} {ws* ++ (l ∷ zs*)} lv
                                  (lane-dn {o} {h} {x} {ws} (l ∷ zs) w) (lane-dn {o*} {ψ (Ψ i N) h} {x*} {ws*} (l ∷ zs*) w*)

-- An order holds the second pair over the first in no case.
ord-over : ∀ b {u u* y y*} → Order b u u* y y* → ¬ y ⊑ u
ord-over asRow  (_ , _ , _ , over , _) = over
ord-over asRead (_ , _ , _ , over , _) = over
ord-over asPut  (_ , _ , _ , over)     = over
ord-over asRoot (_ , _ , over , _)     = over

-- A shown or put row is one of its hot's.
cue-row : ∀ {Γ X} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N} {i : X ∈ Γ} {h m} → Cue Ψ ρ N i h m → Σ _ (Rows (lookup (ρ N) i) h)
cue-row (inj₁ ((e , r , _) , _)) = e , r
cue-row (inj₂ (r , _))           = r

-- A pair seen from another subscription, given what is seen there of
-- whatever its lanes read and whatever made it.
recast : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N p p* q q* b u u*} → Fair Ψ ρ N p p* b u u* → Order b u u* q q*
       → (∀ {X} (i : X ∈ Γ) {h x ys x* ys*} → Live Ψ ρ N i h → u ≡ h ⊕ˡ (sub x ∷ ys) → u* ≡ ψ (Ψ i N) h ⊕ˡ (sub x* ∷ ys*) → Fair Ψ ρ N q q* asRead x x*)
       → (∀ {t l r r*} → instantOf u ≡ cascade t r l → instantOf u* ≡ cascade t r* l → Fair Ψ ρ N q q* Mode.asRoot r r*)
       → Fair Ψ ρ N q q* b u u*
recast (fair _ td cl la _ _) o rf ra = fair o td cl la (λ i {h} {x} {ys} {x*} {ys*} → rf i {h} {x} {ys} {x*} {ys*}) ra

-- An inner child lies in the lanes its parent does.
kid-lane : ∀ {l} → Inner l → ∀ y {h v ys} → y ⊕ [ l ] ≡ h ⊕ˡ (sub v ∷ ys) → Σ (List Label) λ ys′ → y ≡ h ⊕ˡ (sub v ∷ ys′)
kid-lane {l} pl y {h} {v} {ys} e with lane-snoc y l {h} {v} {ys} e
kid-lane {l} pl y e | inj₂ r = r
kid-lane {l} () y e | inj₁ (_ , refl)

-- A subscription live in a scope is live in the scope's tail.
lk-tail : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {Sp q q*}
        → LinkedOn Ψ (λ N → t N ∷ ρ N) Sp q q* → LinkedOn (λ i → Ψ (there i)) ρ Sp q q*
lk-tail {t = t} {ρ} lk N = proj₁ (lk N) , (λ i → proj₁ (proj₂ (lk N)) (there i)) , seat-wk {t = t} {ρ = ρ} (proj₂ (proj₂ (lk N)))

-- What is abroad with a hot fewer.
abroad-wk : ∀ {Γ X} {Ψ : Maps (X ∷ Γ)} {t : ℕ → Tb.Listed X} {ρ : ℕ → All Tb.Listed Γ} {N w w*}
          → Abroad Ψ (λ N′ → t N′ ∷ ρ N′) N w w* → Abroad (λ i → Ψ (there i)) ρ N w w*
abroad-wk A = mkAbroad (λ i h → fair-wk (hangs A (there i) h)) (λ i c e e* → fair-wk (makers A (there i) c e e*))
  (λ i c j {h} {x} {ys} {x*} {ys*} l e e* → fair-wk (readers A (there i) c (there j) {h} {x} {ys} {x*} {ys*} l e e*))

-- Two pairs aside down a walk are aside, neither over the other above it.
as-back : ∀ {k m y y*} ys ys* → ¬ k ⊑ y → ¬ y ⊑ k → ¬ m ⊑ y* → ¬ y* ⊑ m → Aside k m (y ⊕ˡ ys) (y* ⊕ˡ ys*) → Aside k m y y*
as-back {k} {m} {y} {y*} ys ys* a b c d (o , _) =
  mk⇔ (λ h → ord-back [] ys* c d (Equivalence.to o (ord-ext [] ys a h))) (λ h → ord-back [] ys a b (Equivalence.from o (ord-ext [] ys* c h)))
  , a , b , c , d

-- A pair ahead of everything under a row is aside from the row.
as-over : ∀ {k m y y*} → ¬ k ⊑ y → (∀ l ls l* ls* → Ahead k m (y ⊕ˡ (l ∷ ls)) (y* ⊕ˡ (l* ∷ ls*))) → Aside k m y y*
as-over {k} {m} {y} {y*} na F = as-back (ix 0 ∷ []) (ix 0 ∷ []) na nb c d (o , a′ , b′ , c′ , d′)
  where
    under : ∀ {z x} zs → z ≡ x ⊕ zs → z ≡ x ⊕ˡ zs
    under {x = x} zs e = trans e (⊕-ˡ x zs)

    F₀ = F (ix 0) [] (ix 0) []
    o  = proj₁ F₀
    c′ = proj₁ (proj₂ F₀)
    d′ = proj₁ (proj₂ (proj₂ F₀))
    b′ = proj₂ (proj₂ (proj₂ F₀))

    nb : ¬ y ⊑ k
    nb ([] , e)     = na ([] , sym (trans (⊕-identityʳ k) (trans e (⊕-identityʳ y))))
    nb (l ∷ ls , e) = proj₂ (proj₂ (proj₂ (F l ls (ix 0) []))) (subst ((y ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y ⊕ˡ (l ∷ ls))))

    c : ¬ m ⊑ y*
    c h = c′ (⊑-trans h ([ ix 0 ] , refl))

    d : ¬ y* ⊑ m
    d ([] , e)     = c ([] , sym (trans (⊕-identityʳ m) (trans e (⊕-identityʳ y*))))
    d (l ∷ ls , e) = proj₁ (proj₂ (proj₂ (F (ix 0) [] l ls))) (subst ((y* ⊕ˡ (l ∷ ls)) ⊑_) (sym (under (l ∷ ls) e)) (⊑-refl (y* ⊕ˡ (l ∷ ls))))

    a′ : ¬ k ⊑ (y ⊕ [ ix 0 ])
    a′ h = [ na , (λ e → b′ (subst ((y ⊕ [ ix 0 ]) ⊑_) (sym e) (⊑-refl (y ⊕ [ ix 0 ])))) ]′ (⊑-snoc y {ix 0} h)
