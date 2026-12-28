{-# OPTIONS --safe --guardedness #-}

-- WHAT A CUT ALIKE BRINGS.  A pair cutting a stream alike orders each of
-- its rows, unshown ones too, and each of their placements two ways
-- (`Lvl`, `Placed`): so the pair is twin to every row not over it.
module simultaneous.CutAlike where


open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import denotation.EmissionSet using (_≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊑-snoc⁺; ⊑-≼)
open import denotation.Position using (_⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.TableFair using (Hid)
open import simultaneous.PosDown using (Aside; as-from; as-to)
open import simultaneous.TablePos using (Lvl; Placed; Alike; Twin; cut; other)
open import simultaneous.TableDen using (AlignedAt; Maps)
open import simultaneous.TableKit using (Rows)

-- A placement past a position's subscription stays placed one label down.
pl-dn : ∀ {q q* y l} → Placed q q* y l → q ≺ y → ∀ x → Placed q q* (y ⊕ [ x ]) l
pl-dn {q} {y = y} (to , nq , nq* , _) qy x = (λ _ → to qy) , nsub , nq* , (λ _ → ≺-trans {q} {y} {y ⊕ [ x ]} qy (≺-ext y []))
  where
    nsub : ¬ (q ⊑ (y ⊕ [ x ]))
    nsub u with ⊑-snoc y u
    ... | inj₁ v  = nq v
    ... | inj₂ eq = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} qy (⊑-≼ (subst (y ⊑_) (sym eq) (⊑-snoc⁺ y))))

-- A row seen alike is placed alike at its image.
lvl-placed : ∀ {q q* y y*} → Lvl q q* y y* → Placed q q* y y*
lvl-placed (to , fr , _ , nq , nq* , _) = to , nq , nq* , fr

-- A row seen alike cuts the pair alike.
lvl-btw : ∀ {z z* h h*} → Lvl z z* h h* → (h ≺ z → h* ≺ z*) × (h* ≺ z* → h ≺ z)
lvl-btw {z} {z*} {h} {h*} (to , fr , _ , nq , nq* , _) =
  (λ hz → other {z*} {h*} nq* (λ zq → ≺-absurd {h} {z} hz (fr zq))) , (λ qz → other {z} {h} nq (λ zh → ≺-absurd {h*} {z*} qz (to zh)))

-- So does a placement.
pl-btw : ∀ {z z* k l} → Placed z z* k l → (k ≺ z → l ≺ z*) × (l ≺ z* → k ≺ z)
pl-btw {z} {z*} {k} {l} (to , nq , nq* , fr) =
  (λ kz → other {z*} {l} nq* (λ zl → ≺-absurd {k} {z} kz (fr zl))) , (λ lz → other {z} {k} nq (λ zk → ≺-absurd {l} {z*} lz (to zk)))

-- A row seen alike and not over the pair is twin to it.
lvl-twin : ∀ {z z* h h*} → Lvl z z* h h* → ¬ h ⊑ z → Twin z z* h h*
lvl-twin (to , fr , ie , nq , nq* , ov) nh =
  mk⇔ to fr
  , mk⇔ (λ e → sym (Equivalence.to ie (sym e))) (λ e → sym (Equivalence.from ie (sym e)))
  , nq , nh , nq* , (λ u → nh (ov u))
