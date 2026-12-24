{-# OPTIONS --guardedness #-}

-- WHAT A CUT ALIKE BRINGS.  A pair cutting a stream alike orders each of
-- its rows, unshown ones too, and each of their placements two ways
-- (`Lvl`, `Placed`): so the pair is twin to every row not over it, and
-- a subscription's pair cuts its scope alike from its alignment alone.
module simultaneous.CutAlike where

open import Data.Bool using (true)

open import Data.List using ([]; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_; lookup)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)

open import denotation.EmissionSet using (Unpinned; _≺_)
open import denotation.Laws.Modulus using (≺-ext; ≺-≼-≺; ≺-trans; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (_⊑_; ⊑-snoc; ⊑-snoc⁺; ⊑-≼)
open import denotation.Position using (_⊕_)
import quickcheck.Tabled as Tb
open import simultaneous.TablePos using (Lvl; Placed; Alike; Twin; Order; ψ; π; late; cut; cut-put; other)
open import simultaneous.TableDen using (AlignedAt; Maps)
open import simultaneous.TableEnv using (EnvCut)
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

private
  lk-hd : ∀ {X Γ} (xs : All Tb.Listed (X ∷ Γ)) → All.head xs ≡ lookup xs (here refl)
  lk-hd (_ ∷ _) = refl

  lk-tl : ∀ {X Y Γ} (xs : All Tb.Listed (X ∷ Γ)) (i : Y ∈ Γ) → lookup (All.tail xs) i ≡ lookup xs (there i)
  lk-tl (_ ∷ _) i = refl

-- AN ALIGNED PAIR CUTS ITS SCOPE ALIKE: its rows and their placements.
env-cut : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → AlignedAt Ψ ρ N z z* → EnvCut Ψ ρ N z z*
env-cut {[]}    Ψ ρ N al = tt
env-cut {X ∷ Γ} Ψ ρ N {z} {z*} al =
  ( (λ { (_ , x , un , nl) → lvl-btw (cut (al (here refl)) (hd x) un nl) })
  , (λ { ((_ , x) , q) kz → proj₁ (pl-btw (cut-put (al (here refl)) (hd x) q)) kz })
  , (λ { ((_ , x) , q) lz → proj₂ (pl-btw (cut-put (al (here refl)) (hd x) q)) lz }) )
  , env-cut (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N
      (λ i → subst (λ L → Alike (Ψ (there i) N) (Rows L) z z*) (sym (lk-tl (ρ N) i)) (al (there i)))
  where
    hd : ∀ {h e} → Rows (All.head (ρ N)) h e → Rows (lookup (ρ N) (here refl)) h e
    hd {h} {e} = subst (λ L → Rows L h e) (lk-hd (ρ N))

-- A scope cut alike places each hot's rows alike.
env-cut-put : ∀ {Γ} (Ψ : Maps Γ) (ρ : ℕ → All Tb.Listed Γ) N {z z*} → EnvCut Ψ ρ N z z* → ∀ {X} (i : X ∈ Γ) {h e l} → Rows (lookup (ρ N) i) h e
            → π (Ψ i N) h l → l ≺ z* → h ≺ z
env-cut-put Ψ ρ N ((_ , _ , pa) , _) (here refl) {h} {e} r pt = pa ((e , subst (λ L → Rows L h e) (sym (lk-hd (ρ N))) r) , pt)
env-cut-put Ψ ρ N (_ , ec) (there i) {h} {e} r =
  env-cut-put (λ i → Ψ (there i)) (λ N′ → All.tail (ρ N′)) N ec i (subst (λ L → Rows L h e) (sym (lk-tl (ρ N) i)) r)

-- AN ALIGNED PAIR IS TWIN TO EVERY ROW IN SCOPE NOT OVER IT.
al-twin : ∀ {Γ} {Ψ : Maps Γ} {ρ : ℕ → All Tb.Listed Γ} {N z z*} → AlignedAt Ψ ρ N z z*
        → ∀ {X} (i : X ∈ Γ) {h e} → Rows (lookup (ρ N) i) h e → Unpinned e → ¬ late (Ψ i N) h → ¬ h ⊑ z → Order true z z* h (ψ (Ψ i N) h)
al-twin al i x un nl nh = lvl-twin (cut (al i) x un nl) nh
