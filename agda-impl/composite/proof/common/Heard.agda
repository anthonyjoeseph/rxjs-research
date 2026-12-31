{-# OPTIONS --safe --guardedness #-}

-- EACH VALUE HEARD, REPLACED BY A LIST: a `spread` or a `filter` over a
-- source shared, by the source's own rows.
module composite.proof.common.Heard where

open import Data.Bool using (true; false; if_then_else_)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (of; connected)
open import denotation.Position using (Pos; Path; ix; sub; last; _⊕_)
open import denotation.Events using (ofᴱ)
open import denotation.EmissionSet using (EmissionSet; out; end; hot; InE; at-out; on-out; at-end; Few; Ended; LaneOf; _≺_; _≼_; enter; ⟦_⟧)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼)
open import denotation.Laws.Worlds using (Ok; Hots; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-reach; of-end-row)
open import sobs.proof.common.Layers using (module EachLayer)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (module Joined; whole; reached)
open import composite.implementation.Operators using (spread)
open import composite.proof.common.Shared using (module Shared; module Ear)
open import composite.proof.common.Strewn using (Strewn; strewn-merge)

-- A list of one, or none.
one-row : ∀ {A : Set} b {a : A} {s k e} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k e → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
one-row true  at-out          = inj₁ refl
one-row true  (on-out at-end) = inj₂ refl
one-row false at-end          = inj₂ refl

one-val : ∀ {A : Set} b {a c : A} {s k} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k (out c) → b ≡ true × c ≡ a × k ≡ s ⊕ [ ix 0 ]
one-val true  at-out      = refl , refl , refl
one-val true  (on-out ())
one-val false ()

module Each {A B Y : Set} (s : Unbatched [] A) (b : Unbatched (A ∷ []) B) (open Shared s b) (g : A → List Y) {p : Pos} (okp : Ok (Hots ρ) p) where
  open Ear law few-src p
  open Joined {ρ = ρ} good (λ a → of (g a)) (connected (here refl)) okp public using (JoinT; Done; module J; shows; o; io; past; end-done)

  -- The program read.
  each : Unbatched (A ∷ []) Y
  each = spread g (connected (here refl))

  E : EmissionSet Y
  E = enter (⟦ plain each ⟧ ρ) p

  private
    module Lay = EachLayer g (hot H) p io

  -- Where a value's list is laid.
  seat : Pos → Pos
  seat q = (q ⊕ [ sub p ]) ⊕ [ ix 1 ]

  value-of : ∀ {k y} → E k (out y) → Σ Pos λ q → Σ A λ a → H q (out a) × p ≺ q × InE (ofᴱ (seat q) 0 (g a)) k (out y)
  value-of x = go (Lay.vis x tt)
    where
      go : ∀ {k y} → (Σ Pos λ q′ → Lay.Vis k q′ (out y)) → Σ Pos λ q → Σ A λ a → H q (out a) × p ≺ q × InE (ofᴱ (seat q) 0 (g a)) k (out y)
      go (_ , Lay.vlane {a = a} x y) = heard (heard-of x) y
        where
          heard : ∀ {q′ k y} → (Σ Pos λ q → H q (out a) × p ≺ q × q′ ≡ q ⊕ [ sub p ]) → InE (ofᴱ (q′ ⊕ [ ix 1 ]) 0 (g a)) k (out y)
                → Σ Pos λ q → Σ A λ a → H q (out a) × p ≺ q × InE (ofᴱ (seat q) 0 (g a)) k (out y)
          heard (q , h , lt , refl) y = q , a , h , lt , y

  ends-of : ∀ {k} → E k end → Σ Pos λ c → H c end × (p ≺ c × k ≡ c ⊕ [ sub p ] ⊎ c ≼ p × k ≡ p ⊕ [ last ])
  ends-of x = end-of (Lay.end-vend x)

  value-to : ∀ {k y v q a} → Few E v → k ≼ v → H q (out a) → p ≺ q → InE (ofᴱ (seat q) 0 (g a)) k (out y) → E k (out y)
  value-to {k} {y} {v} {q} {a} fe le h lt i = reached (whole shows fe) le (J.lane x tt (past x (i , of-reach (seat q) 0 (g a) {e = out y})) (λ ()) tt)
    where x = hears h tt lt

  end-to : ∀ {v c} → Few E v → (c ⊕ [ sub p ]) ≼ v → H c end → p ≺ c → E (c ⊕ [ sub p ]) end
  end-to {v} {c} fe le h lt = reached (whole shows fe) le (J.oend y ((c ⊕ [ sub p ] , y , ≼-refl {c ⊕ [ sub p ]}) , λ x _ _ _ → over x))
    where
      y = hears h tt lt

      over : ∀ {q a} → o q (out a) → Ended (LaneOf (λ a → ⟦ of (g a) ⟧ ρ) q a) (c ⊕ [ sub p ])
      over {q} {a} x = (q ⊕ [ ix 1 ]) ⊕ [ last ] , past x (of-end-row (q ⊕ [ ix 1 ]) 0 (g a) , of-reach (q ⊕ [ ix 1 ]) 0 (g a) {e = end}) ,
        ≺→≼ {(q ⊕ [ ix 1 ]) ⊕ [ last ]} {c ⊕ [ sub p ]} (subst (_≺ (c ⊕ [ sub p ])) (sym (⊕-assoc q [ ix 1 ] [ last ])) (Lay.past-under x y (Lay.val-end x y) (ix 1 ∷ last ∷ [])))

  -- Each list at finitely many places.
  strewn : (ends : List Path) → (∀ a {k e} {s : Pos} → InE (ofᴱ s 0 (g a)) k e → Σ Path λ zs → zs ∈ ends × k ≡ s ⊕ zs)
         → Σ (List Pos) λ fs → Σ (List Path) λ ps → ∀ {k e} → E k e → Strewn Sources fs ps k
  strewn ends lie = _ , _ , λ (x , _) → strewn-merge {f = λ a → ⟦ of (g a) ⟧ ρ} {ps = [ sub p ] ∷ L.map (λ zs → sub p ∷ ix 1 ∷ zs) ends} (λ h → lift (hears-strewn (λ (x , _) → _ , x) h)) (λ h l → low (heard-of h) (lie _ (proj₁ (proj₁ l)))) x
    where
      lift : ∀ {k} → Strewn Sources [ p ⊕ [ last ] ] [ [ sub p ] ] k → Strewn Sources [ p ⊕ [ last ] ] ([ sub p ] ∷ L.map (λ zs → sub p ∷ ix 1 ∷ zs) ends) k
      lift (inj₁ i)                          = inj₁ i
      lift (inj₂ (y , b , zs , here eq , e)) = inj₂ (y , b , zs , here eq , e)

      low : ∀ {q′ a k} → (Σ Pos λ q → H q (out a) × p ≺ q × q′ ≡ q ⊕ [ sub p ]) → (Σ Path λ zs → zs ∈ ends × k ≡ (q′ ⊕ [ ix 1 ]) ⊕ zs)
          → Strewn Sources [ p ⊕ [ last ] ] ([ sub p ] ∷ L.map (λ zs → sub p ∷ ix 1 ∷ zs) ends) k
      low (q , (x , _) , _ , refl) (zs , i , refl) =
        inj₂ (q , (_ , x) , sub p ∷ ix 1 ∷ zs , there (∈-map⁺ (λ zs → sub p ∷ ix 1 ∷ zs) i) , trans (⊕-assoc (q ⊕ [ sub p ]) [ ix 1 ] zs) (⊕-assoc q [ sub p ] (ix 1 ∷ zs)))
