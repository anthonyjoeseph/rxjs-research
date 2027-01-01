{-# OPTIONS --safe --guardedness #-}

-- TWO READINGS MERGED, AND A CONNECT, ANSWER where their parts do: a
-- question put to the whole is put to each part, and an answer there is one
-- of the whole's (`Pair.pair-at`, `conn-at`).
module library.PairAnswers where

open import Data.Bool using (Bool; true; false)
open import Data.Bool.Properties using (T-≡)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (nothing)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Tree using (mergeᶠ; of)
open import denotation.Position using (Pos; ix; shutAt; _⊕_)
open import denotation.Events using (<ᵖ-part)
open import denotation.EmissionSet using (out; EmissionSet; Few; Den; hot; enter; _≺_; at-out; on-out; at-end; module Op;
  module Joining; module Connecting)
open import denotation.Laws.Connect using (ok₀)
open import denotation.Laws.Worlds using (Ok; Lawful; InvD; _∪ʰ_; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-inv; of-reach; of-rows; of-in)
open import library.Asking using (Asked; ahead)
open import library.Begun using (Found; Ans; At; cut; before-down; vac-at; kid-ok; joiner-ans; excused; answer; found)
open import library.Keeps using (own-ix; own-last; of-keep)
open import library.Spread using (past-sub)
open import library.SrcAt using (Or; Src; module Src; src-at)

open Found
open Ans
open At

of-at : ∀ {A : Set} (xs : List A) {C P p} → At (Op.of xs) C P p
of-at xs = vac-at λ {u} _ → inj₂ (of-keep (λ {q} {l} → before-down u {q} {l}) xs)

few-list : ∀ {A : Set} (xs : List A) s {w} → Few (enter (Op.of xs) s) w
few-list xs s = of-rows s 0 xs , λ { (r , _) _ → of-in s 0 xs r }

------------------------------------------------------------------------
-- Two readings merged

module Pair {B : Set} {H p} (ok : Ok H p) (d : Bool → Den B) (Id : ∀ b → InvD H (d b)) where
  both : List Bool
  both = true ∷ false ∷ []

  outer : EmissionSet Bool
  outer = enter (Op.of both) p

  s₁ s₂ : Pos
  s₁ = (p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  s₂ = (p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

  o₁ : outer (p ⊕ [ ix 0 ]) (out true)
  o₁ = at-out , of-reach p 0 both {p ⊕ [ ix 0 ]} {out true}

  o₂ : outer (p ⊕ [ ix 1 ]) (out false)
  o₂ = on-out at-out , of-reach p 0 both {p ⊕ [ ix 1 ]} {out false}

  ok₁ : Ok H s₁
  ok₁ = kid-ok ok (of-inv both p ok) o₁

  ok₂ : Ok H s₂
  ok₂ = kid-ok ok (of-inv both p ok) o₂

  first : ∀ zs → (s₁ ⊕ zs) ≺ s₂
  first zs = subst (_≺ s₂) (sym (trans (⊕-assoc (p ⊕ [ ix 0 ]) [ ix 1 ] zs) (⊕-assoc p [ ix 0 ] (ix 1 ∷ zs))))
               (subst ((p ⊕ (ix 0 ∷ ix 1 ∷ zs)) ≺_) (sym (⊕-assoc p [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} (ix 1 ∷ zs) [ ix 1 ] refl)))

  module _ {C : Pos → Set} {P : B → Set} where
    pair-at : At (d true) (λ u → C u ⊎ Found P u (enter (d false) s₂)) P s₁ → At (d false) (λ u → C u ⊎ Found P u (enter (d true) s₁)) P s₂
            → At (Op.flatMap (mergeᶠ nothing) d (Op.of both)) C P p
    pair-at g h .reads {u} lt = joiner-ans
      (λ { (on-out (on-out at-end) , _) a → λ _ → Asked.past a (ahead {p} {u} [] own-last lt) })
      (λ { (at-out , _) _ (z , _) _ v a k → g .reads lt₁ .answers z v a λ
             { (excused (inj₁ c)) → k (excused c) ; (excused (inj₂ r)) → k (answer (put₂ r)) ; (answer r) → k (answer (put₁ r)) }
         ; (on-out at-out , _) _ (z , _) _ v a k → h .reads lt₂ .answers z v a λ
             { (excused (inj₁ c)) → k (excused c) ; (excused (inj₂ r)) → k (answer (put₁ r)) ; (answer r) → k (answer (put₂ r)) }
         ; (on-out (on-out ()) , _) })
      where
        lt₁ : s₁ ≺ shutAt u
        lt₁ = ahead {p ⊕ [ ix 0 ]} {u} [] own-ix (ahead {p} {u} [] own-ix lt)

        lt₂ : s₂ ≺ shutAt u
        lt₂ = ahead {p ⊕ [ ix 1 ]} {u} [] own-ix (ahead {p} {u} [] own-ix lt)

        put₁ : Found P u (enter (d true) s₁) → Found P u _
        put₁ r = found (Joining.lane o₁ tt (r .row , past-sub (Id true s₁ ok₁) (r .row)) (λ ()) tt) (r .is) (r .from) (r .to)

        put₂ : Found P u (enter (d false) s₂) → Found P u _
        put₂ r = found (Joining.lane o₂ tt (r .row , past-sub (Id false s₂ ok₂) (r .row)) (λ ()) tt) (r .is) (r .from) (r .to)

conn-at : ∀ {A B : Set} {H p} {s : Den A} {F : Den A → Den B} (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) (ok : Ok H p)
        → ∀ {C} {Pₛ : A → Set} {P : B → Set} → At s C Pₛ (p ⊕ [ ix 1 ])
        → (∀ {t} → Src H s (p ⊕ [ ix 1 ]) (Or C p) Pₛ t → Ok (H ∪ʰ t) (p ⊕ [ ix 0 ]) → At (F (hot t)) (Or C p) P (p ⊕ [ ix 0 ]))
        → At (Op.connect s F) C P p
conn-at {p = p} {s} {F} Is IF ok {C} {Pₛ} {P} g body .reads {u} lt = cut λ
  { (Connecting.body x , _) v a k → body (src-at {s = s} {F} Is IF ok g) (ok₀ {s = s} {F} Is IF p ok) .reads (ahead {p} {u} [] own-ix lt) .answers x v a λ
    { (excused (inj₁ c)) → k (excused c)
    ; (excused (inj₂ h)) → h lt
    ; (answer r)         → k (answer (found (Connecting.body (r .row)) (r .is) (r .from) (r .to))) } }
