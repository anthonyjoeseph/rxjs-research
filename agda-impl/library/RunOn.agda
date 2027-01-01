{-# OPTIONS --safe --guardedness #-}

-- AN EXHAUST'S RUN OVER LISTED TABLES IS DECIDED: each value's lane listed
-- past its subscription, the run read off the listing.
module library.RunOn where

open import Data.List using ([_]; []; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.Bool using (true; false)
import Data.List as L
open import Data.List.Relation.Unary.Any using (here; there) renaming (map to any-map)
import Data.Maybe as M
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using ([_,_]′)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (T?)
open import denotation.Position using (Pos; _<ᵖ_; ix; _⊕_)
open import denotation.EmissionSet using (_≺_; out; At; module ExhaustOn)
open import denotation.Laws.JoinInv using (cur-val)
open import library.HorizonJoin using (module JoinBd)
import quickcheck.Tabled as Tb
open import library.TableKit using (TR)
open import quickcheck.Tabled.Exact.Base using (Exact; values⁻; values⁺)
open import quickcheck.Tabled.Exact.Exhaust using (module ExhaustRunX)
import denotation.EmissionSet as ES

open JoinBd using (outerB; laneB; laneH)

-- AN EXHAUST'S RUN OVER LISTED TABLES IS DECIDED: each value's lane
-- listed past its subscription, the run read off the listing
-- (`ExhaustRunX`).
module RunOn {X Y : Set} (O : Tb.Listed X) (L : X → Pos → Maybe (Tb.Listed Y)) where
  Lane : X → Pos → ES.EmissionSet Y
  Lane a s = TR (L a s)

  Past : Pos → Tb.Row Y → Set
  Past s r = s ≺ proj₁ r

  lst : Pos → Maybe (Tb.Listed Y) → Tb.Listed Y
  lst s nothing  = [] Tb.⊣ false
  lst s (just l) = filter (λ r → T? (s <ᵖ proj₁ r)) (Tb.rows l) Tb.⊣ false

  lst-exact : ∀ s (mm : Maybe (Tb.Listed Y)) → Exact (lst s mm) (λ k e → TR mm k e × s ≺ k)
  lst-exact s nothing  = record { sound = λ () ; complete = λ { ((_ , () , _) , _) } }
  lst-exact s (just l) = record { sound = snd ; complete = cmp }
    where
      snd : ∀ {k e} → (k , e) ∈ Tb.rows (lst s (just l)) → TR (just l) k e × s ≺ k
      snd r = (l , refl , proj₁ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = Tb.rows l} r)) , proj₂ (∈-filter⁻ (λ r′ → T? (s <ᵖ proj₁ r′)) {xs = Tb.rows l} r)
      cmp : ∀ {k e} → TR (just l) k e × s ≺ k → (k , e) ∈ Tb.rows (lst s (just l))
      cmp ((_ , refl , r) , lt) = ∈-filter⁺ (λ r′ → T? (s <ᵖ proj₁ r′)) r lt

  ls : L.List (Pos × X × Tb.Listed Y)
  ls = L.map (λ v → proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))) (Tb.values (Tb.rows O))

  from-ls : ∀ {q a l} → (q , a , l) ∈ ls → (q , a) ∈ Tb.values (Tb.rows O) × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
  from-ls m = go (∈-map⁻ _ m)
    where
      go : ∀ {q a l} → (Σ (Pos × X) λ v → v ∈ Tb.values (Tb.rows O) × (q , a , l) ≡ (proj₁ v , proj₂ v , lst (proj₁ v ⊕ [ ix 1 ]) (L (proj₂ v) (proj₁ v ⊕ [ ix 1 ]))))
         → (q , a) ∈ Tb.values (Tb.rows O) × l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))
      go (_ , vm , refl) = vm , refl

  exo : Exact O (TR (just O))
  exo = record { sound = λ r → O , refl , r ; complete = λ { (_ , refl , r) → r } }

  exl : ∀ {q a l} → (q , a , l) ∈ ls → Exact l (At Lane q a)
  exl {q} {a} m = go (proj₂ (from-ls m))
    where
      go : ∀ {l} → l ≡ lst (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ])) → Exact l (At Lane q a)
      go refl = lst-exact (q ⊕ [ ix 1 ]) (L a (q ⊕ [ ix 1 ]))

  out-of : ∀ {q a l} → (q , a , l) ∈ ls → TR (just O) q (out a)
  out-of m = O , refl , values⁻ (proj₁ (from-ls m))

  lane-of : ∀ {q a} → TR (just O) q (out a) → Σ (Tb.Listed Y) λ l → (q , a , l) ∈ ls
  lane-of (_ , refl , r) = _ , ∈-map⁺ _ (values⁺ r)

  open ExhaustRunX Lane (TR (just O)) O ls exo exl out-of lane-of using (ran→; →ran)
  open Tb.ExhaustL.Ran O ls (Tb.ExhaustL.runs O ls) using (ranᵇ)

  run? : ∀ q → Dec (ExhaustOn.Run (At Lane) (TR (just O)) q)
  run? q = go (ranᵇ q) refl
    where
      go : ∀ b → ranᵇ q ≡ b → Dec (ExhaustOn.Run (At Lane) (TR (just O)) q)
      go true  e = yes (ran→ q e)
      go false e = no (λ R → no-tf (trans (sym (→ran q (proj₂ (cur-val R)) R)) e))
        where
          no-tf : true ≡ false → ⊥
          no-tf ()

run-dec : ∀ {X Y : Set} (m : Maybe (Tb.Listed X)) (L : X → Pos → Maybe (Tb.Listed Y)) q
        → Dec (ExhaustOn.Run (At (λ a s → TR (L a s))) (TR m) q)
run-dec nothing  L q = no (λ R → none (proj₂ (cur-val R)))
  where
    none : ∀ {X : Set} {k e} → TR {X} nothing k e → ⊥
    none (_ , () , _)
run-dec (just O) L q = RunOn.run? O L q
