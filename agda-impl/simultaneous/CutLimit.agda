{-# OPTIONS --safe --guardedness #-}

-- A CLOSED PROGRAM IS THE LIMIT OF ITS FINITE CUTS, each listed whole
-- (`cut-exact`): at one approximant (`cuts-reach`), and in the meaning
-- (`cuts-mean`), cut and unfolded alike.  So a property of the rows up to
-- a position holds of the meaning once it holds of finite lists
-- (`denotation.Laws.Limit.transfer`).
module simultaneous.CutLimit where

open import Data.List using ([]; length)
open import Data.List.Relation.Unary.All using ([])
import Data.List.Relation.Unary.Any as Any
open import Data.Nat using (ℕ; suc; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs)
open import denotation.Position using (root)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; enter; ⟦_⟧; approx)
open import denotation.Laws using () renaming (from to within)
open import denotation.Laws.Count using (ag-cnt; AgC; AgC-sym; AgC-trans; AgC-mono)
open import denotation.Laws.Cut using (capprox; cut-ne)
open import denotation.Laws.Limit using (Limit; transfer)
open import denotation.Laws.Worlds using (⊑-refl; Ok; Hots)
open import quickcheck.Tabled.Exact.Base using (Exact)
open import quickcheck.Tabled.Exact using ([])
open import simultaneous.Listing using (Listing; listed-ag; listed-exact; listC-ok; listC-exact)

-- Within every count, from some stage on: a limit.
counted : ∀ {A} {c : ℕ → EmissionSet A} {t} → (∀ m {N} → suc (suc m) ≤ N → AgC m t (c N)) → Limit c t
counted ag {q} (ks , few) = suc (suc (length ks)) , λ N le →
  ag-cnt (ag (length ks) le) q (inj₁ (ks , ≤-refl , λ x lt → inj₂ (Any.map (λ { refl → ⊑-refl _ }) (few x lt))))

module _ {A : Set} (o : Obs Timeline [] A) p (ok : Ok (Hots []) p) where
  cuts-reach : ∀ n → Limit (λ N → enter (capprox N n o []) p) (enter (approx n o []) p)
  cuts-reach n = counted λ m le → AgC-sym (cut-ne le n o [] (λ ()) p ok)

  cuts-mean : Limit (λ N → enter (capprox N N o []) p) (enter (⟦ o ⟧ []) p)
  cuts-mean = counted λ m {N} le →
    AgC-trans (AgC-mono (≤-trans (n≤1+n _) (≤-trans (n≤1+n _) le)) (within N o [] (λ ()) p ok)) (AgC-sym (cut-ne le N o [] (λ ()) p ok))

cut-exact : ∀ {A} N n (o : Obs Timeline [] A) p → Exact (proj₁ (listC-ok N n o tt p)) (enter (capprox N n o []) p)
cut-exact N n o p = let lc = proj₂ (listC-ok N n o tt p) in listC-exact N n o [] p (proj₁ lc) (proj₂ lc)

-- WHEREVER FINITELY MANY ROWS PRECEDE, THE MEANING'S ARE LISTED: a cut's
-- are.  Sealed: consumers read its type, never its body.
opaque
  listed-at : ∀ {A} (o : Obs Timeline [] A) p → Ok (Hots []) p → Listing (enter (⟦ o ⟧ []) p)
  listed-at o p ok {q} = transfer (cuts-mean o p ok) listed-ag λ N _ → listed-exact (cut-exact N N o p) q

listed : ∀ {A} (o : Obs Timeline [] A) → Listing (enter (⟦ o ⟧ []) root)
listed o = listed-at o root (tt , λ ())
