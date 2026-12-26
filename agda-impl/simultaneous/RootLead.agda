{-# OPTIONS --safe --guardedness #-}

-- AN INSTANT'S LEADING ROW IS CLEAR WHERE A ROW OF ITS IMAGE'S INSTANT IS
-- (`lead`): a closed program's plain hang past an instant's leading row
-- has its elaborated hang past every elaborated row of that instant, the
-- subscribe frame aside.  A boundary at or before the row would have its
-- partner between the two elaborated rows, so in their instant, and so
-- lie in the leading row's; but a boundary's instant is begun before it
-- by a row (`simultaneous.TreeHeld.Backed.led`), or it is the instant's
-- root, which leads no row (`simultaneous.TreeOff.tree-off`).
--
-- Only at the root: below it, a reader's boundaries include its hot's from
-- before its subscription, which lie mid-instant before a lead the
-- reader's own run never orders against them.
module simultaneous.RootLead where

open import Data.Bool using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs)
open import denotation.Position using (Pos; root; _≟ᵖ_; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Ev; Unpinned; _≺_; _≼_)
open import denotation.Laws.Modulus using (≼-trans; ≼-or-≻; ≼-split; ≺-irrefl; ≺-≼-≺)
open import denotation.Laws.Worlds using (_⊑_)
open import simultaneous.Horizon using (hold)
open import simultaneous.Instants using (btw)
open import simultaneous.Readings using (instantOf; rootOf)
open import simultaneous.RootDeep using (ok-root; backed; root-hold; root-off)
open import simultaneous.RootSame using (module Same)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Settled using (reaches)
open import simultaneous.TableCorr using (module Rel)
open import simultaneous.TreeHeld using (Backed)
open import simultaneous.TableTop using (Top; module Top)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

-- An instant's root leads its rows.
root-⊑ : ∀ {b k} → b ≡ rootOf b → instantOf b ≡ instantOf k → b ⊑ k
root-⊑ {b} {i ∙ q} eq ie = q , trans (cong (_⊕ q) (sym (cong (_∙ []) ie))) (cong (_⊕ q) (sym eq))

module Lead {A : Set} n (o : Obs Timeline [] A) {e : Obs Timeline [] (IE A)} {p*} (T : Top n o e p*) where
  open Top T
  open Rel rel using (φ; Bd)
  open Same rel deaf

  lead : ∀ {N k m e*} → Mine N k → (∀ {k′ e′} → cP N k′ e′ → Unpinned e′ → instantOf k′ ≡ instantOf k → k ≼ k′)
       → cQ N m e* → instantOf m ≡ instantOf (φ N k) → ¬ instantOf m ≡ instantOf p* → ClQ N m → ClP N k
  lead {N} {k} {m} o′@(_ , x , _) ld y ie nr (reaches cl) = reaches past
    where
    past : ∀ {b g} → Bd N b g → k ≺ b
    past {b} {g} bd with ≼-or-≻ b k
    ... | inj₂ kb = kb
    ... | inj₁ bk with partner bd
    ...   | b* , _ , bd* , at with ≼-or-≻ b* (φ N k)
    ...     | inj₂ φb = ⊥-elim (≺-irrefl {k} (≺-≼-≺ {k} {b} {k} (proj₁ (at o′) φb) bk))
    ...     | inj₁ bφ = ⊥-elim (no (Backed.led (backed true n o root ok-root bd)))
      where
        ib* : instantOf b* ≡ instantOf (φ N k)
        ib* with ≼-split {b*} {φ N k} bφ
        ... | inj₁ lt   = trans (btw m b* (φ N k) (cl bd*) lt ie) ie
        ... | inj₂ refl = refl

        ib : instantOf b ≡ instantOf k
        ib = proj₂ (at o′) ib*

        no : instantOf b ≡ instantOf root ⊎ b ≡ rootOf b ⊎ Σ Pos (λ y → Σ (Ev A) λ e → cP N y e × Unpinned e × y ≺ hold g b × instantOf y ≡ instantOf b) → ⊥
        no (inj₁ eq)                                = nr (trans ie (home→ o′ (trans (sym ib) eq)))
        no (inj₂ (inj₁ rt))                         = root-off true n o bd x (root-⊑ rt ib)
        no (inj₂ (inj₂ (y , _ , y′ , un , yh , iy))) =
          ⊥-elim (≺-irrefl {y} (≺-≼-≺ {y} {b} {y} (≺-≼-≺ {y} {hold g b} {b} yh (root-hold true n o bd)) (≼-trans {b} {k} {y} bk (ld y′ un (trans iy ib)))))
