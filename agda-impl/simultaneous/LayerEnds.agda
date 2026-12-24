{-# OPTIONS --guardedness #-}

-- WHERE A JOINER AND THE CLOSER END: past their outer's end, read off
-- the denotation; and a row of a joiner over an `each` of a hot, under
-- the hot's end, is its reading of it.
module simultaneous.LayerEnds where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List as L
open import Data.Nat using (s≤s)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂; [_,_]′)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_)
open import Tree using (Obs; FlatOp; flatMap; mergeᶠ; switchᶠ; exhaustᶠ; of; connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (end; _≺_)
open import denotation.Laws.Worlds using (Ok; _⊑_; ⊑-trans; ⊕-identityʳ; Lawful; W; W⁼; InvD)
open import simultaneous.RowUnder using (module Under)
import denotation.Laws.Worlds as Wd
open import simultaneous.InvReads using (inv-capproxʳ; Vars; Reads)
open import denotation.Laws.Cut using (capprox; each-cut)
open import denotation.Laws.Reads using (row-is; after-is; capprox-reads) renaming (module Reads to EvReads)
open import denotation.Laws.Worlds.Leaves using (of-end)
open import simultaneous.CombSent using (module EachAt)
open import simultaneous.ConcatTwo using (module Two; starts₀)
import denotation.EmissionSet as ES
open import adequacy.LaneEnd using (join-end; done-over)
open import denotation.Laws.Modulus using (≼-trans; ≺-trans; ≺-irrefl; ≺-ext)
import quickcheck.Tabled as Tb
open import simultaneous.TableKit using (TR; M) renaming (ends to end-m)
open import simultaneous.TableRows using (part-≺)

-- A JOINER ENDS PAST ITS OUTER'S END.
fm-ended : ∀ op {X Y : Set} (F : X → ES.Den Y) (O : ES.Den X) p {k} → ES.enter (ES.Op.flatMap op F O) p k end → ES.Ended (ES.enter O p) k
fm-ended (mergeᶠ nothing)  F O p x = done-over (mergeᶠ nothing) {F = F} {O = ES.enter O p} (join-end (mergeᶠ nothing) F (ES.enter O p) (proj₁ x))
fm-ended (mergeᶠ (just m)) F O p x = done-over (mergeᶠ (just m)) {F = F} {O = ES.enter O p} (join-end (mergeᶠ (just m)) F (ES.enter O p) (proj₁ x))
fm-ended switchᶠ                 F O p x = done-over switchᶠ {F = F} {O = ES.enter O p} (join-end switchᶠ F (ES.enter O p) (proj₁ x))
fm-ended exhaustᶠ                F O p x = done-over exhaustᶠ {F = F} {O = ES.enter O p} (join-end exhaustᶠ F (ES.enter O p) (proj₁ x))

-- THE JOINER OVER AN `each` OF A HOT, its branches read off the tree: a
-- branch function spelled at the use meets the tree's own only by
-- unfolding the denotation, so the branches are never spelled.
core-under-at : ∀ {Γ X Y Z} (H : Pos → Set) (c₁ es : Pos) (ok : Ok H c₁) (no-c₁ : W⁼ H c₁ es → ⊥) K n
                {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → {H′ : Pos → Set} → Lawful t → t es end → (c₁ ⊕ [ last ]) ≺ es → InvD H (ES.hot t)
              → (∀ {h} → H′ h → H h) → (∀ {h} → H′ h → ¬ es ⊑ h)
              → (U : Vars Γ) → (∀ a → Reads n U (g a)) → (∀ {W} (j : W ∈ Γ) → U j → InvD H′ (lookup ρ j))
              → ∀ {l e} → ES.enter (capprox K n o ρ) c₁ l e → es ⊑ l → l ≡ es ⊕ [ sub c₁ ]
core-under-at H c₁ es ok no-c₁ K n {op = op} {g = g} {i} gv refl ρ t eq L te lp It i₁ i₂ U rg ux {l} {e} x le =
  Under.CoreUnder.core-under H c₁ es ok no-c₁ t gv (λ a → capprox K n (g a) ρ) L te lp It i₁ i₂
    (λ a → inv-capproxʳ K n (g a) ρ U (rg a) ux) op
    (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ l e) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x)) le

-- A JOINER OVER AN `each` OF A HOT ENDS PAST THE HOT'S END, its
-- branches read off the tree as `core-under-at`'s are.
each-ended-at : ∀ {Γ X Y Z} c₁ K n {o : Obs Timeline Γ Z} {op : FlatOp} {g : Y → Obs Timeline Γ Z} {i : X ∈ Γ} (gv : X → List Y)
              → o ≡ flatMap op g (flatMap (mergeᶠ nothing) (λ x → of (gv x)) (connected i))
              → (ρ : ES.DenEnv Γ) (t : ES.EmissionSet X) → lookup ρ i ≡ ES.hot t
              → ∀ {k} → ES.enter (capprox K n o ρ) c₁ k end → ES.Ended (ES.enter (ES.hot t) c₁) k
each-ended-at c₁ K n {op = op} {g = g} {i} gv refl ρ t eq {k} x = proj₁ E₁ , proj₁ (proj₂ E₁) , ≼-trans {proj₁ E₁} {proj₁ E₀} {k} (proj₂ (proj₂ E₁)) (proj₂ (proj₂ E₀))
  where
    O : ES.Den _
    O = ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t)
    E₀ : ES.Ended (ES.enter O c₁) k
    E₀ = fm-ended op (λ a → capprox K n (g a) ρ) O c₁
           (subst (λ d → ES.enter (ES.Op.flatMap op (λ a → capprox K n (g a) ρ) (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) d)) c₁ k end) eq (row-is (each-cut K n op g (mergeᶠ nothing) gv i ρ) x))
    E₁ : ES.Ended (ES.enter (ES.hot t) c₁) (proj₁ E₀)
    E₁ = fm-ended (mergeᶠ nothing) (λ x → ES.Op.of (gv x)) (ES.hot t) c₁ (proj₁ (proj₂ E₀))

-- AN `each` OVER A LAWFUL HOT ENDS WHERE ITS READING OF THE HOT DOES:
-- a lane's end lies before the reading's.
module EachTail {X Y : Set} (g : X → List Y) (t : ES.EmissionSet X) (L : Lawful t) (s : Pos) where
  private
    module Mg = ES.Merge (λ x → ES.Op.of (g x)) (ES.enter (ES.hot t) s)

  each-at-end : ∀ {c} → ES.enter (ES.Op.flatMap (mergeᶠ nothing) (λ x → ES.Op.of (g x)) (ES.hot t)) s c end → ES.enter (ES.hot t) s c end
  each-at-end (Mg.oend r _ , _) = r
  each-at-end (Mg.lane _ _ _ _ () , _)
  each-at-end (Mg.lend {q} {a} (ES.shown x _ sr , _) _ (l , _) _ _ ((_ , (rj , _) , c₀c) , _) , _) with of-end (q ⊕ [ ix 1 ]) 0 (g a) (proj₁ l)
  ... | refl = ⊥-elim (EachAt.lane-past g t L s x sr rj c₀c)
  each-at-end (Mg.run () _ , _)
  each-at-end (Mg.rend () _ _ , _)

-- A CONCAT ENDS UNDER ITS FIRST LANE'S END, where that lane ends under
-- some `Z` past its second value and its own end, and its second lane
-- ends under its subscription: never at its outer's end, which comes
-- first, nor in a second lane started before the first ends.
module ConcatUnder {B : Set} (F : Bool → ES.Den B) (Q : Pos) (Z : Pos → Set)
  (fst-end   : ∀ {c} → ES.After (F true) (Q ⊕ [ ix 0 ] ⊕ [ ix 1 ]) c end → Σ Pos λ z → Z z × z ⊑ c)
  (past-z    : ∀ {z} → Z z → (Q ⊕ [ ix 1 ]) ≺ z × (Q ⊕ [ last ]) ≺ z)
  (snd-under : ∀ {s c} → ES.After (F false) s c end → s ⊑ c) where
  open ES.Bounded 1 F (ES.enter (ES.Op.of (true ∷ false ∷ [])) Q)
  module T2 = Two F (ES.enter (ES.Op.of (true ∷ false ∷ [])) Q) Q true false (λ y → y) (λ y → y)

  ≺-⊑ : ∀ {x z c} → z ⊑ c → x ≺ z → x ≺ c
  ≺-⊑ {x} {z} ([] , refl) lt = subst (x ≺_) (sym (⊕-identityʳ z)) lt
  ≺-⊑ {x} {z} ((l ∷ w) , refl) lt = ≺-trans {x} {z} {z ⊕ (l ∷ w)} lt (≺-ext z w)

  fst-past : ∀ {c} → ES.After (F true) (T2.q₀ ⊕ [ ix 1 ]) c end → T2.q₁ ≺ c × T2.qL ≺ c
  fst-past aft with fst-end aft
  ... | z , zz , zc = ≺-⊑ {T2.q₁} {z} zc (proj₁ (past-z zz)) , ≺-⊑ {T2.qL} {z} zc (proj₂ (past-z zz))

  lane₀ : ∀ {c} → Lane T2.q₀ true c end → ES.After (F true) (T2.q₀ ⊕ [ ix 1 ]) c end
  lane₀ (i , s , (n , st) , aft) with T2.nth-c n
  ... | T2.n₀ with starts₀ st
  ...   | refl = aft

  snd : ∀ {s c} → Starts 1 T2.q₁ (Sched 1) s → ES.After (F false) s c end → Σ Pos λ z → Z z × z ⊑ c
  snd (room (s≤s ())) _
  snd (freed _ (inj₁ (c₀ , ec , lt))) _ = ⊥-elim (≺-irrefl {T2.q₁} (≺-trans {T2.q₁} {c₀} {T2.q₁} (proj₁ (fst-past (T2.end-of ec))) lt))
  snd (freed _ (inj₂ ())) _
  snd (queued {c₀} _ _ (inj₁ (_ , ec , refl)) _ _) aft with fst-end (T2.end-of ec)
  ... | z , zz , zc = z , zz , ⊑-trans {z} {c₀} zc (⊑-trans {c₀} {c₀ ⊕ [ ix 1 ]} ([ ix 1 ] , refl) (snd-under aft))
  snd (queued _ _ (inj₂ ()) _ _) _

  concat-under : ∀ {c} → JoinT c end → Σ Pos λ z → Z z × z ⊑ c
  concat-under (oend xo dn) with T2.o-row xo
  ... | T2.rL with proj₂ dn T2.ob₀ (0 , true , T2.nth₀) (part-≺ Q [] [] refl) (λ ())
  ...   | c₀ , l₀ , c₀qL = ⊥-elim (c₀qL (proj₂ (fst-past (lane₀ l₀))))
  concat-under (lane _ _ _ _ ())
  concat-under (lend xo ru (i , s , (n , st) , aft) nc nh dn) with T2.nth-c n
  ... | T2.n₀ with starts₀ st
  ...   | refl = fst-end aft
  concat-under (lend xo ru (i , s , (n , st) , aft) nc nh dn) | T2.n₁ = snd st aft
  concat-under (run () _)
  concat-under (rend () _ _)
