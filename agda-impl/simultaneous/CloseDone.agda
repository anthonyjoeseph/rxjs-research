{-# OPTIONS --guardedness #-}

-- THE CLOSER'S `outerDone` LIES IN THE OUTER END'S INSTANT: the closer's
-- first part, each outer value's bracket, ends one `sub` under the outer's
-- end, where the concat queues its second part, whose `of` sends
-- `outerDone` one step down.  Every end of the closer lies past it.
module simultaneous.CloseDone where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; ix; sub; last; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (out; end; EmissionSet; Den; DenEnv; hot; enter; shown; ended; late; at-out; on-out;
  module Op; module Merge; module Bounded; module Values; _≺_; _≼_; Few)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl; ≺-absurd; ≼-refl; ≼-split; ≺→≼; ≺-≼-≺; ≼-or-≻)
open import denotation.Laws.Worlds using (Lawful; ⊕-assoc; _⊑_; ⊑-trans; ⊑-cmp; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Worlds.Leaves using (of-in; of-reach; of-end; of-end-row; of-rows; of-func)
open import simultaneous.DenRows using (of-mem)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Cut using (ix-asc)
open import denotation.Laws.Truth using () renaming (past to ix≺last)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.HeldComb using (ev)
open import simultaneous.CombSent using (Clo; assoc³; of-two; module EachEnd)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.InstEmit using (instEmit; value; mark; outerDone)
open import simultaneous.Horizon using (past-sub)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; closer; closing; marked)

module CloseDone (m : Maybe ℕ) {Δ A B} (t : EmissionSet (IE A)) (env : DenEnv Δ) (L : Lawful t) (s : Pos)
                 (past : ∀ zs {k e} → t k e → (s ⊕ zs) ≺ k) where

  ρ : DenEnv (IE A ∷ Δ)
  ρ = hot t ∷ env

  -- The concat's parts, its outer, and the first part's reading.
  G : Bool → Den (IE B)
  G b = ev m (Clo {Δ} {A} {B} b) ρ

  O : EmissionSet Bool
  O = enter (Op.of (true ∷ false ∷ [])) s

  D₀ : Den (IE B)
  D₀ = Op.flatMap (mergeᶠ nothing) (λ x → Op.of (closing {A} {B} x)) (hot t)

  private
    closer-op′ : ∀ m′ → ev m′ (closer {Δ} {A} {B}) ρ ≡ Op.flatMap (mergeᶠ (just 1)) (λ b → ev m′ (Clo {Δ} {A} {B} b) ρ) (Op.of (true ∷ false ∷ []))
    closer-op′ nothing  = refl
    closer-op′ (just _) = refl

    first-op′ : ∀ m′ → ev m′ (Clo {Δ} {A} {B} true) ρ ≡ D₀
    first-op′ nothing  = refl
    first-op′ (just _) = refl

    second-op′ : ∀ m′ → ev m′ (Clo {Δ} {A} {B} false) ρ ≡ Op.of (marked {B} outerDone ∷ [])
    second-op′ nothing  = refl
    second-op′ (just _) = refl

  closer-op : ev m (closer {Δ} {A} {B}) ρ ≡ Op.flatMap (mergeᶠ (just 1)) G (Op.of (true ∷ false ∷ []))
  closer-op = closer-op′ m

  first-op : G true ≡ D₀
  first-op = first-op′ m

  second-op : G false ≡ Op.of (marked {B} outerDone ∷ [])
  second-op = second-op′ m

  module Bd = Bounded 1 G O

  q₀ q₁ s₁ : Pos
  q₀ = s ⊕ [ ix 0 ]
  q₁ = s ⊕ [ ix 1 ]
  s₁ = q₀ ⊕ [ ix 1 ]

  pastS : ∀ {k e} → t k e → s₁ ≺ k
  pastS {k} r = subst (_≺ k) (sym (⊕-assoc s [ ix 0 ] [ ix 1 ])) (past (ix 0 ∷ ix 1 ∷ []) r)

  module Mg = Merge (λ x → Op.of (closing {A} {B} x)) (enter (hot t) s₁)
  module EE = EachEnd (closing {A} {B}) t L (λ _ → ⊤) (λ _ _ _ → tt) (λ _ → tt) s₁ tt

  ------------------------------------------------------------------------
  -- The concat's outer: the first part's value, then the second's

  o₀ : O q₀ (out true)
  o₀ = at-out , of-reach s 0 (true ∷ false ∷ []) {q₀} {out true}

  o₁ : O q₁ (out false)
  o₁ = on-out at-out , of-reach s 0 (true ∷ false ∷ []) {q₁} {out false}

  q₀≺q₁ : q₀ ≺ q₁
  q₀≺q₁ = ix-asc s (s≤s z≤n)

  o-rows : ∀ {k b} → O k (out b) → (k ≡ q₀ × b ≡ true) ⊎ (k ≡ q₁ × b ≡ false)
  o-rows = of-two s

  nth₀ : Values.Nth O 0 q₀ true
  nth₀ = Values.first o₀ least
    where
      least : ∀ {k b} → O k (out b) → q₀ ≼ k
      least r with o-rows r
      ... | inj₁ (refl , _) = ≼-refl {q₀}
      ... | inj₂ (refl , _) = ≺→≼ {q₀} {q₁} q₀≺q₁

  nth₁ : Values.Nth O 1 q₁ false
  nth₁ = Values.next nth₀ o₁ q₀≺q₁ next
    where
      next : ∀ {k b} → O k (out b) → q₀ ≺ k → q₁ ≼ k
      next r lt with o-rows r
      ... | inj₁ (refl , _) = ⊥-elim (≺-irrefl {q₀} lt)
      ... | inj₂ (refl , _) = ≼-refl {q₁}

  nth-row : ∀ {i q a} → Values.Nth O i q a → O q (out a)
  nth-row (Values.first r _)    = r
  nth-row (Values.next _ r _ _) = r

  nth-q₀ : ∀ {i a} → Values.Nth O i q₀ a → i ≡ 0
  nth-q₀ (Values.first _ _) = refl
  nth-q₀ (Values.next n _ lt _) with o-rows (nth-row n)
  ... | inj₁ (refl , _) = ⊥-elim (≺-irrefl {q₀} lt)
  ... | inj₂ (refl , _) = ⊥-elim (≺-absurd {q₀} {q₁} q₀≺q₁ lt)

  nth-q₁ : ∀ {i a} → Values.Nth O i q₁ a → i ≡ 1
  nth-q₁ (Values.first _ least) = ⊥-elim (least o₀ q₀≺q₁)
  nth-q₁ (Values.next n _ lt _) with o-rows (nth-row n)
  ... | inj₁ (refl , _) = cong suc (nth-q₀ n)
  ... | inj₂ (refl , _) = ⊥-elim (≺-irrefl {q₁} lt)

  -- The first value is the first part's.
  nth-first : ∀ {q a} → Values.Nth O 0 q a → q ≡ q₀ × a ≡ true
  nth-first (Values.first r least) with o-rows r
  ... | inj₁ eqs = eqs
  ... | inj₂ (refl , _) = ⊥-elim (least o₀ q₀≺q₁)

  ------------------------------------------------------------------------
  -- Wherever the outer ends

  -- The first part ends one `sub` under an end of the outer.
  end-at : ∀ {c} → enter D₀ s₁ c end → Σ Pos λ y → t y end × c ≡ y ⊕ [ sub s₁ ]
  end-at (Mg.oend (ended {y′} r′ _ , _) _ , _) = y′ , r′ , refl
  end-at (Mg.oend (late {y′} r′ y′s , _) _ , _) = ⊥-elim (≺-irrefl {s₁} (≺-≼-≺ {s₁} {y′} {s₁} (pastS r′) y′s))
  end-at (Mg.oend (shown _ () _ , _) _ , _)
  end-at (Mg.lane _ _ _ _ () , _)
  end-at (Mg.lend {q} {a} (shown x _ sr , _) _ (l , _) _ _ ((_ , (rj , _) , c₀c) , _) , _)
    with of-end (q ⊕ [ ix 1 ]) 0 (closing {A} {B} a) (proj₁ l)
  ... | refl = ⊥-elim (EE.lane-past x sr rj c₀c)
  end-at (Mg.run () _ , _)
  end-at (Mg.rend () _ _ , _)

  -- The concat's first lane starts at once, for the first part.
  ends0-at : ∀ {c} → Bd.Ends 0 [] c → Σ Pos λ y → t y end × c ≡ y ⊕ [ sub s₁ ]
  ends0-at (q , a , s′ , nth , Bd.room _ , en) with nth-first nth
  ... | refl , refl = end-at (subst (λ d → enter d s₁ _ end) first-op (proj₁ en))
  ends0-at (_ , _ , _ , _ , Bd.freed () _ , _)
  ends0-at (_ , _ , _ , _ , Bd.queued () _ _ _ _ , _)

  -- The first part tells no `outerDone`.
  first-quiet : ∀ {k n} → enter D₀ s₁ k (out (instEmit (mark outerDone) n)) → ⊥
  first-quiet (Mg.lane {a = instEmit (value _) _} _ _ (l , _) _ _ , _) with of-mem _ 0 _ (proj₁ l)
  ... | here ()
  ... | there ()
  first-quiet (Mg.lane {a = instEmit (mark _) _} _ _ (l , _) _ _ , _) with of-mem _ 0 _ (proj₁ l)
  ... | ()
  first-quiet (Mg.run () _ , _)

  -- THE CLOSER'S `outerDone` LIES UNDER AN END OF THE OUTER, where the
  -- first part's end queues the second.
  done-at : ∀ {c n} → enter (ev m (closer {Δ} {A} {B}) ρ) s c (out (instEmit (mark outerDone) n))
          → Σ Pos λ y → t y end × c ≡ y ⊕ (sub s₁ ∷ ix 1 ∷ ix 0 ∷ [])
  done-at {c} {n} x with proj₁ (subst (λ d → enter d s c (out (instEmit (mark outerDone) n))) closer-op x)
  ... | Bd.run () _
  ... | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ with o-rows (nth-row nth)
  ...   | inj₁ (refl , refl) with nth-q₀ nth
  ...     | refl with st
  ...       | Bd.room _ = ⊥-elim (first-quiet (subst (λ d → enter d s₁ c (out (instEmit (mark outerDone) n))) first-op en))
  ...       | Bd.freed () _
  ...       | Bd.queued () _ _ _ _
  done-at {c} {n} x | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) with nth-q₁ nth
  ...   | refl with st
  ...     | Bd.room (s≤s ())
  ...     | Bd.freed _ (inj₂ ())
  ...     | Bd.freed _ (inj₁ (c′ , e′ , lt)) with ends0-at e′
  ...       | y , ry , refl = ⊥-elim (≺-absurd {q₁} {y} (past [ ix 1 ] ry) (≺-trans {y} {y ⊕ [ sub s₁ ]} {q₁} (≺-ext y []) lt))
  done-at {c} {n} x | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₂ ()) _ _
  done-at {c} {n} x | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₁ (c′ , e′ , refl)) _ _
    with ends0-at e′
  ... | y , ry , refl with of-in _ 0 (marked {B} outerDone ∷ []) (proj₁ (subst (λ d → enter d _ c (out (instEmit (mark outerDone) n))) second-op en))
  ...   | here refl = y , ry , assoc³ y (sub s₁) (ix 1) (ix 0)
  ...   | there (here refl) with of-func _ 0 (marked {B} outerDone ∷ []) (proj₁ (subst (λ d → enter d _ c (out (instEmit (mark outerDone) n))) second-op en))
                                (of-end-row _ 0 (marked {B} outerDone ∷ []))
  ...     | ()

  done-under : ∀ {c n} → enter (ev m (closer {Δ} {A} {B}) ρ) s c (out (instEmit (mark outerDone) n)) → Σ Pos λ y → t y end × y ⊑ c
  done-under x = let (y , ry , e) = done-at x in y , ry , (sub s₁ ∷ ix 1 ∷ ix 0 ∷ [] , e)

  -- EVERY OUTER VALUE, AND ANYTHING UNDER A `sub` READING OF IT, LIES
  -- BEFORE THE CLOSER'S `outerDone`, whoever reads either: the outer's end
  -- lies past the value, and over the mark.
  below-done : ∀ {r a c n} → t r (out a) → enter (ev m (closer {Δ} {A} {B}) ρ) s c (out (instEmit (mark outerDone) n))
             → ∀ w zs w′ → (r ⊕ (sub w ∷ zs)) ≺ (c ⊕ [ sub w′ ])
  below-done {r} {a} {c} x xc w zs w′ with done-under xc
  ... | y , ry , yc = past-sub {r} {r ⊕ (sub w ∷ zs)} {c ⊕ [ sub w′ ]} (sub w ∷ zs , refl) (≺→≼ {r} {c ⊕ [ sub w′ ]} r≺k) nk
    where
      yk : y ⊑ (c ⊕ [ sub w′ ])
      yk = ⊑-trans {y} {c} {c ⊕ [ sub w′ ]} yc ([ sub w′ ] , refl)

      r≺y : r ≺ y
      r≺y with ≼-split {r} {y} (Lawful.proper L ry x)
      ... | inj₁ lt = lt
      ... | inj₂ eq with Lawful.func L x (subst (λ k → t k end) (sym eq) ry)
      ...   | ()

      r≺k : r ≺ (c ⊕ [ sub w′ ])
      r≺k = ≺-≼-≺ {r} {y} {c ⊕ [ sub w′ ]} r≺y (⊑-≼ {y} {c ⊕ [ sub w′ ]} yk)

      nk : ¬ r ⊑ (c ⊕ [ sub w′ ])
      nk rk with ⊑-cmp r y rk yk
      ... | inj₁ ([] , eq)       = ≺-irrefl {r} (subst (r ≺_) (trans eq (⊕-identityʳ r)) r≺y)
      ... | inj₁ (l ∷ ls , eq)   = Lawful.flat L x (subst (λ k → t k end) eq ry)
      ... | inj₂ yr              = ⊑-≼ {y} {r} yr r≺y

  before-done : ∀ {r a c n} → t r (out a) → enter (ev m (closer {Δ} {A} {B}) ρ) s c (out (instEmit (mark outerDone) n))
              → ∀ w w′ → (r ⊕ [ sub w ]) ≺ (c ⊕ [ sub w′ ])
  before-done x xc w w′ = below-done x xc w [] w′

  ------------------------------------------------------------------------
  -- The first part's end, one `sub` under the outer's

  module FirstEnd {y} (ry : t y end) (fy : Few t y)
                  (flat₀ : ∀ {k e l ys e′} → enter D₀ s₁ k e → enter D₀ s₁ (k ⊕ (l ∷ ys)) e′ → ⊥) where

    c₁ : Pos
    c₁ = y ⊕ [ sub s₁ ]

    rd : enter (hot t) s₁ c₁ end
    rd = ended ry (pastS ry) , row-reach L ry fy (pastS ry) {end}

    -- A value's bracket ends before the outer does.
    bracket : ∀ {r a} → t r (out a) → (((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]) ≺ c₁
    bracket {r} x = ≺-trans {((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]} {y} {c₁}
      (subst (_≺ y) (sym (assoc³ r (sub s₁) (ix 1) last)) (EE.under-before x ry (sub s₁ ∷ ix 1 ∷ last ∷ []))) (≺-ext y [])

    done : Mg.Done c₁
    done = (c₁ , rd , ≼-refl {c₁}) , lanes
      where
        lanes : ∀ {q a} → enter (hot t) s₁ q (out a) → ⊤ → q ≺ c₁ → _ → Σ Pos λ c₀ → _ × c₀ ≼ c₁
        lanes {a = a} (shown {q = r} x _ _ , _) _ _ _ =
          ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ] ,
          ((of-end-row ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) 0 (closing {A} {B} a) ,
            of-reach ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) 0 (closing {A} {B} a) {((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]} {end}) ,
           ≺-ext ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) []) ,
          ≺→≼ {((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]} {c₁} (bracket x)

    -- The rows before it: the reader's, and one or two below each.
    reader : List Pos
    reader = proj₁ (row-reach {j = s₁} L ry fy (pastS ry) {end})

    in-reader : ∀ {q e} → enter (hot t) s₁ q e → q ≺ c₁ → q ∈ reader
    in-reader (r , _) lt = proj₂ (row-reach {j = s₁} L ry fy (pastS ry) {end}) r lt tt

    below : List Pos
    below = reader ++ L.map (λ q → q ⊕ [ ix 0 ]) reader ++ L.map (λ q → (q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) reader
          ++ L.map (λ q → (q ⊕ [ ix 1 ]) ⊕ [ last ]) reader

    in-val : ∀ {q} → q ∈ reader → (q ⊕ [ ix 0 ]) ∈ below
    in-val i = ∈-++⁺ʳ reader (∈-++⁺ˡ (∈-map⁺ _ i))

    in-lane : ∀ {q a k e} → q ∈ reader → enter (Op.of (closing {A} {B} a)) (q ⊕ [ ix 1 ]) k e → k ∈ below
    in-lane {q} {instEmit (value _) _} i (x , _) with of-in (q ⊕ [ ix 1 ]) 0 _ x
    ... | here refl         = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ˡ (∈-map⁺ _ i)))
    ... | there (here refl) = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ʳ (L.map _ reader) (∈-map⁺ _ i)))
    in-lane {q} {instEmit (mark _) _} i (x , _) with of-in (q ⊕ [ ix 1 ]) 0 _ x
    ... | here refl = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ʳ (L.map _ reader) (∈-map⁺ _ i)))

    -- A row under a reader row lies past it.
    under : ∀ {q k} l ls → (q ⊕ (l ∷ ls)) ≺ c₁ → k ≡ q ⊕ (l ∷ ls) → q ≺ c₁
    under {q} l ls lt refl = ≺-trans {q} {q ⊕ (l ∷ ls)} {c₁} (≺-ext q ls) lt

    lane-under : ∀ {q a k e} → enter (Op.of (closing {A} {B} a)) (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → k ≺ c₁ → q ≺ c₁
    lane-under {q} {k = k} _ sk kc = ≺-trans {q} {q ⊕ [ ix 1 ]} {c₁} (≺-ext q []) (≺-trans {q ⊕ [ ix 1 ]} {k} {c₁} sk kc)

    few₀ : ∀ {k e} → Mg.JoinT k e → k ≺ c₁ → k ∈ below
    few₀ (Mg.val {q} o) lt              = in-val (in-reader o (under {q} {q ⊕ [ ix 0 ]} (ix 0) [] lt refl))
    few₀ (Mg.step o) lt                 = ∈-++⁺ˡ (in-reader o lt)
    few₀ (Mg.opin o) lt                 = ∈-++⁺ˡ (in-reader o lt)
    few₀ (Mg.oend o _) lt               = ∈-++⁺ˡ (in-reader o lt)
    few₀ (Mg.opass o _) lt              = ∈-++⁺ˡ (in-reader o lt)
    few₀ (Mg.lane o _ (l , sl) _ _) lt  = in-lane (in-reader o (lane-under l sl lt)) l
    few₀ (Mg.lend o _ (l , sl) _ _ _) lt  = in-lane (in-reader o (lane-under l sl lt)) l
    few₀ (Mg.lpass o _ (l , sl) _ _ _) lt = in-lane (in-reader o (lane-under l sl lt)) l
    few₀ (Mg.hand _ _ _ _ ())
    few₀ (Mg.left o _ (l , sl) _ _) lt  = in-lane (in-reader o (lane-under l sl lt)) l
    few₀ (Mg.run () _)
    few₀ (Mg.rend () _ _)
    few₀ (Mg.rpass () _ _)
    few₀ (Mg.rhand () _)

    end₀ : enter D₀ s₁ c₁ end
    end₀ = Mg.oend rd done , below , λ x lt _ → few₀ x lt

    -- It is the first part's only end.
    end-only : ∀ {c} → enter D₀ s₁ c end → c ≡ c₁
    end-only (Mg.oend (ended {y′} r′ _ , _) _ , _) with ≼-split {y′} {y} (Lawful.proper L ry r′)
    ... | inj₂ refl = refl
    ... | inj₁ lt   = ⊥-elim (Lawful.proper L r′ ry lt)
    end-only (Mg.oend (late {y′} r′ y′s , _) _ , _) = ⊥-elim (≺-irrefl {s₁} (≺-≼-≺ {s₁} {y′} {s₁} (pastS r′) y′s))
    end-only (Mg.oend (shown _ () _ , _) _ , _)
    end-only (Mg.lane _ _ _ _ () , _)
    end-only (Mg.lend {q} {a} (shown x _ sr , _) _ (l , _) _ _ ((_ , (rj , _) , c₀c) , _) , _)
      with of-end (q ⊕ [ ix 1 ]) 0 (closing {A} {B} a) (proj₁ l)
    ... | refl = ⊥-elim (EE.lane-past x sr rj c₀c)
    end-only (Mg.run () _ , _)
    end-only (Mg.rend () _ _ , _)

    ----------------------------------------------------------------------
    -- The concat's lanes: the first part at once, the second where it ends

    s₁≺c₁ : s₁ ≺ c₁
    s₁≺c₁ = ≺-trans {s₁} {y} {c₁} (pastS ry) (≺-ext y [])

    q₁≺c₁ : q₁ ≺ c₁
    q₁≺c₁ = ≺-trans {q₁} {y} {c₁} (past [ ix 1 ] ry) (≺-ext y [])

    ends₀ : Bd.Ends 0 [] c₁
    ends₀ = q₀ , true , s₁ , nth₀ , Bd.room (s≤s z≤n) , subst (λ d → enter d s₁ c₁ end) (sym first-op) end₀ , s₁≺c₁

    ends₀-only : ∀ {c} → Bd.Ends 0 [] c → c ≡ c₁
    ends₀-only {c} (_ , _ , _ , nth , Bd.room _ , en , _) with nth-first nth
    ... | refl , refl = end-only (subst (λ d → enter d s₁ c end) first-op en)
    ends₀-only (_ , _ , _ , _ , Bd.freed () _ , _)
    ends₀-only (_ , _ , _ , _ , Bd.queued () _ _ _ _ , _)

    k-not : ¬ Bd.Kth (_≺ c₁) (Bd.Sched 1) 0
    k-not (inj₁ (c , e , lt)) = ≺-irrefl {c₁} (subst (_≺ c₁) (ends₀-only e) lt)
    k-not (inj₂ ())

    c₂ z₀ : Pos
    c₂ = c₁ ⊕ [ ix 1 ]
    z₀ = c₂ ⊕ [ ix 0 ]

    q₁≺c₂ : q₁ ≺ c₂
    q₁≺c₂ = ≺-trans {q₁} {c₁} {c₂} q₁≺c₁ (≺-ext c₁ [])

    st₁ : Bd.Starts 1 q₁ (Bd.Sched 1) c₂
    st₁ = Bd.queued (s≤s z≤n) q₁≺c₁ (inj₁ (c₁ , ends₀ , refl)) (inj₁ (c₁ , ends₀ , ≼-refl {c₁})) k-not

    -- The second lane starts nowhere else.
    st₁-only : ∀ {s′} → Bd.Starts 1 q₁ (Bd.Sched 1) s′ → s′ ≡ c₂
    st₁-only (Bd.room (s≤s ()))
    st₁-only (Bd.freed _ (inj₁ (c , e , lt))) = ⊥-elim (≺-absurd {q₁} {c₁} q₁≺c₁ (subst (_≺ q₁) (ends₀-only e) lt))
    st₁-only (Bd.freed _ (inj₂ ()))
    st₁-only (Bd.queued _ _ (inj₁ (c , e , refl)) _ _) = cong (_⊕ [ ix 1 ]) (ends₀-only e)
    st₁-only (Bd.queued _ _ (inj₂ ()) _ _)

    -- THE RAW `outerDone`, in the outer end's instant.
    raw : Bd.JoinT z₀ (out (marked {B} outerDone))
    raw = Bd.lane o₁ (1 , false , nth₁)
      (1 , c₂ , (nth₁ , st₁) ,
       subst (λ d → enter d c₂ z₀ (out (marked {B} outerDone))) (sym second-op)
         (at-out , of-reach c₂ 0 (marked {B} outerDone ∷ []) {z₀} {out (marked {B} outerDone)}) ,
       ≺-ext c₂ [])
      (λ ()) tt

    raw-inst : instantOf z₀ ≡ instantOf y
    raw-inst = trans (inst-⊕ c₂ [ ix 0 ]) (trans (inst-⊕ c₁ [ ix 1 ]) (inst-⊕ y [ sub s₁ ]))

    -- Every raw end lies past it: the second lane has ended there.
    done-past : ∀ {c} → Bd.Done c → q₁ ≺ c → z₀ ≺ c
    done-past {c} d q₁c with proj₂ d o₁ (1 , false , nth₁) q₁c (λ ())
    ... | c₀ , (i , s′ , (nth , st) , en , _) , c₀c with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl with of-end c₂ 0 (marked {B} outerDone ∷ []) (proj₁ (subst (λ d → enter d c₂ c₀ end) second-op en))
    ...       | refl = ≺-≼-≺ {z₀} {c₀} {c} (ix≺last c₂ 0) c₀c

    raw-end-after : ∀ {c} → Bd.JoinT c end → z₀ ≺ c
    raw-end-after (Bd.oend (r , _) d) with of-end s 0 (true ∷ false ∷ []) r
    ... | refl = done-past d (ix≺last s 1)
    raw-end-after (Bd.lane _ _ _ _ ())
    raw-end-after (Bd.lend {q} r _ (i , s′ , (nth , st) , en , lt) _ _ d) with o-rows r
    ... | inj₁ (refl , refl) with nth-q₀ nth
    ...   | refl = done-past d (subst (q₁ ≺_) (sym (ends₀-only (q₀ , true , s′ , nth , st , en , lt))) q₁≺c₁)
    raw-end-after (Bd.lend {q} r _ (i , s′ , (nth , st) , en , lt) _ _ d) | inj₂ (refl , refl) with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl = done-past d (≺-trans {q₁} {c₂} {_} q₁≺c₂ lt)
    raw-end-after (Bd.run () _)
    raw-end-after (Bd.rend () _ _)

    ----------------------------------------------------------------------
    -- Finitely many rows before it

    R : List Pos
    R = (q₀ ⊕ [ ix 0 ]) ∷ (q₁ ⊕ [ ix 0 ]) ∷ (s ⊕ [ last ]) ∷ (c₁ ⊕ []) ∷ (c₁ ⊕ [ ix 0 ]) ∷ ((c₂ ⊕ [ last ]) ⊕ [ ix 0 ])
      ∷ of-rows c₂ 0 (marked {B} outerDone ∷ []) ++ below

    in-below : ∀ {k} → k ∈ below → k ∈ R
    in-below i = there (there (there (there (there (there (∈-++⁺ʳ (of-rows c₂ 0 (marked {B} outerDone ∷ [])) i))))))

    c₁⊑z₀ : c₁ ⊑ z₀
    c₁⊑z₀ = ix 1 ∷ ix 0 ∷ [] , ⊕-assoc c₁ [ ix 1 ] [ ix 0 ]

    -- The first part's rows before it: before its end, or its end.
    lane₀-row : ∀ {w k e} → c₁ ⊑ w → enter D₀ s₁ k e → k ≺ w → k ∈ R
    lane₀-row {w} {k} cw x kz with ≼-or-≻ c₁ k
    ... | inj₂ kc = in-below (few₀ (proj₁ x) kc)
    ... | inj₁ ck with ⊑? c₁ k
    ...   | no nk = ⊥-elim (≺-absurd {k} {w} kz (past-sub {c₁} {w} {k} cw ck nk))
    ...   | yes ([] , refl) = there (there (there (here refl)))
    ...   | yes (l ∷ ys , refl) = ⊥-elim (flat₀ end₀ x)

    lane-end : ∀ {q a c} → Bd.Lane q a c end → c ≡ c₁ ⊎ c ≡ c₂ ⊕ [ last ]
    lane-end (i , s′ , (nth , st) , en , lt) with o-rows (nth-row nth)
    ... | inj₁ (refl , refl) with nth-q₀ nth
    ...   | refl = inj₁ (ends₀-only (q₀ , true , s′ , nth , st , en , lt))
    lane-end (i , s′ , (nth , st) , en , lt) | inj₂ (refl , refl) with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl = inj₂ (of-end c₂ 0 (marked {B} outerDone ∷ []) (proj₁ (subst (λ d → enter d c₂ _ end) second-op en)))

    lane-row : ∀ {w q a k e} → c₁ ⊑ w → Bd.Lane q a k e → k ≺ w → k ∈ R
    lane-row {k = k} {e} cw (i , s′ , (nth , st) , en , lt) kz with o-rows (nth-row nth)
    ... | inj₁ (refl , refl) with nth-q₀ nth
    ...   | refl with st
    ...     | Bd.room _ = lane₀-row cw (subst (λ d → enter d s₁ k e) first-op en) kz
    ...     | Bd.freed () _
    ...     | Bd.queued () _ _ _ _
    lane-row {k = k} {e} cw (i , s′ , (nth , st) , en , lt) kz | inj₂ (refl , refl) with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl = there (there (there (there (there (there (∈-++⁺ˡ (of-in c₂ 0 (marked {B} outerDone ∷ [])
                       (proj₁ (subst (λ d → enter d c₂ k e) second-op en)))))))))

    hand-row : ∀ {q a c} → Bd.Lane q a c end → (c ⊕ [ ix 0 ]) ∈ R
    hand-row l with lane-end l
    ... | inj₁ refl = there (there (there (there (here refl))))
    ... | inj₂ refl = there (there (there (there (there (here refl)))))

    o-end : ∀ {c} → O c end → c ∈ R
    o-end (r , _) with of-end s 0 (true ∷ false ∷ []) r
    ... | refl = there (there (here refl))

    o-val : ∀ {q a} → O q (out a) → (q ⊕ [ ix 0 ]) ∈ R
    o-val r with o-rows r
    ... | inj₁ (refl , _) = here refl
    ... | inj₂ (refl , _) = there (here refl)

    raw-reach : ∀ {w k e} → c₁ ⊑ w → Bd.JoinT k e → k ≺ w → k ∈ R
    raw-reach _  (Bd.val r) _                = o-val r
    raw-reach _  (Bd.step (on-out (on-out ()) , _)) _
    raw-reach _  (Bd.opin (on-out (on-out ()) , _)) _
    raw-reach _  (Bd.oend r _) _             = o-end r
    raw-reach _  (Bd.opass r _) _            = o-end r
    raw-reach cw (Bd.lane _ _ l _ _) kz      = lane-row cw l kz
    raw-reach cw (Bd.lend _ _ l _ _ _) kz    = lane-row cw l kz
    raw-reach cw (Bd.lpass _ _ l _ _ _) kz   = lane-row cw l kz
    raw-reach _  (Bd.hand _ _ l _ _) _       = hand-row l
    raw-reach cw (Bd.left _ _ l _ _) kz      = lane-row cw l kz
    raw-reach _  (Bd.run () _)
    raw-reach _  (Bd.rend () _ _)
    raw-reach _  (Bd.rpass () _ _)
    raw-reach _  (Bd.rhand () _)

    -- THE CLOSER'S `outerDone`, at or before each of its ends.
    closer-row : Σ Pos λ z₁ → instantOf z₁ ≡ instantOf y × enter (ev m (closer {Δ} {A} {B}) ρ) s z₁ (out (marked {B} outerDone))
                 × (∀ {c} → enter (ev m (closer {Δ} {A} {B}) ρ) s c end → z₁ ≺ c)
    closer-row = z₀ , raw-inst ,
      subst (λ d → enter d s z₀ (out (marked {B} outerDone))) (sym closer-op) (raw , R , λ x lt _ → raw-reach c₁⊑z₀ x lt) ,
      λ {c} x → raw-end-after (proj₁ (subst (λ d → enter d s c end) closer-op x))

    ----------------------------------------------------------------------
    -- The closer's end: its second part's, one past its `outerDone`

    E : Pos
    E = c₂ ⊕ [ last ]

    c₁⊑E : c₁ ⊑ E
    c₁⊑E = ix 1 ∷ last ∷ [] , ⊕-assoc c₁ [ ix 1 ] [ last ]

    c₁≺E : c₁ ≺ E
    c₁≺E = ≺-trans {c₁} {c₂} {E} (≺-ext c₁ []) (≺-ext c₂ [])

    s₁≺E′ : s₁ ≺ (E ⊕ [ ix 1 ])
    s₁≺E′ = ≺-trans {s₁} {E} {E ⊕ [ ix 1 ]} (≺-trans {s₁} {c₁} {E} s₁≺c₁ c₁≺E) (≺-ext E [])

    -- The first part starts nowhere but where its value asks.
    st₀-only : ∀ {s′} → Bd.Starts 0 q₀ (Bd.Sched 0) s′ → s′ ≡ s₁
    st₀-only (Bd.room _)         = refl
    st₀-only (Bd.freed () _)
    st₀-only (Bd.queued () _ _ _ _)

    -- No part is handed a slot at it.
    no-hand : ¬ Bd.Queued E
    no-hand (i , q , a , nth , st) with o-rows (nth-row nth)
    ... | inj₁ (refl , refl) with nth-q₀ nth
    ...   | refl = ≺-irrefl {s₁} (subst (s₁ ≺_) (st₀-only st) s₁≺E′)
    no-hand (i , q , a , nth , st) | inj₂ (refl , refl) with nth-q₁ nth
    ...   | refl = ≺-irrefl {c₂} (subst (c₂ ≺_) (st₁-only st) (≺-trans {c₂} {E} {E ⊕ [ ix 1 ]} (≺-ext c₂ []) (≺-ext E [])))

    -- Its outer and both parts have ended by it.
    done-E : Bd.Done E
    done-E = (s ⊕ [ last ] , (of-end-row s 0 (true ∷ false ∷ []) , of-reach s 0 (true ∷ false ∷ []) {s ⊕ [ last ]} {end}) ,
              ≺→≼ {s ⊕ [ last ]} {E} (≺-trans {s ⊕ [ last ]} {y} {E} (past [ last ] ry) (≺-trans {y} {c₁} {E} (≺-ext y []) c₁≺E))) ,
             lanes
      where
        lanes : ∀ {q a} → O q (out a) → Bd.Indexed q → q ≺ E → _ → Σ Pos λ c₀ → Bd.Lane q a c₀ end × c₀ ≼ E
        lanes r _ _ _ with o-rows r
        ... | inj₁ (refl , refl) =
          c₁ , (0 , s₁ , (nth₀ , Bd.room (s≤s z≤n)) , subst (λ d → enter d s₁ c₁ end) (sym first-op) end₀ , s₁≺c₁) , ≺→≼ {c₁} {E} c₁≺E
        ... | inj₂ (refl , refl) =
          E , (1 , c₂ , (nth₁ , st₁) ,
               subst (λ d → enter d c₂ E end) (sym second-op)
                 (of-end-row c₂ 0 (marked {B} outerDone ∷ []) , of-reach c₂ 0 (marked {B} outerDone ∷ []) {E} {end}) ,
               ≺-ext c₂ []) ,
          ≼-refl {E}

    -- THE CLOSER ENDS IN THE OUTER END'S INSTANT.
    closer-end : Σ Pos λ c → enter (ev m (closer {Δ} {A} {B}) ρ) s c end × instantOf c ≡ instantOf y
    closer-end = E ,
      subst (λ d → enter d s E end) (sym closer-op)
        (Bd.lend o₁ (1 , false , nth₁)
           (1 , c₂ , (nth₁ , st₁) ,
            subst (λ d → enter d c₂ E end) (sym second-op)
              (of-end-row c₂ 0 (marked {B} outerDone ∷ []) , of-reach c₂ 0 (marked {B} outerDone ∷ []) {E} {end}) ,
            ≺-ext c₂ [])
           (λ ()) no-hand done-E ,
         R , λ x lt _ → raw-reach c₁⊑E x lt) ,
      trans (inst-⊕ c₂ [ last ]) (trans (inst-⊕ c₁ [ ix 1 ]) (inst-⊕ y [ sub s₁ ]))
