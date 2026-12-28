{-# OPTIONS --safe --guardedness #-}

-- A CONCAT'S SECOND PART LIES IN ITS FIRST PART'S END INSTANT, when the
-- first part is `each f` over a hot and the second an `of [ v ]`: the
-- first part ends one `sub` under the hot's end, where the concat queues
-- the second, whose `of` sends `v` one step down.  Every end of the
-- concat lies past it.  Read at the denotation, so the concat may sit at
-- any approximant and read its hot at any index.
module simultaneous.CatDone where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_; length)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc; s≤s; z≤n; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (mergeᶠ)
open import denotation.Position using (Pos; ix; sub; last; _⊕_)
open import denotation.EmissionSet using (out; end; EmissionSet; Den; hot; enter; shown; ended; late; at-out; on-out;
  module Op; module Merge; module Bounded; module Values; _≺_; _≼_; Few)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext; ≺-irrefl; ≺-absurd; ≼-refl; ≼-split; ≺→≼; ≺-≼-≺; ≼-or-≻)
open import denotation.Laws.Worlds using (Lawful; ⊕-assoc; _⊑_; ⊑-cmp; ⊑-≼; ⊕-identityʳ; W⁼; inW; step; plain-ix; plain-last) renaming (here to here⁼)
open import denotation.Laws.Count using (⊑?)
open import denotation.Laws.Worlds.Leaves using (of-in; of-reach; of-end; of-end-row; of-rows; of-func)
open import simultaneous.DenRows using (of-mem; merge-out; hot-out)
open import denotation.Laws.Rejoined using (row-reach)
open import denotation.Laws.Cut using (ix-asc)
open import denotation.Laws.Instants using () renaming (past to ix≺last)
open import simultaneous.CombSent using (assoc³; of-two; module EachAt; of-at)
open import simultaneous.Readings using (instantOf)
open import simultaneous.TakeCut using (inst-⊕)
open import simultaneous.PosUnder using (past-sub)

-- `Q` marks the second part's item; no item of the first part is marked.
-- The hot may end anywhere.
module CatBase {X Y : Set} (f : X → List Y) (one : ∀ x → length (f x) ≤ 1) (Q : Y → Set) (v : Y)
               (quiet : ∀ x {w} → w ∈ f x → Q w → ⊥)
               (t : EmissionSet X) (L : Lawful t) (s : Pos)
               (C : Den Y) (G : Bool → Den Y)
               (cat-op : C ≡ Op.flatMap (mergeᶠ (just 1)) G (Op.of (true ∷ false ∷ [])))
               (first-op : G true ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.of (f x)) (hot t))
               (second-op : G false ≡ Op.of (v ∷ [])) where

  O : EmissionSet Bool
  O = enter (Op.of (true ∷ false ∷ [])) s

  D₀ : Den Y
  D₀ = Op.flatMap (mergeᶠ nothing) (λ x → Op.of (f x)) (hot t)

  module Bd = Bounded 1 G O

  q₀ q₁ s₁ : Pos
  q₀ = s ⊕ [ ix 0 ]
  q₁ = s ⊕ [ ix 1 ]
  s₁ = q₀ ⊕ [ ix 1 ]

  module Mg = Merge (λ x → Op.of (f x)) (enter (hot t) s₁)
  module EE = EachAt f t L s₁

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

  -- The first part tells no marked item.
  first-quiet : ∀ {k w} → enter D₀ s₁ k (out w) → Q w → ⊥
  first-quiet (Mg.lane {a = a} _ _ (l , _) _ _ , _) qw = quiet a (of-mem _ 0 _ (proj₁ l)) qw
  first-quiet (Mg.run () _ , _)

  ends0-any : ∀ {c} → Bd.Ends 0 [] c → (Σ Pos λ y → t y end × c ≡ y ⊕ [ sub s₁ ]) ⊎ c ≡ s₁ ⊕ [ last ]
  ends0-any (q , a , s′ , nth , Bd.room _ , en) with nth-first nth
  ... | refl , refl = EE.each-ends (subst (λ d → enter d s₁ _ end) first-op (proj₁ en))
  ends0-any (_ , _ , _ , _ , Bd.freed () _ , _)
  ends0-any (_ , _ , _ , _ , Bd.queued () _ _ _ _ , _)

  -- THE FIRST PART'S ITEM LIES UNDER THE HOT ROW IT IS READ FROM, past the
  -- row's `sub` reading, which lies past the part's subscription.
  first-row : ∀ {c u} → enter D₀ s₁ c (out u)
            → Σ Pos λ r → Σ X λ a → t r (out a) × s₁ ≺ r × u ∈ f a × (r ⊕ [ sub s₁ ]) ⊑ c
  first-row x with merge-out (λ x → Op.of (f x)) (hot t) s₁ x
  ... | k , a , hk , l , _ with hot-out hk
  ...   | r , tr , sr , refl with of-at ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) 0 (f a) (proj₁ l)
  ...     | l₀ , refl = r , a , tr , sr , of-mem _ 0 (f a) (proj₁ l) , ix 1 ∷ l₀ ∷ [] , ⊕-assoc (r ⊕ [ sub s₁ ]) [ ix 1 ] [ l₀ ]

  -- THE CONCAT'S ITEM IS THE FIRST PART'S, under the hot row it is read
  -- from, or the second part's.
  item-first : ∀ {c u} → enter C s c (out u)
             → (Σ Pos λ r → Σ X λ a → t r (out a) × s₁ ≺ r × u ∈ f a × (r ⊕ [ sub s₁ ]) ⊑ c) ⊎ u ≡ v
  item-first {c} {u} x with proj₁ (subst (λ d → enter d s c (out u)) cat-op x)
  ... | Bd.run () _
  ... | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ with o-rows (nth-row nth)
  ...   | inj₁ (refl , refl) with nth-q₀ nth
  ...     | refl with st
  ...       | Bd.room _ = inj₁ (first-row (subst (λ d → enter d s₁ c (out u)) first-op en))
  ...       | Bd.freed () _
  ...       | Bd.queued () _ _ _ _
  item-first {c} {u} x | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl)
    with of-mem _ 0 (v ∷ []) (proj₁ (subst (λ d → enter d s′ c (out u)) second-op en))
  ... | here eq = inj₂ eq
  ... | there ()

  -- The second part's `of` sends its item one step down.
  second-row : ∀ {s′ c u} → enter (G false) s′ c (out u) → c ≡ s′ ⊕ [ ix 0 ]
  second-row {s′} {c} {u} en with of-in s′ 0 (v ∷ []) (proj₁ (subst (λ d → enter d s′ c (out u)) second-op en))
  ... | here refl = refl
  ... | there (here refl) with of-func s′ 0 (v ∷ []) (proj₁ (subst (λ d → enter d s′ c (out u)) second-op en)) (of-end-row s′ 0 (v ∷ []))
  ...   | ()

  -- THE SECOND PART'S ITEM LIES UNDER AN END OF THE HOT, or in the
  -- concat's own world: past a hot ended before it was read.
  item-own : ∀ {c u} → enter C s c (out u) → Q u
           → (Σ Pos λ y → t y end × c ≡ y ⊕ (sub s₁ ∷ ix 1 ∷ ix 0 ∷ [])) ⊎ W⁼ (λ _ → ⊥) s c
  item-own {c} {u} x qu with proj₁ (subst (λ d → enter d s c (out u)) cat-op x)
  ... | Bd.run () _
  ... | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ with o-rows (nth-row nth)
  ...   | inj₁ (refl , refl) with nth-q₀ nth
  ...     | refl with st
  ...       | Bd.room _ = ⊥-elim (first-quiet (subst (λ d → enter d s₁ c (out u)) first-op en) qu)
  ...       | Bd.freed () _
  ...       | Bd.queued () _ _ _ _
  item-own {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) with nth-q₁ nth
  ...   | refl with st
  ...     | Bd.room (s≤s ())
  ...     | Bd.freed _ _ with second-row en
  ...       | refl = inj₂ (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix))
  item-own {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₂ ()) _ _
  item-own {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₁ (c′ , e′ , refl)) _ _
    with ends0-any e′ | second-row en
  ... | inj₁ (y , ry , refl) | refl = inj₁ (y , ry , assoc³ y (sub s₁) (ix 1) (ix 0))
  ... | inj₂ refl | refl =
    inj₂ (inW (step (inW (step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-last)) plain-ix)) plain-ix))

-- …and where it ends past the concat's subscription.
module CatDone {X Y : Set} (f : X → List Y) (one : ∀ x → length (f x) ≤ 1) (Q : Y → Set) (v : Y)
               (quiet : ∀ x {w} → w ∈ f x → Q w → ⊥)
               (t : EmissionSet X) (L : Lawful t) (s : Pos) (past : ∀ zs {k} → t k end → (s ⊕ zs) ≺ k)
               (C : Den Y) (G : Bool → Den Y)
               (cat-op : C ≡ Op.flatMap (mergeᶠ (just 1)) G (Op.of (true ∷ false ∷ [])))
               (first-op : G true ≡ Op.flatMap (mergeᶠ nothing) (λ x → Op.of (f x)) (hot t))
               (second-op : G false ≡ Op.of (v ∷ [])) where
  open CatBase f one Q v quiet t L s C G cat-op first-op second-op public

  pastS : ∀ {k} → t k end → s₁ ≺ k
  pastS {k} r = subst (_≺ k) (sym (⊕-assoc s [ ix 0 ] [ ix 1 ])) (past (ix 0 ∷ ix 1 ∷ []) r)

  ------------------------------------------------------------------------
  -- Wherever the hot ends

  -- The first part ends one `sub` under an end of the hot.
  end-at : ∀ {c} → enter D₀ s₁ c end → Σ Pos λ y → t y end × c ≡ y ⊕ [ sub s₁ ]
  end-at (Mg.oend (ended {y′} r′ _ , _) _ , _) = y′ , r′ , refl
  end-at (Mg.oend (late {y′} r′ y′s , _) _ , _) = ⊥-elim (≺-irrefl {s₁} (≺-≼-≺ {s₁} {y′} {s₁} (pastS r′) y′s))
  end-at (Mg.oend (shown _ () _ , _) _ , _)
  end-at (Mg.lane _ _ _ _ () , _)
  end-at (Mg.lend {q} {a} (shown x _ sr , _) _ (l , _) _ _ ((_ , (rj , _) , c₀c) , _) , _)
    with of-end (q ⊕ [ ix 1 ]) 0 (f a) (proj₁ l)
  ... | refl = ⊥-elim (EE.lane-past x sr rj c₀c)
  end-at (Mg.run () _ , _)
  end-at (Mg.rend () _ _ , _)

  -- The concat's first lane starts at once, for the first part.
  ends0-at : ∀ {c} → Bd.Ends 0 [] c → Σ Pos λ y → t y end × c ≡ y ⊕ [ sub s₁ ]
  ends0-at (q , a , s′ , nth , Bd.room _ , en) with nth-first nth
  ... | refl , refl = end-at (subst (λ d → enter d s₁ _ end) first-op (proj₁ en))
  ends0-at (_ , _ , _ , _ , Bd.freed () _ , _)
  ends0-at (_ , _ , _ , _ , Bd.queued () _ _ _ _ , _)

  -- THE SECOND PART'S ITEM LIES UNDER AN END OF THE HOT, where the
  -- first part's end queues the second.
  done-at : ∀ {c u} → enter C s c (out u) → Q u
          → Σ Pos λ y → t y end × c ≡ y ⊕ (sub s₁ ∷ ix 1 ∷ ix 0 ∷ [])
  done-at {c} {u} x qu with proj₁ (subst (λ d → enter d s c (out u)) cat-op x)
  ... | Bd.run () _
  ... | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ with o-rows (nth-row nth)
  ...   | inj₁ (refl , refl) with nth-q₀ nth
  ...     | refl with st
  ...       | Bd.room _ = ⊥-elim (first-quiet (subst (λ d → enter d s₁ c (out u)) first-op en) qu)
  ...       | Bd.freed () _
  ...       | Bd.queued () _ _ _ _
  done-at {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) with nth-q₁ nth
  ...   | refl with st
  ...     | Bd.room (s≤s ())
  ...     | Bd.freed _ (inj₂ ())
  ...     | Bd.freed _ (inj₁ (c′ , e′ , lt)) with ends0-at e′
  ...       | y , ry , refl = ⊥-elim (≺-absurd {q₁} {y} (past [ ix 1 ] ry) (≺-trans {y} {y ⊕ [ sub s₁ ]} {q₁} (≺-ext y []) lt))
  done-at {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₂ ()) _ _
  done-at {c} {u} x qu | Bd.lane _ _ (i , s′ , (nth , st) , en , _) _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₁ (c′ , e′ , refl)) _ _
    with ends0-at e′
  ... | y , ry , refl with of-in _ 0 (v ∷ []) (proj₁ (subst (λ d → enter d _ c (out u)) second-op en))
  ...   | here refl = y , ry , assoc³ y (sub s₁) (ix 1) (ix 0)
  ...   | there (here refl) with of-func _ 0 (v ∷ []) (proj₁ (subst (λ d → enter d _ c (out u)) second-op en))
                                (of-end-row _ 0 (v ∷ []))
  ...     | ()

  done-under : ∀ {c u} → enter C s c (out u) → Q u → Σ Pos λ y → t y end × y ⊑ c
  done-under x qu = let (y , ry , e) = done-at x qu in y , ry , (sub s₁ ∷ ix 1 ∷ ix 0 ∷ [] , e)

  -- THE CONCAT ENDS UNDER THE FIRST PART'S END: at it, or at the end of
  -- the second part it queues; its outer ends before the hot does.
  end-under : ∀ {c} → enter C s c end → Σ Pos λ y → t y end × (y ⊕ [ sub s₁ ]) ⊑ c
  end-under {c} x with proj₁ (subst (λ d → enter d s c end) cat-op x)
  ... | Bd.oend xo (_ , dn) with of-end s 0 (true ∷ false ∷ []) (proj₁ xo)
  ...   | refl with dn o₀ (0 , true , nth₀) (ix≺last s 0) (λ ())
  ...     | c₀ , (i , s′ , (nth , st) , en) , c₀c with nth-q₀ nth
  ...       | refl with ends0-at (q₀ , true , s′ , nth , st , en)
  ...         | y , ry , refl = ⊥-elim (≺-irrefl {s ⊕ [ last ]}
                  (≺-≼-≺ {s ⊕ [ last ]} {y ⊕ [ sub s₁ ]} {s ⊕ [ last ]}
                    (≺-trans {s ⊕ [ last ]} {y} {y ⊕ [ sub s₁ ]} (past [ last ] ry) (≺-ext y [])) c₀c))
  end-under {c} x | Bd.lane _ _ _ _ ()
  end-under {c} x | Bd.run () _
  end-under {c} x | Bd.rend () _ _
  end-under {c} x | Bd.lend xo _ (i , s′ , (nth , st) , en) _ _ _ with o-rows (nth-row nth)
  ... | inj₁ (refl , refl) with nth-q₀ nth
  ...   | refl with ends0-at (q₀ , true , s′ , nth , st , en)
  ...     | y , ry , refl = y , ry , [] , sym (⊕-identityʳ (y ⊕ [ sub s₁ ]))
  end-under {c} x | Bd.lend xo _ (i , s′ , (nth , st) , en) _ _ _ | inj₂ (refl , refl) with nth-q₁ nth
  ...   | refl with st
  ...     | Bd.room (s≤s ())
  ...     | Bd.freed _ (inj₂ ())
  ...     | Bd.freed _ (inj₁ (c′ , e′ , lt)) with ends0-at e′
  ...       | y , ry , refl = ⊥-elim (≺-absurd {q₁} {y} (past [ ix 1 ] ry) (≺-trans {y} {y ⊕ [ sub s₁ ]} {q₁} (≺-ext y []) lt))
  end-under {c} x | Bd.lend xo _ (i , s′ , (nth , st) , en) _ _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₂ ()) _ _
  end-under {c} x | Bd.lend xo _ (i , s′ , (nth , st) , en) _ _ _ | inj₂ (refl , refl) | refl | Bd.queued _ _ (inj₁ (c′ , e′ , refl)) _ _
    with ends0-at e′
  ... | y , ry , refl with of-end _ 0 (v ∷ []) (proj₁ (subst (λ d → enter d _ c end) second-op (proj₁ en)))
  ...   | refl = y , ry , ix 1 ∷ last ∷ [] , ⊕-assoc (y ⊕ [ sub s₁ ]) [ ix 1 ] [ last ]

  -- EVERY OUTER VALUE, AND ANYTHING UNDER IT, LIES BEFORE THE SECOND
  -- PART'S ITEM: the hot's end lies past the value, and over the item.
  under-done : ∀ {r a c u} → t r (out a) → enter C s c (out u) → Q u → ∀ zs → (r ⊕ zs) ≺ c
  under-done {r} {a} {c} x xc qu zs with done-under xc qu
  ... | y , ry , yc = past-sub {r} {r ⊕ zs} {c} (zs , refl) (≺→≼ {r} {c} r≺c) nc
    where
      r≺y : r ≺ y
      r≺y with ≼-split {r} {y} (Lawful.proper L ry x)
      ... | inj₁ lt = lt
      ... | inj₂ eq with Lawful.func L x (subst (λ k → t k end) (sym eq) ry)
      ...   | ()

      r≺c : r ≺ c
      r≺c = ≺-≼-≺ {r} {y} {c} r≺y (⊑-≼ {y} {c} yc)

      nc : ¬ r ⊑ c
      nc rc with ⊑-cmp r y rc yc
      ... | inj₁ ([] , eq)       = ≺-irrefl {r} (subst (r ≺_) (trans eq (⊕-identityʳ r)) r≺y)
      ... | inj₁ (l ∷ ls , eq)   = Lawful.flat L x (subst (λ k → t k end) eq ry)
      ... | inj₂ yr              = ⊑-≼ {y} {r} yr r≺y

  -- …and before anything a `sub` reading of the item shows.
  below-done : ∀ {r a c u} → t r (out a) → enter C s c (out u) → Q u
             → ∀ w zs w′ → (r ⊕ (sub w ∷ zs)) ≺ (c ⊕ [ sub w′ ])
  below-done {r} {c = c} x xc qu w zs w′ = ≺-trans {r ⊕ (sub w ∷ zs)} {c} {c ⊕ [ sub w′ ]} (under-done x xc qu (sub w ∷ zs)) (≺-ext c [])

  before-done : ∀ {r a c u} → t r (out a) → enter C s c (out u) → Q u
              → ∀ w w′ → (r ⊕ [ sub w ]) ≺ (c ⊕ [ sub w′ ])
  before-done x xc qu w w′ = below-done x xc qu w [] w′

  ------------------------------------------------------------------------
  -- The first part's end, one `sub` under the hot's

  module FirstEnd {y} (ry : t y end) (fy : Few t y)
                  (flat₀ : ∀ {k e l ys e′} → enter D₀ s₁ k e → enter D₀ s₁ (k ⊕ (l ∷ ys)) e′ → ⊥) where

    c₁ : Pos
    c₁ = y ⊕ [ sub s₁ ]

    rd : enter (hot t) s₁ c₁ end
    rd = ended ry (pastS ry) , row-reach L ry fy (pastS ry) {end}

    -- A value's bracket ends before the hot does.
    bracket : ∀ {r a} → t r (out a) → (((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]) ≺ c₁
    bracket {r} x = ≺-trans {((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]} {y} {c₁}
      (subst (_≺ y) (sym (assoc³ r (sub s₁) (ix 1) last)) (EE.under-before x ry (sub s₁ ∷ ix 1 ∷ last ∷ []))) (≺-ext y [])

    done : Mg.Done c₁
    done = (c₁ , rd , ≼-refl {c₁}) , lanes
      where
        lanes : ∀ {q a} → enter (hot t) s₁ q (out a) → ⊤ → q ≺ c₁ → _ → Σ Pos λ c₀ → _ × c₀ ≼ c₁
        lanes {a = a} (shown {q = r} x _ _ , _) _ _ _ =
          ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ] ,
          ((of-end-row ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) 0 (f a) ,
            of-reach ((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) 0 (f a) {((r ⊕ [ sub s₁ ]) ⊕ [ ix 1 ]) ⊕ [ last ]} {end}) ,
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

    in-lane : ∀ {q a k e} → q ∈ reader → enter (Op.of (f a)) (q ⊕ [ ix 1 ]) k e → k ∈ below
    in-lane {q} {a} i (x , _) = go (f a) (one a) (of-in (q ⊕ [ ix 1 ]) 0 (f a) x)
      where
        go : ∀ {k} ys → length ys ≤ 1 → k ∈ of-rows (q ⊕ [ ix 1 ]) 0 ys → k ∈ below
        go []           _       (here refl)         = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ʳ (L.map _ reader) (∈-map⁺ _ i)))
        go []           _       (there ())
        go (_ ∷ [])     _       (here refl)         = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ˡ (∈-map⁺ _ i)))
        go (_ ∷ [])     _       (there (here refl)) = ∈-++⁺ʳ reader (∈-++⁺ʳ (L.map _ reader) (∈-++⁺ʳ (L.map _ reader) (∈-map⁺ _ i)))
        go (_ ∷ [])     _       (there (there ()))
        go (_ ∷ _ ∷ _)  (s≤s ()) _

    -- A row under a reader row lies past it.
    under : ∀ {q k} l ls → (q ⊕ (l ∷ ls)) ≺ c₁ → k ≡ q ⊕ (l ∷ ls) → q ≺ c₁
    under {q} l ls lt refl = ≺-trans {q} {q ⊕ (l ∷ ls)} {c₁} (≺-ext q ls) lt

    lane-under : ∀ {q a k e} → enter (Op.of (f a)) (q ⊕ [ ix 1 ]) k e → (q ⊕ [ ix 1 ]) ≺ k → k ≺ c₁ → q ≺ c₁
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
      with of-end (q ⊕ [ ix 1 ]) 0 (f a) (proj₁ l)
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

    -- THE RAW ITEM, in the hot end's instant.
    raw : Bd.JoinT z₀ (out v)
    raw = Bd.lane o₁ (1 , false , nth₁)
      (1 , c₂ , (nth₁ , st₁) ,
       subst (λ d → enter d c₂ z₀ (out v)) (sym second-op)
         (at-out , of-reach c₂ 0 (v ∷ []) {z₀} {out (v)}) ,
       ≺-ext c₂ [])
      (λ ()) tt

    raw-inst : instantOf z₀ ≡ instantOf y
    raw-inst = trans (inst-⊕ c₂ [ ix 0 ]) (trans (inst-⊕ c₁ [ ix 1 ]) (inst-⊕ y [ sub s₁ ]))

    -- Every raw end lies past it: the second lane has ended there.
    done-past : ∀ {c} → Bd.Done c → q₁ ≺ c → z₀ ≺ c
    done-past {c} d q₁c with proj₂ d o₁ (1 , false , nth₁) q₁c (λ ())
    ... | c₀ , (i , s′ , (nth , st) , en , _) , c₀c with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl with of-end c₂ 0 (v ∷ []) (proj₁ (subst (λ d → enter d c₂ c₀ end) second-op en))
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
      ∷ of-rows c₂ 0 (v ∷ []) ++ below

    in-below : ∀ {k} → k ∈ below → k ∈ R
    in-below i = there (there (there (there (there (there (∈-++⁺ʳ (of-rows c₂ 0 (v ∷ [])) i))))))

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
    ...     | refl = inj₂ (of-end c₂ 0 (v ∷ []) (proj₁ (subst (λ d → enter d c₂ _ end) second-op en)))

    lane-row : ∀ {w q a k e} → c₁ ⊑ w → Bd.Lane q a k e → k ≺ w → k ∈ R
    lane-row {k = k} {e} cw (i , s′ , (nth , st) , en , lt) kz with o-rows (nth-row nth)
    ... | inj₁ (refl , refl) with nth-q₀ nth
    ...   | refl with st
    ...     | Bd.room _ = lane₀-row cw (subst (λ d → enter d s₁ k e) first-op en) kz
    ...     | Bd.freed () _
    ...     | Bd.queued () _ _ _ _
    lane-row {k = k} {e} cw (i , s′ , (nth , st) , en , lt) kz | inj₂ (refl , refl) with nth-q₁ nth
    ...   | refl with st₁-only st
    ...     | refl = there (there (there (there (there (there (∈-++⁺ˡ (of-in c₂ 0 (v ∷ [])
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

    -- THE SECOND PART'S ITEM, at or before each of the concat's ends.
    item-row : Σ Pos λ z₁ → instantOf z₁ ≡ instantOf y × enter C s z₁ (out v)
                 × (∀ {c} → enter C s c end → z₁ ≺ c)
    item-row = z₀ , raw-inst ,
      subst (λ d → enter d s z₀ (out v)) (sym cat-op) (raw , R , λ x lt _ → raw-reach c₁⊑z₀ x lt) ,
      λ {c} x → raw-end-after (proj₁ (subst (λ d → enter d s c end) cat-op x))

    ----------------------------------------------------------------------
    -- The concat's end: its second part's, one past its item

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
                 (of-end-row c₂ 0 (v ∷ []) , of-reach c₂ 0 (v ∷ []) {E} {end}) ,
               ≺-ext c₂ []) ,
          ≼-refl {E}

    -- THE CONCAT ENDS IN THE HOT END'S INSTANT.
    cat-end : Σ Pos λ c → enter C s c end × instantOf c ≡ instantOf y
    cat-end = E ,
      subst (λ d → enter d s E end) (sym cat-op)
        (Bd.lend o₁ (1 , false , nth₁)
           (1 , c₂ , (nth₁ , st₁) ,
            subst (λ d → enter d c₂ E end) (sym second-op)
              (of-end-row c₂ 0 (v ∷ []) , of-reach c₂ 0 (v ∷ []) {E} {end}) ,
            ≺-ext c₂ [])
           (λ ()) no-hand done-E ,
         R , λ x lt _ → raw-reach c₁⊑E x lt) ,
      trans (inst-⊕ c₂ [ last ]) (trans (inst-⊕ c₁ [ ix 1 ]) (inst-⊕ y [ sub s₁ ]))
