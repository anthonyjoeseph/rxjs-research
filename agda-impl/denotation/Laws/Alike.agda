{-# OPTIONS --safe --guardedness #-}

-- TWO RUNS WITH THE SAME ROWS, and each operator's rows read off its
-- inputs' rows: whatever is alike below is alike above.  Said of a run at
-- one subscription, so an operator asks of its lanes only where it
-- subscribes them (`Subscribed`).
module denotation.Laws.Alike where

open import Data.Bool using (Bool)
open import Data.List using ([]; [_])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.EmissionSet using (EmissionSet; Den; Ev; out; coldAt; hot; enter; Proper; Truncate; Lim; from; _≺_; guard; body; module Op; module Bounded)
open import denotation.Laws using (hot-causal; map-ag; scan-ag; take-ag; conn-ag)
open import denotation.Laws.ConnectNe using (proper-ag)
open import denotation.Laws.Join using (module Join; module BOk)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; AgreeTo-sym; trunc-to; entered-reach; LimD; ≺-ext; ≺-trans; ≼-refl)
open import denotation.Laws.Worlds using (InvAt; InvD; Ok; ok-in; ok-step; world-after)

-- The same rows.
infix 4 _≐_
_≐_ : ∀ {A} → EmissionSet A → EmissionSet A → Set
t ≐ t′ = ∀ Q → AgreeTo Q t t′

rows : ∀ {A} {t t′ : EmissionSet A} → (∀ {k e} → (t k e → t′ k e) × (t′ k e → t k e)) → t ≐ t′
rows h Q = ⟨ (λ _ → h) ⟩

to : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ∀ {k e} → t k e → t′ k e
to a {k} = proj₁ (upto (a k) {k} (≼-refl {k}))

≐-refl : ∀ {A} {t : EmissionSet A} → t ≐ t
≐-refl Q = ⟨ (λ _ → (λ x → x) , (λ x → x)) ⟩

≐-sym : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → t′ ≐ t
≐-sym a Q = AgreeTo-sym (a Q)

≐-trans : ∀ {A} {t t′ t″ : EmissionSet A} → t ≐ t′ → t′ ≐ t″ → t ≐ t″
≐-trans a b = rows ((λ x → to b (to a x)) , (λ x → to (≐-sym a) (to (≐-sym b) x)))

-- Rows already cut to what is reached are cut no further.
≐-cut : ∀ {A} (d : Den A) p → enter d p ≐ Truncate (enter d p)
≐-cut d p = rows ((λ x → x , entered-reach d p x) , proj₁)

------------------------------------------------------------------------
-- One operator at a time

map-alike : ∀ {A B p} (f : A → B) (s s′ : Den A) → enter s p ≐ enter s′ p → enter (Op.map f s) p ≐ enter (Op.map f s′) p
map-alike f s s′ a Q = trunc-to (map-ag f (a Q))

scan-alike : ∀ {A B p} (f : B → A → B) z (s s′ : Den A) → enter s p ≐ enter s′ p → enter (Op.scan f z s) p ≐ enter (Op.scan f z s′) p
scan-alike f z s s′ a Q = trunc-to (scan-ag f z (a Q))

take-alike : ∀ {A p} (i : Bool) (keep : A → Bool) (s s′ : Den A) → enter s p ≐ enter s′ p → enter (Op.takeWhile i keep s) p ≐ enter (Op.takeWhile i keep s′) p
take-alike i keep s s′ a Q = trunc-to (take-ag i keep (a Q))

defer-alike : ∀ {A p} (s s′ : Den A) → enter s (p ⊕ [ ix 1 ]) ≐ enter s′ (p ⊕ [ ix 1 ]) → enter (Op.defer s) p ≐ enter (Op.defer s′) p
defer-alike s s′ a Q = trunc-to (rows ((λ { guard → guard ; (body x) → body (to a x) }) , (λ { guard → guard ; (body x) → body (to (≐-sym a) x) })) Q)

-- A handle over alike runs.
hot-alike : ∀ {A} {t t′ : EmissionSet A} → t ≐ t′ → ∀ p → enter (hot t) p ≐ enter (hot t′) p
hot-alike a p Q = hot-causal (a Q) p

-- A connect, its body asked of the one handle it is given.
conn-alike : ∀ {A B} p (s s′ : Den A) (F F′ : Den A → Den B) → enter s (p ⊕ [ ix 1 ]) ≐ enter s′ (p ⊕ [ ix 1 ])
           → (Proper (enter s (p ⊕ [ ix 1 ])) ≐ Proper (enter s′ (p ⊕ [ ix 1 ]))
              → enter (F (hot (Proper (enter s (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]) ≐ enter (F′ (hot (Proper (enter s′ (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]))
           → enter (Op.connect s F) p ≐ enter (Op.connect s′ F′) p
conn-alike p s s′ F F′ a b Q = trunc-to (conn-ag p (a Q) (b (λ Q′ → proper-ag (a Q′)) Q))

lim-alike : ∀ {A p} (c c′ : ℕ → Den A) → (∀ n → enter (c n) p ≐ enter (c′ n) p) → enter (LimD c) p ≐ enter (LimD c′) p
lim-alike c c′ a Q = trunc-to (rows ((λ { (from N l) → from N λ n le → to (a n) (l n le) }) , (λ { (from N l) → from N λ n le → to (≐-sym (a n)) (l n le) })) Q)

------------------------------------------------------------------------
-- FlatMap

-- Where a flatMap subscribes the lane of a value `a`.
Subscribed : ∀ {A B} → FlatOp → (A → Den B) → EmissionSet A → A → Pos → Set
Subscribed (mergeᶠ (just n)) f o a s = Σ ℕ λ i → Σ Pos λ q → Bounded.Sub n f o i q s a
Subscribed (mergeᶠ nothing)  f o a s = Σ Pos λ q → o q (out a) × s ≡ q ⊕ [ ix 1 ]
Subscribed switchᶠ           f o a s = Σ Pos λ q → o q (out a) × s ≡ q ⊕ [ ix 1 ]
Subscribed exhaustᶠ          f o a s = Σ Pos λ q → o q (out a) × s ≡ q ⊕ [ ix 1 ]

flat-alike : ∀ {A B} op {p} (f f′ : A → Den B) (s s′ : Den A) → enter s p ≐ enter s′ p
           → (∀ a {z} → Subscribed op f (enter s p) a z → enter (f a) z ≐ enter (f′ a) z)
           → enter (Op.flatMap op f s) p ≐ enter (Op.flatMap op f′ s′) p
flat-alike (mergeᶠ nothing) {p} f f′ s s′ a l Q = trunc-to (agree (a Q) same)
  where
    open Join.MergeJ Q
    same : Lanes (enter s p) f f′
    same = lanes (λ {q} {b} {k} x _ _ _ _ → l b (q , x , refl) k) λ {q} {b} {k} x _ _ _ _ _ → upto (l b (q , x , refl) k) {k} (≼-refl {k})
flat-alike (mergeᶠ (just n)) {p} f f′ s s′ a l Q = trunc-to (BP.agree (a Q) same)
  where
    open Join.BoundedJ Q n
    same : Lanes (enter s p) f f′
    same = lanes λ {i} {q} {z} {b} sb _ → l b {z} (i , q , sb) Q
flat-alike switchᶠ {p} f f′ s s′ a l Q = trunc-to (agree (a Q) same)
  where
    open Join.SwitchJ Q
    same : Lanes (enter s p) f f′
    same = lanes (λ {q} {b} {k} x _ _ _ _ → l b (q , x , refl) k) λ {q} {b} {k} x _ _ _ _ _ → upto (l b (q , x , refl) k) {k} (≼-refl {k})
flat-alike exhaustᶠ {p} f f′ s s′ a l Q = trunc-to (agree (a Q) same)
  where
    open Join.ExhaustJ Q
    same : Lanes (enter s p) f f′
    same = lanes (λ {q} {b} {k} x _ _ _ _ → l b (q , x , refl) k) λ {q} {b} {k} x _ _ _ _ _ → upto (l b (q , x , refl) k) {k} (≼-refl {k})

-- A lane is subscribed where the invariant holds, past the flatMap.
subscribed : ∀ {A B H} op {f : A → Den B} {s : Den A} → InvD H s → (∀ a → InvD H (f a)) → ∀ {p} → Ok H p → ∀ a {z} → Subscribed op f (enter s p) a z → Ok H z × p ≺ z
subscribed {A} {H = H} op {f} {s} Is If {p} ok a = go op
  where
    I = Is p ok

    after : ∀ {q e} → enter s p q e → p ≺ q
    after x = world-after (InvAt.world I x) (InvAt.real I x)

    value : ∀ {q} → enter s p q (out a) → Ok H (q ⊕ [ ix 1 ]) × p ≺ (q ⊕ [ ix 1 ])
    value {q} x = ok-step q (ok-in ok (InvAt.world I x) (InvAt.real I x)) , ≺-trans {p} {q} {q ⊕ [ ix 1 ]} (after x) (≺-ext q [])

    go : ∀ op {z} → Subscribed op f (enter s p) a z → Ok H z × p ≺ z
    go (mergeᶠ nothing)      (_ , x , refl) = value x
    go switchᶠ               (_ , x , refl) = value x
    go exhaustᶠ              (_ , x , refl) = value x
    go (mergeᶠ (just n)) {z} (i , q , sb@(N , st)) = BOk.sub-ok n {f} {s} Is If p ok {i} sb
      , ≺-trans {p} {q} {z} (after (Nths.nth-val (enter s p) N)) (Join.BoundedJ.starts-past p n st)
