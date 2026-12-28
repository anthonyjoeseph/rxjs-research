{-# OPTIONS --safe --guardedness #-}

-- WHERE A LANE'S LAYERS PUT THEIR ROWS: positions below a position, and
-- each operator's rows read from its inputs'.
module simultaneous.LaneLayers where

open import Data.Bool using (T; not)
open import Data.Bool.Properties using (T-≡)
open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (of)
open import denotation.Position using (Pos; Label; ix; last; root; _≟ᵖ_; _⊕_)
open import denotation.Events using (Timeline; fresh; ofᴱ; <ᵖ-part; ix-<)
open import denotation.EmissionSet using (EmissionSet; Den; enter; out; InE; at-out; on-out; at-end; _≺_; module Op; module Joining;
  module Bounded)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans)
open import denotation.Laws.Worlds using (⊕-assoc; ⊕-identityʳ)
open import denotation.Laws.Worlds.Leaves using (of-idx)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; laneStart; laneDone; value; begin; over; stop; outerOpen; outerClose; burstEnd; outerDone; subscribed; completed)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; laneˢ; laneSrc; laneStep; undone; marked; piece)

------------------------------------------------------------------------
-- Positions below a position

Under : Pos → Pos → Set
Under x y = Σ (List Label) λ ys → y ≡ x ⊕ ys

under-refl : ∀ x → Under x x
under-refl x = [] , sym (⊕-identityʳ x)

under-⊕ : ∀ {x y} → Under x y → ∀ l → Under x (y ⊕ [ l ])
under-⊕ {x} (ys , refl) l = ys ++ [ l ] , ⊕-assoc x ys [ l ]

under-trans : ∀ {x y z} → Under x y → Under y z → Under x z
under-trans {x} (ys , refl) (zs , refl) = ys ++ zs , ⊕-assoc x ys zs

-- A position below a child lies past its parent,
under-ext : ∀ x {l y} → Under (x ⊕ [ l ]) y → x ≺ y
under-ext x {l} (ys , refl) = subst (x ≺_) (sym (⊕-assoc x [ l ] ys)) (≺-ext x ys)

-- and before every later child.
under-≺ : ∀ p {i j y} → i < j → Under (p ⊕ [ ix i ]) y → y ≺ (p ⊕ [ ix j ])
under-≺ p {i} {j} lt (ys , refl) = subst (_≺ (p ⊕ [ ix j ])) (sym (⊕-assoc p [ ix i ] ys)) (Equivalence.from T-≡ (<ᵖ-part p ys [] (ix-< lt)))

-- and before its parent's last.
under-last : ∀ p {i y} → Under (p ⊕ [ ix i ]) y → y ≺ (p ⊕ [ last ])
under-last p {i} (ys , refl) = subst (_≺ (p ⊕ [ last ])) (sym (⊕-assoc p [ ix i ] ys)) (Equivalence.from T-≡ (<ᵖ-part p ys [] refl))

------------------------------------------------------------------------
-- Where an operator's rows lie, from where its inputs' do

-- A lane starts past its value,
starts-after : ∀ {A B} {n : ℕ} {f : A → Den B} {o : EmissionSet A} {i q ls′ s} → Bounded.Starts n f o i q ls′ s → q ≺ s
starts-after {q = q} (Bounded.room _)                    = ≺-ext q []
starts-after {q = q} (Bounded.freed _ _)                 = ≺-ext q []
starts-after {q = q} (Bounded.queued {c} _ qc _ _ _)     = ≺-trans {q} {c} {c ⊕ [ ix 1 ]} qc (≺-ext c [])

-- so its rows do.
bd-lane-past : ∀ {A B} {n : ℕ} {f : A → Den B} {o : EmissionSet A} {q a k e} → Bounded.Lane n f o q a k e → q ≺ k
bd-lane-past {q = q} {k = k} (_ , s , (_ , st) , (_ , sl)) = ≺-trans {q} {s} {k} (starts-after st) sl

-- A list's rows lie past its subscription.
of-after : ∀ {X : Set} p (xs : List X) {k e} → enter (Op.of xs) p k e → p ≺ k
of-after p xs (x , _) with of-idx p 0 xs x
... | inj₁ (j , _ , refl) = ≺-ext p []
... | inj₂ refl           = ≺-ext p []

-- A one-value list's rows are its value and its end.
one-rows : ∀ {X : Set} p (x : X) {y e} → InE (ofᴱ p 0 (x ∷ [])) y e → y ≡ p ⊕ [ ix 0 ] ⊎ y ≡ p ⊕ [ last ]
one-rows p x at-out          = inj₁ refl
one-rows p x (on-out at-end) = inj₂ refl

-- A joiner's rows lie past `p` when its outer's, its lanes' and its
-- background's do.
join-past : ∀ {A B} {Lane : Pos → A → EmissionSet B} {o : EmissionSet A} {Bg : EmissionSet B} {Over Runs : Pos → Set} {Cut : Pos → Pos → Set} {Hand : Pos → Set} {p}
          → (∀ {k e} → o k e → p ≺ k) → (∀ {q a k e} → o q (out a) → Lane q a k e → q ≺ k) → (∀ {k e} → Bg k e → p ≺ k)
          → ∀ {k e} → Joining.JoinT Lane o Bg Over Runs Cut Hand k e → p ≺ k
join-past {p = p} po pl pb (Joining.val {q} x)               = ≺-trans {p} {q} {q ⊕ [ ix 0 ]} (po x) (≺-ext q [])
join-past po pl pb (Joining.step x)                          = po x
join-past po pl pb (Joining.opin x)                          = po x
join-past po pl pb (Joining.oend x _)                        = po x
join-past po pl pb (Joining.opass x _)                       = po x
join-past {p = p} po pl pb (Joining.lane {q} {k = k} x _ l _ _)  = ≺-trans {p} {q} {k} (po x) (pl x l)
join-past {p = p} po pl pb (Joining.lend {q} {c = c} x _ l _ _ _)  = ≺-trans {p} {q} {c} (po x) (pl x l)
join-past {p = p} po pl pb (Joining.lpass {q} {c = c} x _ l _ _ _) = ≺-trans {p} {q} {c} (po x) (pl x l)
join-past {p = p} po pl pb (Joining.hand {q} {c = c} x _ l _ _)  = ≺-trans {p} {c} {c ⊕ [ ix 0 ]} (≺-trans {p} {q} {c} (po x) (pl x l)) (≺-ext c [])
join-past {p = p} po pl pb (Joining.left {q} {k = k} x _ l _ _)  = ≺-trans {p} {q} {k} (po x) (pl x l)
join-past po pl pb (Joining.run b _)                         = pb b
join-past po pl pb (Joining.rend b _ _)                      = pb b
join-past po pl pb (Joining.rpass b _ _)                     = pb b
join-past {p = p} po pl pb (Joining.rhand {c} b _)           = ≺-trans {p} {c} {c ⊕ [ ix 0 ]} (pb b) (≺-ext c [])

-- What fails a lane's `takeWhile` is a `laneDone`.
done-of : ∀ {B} (a : IE B) → T (not (undone a)) → Σ ℕ λ k → Σ Pos λ n → a ≡ instEmit (mark (laneDone k)) n
done-of (instEmit (mark (laneDone k)) n) _  = k , n , refl
done-of (instEmit (value _) _)      ()
done-of (instEmit (mark begin) _)      ()
done-of (instEmit (mark over) _)       ()
done-of (instEmit (mark stop) _)       ()
done-of (instEmit (mark subscribed) _) ()
done-of (instEmit (mark completed) _)  ()
done-of (instEmit (mark outerOpen) _)  ()
done-of (instEmit (mark outerClose) _) ()
done-of (instEmit (mark laneStart) _)  ()
done-of (instEmit (mark burstEnd) _)   ()
done-of (instEmit (mark outerDone) _)  ()
