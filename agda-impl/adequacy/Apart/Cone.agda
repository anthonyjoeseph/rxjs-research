{-# OPTIONS --safe --guardedness #-}

-- WHAT SITS UNDER A POSITION: everything a subscription there can ever
-- make — the positions below it, every timer cascade a cold subscribed
-- under it fires, at a tick past the one it was subscribed at, and
-- everything below where a position under it is told its instant's end.
-- Two steps of one burst share nothing: a cascade, or an end, under one is
-- keyed by where it was made, which only that step has.
module adequacy.Apart.Cone where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; _++_)
open import Data.List.Properties using (∷-injectiveˡ)
open import Data.Nat using (_<_; _≤_)
open import Data.Nat.Properties using (≤-reflexive; <⇒≤; ≤-<-trans; <-irrefl)
open import Data.Product using (proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import denotation.Position using (Pos; Label; frame; ix; sub; last; shut; shutAt; tick; path; instant; _∙_; cascade; isLt; _<ˡ_; _<ᵖ_; _⊕_; nested; fired; _▸_;
  tickᴿ)
open import denotation.Events using (<ᵖ-below; <ᵖ-▸; <ᵖ-trans; <ᵖ-asym; <ᵖ-irrefl)
open import denotation.Simultaneity using (reflˡ; earlier-tick; effect-tick; step-tick; cascade-inj)
open import denotation.Laws.Worlds using (shut-after; ⊕-assoc; ⊕-identityʳ)
open import operation.Key using (at; after; _<ᴷ_; after-lt)

data Cone (r : Pos) : Pos → Set where
  pre : ∀ y → Cone r (r ⊕ y)
  tag : ∀ {T e l} y → tick e < T → Cone r e → Cone r (cascade T e l ∙ y)
  ends : ∀ {e} y → Cone r e → Cone r (shutAt e ⊕ y)

-- A step a node takes of itself: any but being told an instant's end.
Kid : Label → Set
Kid (ix _)     = ⊤
Kid (sub _)    = ⊤
Kid last       = ⊤
Kid (shut _ _) = ⊥

------------------------------------------------------------------------
-- A cone is closed downward

cone-ext : ∀ {a b} → Cone a b → ∀ y → Cone a (b ⊕ y)
cone-ext {a} (pre z)      y = subst (Cone a) (sym (⊕-assoc a z y)) (pre (z ++ y))
cone-ext (tag z lt c)     y = tag (z ++ y) lt c
cone-ext (ends z c)       y = ends (z ++ y) c

cone-trans : ∀ {a b c} → Cone a b → Cone b c → Cone a c
cone-trans h (pre y)      = cone-ext h y
cone-trans h (tag y lt c) = tag y lt (cone-trans h c)
cone-trans h (ends y c)   = ends y (cone-trans h c)

------------------------------------------------------------------------
-- A cone's members come no earlier than its root

shut-tick : ∀ e → tick (shutAt e) ≡ tick e
shut-tick (frame ∙ _)         = refl
shut-tick (cascade _ _ _ ∙ _) = refl

cone-tick : ∀ {r x} → Cone r x → tick r ≤ tick x
cone-tick {r} (pre y)    = ≤-reflexive (sym (effect-tick r y))
cone-tick (tag y lt c)   = <⇒≤ (≤-<-trans (cone-tick c) lt)
cone-tick {r} (ends {e} y c) = subst (tick r ≤_) (sym (trans (effect-tick (shutAt e) y) (shut-tick e))) (cone-tick c)

cone-ge : ∀ {r x} → Cone r x → r <ᵖ x ≡ true ⊎ r ≡ x
cone-ge {r} (pre [])      = inj₂ (sym (⊕-identityʳ r))
cone-ge {r} (pre (l ∷ y)) = inj₁ (<ᵖ-below r y)
cone-ge {r} (tag {e = e} {l} y lt c) = inj₁ (earlier-tick r e l y (≤-<-trans (cone-tick c) lt))

cone-ge {r} (ends {e} y c) = inj₁ (r< (cone-ge c) (shut-below y))
  where
    r< : r <ᵖ e ≡ true ⊎ r ≡ e → ∀ {z} → e <ᵖ z ≡ true → r <ᵖ z ≡ true
    r< (inj₁ lt)   h = <ᵖ-trans r e _ lt h
    r< (inj₂ refl) h = h

    e< : e <ᵖ shutAt e ≡ true
    e< = Equivalence.to T-≡ (shut-after e)

    shut-below : ∀ y → e <ᵖ (shutAt e ⊕ y) ≡ true
    shut-below []      = e<
    shut-below (l ∷ y) = <ᵖ-trans e (shutAt e) _ e< (<ᵖ-below (shutAt e) {l} y)

-- Before a cone's root, before all of it.
cone-low : ∀ {r x} j → j <ᵖ r ≡ true → Cone r x → j <ᵖ x ≡ true
cone-low j jr c with cone-ge c
... | inj₁ rx   = <ᵖ-trans j _ _ jr rx
... | inj₂ refl = jr

private
  clash : ∀ {u : Bool} → u ≡ false → u ≡ true → ⊥
  clash refl ()

-- Nothing strictly under a position holds it.
cone-up : ∀ {p} l y → Cone (p ⊕ (l ∷ y)) p → ⊥
cone-up {p} l y c with cone-ge c
... | inj₁ h    = clash (<ᵖ-asym p _ (<ᵖ-below p y)) h
... | inj₂ e    = clash (<ᵖ-irrefl p) (subst (λ z → p <ᵖ z ≡ true) e (<ᵖ-below p y))

-- Past a position and not under it: past all of its subtree.
cone-past : ∀ q y → q <ᵖ y ≡ true → (Cone q y → ⊥) → after q <ᴷ at y ≡ true
cone-past q y h ne = after-lt q y h (λ z e → ne (subst (Cone q) (sym e) (pre z)))

------------------------------------------------------------------------
-- Siblings share nothing

private
  kid-shut : ∀ {l n e} → Kid l → l ≡ shut n e → ⊥
  kid-shut () refl

  stripᵗ : ∀ (x : List Label) {a b} y z → x ++ a ∷ y ≡ x ++ b ∷ z → a ≡ b
  stripᵗ []      y z refl = refl
  stripᵗ (c ∷ x) y z e    = stripᵗ x y z (cong tl e)
    where
      tl : List Label → List Label
      tl []      = []
      tl (_ ∷ w) = w

  strip : ∀ p {a b} y z → (p ⊕ (a ∷ y)) ≡ (p ⊕ (b ∷ z)) → a ≡ b
  strip (_ ∙ x) y z e = stripᵗ x y z (cong path e)

  snoc : ∀ p (a : Label) y → (p ⊕ [ a ]) ⊕ y ≡ p ⊕ (a ∷ y)
  snoc p a y = ⊕-assoc p [ a ] y

  stripᴿ : ∀ r {a b} y z → (r ▸ a) ⊕ y ≡ (r ▸ b) ⊕ z → a ≡ b
  stripᴿ (nested p) {a} {b} y z e = strip p y z (trans (sym (snoc p a y)) (trans e (snoc p b z)))
  stripᴿ (fired _ _) y z e = proj₂ (proj₂ (cascade-inj (cong instant e)))

  tick-in : ∀ x {T d l} → instant x ≡ cascade T d l → tick x ≡ T
  tick-in (_ ∙ _) refl = refl

  -- A firing's step is all of its instant that the step's subtree holds.
  step-in : ∀ {T o a b x} → Cone (fired T o ▸ b) x → instant x ≡ cascade T o a → a ≡ b
  step-in (pre y)      refl = refl
  step-in (tag y lt c) refl = ⊥-elim (<-irrefl refl (≤-<-trans (cone-tick c) lt))
  step-in (ends y c)   eq   = step-in c eq

  -- No end told under one step lies under another: the end of an instant
  -- comes past it, so a step below that end holds nothing it was told to.
  told : ∀ r {a b y z e} → a ≢ b → {_ : Kid a} → Cone (r ▸ b) e → (r ▸ a) ⊕ y ≡ (shutAt e ⊕ z) → ⊥
  told (nested (i ∙ []))      ne {ka} c eq = kid-shut ka (∷-injectiveˡ (cong path eq))
  told (nested (i ∙ (l ∷ p))) {a} {b} {y} {z} {e} ne c eq = clash (<ᵖ-irrefl e) (back (cone-ge c))
    where
      at-end : (i ∙ [ l ]) ≡ shutAt e
      at-end = cong₂ (λ j k → j ∙ [ k ]) (cong instant eq) (∷-injectiveˡ (cong path eq))

      deeper : ∀ p → (i ∙ [ l ]) <ᵖ (i ∙ (l ∷ p ++ [ b ])) ≡ true
      deeper []      = <ᵖ-below (i ∙ [ l ]) {b} []
      deeper (m ∷ p) = <ᵖ-below (i ∙ [ l ]) {m} (p ++ [ b ])

      past : e <ᵖ (i ∙ (l ∷ p ++ [ b ])) ≡ true
      past = <ᵖ-trans e (i ∙ [ l ]) _ (subst (λ x → e <ᵖ x ≡ true) (sym at-end) (Equivalence.to T-≡ (shut-after e))) (deeper p)

      back : (i ∙ (l ∷ p ++ [ b ])) <ᵖ e ≡ true ⊎ (i ∙ (l ∷ p ++ [ b ])) ≡ e → e <ᵖ e ≡ true
      back (inj₁ lt) = <ᵖ-trans e _ e past lt
      back (inj₂ q)  = subst (λ x → e <ᵖ x ≡ true) q past
  told (fired _ _) ne c eq = ne (step-in c (sym (cong instant eq)))

  mutual
    -- No cascade made under one step is an instant another reaches.
    cross : ∀ r {a b T d l x} → a ≢ b → {_ : Kid a} {_ : Kid b} → Cone (r ▸ a) x → instant x ≡ cascade T d l → tick d < T → Cone (r ▸ b) d → ⊥
    cross r {a} {b} {T} {d} ne (pre y) eq lt c =
      <-irrefl refl (≤-<-trans (subst (_≤ tick d) (step-tick r b) (cone-tick c)) (subst (tick d <_) tp lt))
      where
        tp : T ≡ tickᴿ r
        tp = trans (sym (tick-in ((r ▸ a) ⊕ y) eq)) (trans (effect-tick (r ▸ a) y) (step-tick r a))
    cross r ne {ka} {kb} (tag y lt c) refl _ c′ = apart r ne {ka} {kb} c c′ refl
    cross r ne {ka} {kb} (ends y c)   eq lt c′  = cross r ne {ka} {kb} c eq lt c′

    apart : ∀ r {a b x x′} → a ≢ b → {_ : Kid a} {_ : Kid b} → Cone (r ▸ a) x → Cone (r ▸ b) x′ → x ≡ x′ → ⊥
    apart r ne           (pre y)      (pre z)       eq   = ne (stripᴿ r y z eq)
    apart r ne {ka} {kb} (pre y)      (tag z lt c)  eq   = cross r ne {ka} {kb} (pre y) (cong instant eq) lt c
    apart r ne {ka} {kb} (tag y lt c) (pre z)       eq   = cross r (λ e → ne (sym e)) {kb} {ka} (pre z) (sym (cong instant eq)) lt c
    apart r ne {ka} {kb} (pre y)      (ends z c)    eq   = told r ne {ka} c eq
    apart r ne {ka} {kb} (ends y c)   (pre z)       eq   = told r (λ e → ne (sym e)) {kb} c (sym eq)
    apart r ne {ka} {kb} (tag y lt c) (tag z _ c′)  refl = apart r ne {ka} {kb} c c′ refl
    apart r ne {ka} {kb} (tag y lt c) (ends z c′)   eq   = cross r (λ e → ne (sym e)) {kb} {ka} c′ (sym (cong instant eq)) lt c
    apart r ne {ka} {kb} (ends y c)   (tag z lt c′) eq   = cross r ne {ka} {kb} c (cong instant eq) lt c′
    apart r ne {ka} {kb} (ends y c)   (ends z c′)   refl = apart r ne {ka} {kb} c c′ refl

cone-apart : ∀ r {a b x} → a ≢ b → {_ : Kid a} {_ : Kid b} → Cone (r ▸ a) x → Cone (r ▸ b) x → ⊥
cone-apart r ne {ka} {kb} c c′ = apart r ne {ka} {kb} c c′ refl

-- A later step's subtree is past an earlier one's.
cone-after : ∀ r {a b y} → a <ˡ b ≡ true → {_ : Kid a} {_ : Kid b} → Cone (r ▸ b) y → after (r ▸ a) <ᴷ at y ≡ true
cone-after r {a} {b} {y} ab {ka} {kb} c = cone-past (r ▸ a) y lt (λ c′ → cone-apart r ne {ka} {kb} c′ c)
  where
    ne : a ≢ b
    ne refl = clash (cong isLt (reflˡ a)) ab
    ab′ : (r ▸ a) <ᵖ (r ▸ b) ≡ true
    ab′ = <ᵖ-▸ r ab
    lt : (r ▸ a) <ᵖ y ≡ true
    lt with cone-ge c
    ... | inj₁ by   = <ᵖ-trans (r ▸ a) (r ▸ b) y ab′ by
    ... | inj₂ refl = ab′
