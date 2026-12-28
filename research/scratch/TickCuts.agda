{-# OPTIONS --safe --guardedness #-}

-- CUT BY WHOLE TICKS, A PROGRAM HANGS IN ONE PLACE AND THE HANGS PAIR
-- THEMSELVES.  A cut that keeps every row up to tick `N` and nothing
-- later (`cut`) has one boundary, the first position of the next tick
-- (`first`), on the plain side and the elaborated side alike.  It is
-- bounded with no fact about the operator (`bounded`), the two
-- boundaries correspond wherever images and placements keep their row's
-- tick (`pair`), and a correspondence that names no cut is stable across
-- cuts (`stable`): no operator proves a pairing.
--
-- What this does not give is that such a cut can be listed: that is the
-- hypothesis every instant is finite, at every subscription a program
-- makes.
module scratch.TickCuts where

open import Data.Bool using (T; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; _<ᵇ_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≮⇒≥; ≤-trans; <-cmp; ≤-pred; <-irrefl)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; Path; Label; ix; sub; last; _∙_; frame; cascade; tick; _⊕_; Cmp; lt; eq; gt; cmpℕ; lexi; isLt; cmpLabel; cmpPath; cmpPos)
open import denotation.Simultaneity using (ℕ-eq; effect-tick)
open import denotation.EmissionSet using (Ev; pin; EmissionSet; _≺_; _≼_)
open import denotation.Laws.Modulus using (⟨_⟩; ≺-absurd)
open import simultaneous.Horizon using (Tag; free; held; module Cuts)
open import simultaneous.HorizonCorr using (module Inter)
open import denotation.Position using (_≟ᵖ_; root)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Unpinned)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.TableCorr using (Stable)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- The order reads the tick first

cmp-lt : ∀ t u → t < u → cmpℕ t u ≡ lt
cmp-lt t u h with t <ᵇ u | <⇒<ᵇ h
... | true | _ = refl

lt-tick : ∀ p q → tick p < tick q → p ≺ q
lt-tick (frame ∙ _)          (frame ∙ _)          ()
lt-tick (frame ∙ _)          (cascade _ _ _ ∙ _)  _ = tt
lt-tick (cascade _ _ _ ∙ _)  (frame ∙ _)          ()
lt-tick (cascade t _ _ ∙ _)  (cascade u _ _ ∙ _)  h rewrite cmp-lt t u h = tt

tick-mono : ∀ {y k} → y ≼ k → tick y ≤ tick k
tick-mono {y} {k} yk = ≮⇒≥ (λ l → yk (lt-tick k y l))

-- The first position of a tick.
first : ℕ → Pos
first t = cascade t (frame ∙ []) (ix 0) ∙ []

private
  is-lt : ∀ c → T (isLt c) → c ≡ lt
  is-lt lt _ = refl

  nl-lexi : ∀ {a b} → ¬ a ≡ lt → ¬ b ≡ lt → ¬ lexi a b ≡ lt
  nl-lexi {eq} _  nb h = nb h
  nl-lexi {lt} na _  _ = na refl
  nl-lexi {gt} _  _  ()

  nl-pos : ∀ e → ¬ cmpPos e (frame ∙ []) ≡ lt
  nl-pos (frame ∙ [])         ()
  nl-pos (frame ∙ (_ ∷ _))    ()
  nl-pos (cascade _ _ _ ∙ _)  ()

  nl-lab : ∀ a → ¬ cmpLabel a (ix 0) ≡ lt
  nl-lab (ix zero)    ()
  nl-lab (ix (suc _)) ()
  nl-lab (sub _)      ()
  nl-lab last         ()

  nl-path : ∀ xs → ¬ cmpPath xs [] ≡ lt
  nl-path []      ()
  nl-path (_ ∷ _) ()

  nl-ℕ : ∀ n → ¬ cmpℕ n n ≡ lt
  nl-ℕ n h with trans (sym h) (ℕ-eq n)
  ... | ()

-- Before a tick's first position: at an earlier tick, and conversely.
first→ : ∀ N k → k ≺ first (suc N) → tick k ≤ N
first→ N (frame ∙ _) _ = z≤n
first→ N (cascade t e a ∙ xs) h with <-cmp t (suc N)
... | tri< l _ _ = ≤-pred l
... | tri> _ _ g = ⊥-elim (≺-absurd {cascade t e a ∙ xs} {first (suc N)} h (lt-tick (first (suc N)) (cascade t e a ∙ xs) g))
... | tri≈ _ refl _ = ⊥-elim (nl-lexi (nl-lexi (nl-ℕ (suc N)) (nl-lexi (nl-pos e) (nl-lab a))) (nl-path xs) (is-lt _ h))

first← : ∀ N k → tick k ≤ N → k ≺ first (suc N)
first← N k h = lt-tick k (first (suc N)) (s≤s h)

------------------------------------------------------------------------
-- A cut by ticks

-- Every row up to tick `N`.
cut : ∀ {X : Set} → EmissionSet X → ℕ → EmissionSet X
cut t N k e = t k e × tick k ≤ N

-- Its one boundary.
Bd : ℕ → Pos → Tag → Set
Bd N b g = g ≡ free × b ≡ first (suc N)

-- Bounded, where a pin sits in its connect's tick.
bounded : ∀ {X : Set} (t : EmissionSet X) → (∀ {y q} → t y (pin q) → tick y ≡ tick q) → Cuts.Bounded (cut t) Bd
bounded t pin-in = record
  { gap = gap ; held-in = λ { (() , _) } ; held-under = λ { (() , _) }
  ; fwd = λ {N} {k} cl le → ⟨ (λ {y} yk → (λ { (x , l) → x , ≤-trans l le })
                                        , (λ { (x , _) → x , ≤-trans (tick-mono {y} {k} yk) (first→ N k (cl (refl , refl))) })) ⟩
  ; fwd-pin = λ {N} {q} cl _ le _ → (λ { (x , l) → x , ≤-trans l le })
                                  , (λ { (x , _) → x , subst (_≤ N) (sym (pin-in x)) (first→ N q (cl (refl , refl))) }) }
  where
    gap : ∀ {N b g y e} → Bd N b g → cut t N y e → ¬ Σ Path (λ zs → b ≡ y ⊕ zs)
    gap {N} {y = y} (refl , refl) (_ , le) (zs , w) =
      <-irrefl refl (subst (_≤ N) (trans (sym (effect-tick y zs)) (sym (cong tick w))) le)

------------------------------------------------------------------------
-- The boundaries of two cuts by ticks correspond

module _ (Row : Pos → Set) (φ : Pos → Pos) (Puts : Pos → Pos → Set)
         (tick-φ : ∀ {k} → Row k → tick (φ k) ≡ tick k)
         (tick-put : ∀ {k l} → Puts k l → tick l ≡ tick k) where

  pair : ∀ N → Inter.BCorr Row φ Puts (Bd N) (Bd N)
  pair N = record
    { to   = λ { (refl , refl) → first (suc N) , free , (refl , refl) , btw , (pb , pa) , Inter.plain-free }
    ; from = λ { (refl , refl) → first (suc N) , free , (refl , refl) , btw , (pb , pa) , Inter.elab-free } }
    where
      z = first (suc N)

      btw : Inter.Between Row φ Puts (Bd N) (Bd N) z z
      btw {k} r = (λ l → first← N (φ k) (subst (_≤ N) (sym (tick-φ r)) (first→ N k l)))
                , (λ l → first← N k (subst (_≤ N) (tick-φ r) (first→ N (φ k) l)))

      pb : Inter.PutBefore Row φ Puts (Bd N) (Bd N) z z
      pb {k} {l} x h = first← N l (subst (_≤ N) (sym (tick-put x)) (first→ N k h))

      pa : Inter.PutAfter Row φ Puts (Bd N) (Bd N) z z
      pa {k} {l} x h = first← N k (subst (_≤ N) (tick-put x) (first→ N l h))

------------------------------------------------------------------------
-- Two cuts by ticks agree across cuts

-- A correspondence read off the whole run names no cut, so a deeper
-- cut's row at a kept tick is the shallower's, imaged and placed alike.
module _ {A : Set} (L : EmissionSet A) (L* : EmissionSet (IE A)) (Sp : ℕ → Set)
         (φ : Pos → Pos) (Put : Pos → Pos → Set) (Late : Pos → Set)
         (tick-φ : ∀ {k e} → L k e → Unpinned e → ¬ Late k → tick (φ k) ≡ tick k)
         (tick-put : ∀ {k l} → Put k l → tick l ≡ tick k)
         (pin-in : ∀ {y q} → L y (pin q) → tick y ≡ tick q) where

  stable : Stable Sp (cut L) (cut L*) (λ _ → φ) (λ _ → Put) (λ _ → Late) Bd Bd
  stable = record
    { pull     = λ {N} {N′} {k} _ (x , _) un nl cl →
                   (x , subst (_≤ N) (tick-φ x un nl) (first→ N (φ k) (cl (refl , refl)))) , nl , refl
    ; put-pull = λ {N} {N′} {k} {e} {l} _ (x , _) pt cl →
                   (e , x , subst (_≤ N) (tick-put pt) (first→ N l (cl (refl , refl)))) , pt , (λ z → z)
    ; pin-pull = λ {N} {N′} {k} {r} _ (x , _) pt _ cl _ _ →
                   (x , subst (_≤ N) (sym (pin-in x)) (first→ N r (cl (refl , refl)))) , pt }
