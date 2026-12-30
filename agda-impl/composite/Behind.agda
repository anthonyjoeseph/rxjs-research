{-# OPTIONS --safe --guardedness #-}

-- `concat(s, t)`, SUBSCRIBED ANYWHERE: the first lane at once, the second
-- where the first has completed.  A value of the whole is one of a lane's.
module composite.Behind where

open import Data.Bool using (Bool; T; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.Nat using (suc; s≤s)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Tree using (of)
open import denotation.Position using (Pos; ix; last; _⊕_; _<ˡ_)
open import denotation.Events using (<ᵖ-part)
open import denotation.EmissionSet using (out; end; at-out; on-out; at-end; DenEnv; EmissionSet; _≺_; _≼_; enter; module Joining;
  module Bounded; module Values)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-irrefl; ≺-absurd; ≺-≼-≺)
open import denotation.Laws.Worlds using (Ok; Hots; GoodEnv)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import simultaneous.SObs using (SObs; plain)
open import composite.Merged using (module Joined)

-- Two values of one list stand in its order.
in-list : ∀ p i j → (ix i <ˡ ix j) ≡ true → (p ⊕ [ ix i ]) ≺ (p ⊕ [ ix j ])
in-list p i j lt = subst T (sym (<ᵖ-part p [] [] lt)) tt

module Then {Γ : List Set} {B : Set} {ρ : DenEnv Γ} (g : GoodEnv ρ) (s t : SObs Γ B) {p : Pos} (ok : Ok (Hots ρ) p) where
  q₀ q₁ e₀ p₀ : Pos
  q₀ = p ⊕ [ ix 0 ]
  q₁ = p ⊕ [ ix 1 ]
  e₀ = p ⊕ [ last ]
  p₀ = q₀ ⊕ [ ix 1 ]

  pick : Bool → SObs Γ B
  pick b = if b then s else t

  src : SObs Γ Bool
  src = of (true ∷ false ∷ [])

  open Joined {ρ = ρ} g (λ b → plain (pick b)) (plain src) ok public using (F; o; io; ok-lane; lane-inv)
  open Bounded 1 F o public using (JoinT; Done; Sub; Lane)
  open Bounded 1 F o using (room; freed; queued)
  open Values o using (Nth; first; next)

  First : EmissionSet B
  First = enter (F true) p₀

  -- Where the second lane is subscribed: at its turn if the first has
  -- completed by then, or as it does.
  data Turn (u : Pos) : Set where
    now  : ∀ {c} → First c end → c ≺ q₁ → u ≡ q₁ ⊕ [ ix 1 ] → Turn u
    then : ∀ {c} → First c end → q₁ ≺ c → u ≡ c ⊕ [ ix 1 ] → Turn u

  q₀-q₁ : q₀ ≺ q₁
  q₀-q₁ = in-list p 0 1 refl
  q₁-e₀ : q₁ ≺ e₀
  q₁-e₀ = subst T (sym (<ᵖ-part p {ix 1} {last} [] [] refl)) tt

  x₀ : o q₀ (out true)
  x₀ = at-out , of-reach p 0 _ {e = out true}
  x₁ : o q₁ (out false)
  x₁ = on-out at-out , of-reach p 0 _ {e = out false}

  private
    split : ∀ {q b} → o q (out b) → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false)
    split (at-out , _)              = inj₁ (refl , refl)
    split (on-out at-out , _)       = inj₂ (refl , refl)
    split (on-out (on-out ()) , _)

    nth : ∀ {i q b} → Nth i q b → (i ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (i ≡ 1 × q ≡ q₁ × b ≡ false)
    nth (first x mn) = go (split x) mn
      where
        go : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → (∀ {k b′} → o k (out b′) → q ≼ k) → (0 ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (0 ≡ 1 × q ≡ q₁ × b ≡ false)
        go (inj₁ (e , e′)) _     = inj₁ (refl , e , e′)
        go (inj₂ (refl , _)) mn = ⊥-elim (mn x₀ q₀-q₁)
    nth (next N x lt _) = go (nth N) (split x) lt
      where
        go : ∀ {i q b q′ b′} → (i ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (i ≡ 1 × q ≡ q₁ × b ≡ false) → (q′ ≡ q₀ × b′ ≡ true) ⊎ (q′ ≡ q₁ × b′ ≡ false) → q ≺ q′
           → (suc i ≡ 0 × q′ ≡ q₀ × b′ ≡ true) ⊎ (suc i ≡ 1 × q′ ≡ q₁ × b′ ≡ false)
        go (inj₁ (refl , refl , _)) (inj₁ (refl , _)) lt = ⊥-elim (≺-irrefl {q₀} lt)
        go (inj₁ (refl , refl , _)) (inj₂ (e , e′))   lt = inj₂ (refl , e , e′)
        go (inj₂ (refl , refl , _)) (inj₁ (refl , _)) lt = ⊥-elim (≺-absurd {q₀} {q₁} q₀-q₁ lt)
        go (inj₂ (refl , refl , _)) (inj₂ (refl , _)) lt = ⊥-elim (≺-irrefl {q₁} lt)

    start₀ : ∀ {u} → Sub 0 q₀ u true → u ≡ p₀
    start₀ (_ , room _)               = refl
    start₀ (_ , freed () _)
    start₀ (_ , queued () _ _ _ _)

    first-end : ∀ {c} → Bounded.Ends 1 F o 0 [] c → First c end
    first-end (q , b , u , N , St , (y , _)) = go (nth N) St y
      where
        go : ∀ {q b u c} → (0 ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (0 ≡ 1 × q ≡ q₁ × b ≡ false) → Bounded.Starts 1 F o 0 q [] u → enter (F b) u c end → First c end
        go (inj₁ (_ , refl , refl)) (room _)             y = y
        go (inj₁ (_ , refl , refl)) (freed () _)         y
        go (inj₁ (_ , refl , refl)) (queued () _ _ _ _)  y
        go (inj₂ (() , _)) _ _

    start₁ : ∀ {u} → Sub 1 q₁ u false → Turn u
    start₁ (_ , room (s≤s ()))
    start₁ (_ , freed _ (inj₁ (c , l , lt)))                = now (first-end l) lt refl
    start₁ (_ , freed _ (inj₂ ()))
    start₁ (_ , queued _ lt (inj₁ (c , l , refl)) _ _)     = then (first-end l) lt refl
    start₁ (_ , queued _ _ (inj₂ ()) _ _)

  -- A lane is one of the two, where it is subscribed.
  lane-of : ∀ {q b k e} → Lane q b k e → First k e ⊎ Σ Pos λ u → Turn u × enter (F false) u k e
  lane-of {q} {b} {k} {e} (i , u , (N , St) , (y , _)) = go (nth N) (N , St) y
    where
      go : ∀ {i q b u} → (i ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (i ≡ 1 × q ≡ q₁ × b ≡ false) → Sub i q u b → enter (F b) u k e → First k e ⊎ Σ Pos λ u → Turn u × enter (F false) u k e
      go (inj₁ (refl , refl , refl)) sb y = inj₁ (subst (λ u → enter (F true) u k e) (start₀ sb) y)
      go (inj₂ (refl , refl , refl)) sb y = inj₂ (_ , start₁ sb , y)

  second-of : ∀ {k e} → Lane q₁ false k e → Σ Pos λ u → Turn u × enter (F false) u k e
  second-of {k} {e} (i , u , (N , St) , (y , _)) = go (nth N) (N , St) y refl
    where
      go : ∀ {i q b u} → (i ≡ 0 × q ≡ q₀ × b ≡ true) ⊎ (i ≡ 1 × q ≡ q₁ × b ≡ false) → Sub i q u b → enter (F b) u k e → b ≡ false → Σ Pos λ u → Turn u × enter (F false) u k e
      go (inj₂ (refl , refl , refl)) sb y _ = _ , start₁ sb , y
      go (inj₁ (_ , _ , refl)) _ _ ()

  value-of : ∀ {k a} → JoinT k (out a) → First k (out a) ⊎ Σ Pos λ u → Turn u × enter (F false) u k (out a)
  value-of (Joining.lane _ _ l _ _) = lane-of l
  value-of (Joining.run () _)

  -- It completes no sooner than its second lane.
  end-done : ∀ {c} → JoinT c end → Done c
  end-done (Joining.oend _ d)         = d
  end-done (Joining.lend _ _ _ _ _ d) = d
  end-done (Joining.lane _ _ _ _ ())
  end-done (Joining.run _ ())
  end-done (Joining.rend () _ _)

  end-of : ∀ {k} → JoinT k end → Σ Pos λ u → Σ Pos λ c → Turn u × enter (F false) u c end × c ≼ k
  end-of {k} x = go (end-done x)
    where
      out-end : ∀ {e} → o e end → q₁ ≺ e
      out-end (on-out (on-out at-end) , _) = q₁-e₀

      go : Done k → Σ Pos λ u → Σ Pos λ c → Turn u × enter (F false) u c end × c ≼ k
      go ((e , y , le) , h) = at-lane (h x₁ (1 , false , second) (≺-≼-≺ {q₁} {e} {k} (out-end y) le) (λ ()))
        where
          second : Nth 1 q₁ false
          second = next (first x₀ λ x → least (split x)) x₁ q₀-q₁ λ x lt → after (split x) lt
            where
              least : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → q₀ ≼ q
              least (inj₁ (refl , _)) = ≼-refl {q₀}
              least (inj₂ (refl , _)) = ≺→≼ {q₀} {q₁} q₀-q₁
              after : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → q₀ ≺ q → q₁ ≼ q
              after (inj₁ (refl , _)) lt = ⊥-elim (≺-irrefl {q₀} lt)
              after (inj₂ (refl , _)) _  = ≼-refl {q₁}

          at-lane : (Σ Pos λ c → Lane q₁ false c end × c ≼ k) → Σ Pos λ u → Σ Pos λ c → Turn u × enter (F false) u c end × c ≼ k
          at-lane (c , l , le) = let (u , tn , y) = second-of l in u , c , tn , y , le
