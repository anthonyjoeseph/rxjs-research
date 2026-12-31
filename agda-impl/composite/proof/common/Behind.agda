{-# OPTIONS --safe --guardedness #-}

-- `concat(s, t)`, SUBSCRIBED ANYWHERE: the first lane at once, the second
-- where the first has completed.  A value of the whole is one of a lane's.
module composite.proof.common.Behind where

open import Data.Bool using (Bool; T; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (suc; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₂; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)

open import Tree using (of)
open import denotation.Position using (Pos; ix; last; _⊕_; _<ˡ_)
open import denotation.Events using (<ᵖ-part)
open import denotation.EmissionSet using (out; end; at-out; on-out; at-end; DenEnv; EmissionSet; Few; _≺_; _≼_; enter; module Joining;
  module Bounded; module Values)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (entered-few; ≼-refl; ≺→≼; ≺-irrefl; ≺-absurd; ≺-≼-≺; ≺-trans; ≺-ext)
open import denotation.Laws.Worlds using (Ok; Hots; GoodEnv; InvAt; ⊑-≼; ⊑-snoc⁺; world-after; ok-in; ok-step)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Merged using (module Joined; val-end)

-- Two values of one list stand in its order.
in-list : ∀ p i j → (ix i <ˡ ix j) ≡ true → (p ⊕ [ ix i ]) ≺ (p ⊕ [ ix j ])
in-list p i j lt = subst T (sym (<ᵖ-part p [] [] lt)) tt

module Then {Γ : List Set} {B : Set} {ρ : DenEnv Γ} (g : GoodEnv ρ) (s t : Unbatched Γ B) {p : Pos} (ok : Ok (Hots ρ) p) where
  q₀ q₁ e₀ p₀ : Pos
  q₀ = p ⊕ [ ix 0 ]
  q₁ = p ⊕ [ ix 1 ]
  e₀ = p ⊕ [ last ]
  p₀ = q₀ ⊕ [ ix 1 ]

  pick : Bool → Unbatched Γ B
  pick b = if b then s else t

  src : Unbatched Γ Bool
  src = of (true ∷ false ∷ [])

  open Joined {ρ = ρ} g (λ b → plain (pick b)) (plain src) ok public using (F; o; io; ok-lane; lane-inv)
  open Bounded 1 F o public using (JoinT; Done; Sub; Lane)
  open Bounded 1 F o using (room; freed; queued)
  open Values o using (Nth; first; next)

  x₀ : o q₀ (out true)
  x₀ = at-out , of-reach p 0 _ {e = out true}
  x₁ : o q₁ (out false)
  x₁ = on-out at-out , of-reach p 0 _ {e = out false}

  First : EmissionSet B
  First = enter (F true) p₀

  -- Where the second lane is subscribed: at its turn if the first has
  -- completed by then, or as it does.
  data Turn (u : Pos) : Set where
    now  : ∀ {c} → First c end → c ≺ q₁ → u ≡ q₁ ⊕ [ ix 1 ] → Turn u
    then : ∀ {c} → First c end → q₁ ≺ c → u ≡ c ⊕ [ ix 1 ] → Turn u

  -- It is subscribed lawfully, past all the first lane shows, and at one
  -- place.
  turn-ok : ∀ {u} → Turn u → Ok (Hots ρ) u
  turn-ok (now _ _ refl)      = ok-step q₁ (ok-in ok (InvAt.world io x₁) (InvAt.real io x₁))
  turn-ok (then {c} z _ refl) = ok-step c (ok-in (ok-lane x₀) (InvAt.world I z) (InvAt.real I z))
    where I = lane-inv x₀ true

  turn-inv : ∀ {u} → Turn u → InvAt (Hots ρ) u (enter (F false) u)
  turn-inv tn = inv-⟦⟧ (plain t) ρ g _ (turn-ok tn)

  after-turn : ∀ {u k e} → Turn u → enter (F false) u k e → u ≺ k
  after-turn tn y = world-after (InvAt.world (turn-inv tn) y) (InvAt.real (turn-inv tn) y)

  turn-past : ∀ {u k a} → First k (out a) → Turn u → k ≺ u
  turn-past {k = k} y (now {c} z lt refl)  = ≺-trans {k} {c} {q₁ ⊕ [ ix 1 ]} (val-end (lane-inv x₀ true) y z) (≺-trans {c} {q₁} {q₁ ⊕ [ ix 1 ]} lt (≺-ext q₁ []))
  turn-past {k = k} y (then {c} z _ refl) = ≺-trans {k} {c} {c ⊕ [ ix 1 ]} (val-end (lane-inv x₀ true) y z) (≺-ext c [])

  turn-in : ∀ {u} → Turn u → p ≺ u
  turn-in (now _ _ refl)        = ≺-trans {p} {q₁} {q₁ ⊕ [ ix 1 ]} (≺-ext p []) (≺-ext q₁ [])
  turn-in (then {c} _ lt refl) = ≺-trans {p} {q₁} {c ⊕ [ ix 1 ]} (≺-ext p []) (≺-trans {q₁} {c} {c ⊕ [ ix 1 ]} lt (≺-ext c []))

  turn-fun : ∀ {u u′} → Turn u → Turn u′ → u ≡ u′
  turn-fun tn tn′ = by tn tn′
    where
      one : ∀ {c c′} → First c end → First c′ end → c ≡ c′
      one = end-uniq (lane-inv x₀ true)
      by : ∀ {u u′} → Turn u → Turn u′ → u ≡ u′
      by (now _ _ refl) (now _ _ refl) = refl
      by (now {c} z lt _) (then {c′} z′ lt′ _) = ⊥-elim (≺-absurd {c} {q₁} lt (subst (q₁ ≺_) (one z′ z) lt′))
      by (then {c} z lt _) (now {c′} z′ lt′ _) = ⊥-elim (≺-absurd {c′} {q₁} lt′ (subst (q₁ ≺_) (one z z′) lt))
      by (then z _ refl) (then z′ _ refl) = cong (_⊕ [ ix 1 ]) (one z z′)

  q₀-q₁ : q₀ ≺ q₁
  q₀-q₁ = in-list p 0 1 refl
  q₁-e₀ : q₁ ≺ e₀
  q₁-e₀ = subst T (sym (<ᵖ-part p {ix 1} {last} [] [] refl)) tt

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

  private
    head : Nth 0 q₀ true
    head = first x₀ λ x → least (split x)
      where
        least : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → q₀ ≼ q
        least (inj₁ (refl , _)) = ≼-refl {q₀}
        least (inj₂ (refl , _)) = ≺→≼ {q₀} {q₁} q₀-q₁

    second : Nth 1 q₁ false
    second = next head x₁ q₀-q₁ λ x lt → after (split x) lt
      where
        after : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → q₀ ≺ q → q₁ ≼ q
        after (inj₁ (refl , _)) lt = ⊥-elim (≺-irrefl {q₀} lt)
        after (inj₂ (refl , _)) _  = ≼-refl {q₁}

    in-first : ∀ {k e} → First k e → Lane q₀ true k e
    in-first y = 0 , p₀ , (head , room (s≤s z≤n)) , (y , world-after (InvAt.world I y) (InvAt.real I y))
      where I = lane-inv x₀ true

    starts : ∀ {u} → Turn u → Sub 1 q₁ u false
    starts (now {c} z lt refl)  = second , freed (s≤s z≤n) (inj₁ (c , (q₀ , true , p₀ , head , room (s≤s z≤n) , proj₂ (proj₂ (proj₂ (in-first z)))) , lt))
    starts (then {c} z lt refl) = second , queued (s≤s z≤n) lt (inj₁ (c , ends , refl)) (inj₁ (c , ends , ≼-refl {c})) λ
      { (inj₁ (c′ , e , lt′)) → ≺-irrefl {c} (subst (_≺ c) (end-uniq (lane-inv x₀ true) (first-end e) z) lt′) ; (inj₂ ()) }
      where
        ends : Bounded.Ends 1 F o 0 [] c
        ends = q₀ , true , p₀ , head , room (s≤s z≤n) , proj₂ (proj₂ (proj₂ (in-first z)))

  -- What either lane shows, the whole does.
  of-first : ∀ {k a} → First k (out a) → JoinT k (out a)
  of-first y = Joining.lane x₀ (0 , true , head) (in-first y) (λ ()) tt

  of-second : ∀ {u k a} → Turn u → enter (F false) u k (out a) → JoinT k (out a)
  of-second {u} tn y = Joining.lane x₁ (1 , false , second) (1 , u , starts tn , (y , after-turn tn y)) (λ ()) tt

  -- Few rows of the whole lie before a value of the first lane: the
  -- second starts past it.
  few-first : ∀ {q a} → First q (out a) → Few JoinT q
  few-first {q} y = q₀ ∷ q₁ ∷ e₀ ∷ (q₀ ⊕ [ ix 0 ]) ∷ (q₁ ⊕ [ ix 0 ]) ∷ ks , λ { {k} x lt → place x lt }
    where
      ks = proj₁ (entered-few (F true) p₀ tt y)
      Here = λ k → k ∈ q₀ ∷ q₁ ∷ e₀ ∷ (q₀ ⊕ [ ix 0 ]) ∷ (q₁ ⊕ [ ix 0 ]) ∷ ks

      outer : ∀ {k e} → o k e → Here k
      outer (at-out , _)                 = here refl
      outer (on-out at-out , _)          = there (here refl)
      outer (on-out (on-out at-end) , _) = there (there (here refl))

      ends-later : ∀ {c} → First c end → q ≺ c
      ends-later = val-end (lane-inv x₀ true) y

      behind : ∀ {u k e} → Turn u → enter (F false) u k e → q ≺ k
      behind {u} {k} tn w = ≺-trans {q} {u} {k} (turn-past y tn) (after-turn tn w)

      in-lane : ∀ {k e} → First k e ⊎ (Σ Pos λ u → Turn u × enter (F false) u k e) → k ≺ q → Here k
      in-lane (inj₁ z) lt                = there (there (there (there (there (proj₂ (entered-few (F true) p₀ tt y) z lt)))))
      in-lane {k} (inj₂ (u , tn , w)) lt = ⊥-elim (≺-absurd {k} {q} lt (behind tn w))

      handed : ∀ {c} → First c end ⊎ (Σ Pos λ u → Turn u × enter (F false) u c end) → q ≺ c
      handed (inj₁ z)            = ends-later z
      handed (inj₂ (_ , tn , w)) = behind tn w

      place : ∀ {k e} → JoinT k e → k ≺ q → Here k
      place (Joining.val x) _ with split x
      ... | inj₁ (refl , _) = there (there (there (here refl)))
      ... | inj₂ (refl , _) = there (there (there (there (here refl))))
      place (Joining.step x) _              = outer x
      place (Joining.opin x) _              = outer x
      place (Joining.oend x _) _            = outer x
      place (Joining.opass x _) _           = outer x
      place (Joining.lane _ _ l _ _) lt     = in-lane (lane-of l) lt
      place (Joining.lend _ _ l _ _ _) lt   = in-lane (lane-of l) lt
      place (Joining.lpass _ _ l _ _ _) lt  = in-lane (lane-of l) lt
      place (Joining.left _ _ l _ _) lt     = in-lane (lane-of l) lt
      place (Joining.hand {c = c} _ _ l _ _) lt = ⊥-elim (≺-absurd {c ⊕ [ ix 0 ]} {q} lt (≺-≼-≺ {q} {c} {c ⊕ [ ix 0 ]} (handed (lane-of l)) (⊑-≼ {c} {c ⊕ [ ix 0 ]} (⊑-snoc⁺ c))))
      place (Joining.run () _) _
      place (Joining.rend () _ _) _
      place (Joining.rpass () _ _) _
      place (Joining.rhand () _) _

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
          at-lane : (Σ Pos λ c → Lane q₁ false c end × c ≼ k) → Σ Pos λ u → Σ Pos λ c → Turn u × enter (F false) u c end × c ≼ k
          at-lane (c , l , le) = let (u , tn , y) = second-of l in u , c , tn , y , le
