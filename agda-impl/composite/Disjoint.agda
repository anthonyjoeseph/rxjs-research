{-# OPTIONS --safe --guardedness #-}

-- LANES THAT NEVER MEET.  Where every lane but the last has completed
-- before the next value arrives, no policy has anything to decide:
-- nothing waits, nothing is cut and nothing is dropped, so every
-- flattening shows the rows a `mergeMap` does, each at its position.
module composite.Disjoint where

open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _∸_; z≤n; s≤s; _≤?_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties using (≤-trans; <-irrefl; ≰⇒>; m<n⇒m<1+n; n<1+n; m≤n⇒m<n∨m≡n; ∸-monoʳ-<; <-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)

open import Tree using (FlatOp; mergeᶠ; switchᶠ; exhaustᶠ; flatMap)
open import denotation.Position using (Pos; ix; _⊕_; inside; root)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Den; _≺_; _≼_; Truncate; Ended; LaneOf; Work; enter; ⟦_⟧;
  module Joining; module Merge; module Bounded; module Switch; module Exhaust; module Values; module ExhaustOn)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.BoundedInv using (module BoundedI; end-uniq)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺→≼; ≼-refl; ≺-trans; ≺-ext; ≼-or-≻; ≺-absurd; ≺-≼-≺; ≼-≺-≺)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (InvAt; Ok; InvD; real-snoc; plain-ix; ⊕-injˡ; ⊑-≼; inside-⊑)
open import denotation.Read using (Run; []; _∷_; Visible; After)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import simultaneous.Layers using (inv-at; seen-at; run-past-end; pinby-vis)
open import simultaneous.Relations using (events; Met)
open import simultaneous.SObs using (SObs; plain)
open import composite.Reading using (at-root)
open import composite.Operators using (mergeMap)

------------------------------------------------------------------------
-- A source's values, one after another

module Along {A : Set} (s : SObs [] A) (P : Pos → A → Set) where
  private o = events s
  open Values o using (Next)

  module _ (from-first : ∀ {q a} → o q (out a) → (∀ {k b} → o k (out b) → q ≼ k) → P q a)
           (to-next : ∀ {q a q′ a′} → o q (out a) → P q a → o q′ (out a′) → q ≺ q′ → Next q q′ → P q′ a′) where
    private
      -- What a run's cursor knows.
      data At : Maybe Pos → Set where
        fresh : At nothing
        past  : ∀ {q a} → o q (out a) → P q a → At (just q)

      walk : ∀ {c rs} → At c → Run o c rs → ∀ {q a} → (q , out a) ∈ rs → P q a
      step : ∀ {c q a} → At c → o q (out a) → After c q → (∀ {k e} → o k e → Visible e → After c k → q ≼ k) → P q a

      step fresh      x _  lst = from-first x λ y → lst y tt tt
      step (past y p) x lt lst = to-next y p x lt λ z → lst z tt

      walk at ((((x , _) , _) , _ , aft , lst) ∷ run) (here refl) = step at x aft lst
      walk at (_∷_ {e = out _} (((x , _) , _) , _ , aft , lst) run) (there i) = walk (past x (step at x aft lst)) run i
      walk at (_∷_ {e = end} (((x , _) , _) , _) run) (there i) with run-past-end {t = o} x run | i
      ... | refl | ()
      walk at (_∷_ {e = skip} (_ , () , _) _) (there _)
      walk at (_∷_ {e = pin _} (_ , () , _) _) (there _)

    along : ∀ {q a} → o q (out a) → P q a
    along x = let (rs , run) = reach (plain s) (simulated (plain s)) [] (seen-at (plain s) x tt) tt tt in walk fresh run (∈-++⁺ʳ rs (here refl))

------------------------------------------------------------------------
-- The two joins

module Lanes {A B : Set} (f : A → SObs [] B) (s : SObs [] A) where
  private
    F : A → Den B
    F a = ⟦ plain (f a) ⟧ []

    o = events s

  io : InvAt (λ _ → ⊥) root o
  io = inv-at (plain s)

  ok-lane : ∀ {q e} → o q e → Ok (λ _ → ⊥) (q ⊕ [ ix 1 ])
  ok-lane {q} x = real-snoc q plain-ix (InvAt.real io x) , λ ()

  lane-inv : ∀ {q e} → o q e → ∀ a → InvAt (λ _ → ⊥) (q ⊕ [ ix 1 ]) (enter (F a) (q ⊕ [ ix 1 ]))
  lane-inv {q} x a = inv-⟦⟧ (plain (f a)) [] (λ ()) (q ⊕ [ ix 1 ]) (ok-lane x)

  L : Pos → A → EmissionSet B
  L = LaneOf F

  -- Over before any later row of the source.
  Over : Pos → A → Set
  Over q a = Σ Pos λ c → L q a c end × (∀ {q′ e} → o q′ e → q ≺ q′ → c ≺ q′)

  -- Each lane is over before the next value arrives, or no value does.
  Apart : Set
  Apart = ∀ {q a} → o q (out a) → Over q a ⊎ (∀ {k b} → o k (out b) → k ≼ q)

  module Same (apart : Apart) where
    private
      q≺ : ∀ {q a k e} → L q a k e → q ≺ k
      q≺ {q} {k = k} (_ , lt) = ≺-trans {q} {q ⊕ [ ix 1 ]} {k} (≺-ext q []) lt

      one-end : ∀ {q a c c′} → o q (out a) → L q a c end → L q a c′ end → c ≡ c′
      one-end {a = a} x (y , _) (y′ , _) = end-uniq (lane-inv x a) y y′

      later-over : ∀ {q a q′ a′} → o q (out a) → o q′ (out a′) → q ≺ q′ → Over q a
      later-over x x′ lt with apart x
      ... | inj₁ ov = ov
      ... | inj₂ h  = ⊥-elim (h x′ lt)

      -- A lane done lies before what the source shows next.
      clear : ∀ {q a c q′ a′} → o q (out a) → L q a c end → o q′ (out a′) → q ≺ q′ → c ≺ q′
      clear {q′ = q′} x l x′ lt with later-over x x′ lt
      ... | c₀ , l₀ , b = subst (_≺ q′) (one-end x l₀ l) (b x′ lt)

      -- No row of a lane falls at or before its value, or after the next.
      visible-clear : ∀ {q a k e q′ a′} → o q (out a) → L q a k e → (∀ {r} → e ≡ pin r → ⊥) → o q′ (out a′) → q ≺ q′ → k ≺ q′
      visible-clear {a = a} {k} {q′ = q′} x (y , _) np x′ lt with later-over x x′ lt
      ... | c , (yc , _) , b = ≼-≺-≺ {k} {c} {q′} (λ ck → np (proj₁ (proj₂ (InvAt.quiet (lane-inv x a) yc y ck)))) (b x′ lt)

      pin-clear : ∀ {q a k r q′ a′} → o q (out a) → L q a k (pin r) → o q′ (out a′) → q ≺ q′ → r ≺ q′
      pin-clear {a = a} {k} {r} {q′} x (y , _) x′ lt with later-over x x′ lt
      ... | c , (yc , _) , b with ≼-or-≻ k c
      ...   | inj₂ ck with InvAt.quiet (lane-inv x a) yc y ck
      ...     | _ , refl , rc = ≺-trans {r} {c} {q′} rc (b x′ lt)
      pin-clear {a = a} {k} {r} {q′} x (y , _) x′ lt | c , (yc , _) , b | inj₁ kc =
        ≼-≺-≺ {r} {k} {q′} (⊑-≼ {r} {k} (inside-⊑ r k (proj₂ (InvAt.pinned (lane-inv x a) y)))) (≼-≺-≺ {k} {c} {q′} kc (b x′ lt))

      pinned-in : ∀ {q a k r} → o q (out a) → L q a k (pin r) → T (inside r k)
      pinned-in {a = a} x (y , _) = proj₂ (InvAt.pinned (lane-inv x a) y)

      val-first : ∀ {q a a′} → o q (out a) → o q (out a′) → a ≡ a′
      val-first x x′ with InvAt.func io x x′
      ... | refl = refl

    -- What a policy must say of such lanes for its join to be the merge.
    module Policy (Lane : Pos → A → EmissionSet B) (Runs : Pos → Set) (Cut : Pos → Pos → Set) (Hand : Pos → Set)
                  (runs  : ∀ {q a} → o q (out a) → Runs q)
                  (there′ : ∀ {q a k e} → o q (out a) → Lane q a k e → L q a k e)
                  (back  : ∀ {q a k e} → o q (out a) → L q a k e → Lane q a k e)
                  (cut   : ∀ {q a k} → o q (out a) → Cut q k → Σ Pos λ q′ → Σ A λ a′ → o q′ (out a′) × q ≺ q′ × q′ ≺ k)
                  (hand  : ∀ {q a c} → o q (out a) → L q a c end → ¬ Hand c) where
      private
        module J = Joining Lane o (λ _ _ → ⊥) (Ended o) Runs Cut Hand
        module M = Merge F o

        uncut : ∀ {q a k e} → o q (out a) → L q a k e → (∀ {r} → e ≡ pin r → ⊥) → ¬ Cut q k
        uncut {k = k} x l np cu with cut x cu
        ... | q′ , _ , x′ , lt , lt′ = ≺-absurd {k} {q′} (visible-clear x l np x′ lt) lt′

        uncut-pin : ∀ {q a k r} → o q (out a) → L q a k (pin r) → ¬ Cut q r
        uncut-pin {r = r} x l cu with cut x cu
        ... | q′ , _ , x′ , lt , lt′ = ≺-absurd {r} {q′} (pin-clear x l x′ lt) lt′

        -- Every lane begun before a completion is over by it.
        done-m : ∀ {c} → (∀ {q a} → o q (out a) → q ≺ c → Over q a → Ended (L q a) c) → J.Done c → M.Done c
        done-m {c} sure (oe , h) = oe , go
          where
            go : ∀ {q a} → o q (out a) → ⊤ → q ≺ c → ¬ ⊥ → Ended (L q a) c
            go {q} x _ lt _ with apart x
            ... | inj₁ ov = sure x lt ov
            ... | inj₂ h′ = let (c₀ , l , le) = h x (runs x) lt (λ cu → let (q′ , _ , x′ , lt′ , _) = cut x cu in h′ x′ lt′) in c₀ , there′ x l , le

        done-j : ∀ {c} → M.Done c → J.Done c
        done-j (oe , h) = oe , λ x _ lt _ → let (c₀ , l , le) = h x tt lt (λ ()) in c₀ , back x l , le

        by-outer : ∀ {c} → o c end → ∀ {q a} → o q (out a) → q ≺ c → Over q a → Ended (L q a) c
        by-outer {c} y _ lt (c₀ , l , b) = c₀ , l , ≺→≼ {c₀} {c} (b y lt)

        by-lane : ∀ {q₂ a₂ c} → o q₂ (out a₂) → L q₂ a₂ c end → ∀ {q a} → o q (out a) → q ≺ c → Over q a → Ended (L q a) c
        by-lane {q₂} {_} {c} x₂ l₂ {q} x lt (c₀ , l , b) with ≼-or-≻ q q₂ | ≼-or-≻ q₂ q
        ... | inj₂ gt | _       = ⊥-elim (≺-absurd {c} {q} (clear x₂ l₂ x gt) lt)
        ... | _       | inj₂ gt = c₀ , l , ≺→≼ {c₀} {c} (≺-trans {c₀} {q₂} {c} (b x₂ gt) (q≺ l₂))
        ... | inj₁ le | inj₁ le′ with ≼-split {q} {q₂} le
        ...   | inj₁ gt   = ⊥-elim (le′ gt)
        ...   | inj₂ refl with val-first x x₂
        ...     | refl = c , l₂ , ≼-refl {c}

        out≢ : ∀ {b : B} {r} → out b ≡ pin r → ⊥
        out≢ ()
        skip≢ : ∀ {r} → skip {B} ≡ pin r → ⊥
        skip≢ ()
        end≢ : ∀ {r} → end {B} ≡ pin r → ⊥
        end≢ ()

      to-merge : ∀ {k e} → J.JoinT k e → M.JoinT k e
      to-merge (Joining.val x)               = M.val x
      to-merge (Joining.step x)              = M.step x
      to-merge (Joining.opin x)              = M.opin x
      to-merge (Joining.oend y d)            = M.oend y (done-m (by-outer y) d)
      to-merge (Joining.opass y nd)          = M.opass y λ d → nd (done-j d)
      to-merge (Joining.lane x _ l _ w)      = M.lane x tt (there′ x l) (λ ()) w
      to-merge (Joining.lend x _ l _ _ d)    = M.lend x tt (there′ x l) (λ ()) (λ ()) (done-m (by-lane x (there′ x l)) d)
      to-merge (Joining.lpass x _ l _ _ nd)  = M.lpass x tt (there′ x l) (λ ()) (λ ()) λ d → nd (done-j d)
      to-merge (Joining.hand x _ l _ h)      = ⊥-elim (hand x (there′ x l) h)
      to-merge (Joining.left x _ l _ i)      = M.left x tt (there′ x l) (λ ()) i
      to-merge (Joining.run () _)
      to-merge (Joining.rend () _ _)
      to-merge (Joining.rpass () _ _)
      to-merge (Joining.rhand () _)

      from-merge : ∀ {k e} → M.JoinT k e → J.JoinT k e
      from-merge (Joining.val x)               = J.val x
      from-merge (Joining.step x)              = J.step x
      from-merge (Joining.opin x)              = J.opin x
      from-merge (Joining.oend y d)            = J.oend y (done-j d)
      from-merge (Joining.opass y nd)          = J.opass y λ d → nd (done-m (by-outer y) d)
      from-merge (Joining.lane {e = out _} x _ l _ w) = J.lane x (runs x) (back x l) (uncut x l out≢) w
      from-merge (Joining.lane {e = skip} x _ l _ w)  = J.lane x (runs x) (back x l) (uncut x l skip≢) w
      from-merge (Joining.lane {e = pin _} x _ l _ _) = J.left x (runs x) (back x l) (uncut-pin x l) (pinned-in x l)
      from-merge (Joining.lane {e = end} _ _ _ _ ())
      from-merge (Joining.lend x _ l _ _ d)    = J.lend x (runs x) (back x l) (uncut x l end≢) (hand x l) (done-j d)
      from-merge (Joining.lpass x _ l _ _ nd)  = J.lpass x (runs x) (back x l) (uncut x l end≢) (hand x l) λ d → nd (done-m (by-lane x l) d)
      from-merge (Joining.hand _ _ _ _ ())
      from-merge (Joining.left x _ l _ i)      = J.left x (runs x) (back x l) (uncut-pin x l) i
      from-merge (Joining.run () _)
      from-merge (Joining.rend () _ _)
      from-merge (Joining.rpass () _ _)
      from-merge (Joining.rhand () _)

    -- Every value a switch, an exhaust or a bounded merge runs at once.
    module Sw where
      open Policy (LaneOf F) (λ _ → ⊤) (Switch.Cut F o) (λ _ → ⊥) (λ _ → tt) (λ _ l → l) (λ _ l → l) (λ _ cu → cu) (λ _ _ ()) public

    module Ex where
      private module E = ExhaustOn (LaneOf F) o

      runs : ∀ {q a} → o q (out a) → E.Run q
      runs = Along.along s (λ q _ → E.Run q) E.cur₀
        λ x r x′ lt nx → let (c , l , b) = later-over x x′ lt in E.run r x l (b x′ lt) x′ lt nx

      open Policy (LaneOf F) E.Run (λ _ _ → ⊥) (λ _ → ⊥) runs (λ _ l → l) (λ _ l → l) (λ _ ()) (λ _ _ ()) public

    module Bd (m : ℕ) where
      private
        n = suc m
        module D = Bounded n F o
        open Values o using (Nth; first; next)
        open Nths o using (nth-val; nth-fun; nth-lt; nth-inj; nth-at)

        fi : ∀ a → InvD (λ _ → ⊥) (F a)
        fi a = inv-⟦⟧ (plain (f a)) [] (λ ())

        idx : ∀ {q a} → o q (out a) → Σ ℕ λ i → Nth i q a
        idx = Along.along s (λ q a → Σ ℕ λ i → Nth i q a) (λ x mn → 0 , first x mn) λ _ (i , N) x′ lt nx → suc i , next N x′ lt nx

        kth-all : ∀ {P : Pos → Set} i → (∀ {j} → j < i → Σ Pos λ c → D.Ends j (D.Sched j) c × P c) → ∀ {k} → k < i → D.Kth P (D.Sched i) k
        kth-all zero    _ ()
        kth-all (suc i) h {zero}  _        = inj₁ (h (n<1+n i))
        kth-all (suc i) h {suc k} (s≤s lt) = inj₁ (h (n<1+n i) , kth-all i (λ j → h (m<n⇒m<1+n j)) lt)

        earlier : ∀ {i q a} → Nth i q a → ∀ {j} → j < i → Σ Pos λ q′ → Σ A λ a′ → Nth j q′ a′
        earlier (next {i = i} N _ _ _) {j} (s≤s le) with j ≤? i
        ... | no ¬le = ⊥-elim (¬le le)
        ... | yes _ with m≤n⇒m<n∨m≡n le
        ...   | inj₁ lt   = earlier N lt
        ...   | inj₂ refl = _ , _ , N

        at-once : ∀ {i} → Acc _<_ i → ∀ {q a} → Nth i q a → D.Starts i q (D.Sched i) (q ⊕ [ ix 1 ])
        ended : ∀ {i} → Acc _<_ i → ∀ {q a} → Nth i q a → ∀ {j} → j < i → Σ Pos λ c → D.Ends j (D.Sched j) c × c ≺ q

        ended (acc rs) N lt with earlier N lt
        ... | q′ , a′ , N′ with later-over (nth-val N′) (nth-val N) (nth-lt lt N′ N)
        ...   | c , l , b = c , (q′ , a′ , _ , N′ , at-once (rs lt) N′ , l) , b (nth-val N) (nth-lt lt N′ N)

        at-once {i} ac N with n ≤? i
        ... | no ¬le = D.room (≰⇒> ¬le)
        ... | yes le = D.freed le (kth-all i (ended ac N) (∸-monoʳ-< (s≤s z≤n) le))

        starts : ∀ {i q a} → Nth i q a → D.Starts i q (D.Sched i) (q ⊕ [ ix 1 ])
        starts {i} = at-once (<-wellFounded i)

        only : ∀ {i q a s′} → Nth i q a → D.Starts i q (D.Sched i) s′ → s′ ≡ q ⊕ [ ix 1 ]
        only _ (D.room _)    = refl
        only _ (D.freed _ _) = refl
        only {i} {q} N (D.queued {c} le lt _ _ nk) =
          ⊥-elim (nk (kth-all i (λ j → let (c₀ , e , lt₀) = ended (<-wellFounded i) N j in c₀ , e , ≺-trans {c₀} {q} {c} lt₀ lt) (∸-monoʳ-< (s≤s z≤n) le)))

        out-of : ∀ {q a k e} → o q (out a) → D.Lane q a k e → L q a k e
        out-of {q} {a} {k} {e} _ (_ , _ , (N , st) , l) = subst (λ w → enter (F a) w k e × w ≺ k) (only N st) l

        into : ∀ {q a k e} → o q (out a) → L q a k e → D.Lane q a k e
        into x l = let (i , N) = idx x in i , _ , (N , starts N) , l

        no-hand : ∀ {q a c} → o q (out a) → L q a c end → ¬ D.Queued c
        no-hand {q} {a} {c} x l (i , q′ , a′ , N , st) with ⊕-injˡ c q′ (only N st)
        ... | refl with ≼-or-≻ q′ q
        ...   | inj₁ le = le (q≺ l)
        ...   | inj₂ lt = ≺-irrefl {c} (clear x l (nth-val N) lt)

      open Policy D.Lane D.Indexed (λ _ _ → ⊥) D.Queued (λ x → let (i , N) = idx x in i , _ , N) out-of into (λ _ ()) no-hand public
