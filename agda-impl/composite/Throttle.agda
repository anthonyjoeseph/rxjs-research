{-# OPTIONS --safe --guardedness #-}

-- `throttleTime`: a value is let through only when the last one's timer
-- has fired, so what is shown is some of the source's values, none closer
-- to the last than the wait.
module composite.Throttle where

open import Data.Bool using (false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Binary.Sublist.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Linked using (Linked)
open import Data.List.Relation.Unary.Linked.Properties using (AllPairs⇒Linked)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as Pairs
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-monoˡ-≤; m≤m+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Tree using (cold; of; connected)
open import denotation.Position using (Pos; ix; sub; last; _⊕_; root; tick)
open import denotation.Simultaneity using (effect-tick)
open import denotation.Events using (ofᴱ)
open import denotation.EmissionSet using (out; end; InE; at-out; on-out; on-skip; at-skip; at-end; Den; DenEnv; EmissionSet; LaneOf;
  _≺_; _≼_; enter; ⟦_⟧; module Joining; module Merge; module ExhaustOn; module TakeWhile;
  module Scan)
open import denotation.Laws.JoinInv using (cur-last)
open import denotation.Laws.Modulus using (≺→≼; ≼-split; ≼-or-≻; ≺-irrefl; ≺-≼-≺; ≼-antisym)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl; ⊑-trans; ⊑-snoc⁺; ⊑-≼; InvAt; ⊕-assoc)
open import adequacy.Admit using (module ExCur)
open import simultaneous.Layers using (run-row)
open import simultaneous.Relations using (events; Met; outs)
open import simultaneous.SObs using (SObs; plain)
open import composite.Behind using (module Then)
open import composite.Heard using (module Each)
open import composite.Merged using (module Joined)
open import composite.Noticed using (module Notices)
open import composite.Operators using (notices; filter; present; isNothing; hold; shut-for; let-through; until-over; throttled; throttleTime)
open import composite.Pair using (tick-≼)
open import composite.Reading using (⊑-tick)
open import composite.Runs using (timed; wait)
open import composite.Selected using (chosen; rising; outs-has)
open import composite.Shared using (module Shared)
open import composite.Shifted using (Moved; delayed; under)
open import composite.Sides using (module Sides)
open import composite.Transfer using (module Shift)

------------------------------------------------------------------------
-- The timer

module _ {Γ : List Set} {ρ : DenEnv Γ} (d : ℕ) where

  bell : SObs Γ ⊤
  bell = cold (wait d)

  -- Everything it does, it does when it fires.
  fires-at : ∀ {u k e} → enter (⟦ plain bell ⟧ ρ) u k e → tick k ≡ tick u + suc d
  fires-at (at-out , _)                 = refl
  fires-at (on-out at-skip , _)         = refl
  fires-at (on-out (on-skip at-end) , _) = refl

  -- A lane shut for the wait completes no sooner than that.
  shut-long : ∀ {A : Set} {u c} → enter (⟦ plain (shut-for {A = A} (wait d)) ⟧ ρ) u c end → tick u + suc d ≤ tick c
  shut-long {A} {u} {c} (x , _) = outer (done {f = λ _ → ⟦ of [] ⟧ ρ} x)
    where
      done : ∀ {X Y : Set} {f : X → Den Y} {o : EmissionSet X} {c} → Merge.JoinT f o c end → Σ Pos λ z → o z end × z ≼ c
      done (Joining.oend _ (o , _))         = o
      done (Joining.lend _ _ _ _ _ (o , _)) = o
      done (Joining.lane _ _ _ _ ())
      done (Joining.run _ ())
      done (Joining.rend () _ _)

      late : ∀ {z z′ e} → enter (⟦ plain bell ⟧ ρ) u z e → tick z ≡ tick z′ → tick u + suc d ≤ tick z′
      late t eq = ≤-reflexive (trans (sym (fires-at t)) eq)

      folded : ∀ {X B : Set} {f : B → X → B} {i} {t : EmissionSet X} {z b} → Scan.Acc f i t z b → Σ X λ a → t z (out a)
      folded (Scan.acc₀ t _)     = _ , t
      folded (Scan.acc _ t _ _) = _ , t

      outer : _ → tick u + suc d ≤ tick c
      outer (z , (y , _) , le) = ≤-trans (inner (done {f = λ st → ⟦ of (proj₂ st) ⟧ ρ} y)) (tick-≼ {z} {c} le)
        where
          inner : _ → tick u + suc d ≤ tick z
          inner (z′ , (TakeWhile.stop {q} (Scan.sval a , _) _ _ , _) , le′) =
            ≤-trans (late {z′ = q ⊕ [ last ]} (proj₂ (folded a)) (sym (effect-tick q [ last ]))) (tick-≼ {q ⊕ [ last ]} {z} le′)
          inner (z′ , (TakeWhile.tend (Scan.send t , _) _ , _) , le′) = ≤-trans (late {z′ = z′} t refl) (tick-≼ {z′} {z} le′)

------------------------------------------------------------------------
-- The shared notices, read

module _ {A : Set} (d : ℕ) (s : SObs [] A) where
  private
    quiet : SObs (Maybe A ∷ []) (Maybe A)
    quiet = filter isNothing (connected (here refl))

    module T = Shared (notices s) (throttled (wait d))
    open T using (ρ; H; P; R; okP; okR; good; law; from-R; past-under)
    module N = Notices s okR
    module Si = Sides {ρ = ρ} good (let-through (wait d)) quiet okP
    module V = Each (notices s) (throttled (wait d)) present Si.ok₀
    module Q = Each (notices s) (throttled (wait d)) (λ m → if isNothing m then m ∷ [] else []) Si.ok₁

    Hold : A → Den (Maybe A)
    Hold a = ⟦ plain (hold (wait d) a) ⟧ ρ

    module X = ExhaustOn (LaneOf Hold) V.E
    module Lane = Joined {ρ = ρ} good (λ a → plain (hold (wait d) a)) (plain V.each) Si.ok₀

    present-val : ∀ (m : Maybe A) {a s k} → InE (ofᴱ s 0 (present m)) k (out a) → m ≡ just a × k ≡ s ⊕ [ ix 0 ]
    present-val (just _) at-out      = refl , refl
    present-val (just _) (on-out ())
    present-val nothing  ()

    -- Where the value of the source row `q` is judged, and shown.
    seat spot : Pos → Pos
    seat q = V.seat q ⊕ [ ix 0 ]
    spot q = (((((seat q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

    judged : ∀ {z a} → V.E z (out a) → Σ Pos λ q → H q (out (just a)) × z ≡ seat q
    judged {z} {a} x = go (V.value-of x)
      where
        go : (Σ Pos λ q → Σ (Maybe A) λ m → H q (out m) × Si.p₀ ≺ q × InE (ofᴱ (V.seat q) 0 (present m)) z (out a)) → Σ Pos λ q → H q (out (just a)) × z ≡ seat q
        go (q , m , h , _ , i) = let (e , e′) = present-val m i in q , subst (λ m → H q (out m)) e h , e′

    Shows : Pos → A → Set
    Shows k a = Σ Pos λ q → H q (out (just a)) × X.Run (seat q) × k ≡ spot q

    held-val : ∀ {z b k a} → V.E z (out b) → enter (Hold b) (z ⊕ [ ix 1 ]) k (out (just a)) → b ≡ a × k ≡ (((z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
    held-val {z} {b} {k} {a} x (y , _) = go (B.value-of y)
      where
        module B = Then {ρ = ρ} good (of (just b ∷ [])) (shut-for (wait d)) (Lane.ok-lane x)
        go : B.First k (out (just a)) ⊎ (Σ Pos λ u → B.Turn u × enter (B.F false) u k (out (just a))) → b ≡ a × k ≡ (((z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
        go (inj₁ (at-out , _))    = refl , refl
        go (inj₁ (on-out () , _))
        go (inj₂ (_ , _ , Joining.lane _ _ ((() , _) , _) _ _ , _))
        go (inj₂ (_ , _ , Joining.run () _ , _))

    through : ∀ {k a} → Si.S k (out (just a)) → Σ Pos λ q → H q (out (just a)) × X.Run (seat q) × k ≡ (((seat q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
    through {k} {a} (Joining.run () _ , _)
    through {k} {a} (Joining.lane x r (y , _) _ _ , _) = go x r (held-val x y)
      where
        go : ∀ {z b} → V.E z (out b) → X.Run z → b ≡ a × k ≡ (((z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
           → Σ Pos λ q → H q (out (just a)) × X.Run (seat q) × k ≡ (((seat q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
        go x r (refl , refl) = let (q , h , e) = judged x in q , h , subst X.Run e r , cong (λ z → (((z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) e

    -- Only a completion is told past the gate.
    not-quiet : ∀ {k a} → Si.T k (out (just a)) → ⊥
    not-quiet y = go (Q.value-of y)
      where
        go : ∀ {k a} → (Σ Pos λ q → Σ (Maybe A) λ m → H q (out m) × Si.p₁ ≺ q × InE (ofᴱ (Q.seat q) 0 (if isNothing m then m ∷ [] else [])) k (out (just a))) → ⊥
        go (_ , nothing  , _ , _ , on-out ())
        go (_ , just _   , _ , _ , ())

    shown-by : ∀ {k a} → events (throttleTime (wait d) s) k (out a) → Shows k a
    shown-by {k} {a} (x , _) = go (proj₁ (T.of-body x tt))
      where
        at-gate : ∀ {z m} → Si.JoinT z (out m) → InE (ofᴱ (z ⊕ [ ix 1 ]) 0 (present m)) k (out a) → Shows k a
        at-gate {z} {m} x i = by (present-val m i) x
          where
            by : m ≡ just a × k ≡ (z ⊕ [ ix 1 ]) ⊕ [ ix 0 ] → Si.JoinT z (out m) → Shows k a
            by (refl , refl) x = side (Si.from-slot x)
              where
                side : Si.S z (out (just a)) ⊎ Si.T z (out (just a)) → Shows ((z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) a
                side (inj₁ y) = let (q , h , r , e) = through y in q , h , r , cong (λ z → (z ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) e
                side (inj₂ y) = ⊥-elim (not-quiet y)

        go : Merge.JoinT (λ m → ⟦ of (present m) ⟧ ρ) (enter (⟦ plain (until-over (wait d)) ⟧ ρ) P) k (out a) → Shows k a
        go (Joining.run () _)
        go (Joining.lane (TakeWhile.pass (x , _) _ _ , _) _ ((i , _) , _) _ _) = at-gate x i
        go (Joining.lane (TakeWhile.fail _ _ _ () , _) _ _ _ _)

    ----------------------------------------------------------------------
    -- Which source rows, in what order

    under-row : ∀ q → q ⊑ spot q
    under-row q = up (up (up (up (up (up (up (up (up (⊑-refl q)))))))))
      where
        up : ∀ {y l} → q ⊑ y → q ⊑ (y ⊕ [ l ])
        up {y} {l} h = ⊑-trans {q} {y} {y ⊕ [ l ]} h (⊑-snoc⁺ y)

    spot-tick : ∀ q → tick (spot q) ≡ tick q
    spot-tick q = ⊑-tick (under-row q)

    seat-tick : ∀ q → tick (seat q) ≡ tick q
    seat-tick q = trans (effect-tick (V.seat q) [ ix 0 ]) (trans (effect-tick (q ⊕ [ sub Si.p₀ ]) [ ix 1 ]) (effect-tick q [ sub Si.p₀ ]))

    -- One lane runs at a time, each its wait past the last.
    Apart : Pos → Pos → Set
    Apart y z = tick y + suc d ≤ tick z

    lane-long : ∀ {z a c} → V.E z (out a) → LaneOf Hold z a c end → tick z + suc d ≤ tick c
    lane-long {z} {a} {c} x ((y , _) , _) = go (B.end-of y)
      where
        module B = Then {ρ = ρ} good (of (just a ∷ [])) (shut-for (wait d)) (Lane.ok-lane x)

        from : ∀ {u} → B.Turn u → tick z ≤ tick u
        from (B.now _ _ refl)        = ≤-reflexive (sym (trans (effect-tick B.q₁ [ ix 1 ]) (trans (effect-tick (z ⊕ [ ix 1 ]) [ ix 1 ]) (effect-tick z [ ix 1 ]))))
        from (B.then {c} _ lt refl) = ≤-trans (≤-reflexive (sym (trans (effect-tick (z ⊕ [ ix 1 ]) [ ix 1 ]) (effect-tick z [ ix 1 ]))))
          (≤-trans (tick-≼ {B.q₁} {c} (≺→≼ {B.q₁} {c} lt)) (≤-reflexive (sym (effect-tick c [ ix 1 ]))))

        go : (Σ Pos λ u → Σ Pos λ c′ → B.Turn u × enter (B.F false) u c′ end × c′ ≼ c) → tick z + suc d ≤ tick c
        go (u , c′ , tn , y , le) = ≤-trans (+-monoˡ-≤ (suc d) (from tn)) (≤-trans (shut-long {ρ = ρ} d y) (tick-≼ {c′} {c} le))

    -- The last lane run, by a row, is the row's own or its wait past every
    -- lane run before.
    spaced : ∀ {z r} → X.Cur z r → ∀ {y} → X.Run y → y ≼ z → y ≡ r ⊎ Apart y r
    spaced {z} (X.cur₀ x mn) {y} ry le = inj₁ (≼-antisym {y} {z} le (mn (proj₂ (cur-last ry))))
    spaced {z} (X.run {q₁} {r₁} {c = c} cu xr l cz x lt nx) {y} ry le = go (≼-split {y} {z} le)
      where
        gap : Apart r₁ z
        gap = ≤-trans (lane-long xr l) (tick-≼ {c} {z} (≺→≼ {c} {z} cz))

        go : y ≺ z ⊎ y ≡ z → y ≡ z ⊎ Apart y z
        go (inj₂ e)  = inj₁ e
        go (inj₁ yz) = inj₂ (by (spaced cu ry (before (≼-or-≻ y q₁))))
          where
            before : y ≼ q₁ ⊎ q₁ ≺ y → y ≼ q₁
            before (inj₁ le) = le
            before (inj₂ gt) = ⊥-elim (nx (proj₂ (cur-last ry)) gt yz)

            by : y ≡ r₁ ⊎ Apart y r₁ → Apart y z
            by (inj₁ refl) = gap
            by (inj₂ ap)   = ≤-trans ap (≤-trans (m≤m+n (tick r₁) (suc d)) gap)
    spaced {z} (X.drop {q₁} {r₁} cu xr no x lt nx) {y} ry le = go (≼-split {y} {z} le)
      where
        go : y ≺ z ⊎ y ≡ z → y ≡ r₁ ⊎ Apart y r₁
        go (inj₁ yz) = spaced cu ry (before (≼-or-≻ y q₁))
          where
            before : y ≼ q₁ ⊎ q₁ ≺ y → y ≼ q₁
            before (inj₁ le) = le
            before (inj₂ gt) = ⊥-elim (nx (proj₂ (cur-last ry)) gt yz)
        go (inj₂ refl) = inj₁ (sym (ExCur.cur-fun Hold V.E (InvAt.func Lane.io) (X.drop cu xr no x lt nx) ry))

    order : ∀ {q q′ a a′} → H q (out (just a)) → H q′ (out (just a′)) → spot q ≺ spot q′ → q ≺ q′
    order {q} {q′} h h′ lt = go (T.apart h h′ (under-row q) (under-row q′) lt)
      where
        go : q ≺ q′ ⊎ q ≡ q′ → q ≺ q′
        go (inj₁ lt)   = lt
        go (inj₂ refl) = ⊥-elim (≺-irrefl {spot q} lt)

    seats : ∀ {q q′ e e′} → H q e → H q′ e′ → q ≺ q′ → seat q ≺ seat q′
    seats {q} {q′} h h′ lt = subst (_≺ seat q′) (sym (seat-under q)) (≺-≼-≺ {q ⊕ _} {q′} {seat q′} (past-under (proj₁ h) (proj₁ h′) lt _) (⊑-≼ {q′} {seat q′} (_ , seat-under q′)))
      where
        seat-under : ∀ q → seat q ≡ q ⊕ (sub Si.p₀ ∷ ix 1 ∷ ix 0 ∷ [])
        seat-under q = trans (⊕-assoc (q ⊕ [ sub Si.p₀ ]) [ ix 1 ] [ ix 0 ]) (⊕-assoc q [ sub Si.p₀ ] (ix 1 ∷ ix 0 ∷ []))

    apart : ∀ {k k′ a a′} → Shows k a → Shows k′ a′ → k ≺ k′ → tick k + suc d ≤ tick k′
    apart (q , h , r , refl) (q′ , h′ , r′ , refl) lt = go (spaced r′ r (≺→≼ {seat q} {seat q′} late))
      where
        late : seat q ≺ seat q′
        late = seats h h′ (order h h′ lt)

        go : seat q ≡ seat q′ ⊎ Apart (seat q) (seat q′) → tick (spot q) + suc d ≤ tick (spot q′)
        go (inj₁ e)  = ⊥-elim (≺-irrefl {seat q} (subst (seat q ≺_) (sym e) late))
        go (inj₂ ap) = subst₂ (λ x y → x + suc d ≤ y) (trans (seat-tick q) (sym (spot-tick q))) (trans (seat-tick q′) (sym (spot-tick q′))) ap

    ----------------------------------------------------------------------
    -- Each value shown, among the source's

    Shown : Pos → Pos → Set
    Shown k k′ = Σ Pos λ q → Σ A λ a → H q (out (just a)) × k ≡ spot q × Moved root N.p₀ k′ q

    on-time : ∀ {k k′} → Shown k k′ → tick k ≡ tick k′
    on-time (q , _ , _ , refl , m) = let (_ , a , b) = delayed m in trans (spot-tick q) (trans b (sym a))

    mono : ∀ {k k′ l l′} → Shown k k′ → Shown l l′ → k ≺ l → k′ ≺ l′
    mono (_ , _ , h , refl , m) (_ , _ , h′ , refl , m′) lt = proj₂ (Shift.cmp (under root N.p₀) m m′) (order h h′ lt)

    chosen-by : ∀ {k a} → events (throttleTime (wait d) s) k (out a) → Σ Pos λ k′ → Shown k k′ × events s k′ (out a)
    chosen-by x = let (q , h , _ , e) = shown-by x ; (k′ , m , y) = N.from-there (N.a-value (proj₁ (proj₁ h))) tt in k′ , (q , _ , h , e , m) , y

  throttle-selects : ∀ {rs} → Met (events (throttleTime (wait d) s)) rs → Σ _ λ rs′ → Met (events s) rs′ × timed rs ⊆ timed rs′
  throttle-selects = chosen Shown on-time mono s chosen-by

  throttle-spaced : ∀ {rs} → Met (events (throttleTime (wait d) s)) rs → Linked (λ x y → proj₁ x + suc d ≤ proj₁ y) (timed rs)
  throttle-spaced {rs} m = AllPairs⇒Linked (Pairs.map⁺ (go (outs rs) (rising m) λ i → shown-by (proj₁ (run-row m (outs-has i)))))
    where
      go : ∀ os → AllPairs (λ x y → proj₁ x ≺ proj₁ y) os → (∀ {o} → o ∈ os → Shows (proj₁ o) (proj₂ o)) → AllPairs (λ x y → tick (proj₁ x) + suc d ≤ tick (proj₁ y)) os
      go []       _        _ = []
      go (o ∷ os) (l ∷ ls) h = All.tabulate (λ i → apart (h (here refl)) (h (there i)) (All.lookup l i)) ∷ go os ls (λ i → h (there i))
