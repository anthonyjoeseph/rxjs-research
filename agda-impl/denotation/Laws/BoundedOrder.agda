{-# OPTIONS --safe --guardedness #-}

-- A BOUNDED MERGE'S LANES START IN ORDER, seen from any row `c₀` a lane
-- shows: a lane before one subscribed by then was itself subscribed by
-- then, and what a lane shows under its own subscription another lane's
-- later rows lie past.
--
-- A value or a lane's end lies wholly before a row past it, its second
-- child included, for nothing of a lane sits under the first child of
-- such a row (`row-past`); so a lane whose turn came before `c₀` starts
-- before it.
module denotation.Laws.BoundedOrder where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.Nat using (ℕ; zero; suc; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (<-cmp; <⇒≤; <⇒≱; ≤-pred; ≤-refl; ≤-trans; m≤n⇒m<n∨m≡n; m∸n+n≡m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function using (Equivalence)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)

open import denotation.Events using (<ᵖ-between; <ᵖ-part)
open import denotation.EmissionSet using (EmissionSet; Den; out; end; After; _≺_; _≼_; module Bounded; module Values)
open import denotation.Position using (Pos; ix; sub; last; shut; _⊕_; _≟ᵖ_)
open import denotation.Read using (Visible)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.JoinInv using (ix01; ix10)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≺-irrefl; ≺-trans; ≼-refl; ≼-≺-≺; ≺-≼-≺; ≺-ext; ≺-absurd)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Under using (under-c₀)
open import denotation.Laws.Worlds using (Ok; InvAt; InvD; W⁼; plain-ix; step; here; inW; nest; nest⁼; ⊑-refl; ⊑-snoc; ⊑-≼; _⊑_;
  world-after; world-after⁼; w-up; leads; flat-under; ⊕-assoc; ⊕-identityʳ; ⊕-injʳ)
open import denotation.Laws.Worlds.Leaves using (out-inj)

-- Past `r` and not past its second child: at it, or under its first.
split-kid : ∀ r {c} → r ≺ c → (r ⊕ [ ix 1 ]) ≺ c ⊎ (c ≡ r ⊕ [ ix 1 ] ⊎ (r ⊕ [ ix 0 ]) ⊑ c)
split-kid r {c} rc = [ (λ le → [ (λ lt → inj₂ (between lt)) , (λ eq → inj₂ (inj₁ eq)) ]′ (at-most le)) , inj₁ ]′ (≼-or-≻ c (r ⊕ [ ix 1 ]))
  where
    at-most : c ≼ (r ⊕ [ ix 1 ]) → c ≺ (r ⊕ [ ix 1 ]) ⊎ c ≡ r ⊕ [ ix 1 ]
    at-most = ≼-split {c} {r ⊕ [ ix 1 ]}

    between : c ≺ (r ⊕ [ ix 1 ]) → c ≡ r ⊕ [ ix 1 ] ⊎ (r ⊕ [ ix 0 ]) ⊑ c
    between lt with <ᵖ-between r c [ ix 1 ] (Equivalence.to T-≡ rc) (Equivalence.to T-≡ lt)
    ... | [] , refl = ⊥-elim (≺-irrefl {r} (subst (r ≺_) (⊕-identityʳ r) rc))
    ... | ix zero ∷ ws , refl = inj₂ (ws , sym (⊕-assoc r [ ix 0 ] ws))
    ... | ix (suc zero) ∷ ws , refl = ⊥-elim (⊑-≼ {r ⊕ [ ix 1 ]} {r ⊕ (ix 1 ∷ ws)} (ws , sym (⊕-assoc r [ ix 1 ] ws)) lt)
    ... | ix (suc (suc _)) ∷ ws , refl = ⊥-elim (≺-absurd {r ⊕ (ix (suc (suc _)) ∷ ws)} {r ⊕ [ ix 1 ]} lt (Equivalence.from T-≡ (<ᵖ-part r [] ws refl)))
    ... | sub _ ∷ ws , refl = ⊥-elim (≺-absurd {r ⊕ (sub _ ∷ ws)} {r ⊕ [ ix 1 ]} lt (Equivalence.from T-≡ (<ᵖ-part r [] ws refl)))
    ... | last ∷ ws , refl = ⊥-elim (≺-absurd {r ⊕ (last ∷ ws)} {r ⊕ [ ix 1 ]} lt (Equivalence.from T-≡ (<ᵖ-part r [] ws refl)))
    ... | shut _ _ ∷ ws , refl = ⊥-elim (≺-absurd {r ⊕ (shut _ _ ∷ ws)} {r ⊕ [ ix 1 ]} lt (Equivalence.from T-≡ (<ᵖ-part r [] ws refl)))

module Order {A B H at} (ok : Ok H at) (m : ℕ) (F : A → Den B) (fi : ∀ a → InvD H (F a)) {O : EmissionSet A} (Io : InvAt H at O) where
  open Bounded m F O
  open Values O using (Nth; first; next)
  open BoundedI ok m F fi Io using (kth-cons; kth-down; kth-mono; kth-lane; ending; at-c; strip; seat*; seat′; row-w; end-w; LI; sub-fun;
                                    lane-end; rel; apart; queued-in; apart-ww; apart-lead)
  open Nths O using (nth-val; nth-fun; nth-lt)

  -- Lane i subscribed before `c₀`.
  Early : Pos → ℕ → Set
  Early c₀ i = Σ Pos λ q → Σ A λ a → Σ Pos λ s → Sub i q s a × s ≺ c₀

  ends-fun : ∀ {i c c′} → Ends i (Sched i) c → Ends i (Sched i) c′ → c ≡ c′
  ends-fun (_ , _ , _ , nq , st , af) (_ , _ , _ , nq′ , st′ , af′) with sub-fun (nq , st) (nq′ , st′)
  ... | refl , refl , refl = lane-end (nq , st) af af′

  -- What a lane shows lies no later than its end.
  row-end : ∀ {i q s a y c e} → Sub i q s a → After (F a) s y e → Visible e → After (F a) s c end → y ≼ c
  row-end sb (y , _) vi (z , _) lt with InvAt.quiet (LI sb) z y lt
  ... | _ , refl , _ = vi

  ------------------------------------------------------------------------
  -- A lane's row lies past the second child of a value, or of another
  -- lane's end, before it

  private
    -- A value's children: its lane's root, apart from every other lane;
    -- its first child in no lane's world.
    kid-val : ∀ {j q a s c r b e} → Sub j q s a → After (F a) s c e → O r (out b)
            → c ≡ r ⊕ [ ix 1 ] ⊎ (r ⊕ [ ix 0 ]) ⊑ c → ⊥
    kid-val {s = s} {c} {r} sb af xr k with seat* sb
    ... | seat′ {r = r₀} _ rs _ nr rw = [ at-kid , led ]′ k
      where
        xr₀ = nth-val nr
        at-kid : c ≡ r ⊕ [ ix 1 ] → ⊥
        at-kid eq with r ≟ᵖ r₀
        ... | yes refl = world-after⁼ (subst (λ z → W⁼ H z s) (sym eq) rw) rs (proj₂ af)
        ... | no ne    = apart-ww xr₀ xr (λ e → ne (sym e)) (nest⁼ rw (inW (row-w sb af))) (subst (W⁼ H (r ⊕ [ ix 1 ])) (sym eq) here)
        led : (r ⊕ [ ix 0 ]) ⊑ c → ⊥
        led = leads (proj₂ ok) (step (inW (InvAt.world Io xr)) plain-ix)
                (λ v → [ (λ eq → ix10 (⊕-injʳ r₀ r eq)) , (λ v′ → InvAt.under Io xr₀ xr plain-ix v′ (⊑-refl r)) ]′ (w-up plain-ix v))
                (λ le → [ flat-under Io xr xr₀ , (λ eq → ix01 (⊕-injʳ r r₀ eq)) ]′ (⊑-snoc r₀ le))
                (nest⁼ rw (inW (row-w sb af)))

    -- Two lanes: apart, or one queued past the other.
    kid-end : ∀ {j q a s c e j′ q′ a′ s′ r} → Sub j q s a → After (F a) s c e → Visible e → Sub j′ q′ s′ a′ → After (F a′) s′ r end
            → r ≺ c → c ≡ r ⊕ [ ix 1 ] ⊎ (r ⊕ [ ix 0 ]) ⊑ c → (r ⊕ [ ix 1 ]) ≺ c
    kid-end {j} {j′ = j′} sb af vi sb′ af′ rc k with <-cmp j j′
    kid-end {r = r} sb af vi sb′ af′ rc k | tri≈ _ refl _ with sub-fun sb sb′
    ... | refl , refl , refl = ⊥-elim (row-end sb af vi af′ rc)
    kid-end {c = c} {r = r} sb af vi sb′ af′ rc k | tri< lt _ _ with rel lt sb sb′
    ... | apart xr xr′ ne rw rw′ =
      ⊥-elim ([ (λ eq → apart-ww xr xr′ ne (nest⁼ rw (inW (row-w sb af))) (subst (W⁼ H _) (sym eq) (nest⁼ rw′ (inW (end-w sb′ af′)))))
              , (λ le → apart-lead xr′ xr (λ e → ne (sym e)) (nest⁼ rw′ (inW (step (inW (row-w sb′ af′)) plain-ix))) (nest rw (row-w sb af)) le) ]′ k)
    ... | queued-in {c₁} e _ v =
      ⊥-elim (row-end sb af vi e (≺-trans {c₁} {r} {c} (≺-trans {c₁} {c₁ ⊕ [ ix 1 ]} {r} (≺-ext c₁ [])
        (world-after (nest v (row-w sb′ af′)) (InvAt.real (LI sb′) (proj₁ af′)))) rc))
    kid-end {c = c} {r = r} sb af vi sb′ af′ rc k | tri> _ _ gt with rel gt sb′ sb
    ... | apart xr′ xr ne rw′ rw =
      ⊥-elim ([ (λ eq → apart-ww xr′ xr ne (subst (W⁼ H _) (sym eq) (nest⁼ rw′ (inW (end-w sb′ af′)))) (nest⁼ rw (inW (row-w sb af))))
              , (λ le → apart-lead xr′ xr ne (nest⁼ rw′ (inW (step (inW (row-w sb′ af′)) plain-ix))) (nest rw (row-w sb af)) le) ]′ k)
    ... | queued-in e _ v = world-after (nest (subst (λ z → W⁼ H (z ⊕ [ ix 1 ]) _) (lane-end sb′ e af′) v) (row-w sb af)) (InvAt.real (LI sb) (proj₁ af))

  row-past : ∀ {j q a s c r e} → Sub j q s a → After (F a) s c e → Visible e
           → (Σ A λ b → O r (out b)) ⊎ (Σ ℕ λ j′ → Ends j′ (Sched j′) r)
           → r ≺ c → (r ⊕ [ ix 1 ]) ≺ c
  row-past {c = c} {r} sb af vi (inj₁ (_ , xr)) rc = [ (λ lt → lt) , (λ k → ⊥-elim (kid-val {c = c} {r} sb af xr k)) ]′ (split-kid r {c} rc)
  row-past {c = c} {r} sb af vi (inj₂ (_ , (_ , _ , _ , nj , st , af′))) rc = [ (λ lt → lt) , kid-end {c = c} {r = r} sb af vi (nj , st) af′ rc ]′ (split-kid r {c} rc)

  -- A lane's row under its subscription lies before another lane's row
  -- past that subscription.
  row-before : ∀ {i q a s y e j₀ q₀ a₀ s₀ c₀ e₀} → (i ≡ j₀ → ⊥) → Sub i q s a → After (F a) s y e → Visible e → s ⊑ y
             → Sub j₀ q₀ s₀ a₀ → After (F a₀) s₀ c₀ e₀ → Visible e₀ → s ≺ c₀ → y ≺ c₀
  row-before {i} {s = s} {y} {j₀ = j₀} {c₀ = c₀} ne sb af vi sy sb₀ af₀ vi₀ sc with ≼-or-≻ c₀ y
  ... | inj₂ lt = lt
  ... | inj₁ le with <-cmp i j₀
  ...   | tri≈ _ eq _ = ⊥-elim (ne eq)
  row-before {i} {s = s} {y} {j₀ = j₀} {c₀ = c₀} ne sb af vi sy sb₀ af₀ vi₀ sc | inj₁ le | tri< lt _ _ with rel lt sb sb₀
  ... | apart xr xr₀ ne′ rw rw₀ = ⊥-elim (apart-lead xr xr₀ ne′ rw (nest rw₀ (row-w sb₀ af₀)) (under-c₀ s y c₀ sy sc le))
  ... | queued-in {c} e _ v =
    ≼-≺-≺ {y} {c} {c₀} (row-end sb af vi e)
      (≺-trans {c} {c ⊕ [ ix 1 ]} {c₀} (≺-ext c []) (world-after (nest v (row-w sb₀ af₀)) (InvAt.real (LI sb₀) (proj₁ af₀))))
  row-before {i} {s = s} {y} {j₀ = j₀} {c₀ = c₀} ne sb af vi sy sb₀ af₀ vi₀ sc | inj₁ le | tri> _ _ gt with rel gt sb₀ sb
  ... | apart xr₀ xr ne′ rw₀ rw = ⊥-elim (apart-lead xr xr₀ (λ e → ne′ (sym e)) rw (nest rw₀ (row-w sb₀ af₀)) (under-c₀ s y c₀ sy sc le))
  ... | queued-in {c} e _ v with seat* sb
  ...   | seat′ _ rs _ _ _ =
    ⊥-elim (world-after⁼ v rs (≺-trans {s} {c} {c ⊕ [ ix 1 ]} (≺-≼-≺ {s} {c₀} {c} sc (row-end sb₀ af₀ vi₀ e)) (≺-ext c [])))

  -- Two lanes show nothing at one place.
  row-lane : ∀ {i j q a s q′ a′ s′ y e e′} → i < j → Sub i q s a → After (F a) s y e → Visible e → Sub j q′ s′ a′ → After (F a′) s′ y e′ → ⊥
  row-lane {y = y} lt sb af vi sb′ af′ with rel lt sb sb′
  ... | apart xr xr′ ne rw rw′ = apart-ww xr xr′ ne (nest⁼ rw (inW (row-w sb af))) (nest⁼ rw′ (inW (row-w sb′ af′)))
  ... | queued-in {c} e _ v = row-end sb af vi e (≺-trans {c} {c ⊕ [ ix 1 ]} {y} (≺-ext c []) (world-after (nest v (row-w sb′ af′)) (InvAt.real (LI sb′) (proj₁ af′))))

  ------------------------------------------------------------------------
  -- The values, by index

  val-fun : ∀ {i q q′ a a′} → Nth i q a → Nth i q′ a′ → q ≡ q′ × a ≡ a′
  val-fun n n′ with nth-fun n n′
  ... | refl = refl , out-inj (InvAt.func Io (nth-val n) (nth-val n′))

  nth-down : ∀ {i j q a} → j ≤ i → Nth i q a → Σ Pos λ q′ → Σ A λ a′ → Nth j q′ a′
  nth-down le n with m≤n⇒m<n∨m≡n le
  nth-down le n | inj₂ refl = _ , _ , n
  nth-down le (first _ _) | inj₁ ()
  nth-down le (next N _ _ _) | inj₁ lt = nth-down (≤-pred lt) N

  lt-or-ge : ∀ x y → x < y ⊎ y ≤ x
  lt-or-ge x y with <-cmp x y
  ... | tri< lt _ _   = inj₁ lt
  ... | tri≈ _ refl _ = inj₂ ≤-refl
  ... | tri> _ _ gt   = inj₂ (<⇒≤ gt)

  -- Where a lane starts lies past its value.
  q-before : ∀ {i q ls s} → Starts i q ls s → q ≺ s
  q-before {q = q} (room _)          = ≺-ext q []
  q-before {q = q} (freed _ _)       = ≺-ext q []
  q-before {q = q} (queued {c} _ qc _ _ _) = ≺-trans {q} {c} {c ⊕ [ ix 1 ]} qc (≺-ext c [])

  ------------------------------------------------------------------------
  -- The k-th end in order, below a bound.

  pick : ∀ i {k b} → Kth (_≺ b) (Sched i) k → ¬ ¬ Σ Pos λ c → c ≺ b × Kth (_≼ c) (Sched i) k × ¬ Kth (_≺ c) (Sched i) k
  pick zero ()
  pick (suc i) {k} {b} K κ = ¬¬-excluded-middle {A = Σ Pos λ e → Ends i (Sched i) e × e ≺ b} λ
    { (no ¬X) → pick i (tl ¬X K) λ (c , cb , Kl , nK) →
        κ (c , cb , kth-cons Kl , λ K′ → nK (tl (λ (e , ee , ec) → ¬X (e , ee , ≺-trans {e} {c} {b} ec cb)) K′))
    ; (yes (e , ee , eb)) → with-e k K κ e ee eb }
    where
      -- Without lane i below `b`, the count is the earlier lanes'.
      tl : ∀ {k b′} → ¬ (Σ Pos λ e → Ends i (Sched i) e × e ≺ b′) → Kth (_≺ b′) (Sched (suc i)) k → Kth (_≺ b′) (Sched i) k
      tl {zero}  ¬X (inj₁ (e , ee , eb))       = ⊥-elim (¬X (e , ee , eb))
      tl {zero}  ¬X (inj₂ K′)                  = K′
      tl {suc k} ¬X (inj₁ ((e , ee , eb) , _)) = ⊥-elim (¬X (e , ee , eb))
      tl {suc k} ¬X (inj₂ K′)                  = K′
      own : ∀ {e e′} → Ends i (Sched i) e → Ends i (Sched i) e′ → e′ ≺ e → ⊥
      own {e} ee ee′ lt with ends-fun ee ee′
      ... | refl = ≺-irrefl {e} lt
      with-e : ∀ k → Kth (_≺ b) (Sched (suc i)) k → ¬ (Σ Pos λ c → c ≺ b × Kth (_≼ c) (Sched (suc i)) k × ¬ Kth (_≺ c) (Sched (suc i)) k)
             → ∀ e → Ends i (Sched i) e → e ≺ b → ⊥
      with-e zero _ κ e ee eb = ¬¬-excluded-middle {A = Kth (_≺ e) (Sched i) 0} λ
        { (no nKe) → κ (e , eb , inj₁ (e , ee , ≼-refl {e}) , λ { (inj₁ (e′ , ee′ , lt)) → own ee ee′ lt ; (inj₂ K′) → nKe K′ })
        ; (yes Ke) → pick i Ke λ (c , ce , Kl , nK) →
            κ (c , ≺-trans {c} {e} {b} ce eb , inj₂ Kl , λ { (inj₁ (e′ , ee′ , lt)) → own ee ee′ (≺-trans {e′} {c} {e} lt ce) ; (inj₂ K′) → nK K′ }) }
      with-e (suc k) K κ e ee eb = pick i (down K) λ (c′ , c′b , Kl′ , nK′) → [ (λ ec′ → κ (c′ , c′b , inj₁ ((e , ee , ec′) , Kl′) , λ { (inj₁ (_ , K′)) → nK′ K′ ; (inj₂ K′) → nK′ (kth-down (Sched i) K′) }))
                                                                            , (λ c′e → past c′ c′e Kl′) ]′ (≼-or-≻ e c′)
        where
          down : Kth (_≺ b) (Sched (suc i)) (suc k) → Kth (_≺ b) (Sched i) k
          down (inj₁ (_ , K′)) = K′
          down (inj₂ K′)       = kth-down (Sched i) K′
          past : ∀ c′ → c′ ≺ e → Kth (_≼ c′) (Sched i) k → ⊥
          past c′ c′e Kl′ = ¬¬-excluded-middle {A = Kth (_≺ e) (Sched i) (suc k)} λ
            { (no nKe) → κ (e , eb , inj₁ ((e , ee , ≼-refl {e}) , kth-mono (λ {x} xc′ → ≼-≺-≺′ {x} xc′ c′e) (Sched i) Kl′)
                            , λ { (inj₁ ((e′ , ee′ , lt) , _)) → own ee ee′ lt ; (inj₂ K′) → nKe K′ })
            ; (yes Ke) → pick i Ke λ (c , ce , Kl , nK) →
                κ (c , ≺-trans {c} {e} {b} ce eb , inj₂ Kl , λ { (inj₁ ((e′ , ee′ , lt) , _)) → own ee ee′ (≺-trans {e′} {c} {e} lt ce) ; (inj₂ K′) → nK K′ }) }
            where
              ≼-≺-≺′ : ∀ {x} → x ≼ c′ → c′ ≺ e → x ≼ e
              ≼-≺-≺′ {x} xc′ ce′ ex = xc′ (≺-trans {c′} {e} {x} ce′ ex)

  ------------------------------------------------------------------------
  -- Lane h started before a lane's row, given the room or the ends.

  module Before {j₀ q₀ a₀ s₀ c₀ e₀} (sb₀ : Sub j₀ q₀ s₀ a₀) (af₀ : After (F a₀) s₀ c₀ e₀) (vi₀ : Visible e₀) where

    -- No lane ends where a value is.
    private
      no-at : ∀ {j c q a} → Ends j (Sched j) c → O q (out a) → c ≡ q → ⊥
      no-at {c = c} (_ , _ , _ , nj , stj , afj) xq refl with seat* (nj , stj)
      ... | seat′ _ _ _ nr rw = InvAt.under Io (nth-val nr) xq plain-ix (nest⁼ rw (inW (row-w (nj , stj) afj))) (⊑-refl c)

    start-by : ∀ {h q a} → Nth h q a → q ≺ c₀ → h < m ⊎ (m ≤ h × Kth (_≺ c₀) (Sched h) (h ∸ m)) → ¬ ¬ Early c₀ h
    start-by {q = q} {a} nq qc (inj₁ lt) κ = κ (q , a , _ , (nq , room lt) , row-past sb₀ af₀ vi₀ (inj₁ (a , nth-val nq)) qc)
    start-by {h} {q} {a} nq qc (inj₂ (le , K)) κ = ¬¬-excluded-middle {A = Kth (_≺ q) (Sched h) (h ∸ m)} λ
      { (yes Kq) → κ (q , a , _ , (nq , freed le Kq) , row-past sb₀ af₀ vi₀ (inj₁ (a , nth-val nq)) qc)
      ; (no nKq) → pick h K λ (c , cc₀ , Kl , nKl) →
          let K0 = at-c (Sched h) (h ∸ m) Kl nKl in
          [ (λ cq → [ (λ c<q → nKq (kth-mono (λ {x} xc → ≼-≺-≺ {x} {c} {q} xc c<q) (Sched h) Kl))
                    , (λ c≡q → end-at K0 (λ e → no-at e (nth-val nq) c≡q)) ]′ (≼-split {c} {q} cq))
          , (λ q<c → end-at K0 λ e → κ (q , a , _ , (nq , queued le q<c K0 Kl nKl) , row-past sb₀ af₀ vi₀ (inj₂ (_ , e)) cc₀)) ]′
          (≼-or-≻ c q) }
      where
        end-at : ∀ {c} → Kth (_≡ c) (Sched h) 0 → (∀ {j} → Ends j (Sched j) c → ⊥) → ⊥
        end-at K0 k with kth-lane h K0
        ... | ending _ e refl = k e

    -- A lane begun by then, its slot taken: as many ends before.
    ends-by : ∀ {j q s} → m ≤ j → Starts j q (Sched j) s → s ≺ c₀ → Kth (_≺ c₀) (Sched j) (j ∸ m)
    ends-by m≤j (room lt) _ = ⊥-elim (<⇒≱ lt m≤j)
    ends-by {q = q} m≤j (freed _ K) sc = kth-mono (λ {x} xq → ≺-trans {x} {q} {c₀} xq (≺-trans {q} {q ⊕ [ ix 1 ]} {c₀} (≺-ext q []) sc)) _ K
    ends-by m≤j (queued {c} _ _ _ K _) sc = kth-mono (λ {x} xc → ≼-≺-≺ {x} {c} {c₀} xc (≺-trans {c} {c ⊕ [ ix 1 ]} {c₀} (≺-ext c []) sc)) _ K

    -- LANES START IN ORDER: a lane before one begun by then is.
    begun-down : ∀ {h j} → h < j → Early c₀ j → ¬ ¬ Early c₀ h
    begun-down {h} {j} h<j (qj , aj , sj , (nj , stj) , sc) κ =
      let (qh , ah , nh) = nth-down (<⇒≤ h<j) nj
          qhc = ≺-trans {qh} {qj} {c₀} (nth-lt h<j nh nj) (≺-trans {qj} {sj} {c₀} (q-before stj) sc)
      in [ (λ h<m → start-by nh qhc (inj₁ h<m) κ)
         , (λ m≤h → start-by nh qhc (inj₂ (m≤h , shrink m≤h (ends-by (≤-trans m≤h (<⇒≤ h<j)) stj sc))) κ) ]′ (lt-or-ge h m)
      where
        shrink : ∀ {Q} → m ≤ h → Kth Q (Sched j) (j ∸ m) → Kth Q (Sched h) (h ∸ m)
        shrink {Q} m≤h K = strip (j ∸ h) h m≤h (subst (λ x → Kth Q (Sched x) (x ∸ m)) (sym (m∸n+n≡m (<⇒≤ h<j))) K)
