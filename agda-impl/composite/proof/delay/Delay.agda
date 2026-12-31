{-# OPTIONS --safe --guardedness #-}

-- A SOURCE, DELAYED.  Each value starts a timer of its own, and the
-- timer shows the value.  Every timer is as long, so they fire in the
-- order they were started: a run of the delay is a run of the source,
-- each value later by the wait.
module composite.proof.delay.Delay where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (map-∘)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.Nat using (ℕ; suc; _+_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m<m+n; +-monoˡ-<; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Tree using (cold; map)
open import denotation.Events using (Events; start; <ᵖ-▸; <ᵖ-apart)
open import denotation.Position using (Pos; ix; last; root; tick; isLt; Root; fired; _▸_; _⊕_)
open import denotation.Simultaneity using (effect-tick; isLt-lt; lexi-l; later-tick; same-tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; InE; at-out; at-skip; at-end; on-out; on-skip;
  MapT; map-out; map-skip; map-pin; map-end; _≺_; _≼_; Few; Ended; LaneOf; enter; ⟦_⟧; module Joining)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≺-irrefl; ≺-absurd; ≺→≼; ≺-≼-≺; ≺-trans; ≺-ext; ≼-refl; ≼-split; ≼-or-≻)
open import denotation.Laws.Worlds using (InvAt; timer-after; ⊕-assoc; ⊕-identityʳ)
open import denotation.Read using (Run; []; _∷_; Visible)
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import composite.proof.common.Ticks using (tick-≺)
open import sobs.proof.common.Layers using (inv-at; seen-at; run-row)
open import library.Stamps using (Met; Ends; values)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; Fixed; fixedˢ; plain)
open import composite.proof.common.Chain using (ends-snoc; Over; over-fun)
open import composite.proof.common.Living using (live-merged; few-by-tick)
open import composite.proof.common.Merged using (module Merged; val-end; reached; few-visible; listed)
open import composite.implementation.Operators using (delay)
open import composite.proof.common.Reading using (closed; read-off; Match; Read; []; keep; drop; at-root)
open import composite.proof.Runs using (timed; Finishes; Live; wait)
open import composite.proof.flatMap.Turns using (finished; values-timed)

------------------------------------------------------------------------
-- One timer

module _ (d : ℕ) where

  -- The timer a subscription at `p` creates.
  timer : Pos → Root
  timer p = fired (tick p + suc d) (p ⊕ [ last ])

  source : Unbatched [] ⊤
  source = cold (wait d)

  one-shot : ∀ {A : Set} → A → Unbatched [] A
  one-shot a = map (λ _ → a) source

  -- What it shows.
  data Shot {A : Set} (p : Pos) (a : A) : Pos → Ev A → Set where
    fires : Shot p a (timer p ▸ ix 0) (out a)
    rests : Shot p a (timer p ▸ ix 1) skip
    stops : Shot p a (timer p ▸ last) end

  shot-rows : Pos → List Pos
  shot-rows p = (timer p ▸ ix 0) ∷ (timer p ▸ ix 1) ∷ (timer p ▸ last) ∷ []

  shot-in : ∀ {A : Set} {p k} {a : A} {e} → Shot p a k e → k ∈ shot-rows p
  shot-in fires = here refl
  shot-in rests = there (here refl)
  shot-in stops = there (there (here refl))

  shot : ∀ {A : Set} {p k} {a : A} {e} → enter (⟦ plain (one-shot a) ⟧ []) p k e → Shot p a k e
  shot (map-out (at-out , _) , _)                       = fires
  shot (map-out (on-out (on-skip ()) , _) , _)
  shot (map-skip (on-out at-skip , _) , _)              = rests
  shot (map-skip (on-out (on-skip ()) , _) , _)
  shot (map-pin (on-out (on-skip ()) , _) , _)
  shot (map-end (on-out (on-skip at-end) , _) , _)      = stops

  private
    leaf : Pos → Events ⊤
    leaf p = go (wait d)
      where
        go : Fixed ⊤ → Events ⊤
        go (fixedˢ m) = start p m

    leaf-in : ∀ {p k e} → InE (leaf p) k e → k ∈ shot-rows p
    leaf-in at-out                    = here refl
    leaf-in (on-out at-skip)          = there (here refl)
    leaf-in (on-out (on-skip at-end)) = there (there (here refl))

    cold-in : ∀ {p k e} → InE (leaf p) k e → enter (⟦ plain source ⟧ []) p k e
    cold-in {p} x = x , shot-rows p , λ y _ _ → leaf-in y

    all-in : ∀ {A : Set} {p k} {a : A} {e} → MapT (λ _ → a) (enter (⟦ plain source ⟧ []) p) k e → k ∈ shot-rows p
    all-in (map-out x)  = leaf-in (proj₁ x)
    all-in (map-skip x) = leaf-in (proj₁ x)
    all-in (map-pin x)  = leaf-in (proj₁ x)
    all-in (map-end x)  = leaf-in (proj₁ x)

  shoots : ∀ {A : Set} {p k} {a : A} {e} → Shot p a k e → enter (⟦ plain (one-shot a) ⟧ []) p k e
  shoots {p = p} fires = map-out (cold-in at-out) , shot-rows p , λ y _ _ → all-in y
  shoots {p = p} rests = map-skip (cold-in (on-out at-skip)) , shot-rows p , λ y _ _ → all-in y
  shoots {p = p} stops = map-end (cold-in (on-out (on-skip at-end))) , shot-rows p , λ y _ _ → all-in y

  live-shot : ∀ {A : Set} (a : A) → Live (one-shot a)
  live-shot a _ = shot-rows root , λ x _ → shot-in (shot {p = root} x)

  ----------------------------------------------------------------------
  -- The timers of two positions fire in the positions' order

  -- The timer a value at `q` starts.
  after : Pos → Root
  after q = timer (q ⊕ [ ix 1 ])

  after-tick : ∀ q l → tick (after q ▸ l) ≡ tick q + suc d
  after-tick q _ = cong (_+ suc d) (effect-tick q [ ix 1 ])

  in-turn : ∀ {q r l} → q ≺ r → (∀ x xs → r ≡ q ⊕ (x ∷ xs) → ⊥) → (after q ▸ l) ≺ (after r ▸ l)
  in-turn {q} {r} {l} lt apart = go (m≤n⇒m<n∨m≡n (tick-≺ {q} {r} lt))
    where
      eq = effect-tick q [ ix 1 ]
      er = effect-tick r [ ix 1 ]

      creators : ((q ⊕ [ ix 1 ]) ⊕ [ last ]) ≺ ((r ⊕ [ ix 1 ]) ⊕ [ last ])
      creators = subst₂ _≺_ (sym (⊕-assoc q [ ix 1 ] [ last ])) (sym (⊕-assoc r [ ix 1 ] [ last ]))
        (≺-trans {q ⊕ (ix 1 ∷ last ∷ [])} {r} {r ⊕ (ix 1 ∷ last ∷ [])}
          (Equivalence.from T-≡ (<ᵖ-apart q r (ix 1 ∷ last ∷ []) (Equivalence.to T-≡ lt) λ { [] e → ≺-irrefl {q} (subst (q ≺_) (trans e (⊕-identityʳ q)) lt) ; (x ∷ xs) e → apart x xs e }))
          (≺-ext r (last ∷ [])))

      go : tick q < tick r ⊎ tick q ≡ tick r → (after q ▸ l) ≺ (after r ▸ l)
      go (inj₁ h) = Equivalence.from T-≡ (cong isLt (lexi-l (isLt-lt (later-tick ((q ⊕ [ ix 1 ]) ⊕ [ last ]) ((r ⊕ [ ix 1 ]) ⊕ [ last ]) l l (+-monoˡ-< (suc d) (subst₂ _<_ (sym eq) (sym er) h))))))
      go (inj₂ h) = subst (λ t → (after q ▸ l) ≺ (fired (t + suc d) ((r ⊕ [ ix 1 ]) ⊕ [ last ]) ▸ l)) (trans eq (trans h (sym er)))
        (Equivalence.from T-≡ (cong isLt (lexi-l (isLt-lt (same-tick (tick (q ⊕ [ ix 1 ]) + suc d) {(q ⊕ [ ix 1 ]) ⊕ [ last ]} {(r ⊕ [ ix 1 ]) ⊕ [ last ]} l l (Equivalence.to T-≡ creators))))))

  ----------------------------------------------------------------------
  -- The delay

  module _ {A : Set} (s : Unbatched [] A) where
    private
      module M = Merged one-shot s at-root
      open M using (o; JoinT)

      X : EmissionSet A
      X = events (delay (wait d) s)

      mono : ∀ {q r e e′ l} → o q e → o r e′ → q ≺ r → (after q ▸ l) ≺ (after r ▸ l)
      mono {q} {r} {e′ = e′} {l} x y lt = in-turn {q} {r} {l} lt λ _ _ eq → InvAt.flat M.io x (subst (λ z → o z e′) eq y)

      from-value : ∀ {k b} → JoinT k (out b) → Σ Pos λ q → k ≡ after q ▸ ix 0 × o q (out b)
      from-value (Joining.lane {q = q} x _ l _ _) with shot {p = q ⊕ [ ix 1 ]} (proj₁ l)
      ... | fires = q , refl , x
      from-value (Joining.run () _)

      to-value : ∀ {q b} → o q (out b) → JoinT (after q ▸ ix 0) (out b)
      to-value x = Joining.lane x tt (M.past x (shoots {p = _ ⊕ [ ix 1 ]} fires)) (λ ()) tt

      s-first : ∀ {k c a} → o k (out a) → o c end → k ≺ c
      s-first = val-end M.io
      x-first : ∀ {k c a} → X k (out a) → X c end → k ≺ c
      x-first = val-end (inv-at (plain (delay (wait d) s)))

      -- Past the merge's end, every timer has fired.
      by-end : ∀ {q a k} → o q (out a) → Ended o k → JoinT k end → (after q ▸ ix 0) ≺ k
      by-end {q} {a} {k} x (c , y , le) z = rung (proj₂ (M.end-done z) x tt (≺-≼-≺ {q} {c} {k} (s-first x y) le) (λ ()))
        where
          rung : Ended (LaneOf M.F q a) k → (after q ▸ ix 0) ≺ k
          rung (e , (l , _) , le′) with shot {p = q ⊕ [ ix 1 ]} l
          ... | stops = ≺-≼-≺ {after q ▸ ix 0} {after q ▸ last} {k} (Equivalence.from T-≡ (<ᵖ-▸ (after q) {ix 0} {last} refl)) le′

      data At : Pos → Pos → Set where
        value : ∀ {q a} → o q (out a) → At (after q ▸ ix 0) q
        ends  : ∀ {k c} → X k end → o c end → At k c

      fwd : ∀ {k e e′} → X k e → Visible e → just e ≡ just e′ → Σ Pos λ q → At k q × o q e′ × Visible e′
      fwd {e = out a} x _ refl = go (from-value (proj₁ x))
        where
          go : ∀ {k} → (Σ Pos λ q → k ≡ after q ▸ ix 0 × o q (out a)) → Σ Pos λ q → At k q × o q (out a) × Visible (out a)
          go (q , refl , y) = q , value y , y , tt
      fwd {e = end} x _ refl = let (c , y , _) = proj₁ (M.end-done (proj₁ x)) in c , ends x y , y , tt
      fwd {e = skip} _ ()
      fwd {e = pin _} _ ()

      bwd : ∀ {k q e e′ q′ f} → X k e → Visible e → just e ≡ just e′ → At k q → o q′ f → Visible f → q′ ≺ q
          → Σ Pos λ k′ → Σ (Ev A) λ f′ → At k′ q′ × X k′ f′ × Visible f′ × just f′ ≡ just f
      bwd {k} {q′ = q′} {f = out b} x vi _ at y _ lt = after q′ ▸ ix 0 , out b , value y , reached (few-visible x vi) (≺→≼ {after q′ ▸ ix 0} {k} (before at lt)) (to-value y) , tt , refl
        where
          before : ∀ {k q} → At k q → q′ ≺ q → (after q′ ▸ ix 0) ≺ k
          before (value z) h  = mono {l = ix 0} y z h
          before (ends z _) _ = by-end y (proj₁ (M.end-done (proj₁ z))) (proj₁ z)
      bwd {q = q} {q′ = q′} {f = end} _ _ _ (value y) z _ lt  = ⊥-elim (≺-absurd {q′} {q} lt (s-first y z))
      bwd {q = q} {q′ = q′} {f = end} _ _ _ (ends _ y) z _ lt = ⊥-elim (≺-irrefl {q′} (subst (q′ ≺_) (end-uniq M.io y z) lt))
      bwd {f = skip} _ _ _ _ _ ()
      bwd {f = pin _} _ _ _ _ _ ()

      back : ∀ {q r a b} → o q (out a) → o r (out b) → (after q ▸ ix 0) ≺ (after r ▸ ix 0) → q ≺ r
      back {q} {r} x y lt = pick (≼-or-≻ q r)
        where
          pick : q ≼ r ⊎ r ≺ q → q ≺ r
          pick (inj₂ gt) = ⊥-elim (≺-absurd {after q ▸ ix 0} {after r ▸ ix 0} lt (mono {l = ix 0} y x gt))
          pick (inj₁ le) with ≼-split {q} {r} le
          ... | inj₁ h    = h
          ... | inj₂ refl = ⊥-elim (≺-irrefl {after q ▸ ix 0} lt)

      ord : ∀ {k q l r} → At k q → At l r → (k ≺ l → q ≺ r) × (q ≺ r → k ≺ l)
      ord (value x) (value y) = back x y , mono {l = ix 0} x y
      ord (value x) (ends z w) = (λ _ → s-first x w) , (λ _ → by-end x (proj₁ (M.end-done (proj₁ z))) (proj₁ z))
      ord {k} {q} {l} {r} (ends z w) (value x) =
        (λ lt → ⊥-elim (≺-absurd {k} {l} lt (by-end x (proj₁ (M.end-done (proj₁ z))) (proj₁ z)))) , (λ lt → ⊥-elim (≺-absurd {q} {r} lt (s-first x w)))
      ord {k} {q} (ends z w) (ends z′ w′) =
          (λ lt → ⊥-elim (≺-irrefl {k} (subst (k ≺_) (end-uniq (inv-at (plain (delay (wait d) s))) z′ z) lt)))
        , (λ lt → ⊥-elim (≺-irrefl {q} (subst (q ≺_) (end-uniq M.io w′ w) lt)))

      matched : Match just At X (events s)
      matched = record { fwd = fwd ; bwd = bwd ; ord = ord }

      told : ∀ {c c′ rs rs′} → Run X c rs → Run (events s) c′ rs′ → Read just At rs rs′ → timed rs ≡ L.map (λ r → proj₁ r + suc d , proj₂ r) (timed rs′)
      told [] [] [] = refl
      told (_∷_ {e = out a} ((x , _) , _) run) (_ ∷ run′) (keep (value {q} _) refl r) = cong₂ (λ t us → (t , a) ∷ us) (after-tick q (ix 0)) (told run run′ r)
      told (_∷_ {q = k} {e = out a} ((x , _) , _) run) (_ ∷ run′) (keep (ends z _) refl r) = ⊥-elim (≺-irrefl {k} (x-first (proj₁ x) z))
      told (_∷_ {e = end} _ run) (_ ∷ run′) (keep _ refl r) = told run run′ r
      told (_∷_ {e = skip} (_ , () , _) _)
      told (_∷_ {e = pin _} (_ , () , _) _)
      told _ _ (drop () _)

      ended : ∀ {rs rs′ : List (Pos × Ev A)} → Read just At rs rs′ → Ends rs → Ends rs′
      ended (keep _ refl _) (here refl) = here refl
      ended (keep _ _ r)    (there i)   = there (ended r i)
      ended (drop () _)     _

    delay-shifts : ∀ {rs} → Met X rs
      → Σ _ λ rs′ → Met (events s) rs′ × timed rs ≡ L.map (λ r → proj₁ r + suc d , proj₂ r) (timed rs′) × (Ends rs → Ends rs′)
    delay-shifts {rs} m = go (read-off (closed (delay (wait d) s)) (closed s) matched m)
      where
        go : (Σ _ λ rs′ → Met (events s) rs′ × Read just At rs rs′)
           → Σ _ λ rs′ → Met (events s) rs′ × timed rs ≡ L.map (λ r → proj₁ r + suc d , proj₂ r) (timed rs′) × (Ends rs → Ends rs′)
        go (rs′ , m′ , r) = rs′ , m′ , told m m′ r , ended r

    delay-finishes : ∀ {vs} → Live s → Finishes s vs → Finishes (delay (wait d) s) vs
    delay-finishes {vs} lv fin = from-source (finished s fin)
      where
        few : ∀ {c} → o c end → ∀ v → Few JoinT v
        few {c} y = few-by-tick one-shot s at-root (live-merged one-shot s at-root lv (λ {_} {a} _ → live-shot a) (proj₁ (listed s at-root y)) (proj₂ (listed s at-root y)))

        -- The timer the source's end would start is past every other.
        done : ∀ {c} → o c end → M.Done (after c ▸ last)
        done {c} y = (c , y , ≺→≼ {c} {after c ▸ last} c-first) , λ {q} x _ _ _ →
            after q ▸ last , M.past x (shoots {p = q ⊕ [ ix 1 ]} stops) , ≺→≼ {after q ▸ last} {after c ▸ last} (mono {l = last} x y (s-first x y))
          where
            c-first : c ≺ (after c ▸ last)
            c-first = ≺-trans {c} {(c ⊕ [ ix 1 ]) ⊕ [ last ]} {after c ▸ last}
              (subst (c ≺_) (sym (⊕-assoc c [ ix 1 ] [ last ])) (≺-ext c (last ∷ [])))
              (timer-after ((c ⊕ [ ix 1 ]) ⊕ [ last ]) last (subst (_< tick (c ⊕ [ ix 1 ]) + suc d) (sym (effect-tick (c ⊕ [ ix 1 ]) [ last ])) (m<m+n (tick (c ⊕ [ ix 1 ])) (s≤s z≤n))))

        from-source : (Σ _ λ ws → Σ ℕ λ t → Over s ws t × L.map proj₂ ws ≡ vs) → Finishes (delay (wait d) s) vs
        from-source (ws , t , (xs , c , m , eq , et) , ev) = shown (M.finished (done y))
          where
            y : o c end
            y = proj₁ (run-row m (∈-++⁺ʳ xs (here refl)))

            read : ∀ {rs} → Met X rs → Ends rs → (Σ _ λ rs′ → Met (events s) rs′ × timed rs ≡ L.map (λ r → proj₁ r + suc d , proj₂ r) (timed rs′) × (Ends rs → Ends rs′))
                 → Finishes (delay (wait d) s) vs
            read {rs} mr en (rs′ , m′ , eqt , e) = rs , mr , en , values-of (finished s (rs′ , m′ , e en , refl))
              where
                later-values : ∀ (us : List (ℕ × A)) → L.map proj₂ (L.map (λ r → proj₁ r + suc d , proj₂ r) us) ≡ L.map proj₂ us
                later-values us = sym (map-∘ us)

                values-of : (Σ _ λ ws′ → Σ ℕ λ t′ → Over s ws′ t′ × L.map proj₂ ws′ ≡ values rs′) → values rs ≡ vs
                values-of (ws′ , t′ , ov , ev′) = trans (values-timed rs) (trans (cong (L.map proj₂) eqt) (trans (later-values (timed rs′)) (trans (sym (values-timed rs′))
                  (trans (sym ev′) (trans (cong (L.map proj₂) (proj₁ (over-fun s ov (xs , c , m , eq , et)))) ev)))))

            shown : Ended JoinT (after c ▸ last) → Finishes (delay (wait d) s) vs
            shown (c* , z , _) = go (reach (plain (delay (wait d) s)) (simulated (plain (delay (wait d) s))) [] (seen-at (plain (delay (wait d) s)) (reached (few y c*) (≼-refl {c*}) z) tt) tt tt)
              where
                go : (Σ _ λ ys → Met X (ys ++ [ (c* , end) ])) → Finishes (delay (wait d) s) vs
                go (ys , mr) = read mr (ends-snoc ys) (delay-shifts mr)
