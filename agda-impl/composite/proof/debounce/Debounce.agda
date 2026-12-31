{-# OPTIONS --safe --guardedness #-}

-- `debounceTime`: each value waits for its timer or for the source to
-- complete, and the first of what comes after it decides.  So a value
-- shown was followed by nothing for the wait, or was the last.
module composite.proof.debounce.Debounce where

open import Data.List using (List; []; _∷_; [_])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _+_; _≤_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Tree using (cold; connected; map)
open import denotation.Position using (Pos; ix; sub; last; _⊕_; root; tick)
open import denotation.Events using (ofᴱ)
open import denotation.EmissionSet using (out; end; hot; InE; at-out; on-out; map-out; _≺_; _≼_; enter; ⟦_⟧; module Joining)
open import denotation.Laws.Modulus using (≺→≼; ≺-≼-≺; entered-few)
open import denotation.Laws.Shows using (few-reach)
open import denotation.Laws.Worlds using (_⊑_; ⊑-trans; ⊑-snoc⁺; ⊑-≼)
open import denotation.Laws.Worlds.Leaves using (of-idx)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.debounce.First using (first-only)
open import composite.proof.common.Merged using (module Joined; few-visible; reached; val-end)
open import composite.proof.common.Noticed using (module Notices; few-map)
open import composite.implementation.Operators using (notices; mergeMap; settle; settling; first-of; debounceTime)
open import composite.proof.merge.Pair using (tick-≼)
open import composite.proof.common.Reading using (⊑-tick)
open import composite.proof.Runs using (wait)
open import composite.proof.common.Shared using (module Shared; module Ear)
open import composite.proof.common.Shifted using (Moved; delayed; under)
open import composite.proof.common.Sides using (module Sides)
open import composite.proof.throttle.Throttle using (fires-at)
open import composite.proof.common.Transfer using (module Shift)

of-under : ∀ {X : Set} {s i} {xs : List X} {k e} → InE (ofᴱ s i xs) k e → s ⊑ k
of-under {s = s} {i} {xs} x = go (of-idx s i xs x)
  where
    go : ∀ {k} → (Σ _ λ j → i ≤ j × k ≡ s ⊕ [ ix j ]) ⊎ k ≡ s ⊕ [ last ] → s ⊑ k
    go (inj₁ (_ , _ , refl)) = ⊑-snoc⁺ s
    go (inj₂ refl)           = ⊑-snoc⁺ s

module _ {A : Set} (d : ℕ) (s : Unbatched [] A) where
  private
    each : Unbatched (Maybe A ∷ []) A
    each = mergeMap (settling (wait d)) (connected (here refl))

    module T = Shared (notices s) each
    open T using (ρ; H; P; okP; okR; good; past-under; proper)
    module N = Notices s okR
    module Lane = Joined {ρ = ρ} good (λ m → plain (settling (wait d) m)) (connected (here refl)) okP
    module EP = Ear T.law T.few-src P

    Quiet : Pos → A → Set
    Quiet T v = Σ Pos λ q → events s q (out v)
      × ((tick T ≡ tick q + suc d × (∀ {k b} → events s k (out b) → q ≺ k → tick T ≤ tick k))
        ⊎ (Σ Pos λ c → events s c end × tick c ≡ tick T × (∀ {k b} → events s k (out b) → k ≼ q)))

    same-tick : ∀ {k k′} → Moved root N.p₀ k k′ → tick k ≡ tick k′
    same-tick m = let (_ , a , b) = delayed m in trans a (sym b)

    -- The value at `w`, waiting from there.
    module Waiting {w a} (hw : H w (out (just a))) (Pw : P ≺ w) where
      wʳ L : Pos
      wʳ = w ⊕ [ sub P ]
      L = wʳ ⊕ [ ix 1 ]

      module M = Sides {ρ = ρ} good (map (settle a) (connected (here refl))) (map (λ _ → a ∷ []) (cold (wait d))) (Lane.ok-lane (EP.hears hw tt Pw))
      module E = Ear T.law T.few-src M.p₀

      U = enter (⟦ plain (first-of (wait d) a) ⟧ ρ) L

      under-w : ∀ {k} → L ⊑ k → w ⊑ k
      under-w {k} = ⊑-trans {w} {L} {k} (⊑-trans {w} {wʳ} {L} (⊑-snoc⁺ w) (⊑-snoc⁺ wʳ))

      w-p₀ : w ⊑ M.p₀
      w-p₀ = under-w (⊑-trans {L} {M.q₀} {M.p₀} (⊑-snoc⁺ L) (⊑-snoc⁺ M.q₀))
      w-p₁ : w ⊑ M.p₁
      w-p₁ = under-w (⊑-trans {L} {M.q₁} {M.p₁} (⊑-snoc⁺ L) (⊑-snoc⁺ M.q₁))

      -- Where the source shows it, and any other.
      here-at : Σ Pos λ q → Moved root N.p₀ q w × events s q (out a)
      here-at = N.from-there (N.a-value (proj₁ (proj₁ hw))) tt
      q = proj₁ here-at

      other : ∀ {k b} → events s k (out b) → Σ Pos λ k₂ → N.Source k₂ (out b) × H k₂ (out (just b)) × tick k ≡ tick k₂ × (q ≺ k → w ≺ k₂)
      other x = let (k₂ , m , y) = N.to-there x tt in
        k₂ , y , proper (N.is-told y) tt , same-tick m , proj₁ (Shift.cmp (under root N.p₀) (proj₁ (proj₂ here-at)) m)

      -- What decides comes no later than the next value.
      decides : ∀ {y₀ l} → U y₀ (out l) → (∀ {k b} → U k (out b) → y₀ ≼ k) → ∀ {k₂ b} → H k₂ (out (just b)) → w ≺ k₂ → y₀ ≼ (k₂ ⊕ [ sub M.p₀ ])
      decides {y₀} u mn {k₂} {b} hk lt gt = mn (reached (few-visible u tt) (≺→≼ {k₂ ⊕ [ sub M.p₀ ]} {y₀} gt) (M.of-left row)) gt
        where
          joined : M.p₀ ≺ k₂
          joined = let (ys , eq) = w-p₀ in subst (_≺ k₂) (sym eq) (past-under (proj₁ hw) (proj₁ hk) lt ys)

          heard : E.Hears (k₂ ⊕ [ sub M.p₀ ]) (out (just b))
          heard = E.hears hk tt joined

          row : M.S (k₂ ⊕ [ sub M.p₀ ]) (out [])
          row = map-out heard , few-reach {e = out []} (few-map (entered-few (hot H) M.p₀ tt heard))

      judge : ∀ {T y₀ l v} → U y₀ (out l) → (∀ {k b} → U k (out b) → y₀ ≼ k) → tick T ≡ tick y₀ → (∀ {z} → z ≡ l → Σ Pos λ r → InE (ofᴱ r 0 z) T (out v)) → Quiet T v
      judge {T} {y₀} {l} {v} u mn eq held = go (M.from-slot (proj₁ u))
        where
          only : ∀ {r a′} → InE (ofᴱ r 0 [ a′ ]) T (out v) → a′ ≡ v
          only at-out      = refl
          only (on-out ())

          go : M.S y₀ (out l) ⊎ M.T y₀ (out l) → Quiet T v
          go (inj₂ (map-out t , _)) = timed (only (proj₂ (held refl)))
            where
              timed : a ≡ v → Quiet T v
              timed refl = q , proj₂ (proj₂ here-at) , inj₁ (rung , later)
                where
                  rung : tick T ≡ tick q + suc d
                  rung = trans eq (trans (fires-at {ρ = ρ} d t) (cong (_+ suc d) (trans (⊑-tick w-p₁) (sym (same-tick (proj₁ (proj₂ here-at)))))))

                  later : ∀ {k b} → events s k (out b) → q ≺ k → tick T ≤ tick k
                  later {k} x lt = let (k₂ , _ , hk , ek , f) = other x in
                    subst₂ _≤_ (sym eq) (trans (⊑-tick (⊑-snoc⁺ k₂)) (sym ek)) (tick-≼ {y₀} {k₂ ⊕ [ sub M.p₀ ]} (decides u mn hk (f lt)))
          go (inj₁ (map-out {a = m} h , _)) = told m h (held refl)
            where
              told : ∀ m → E.Hears y₀ (out m) → (Σ Pos λ r → InE (ofᴱ r 0 (settle a m)) T (out v)) → Quiet T v
              told (just _) _ (_ , ())
              told nothing  h (_ , i) = over (only i) (E.heard-of h)
                where
                  over : a ≡ v → (Σ Pos λ q′ → H q′ (out nothing) × M.p₀ ≺ q′ × y₀ ≡ q′ ⊕ [ sub M.p₀ ]) → Quiet T v
                  over refl (q′ , h′ , _ , at) = done (N.a-completion (proj₁ (proj₁ h′)))
                    where
                      done : (Σ Pos λ c → N.Source c end × c ≺ q′ × tick q′ ≡ tick c) → Quiet T v
                      done (c , y , lt , ec) = let (c₀ , mc , yc) = N.from-there y tt in
                        q , proj₂ (proj₂ here-at) , inj₂ (c₀ , yc , trans (same-tick mc) (sym (trans eq (trans (cong tick at) (trans (⊑-tick (⊑-snoc⁺ q′)) ec)))) , λ x lt′ → none (other x) lt′)
                        where
                          none : ∀ {k b} → (Σ Pos λ k₂ → N.Source k₂ (out b) × H k₂ (out (just b)) × tick k ≡ tick k₂ × (q ≺ k → w ≺ k₂)) → q ≺ k → _
                          none (k₂ , yk , hk , _ , f) lt′ = decides u mn hk (f lt′) (subst ((k₂ ⊕ [ sub M.p₀ ]) ≺_) (sym at) under-q′)
                            where
                              k₂-q′ : k₂ ≺ q′
                              k₂-q′ = ≺-≼-≺ {k₂} {c} {q′} (val-end N.source-inv yk y) (≺→≼ {c} {q′} lt)

                              under-q′ : (k₂ ⊕ [ sub M.p₀ ]) ≺ (q′ ⊕ [ sub M.p₀ ])
                              under-q′ = ≺-≼-≺ {k₂ ⊕ [ sub M.p₀ ]} {q′} {q′ ⊕ [ sub M.p₀ ]} (past-under (proj₁ hk) (proj₁ h′) k₂-q′ _) (⊑-≼ {q′} {q′ ⊕ [ sub M.p₀ ]} (⊑-snoc⁺ q′))

      shown : ∀ {T v} → enter (⟦ plain (settling (wait d) (just a)) ⟧ ρ) L T (out v) → Quiet T v
      shown (Joining.run () _ , _)
      shown {T} (Joining.lane {q = z} {a = l} x _ ((i , _) , _) _ _ , _) = go (first-only (first-of (wait d) a) x)
        where
          go : (Σ Pos λ y₀ → U y₀ (out l) × (∀ {k b} → U k (out b) → y₀ ≼ k) × y₀ ⊑ z) → Quiet T _
          go (y₀ , u , mn , le) = judge u mn (⊑-tick (⊑-trans {y₀} {z} {T} le (⊑-trans {z} {z ⊕ [ ix 1 ]} {T} (⊑-snoc⁺ z) (of-under i)))) λ { refl → _ , i }

  -- Shown once the source is silent for the wait, or as it completes.
  debounce-silence : ∀ {T v} → events (debounceTime (wait d) s) T (out v)
    → Σ Pos λ q → events s q (out v)
        × ((tick T ≡ tick q + suc d × (∀ {k b} → events s k (out b) → q ≺ k → tick T ≤ tick k))
          ⊎ (Σ Pos λ c → events s c end × tick c ≡ tick T × (∀ {k b} → events s k (out b) → k ≼ q)))
  debounce-silence {T} {v} (x , _) = go (proj₁ (T.of-body x tt))
    where
      go : Lane.JoinT T (out v) → Quiet T v
      go (Joining.run () _)
      go (Joining.lane {a = m} x _ (y , _) _ _) = by m (EP.heard-of x) y
        where
          by : ∀ m {w′} → (Σ Pos λ w → H w (out m) × P ≺ w × w′ ≡ w ⊕ [ sub P ]) → enter (⟦ plain (settling (wait d) m) ⟧ ρ) (w′ ⊕ [ ix 1 ]) T (out v) → Quiet T v
          by nothing  _ (() , _)
          by (just a) (w , hw , Pw , refl) y = Waiting.shown hw Pw y
