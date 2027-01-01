{-# OPTIONS --safe --guardedness #-}

-- `repeat(n)` IS THE SOURCE CONCATENATED WITH ITSELF, whatever the source
-- does.  Both run it to its end so many times and then once more so far;
-- the one counts from the first subscription, the other from the last
-- end, and what a run already over hides is the same either way.
module composite.proof.repeat.Repeat where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_]; replicate; foldr)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; ∷-injective; ∷ʳ-injective)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _+_; _<?_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ; ≤-trans; n≤0⇒n≡0; ≮⇒≥; m≤n+m)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Tree using (of; empty)
open import denotation.Position using (Pos; tick)
open import denotation.EmissionSet using (EmissionSet; out; end)
open import denotation.Read using (Run; []; _∷_)
open import library.Layers using (run-row)
open import library.Stamps using (Met; Ends)
open import library.Programs using (events; Unbatched)
open import library.SameList using (Over; over-fun; later; end-last; ends-snoc)
open import composite.proof.common.Now using (now-≈; now-of; now-empty; now-concat; module Now)
open import composite.proof.common.Onto using (unsnoc)
open import composite.implementation.Operators using (concatᵒ; repeat)
open import library.Runs using (heard; timed; _⊑_; _≈_)
open import library.ClearOf using (Spent; Clear)
open import composite.proof.repeat.Spent using (module Lanes)
open import library.KeptLists using (Kept; []; _∷_; nonempty)
open import composite.proof.repeat.Strung using (module Strung)
open import library.KeptRows using (saying; told-open; heard-timed; same-open; timed-snoc; same-over; later-++; later-chain;
  kept-later; kept-earlier)

-- A run still open ends with the last value told.
last-open : ∀ {A : Set} {t : EmissionSet A} {rs xs u b} → Run t nothing rs → ¬ Ends rs → timed rs ≡ xs ∷ʳ (u , b)
          → Σ _ λ zs → Σ Pos λ k → rs ≡ zs ∷ʳ (k , out b) × tick k ≡ u
last-open {rs = rs} {xs} m n eq = go (unsnoc _ rs (trans (told-open m n) (trans (cong saying eq) (map-++ _ xs _))))
  where
    go : (Σ _ λ zs → Σ _ λ z → rs ≡ zs ∷ʳ z × _ × (tick (proj₁ z) , proj₂ z) ≡ _) → Σ _ λ zs → Σ Pos λ k → rs ≡ zs ∷ʳ (k , out _) × tick k ≡ _
    go (zs , (k , _) , eq , _ , refl) = zs , k , eq , refl

-- A run to one event is told by another program's run to the same.
carry : ∀ {A} (s t : Unbatched [] A) → s ⊑ t → ∀ r {k e} → Met (events s) (r ++ [ (k , e) ])
      → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
carry s t le r {k} {e} m = go (le m)
  where
    go : (Σ _ λ rs → Met (events t) rs × heard (r ++ [ (k , e) ]) ≡ heard rs) → Σ _ λ r′ → Σ Pos λ k′ → _
    go (rs , m′ , eq) = split (unsnoc _ rs (trans (sym eq) (map-++ _ r [ (k , e) ]))) m′ eq
      where
        split : (Σ _ λ zs → Σ _ λ z → rs ≡ zs ∷ʳ z × _ × (tick (proj₁ z) , proj₂ z) ≡ (tick k , e)) → Met (events t) rs → heard (r ++ [ (k , e) ]) ≡ heard rs
              → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
        split (zs , (k′ , _) , refl , _ , same) m′ eq = as (cong proj₁ same) (cong proj₂ same) m′ eq
          where
            as : ∀ {e′} → tick k′ ≡ tick k → e′ ≡ e → Met (events t) (zs ++ [ (k′ , e′) ]) → heard (r ++ [ (k , e) ]) ≡ heard (zs ++ [ (k′ , e′) ])
               → Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , e) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , e) ]) ≡ timed (r ++ [ (k , e) ])
            as at refl m′ eq = zs , k′ , m′ , at , heard-timed (zs ++ [ (k′ , e) ]) (r ++ [ (k , e) ]) (sym eq)

over-⊑ : ∀ {A} (s t : Unbatched [] A) → s ⊑ t → ∀ {vs d} → Over s vs d → Over t vs d
over-⊑ s t le (xs , c , m , told , at) = let (ys , c′ , m′ , at′ , told′) = carry s t le xs m in ys , c′ , m′ , trans told′ told , trans at′ at

------------------------------------------------------------------------
-- Once more

module Once {A : Set} (times : ℕ) (s t : Unbatched [] A) (same : repeat times s ≈ t) (now : ∀ {vs} → Over t vs 0 → Spent t) where
  private
    g : Bool → Unbatched [] A
    g b = if b then s else t

    ts = replicate times tt

    module R = Strung (λ _ → s) (tt ∷ ts)
    module E = Strung (λ _ → s) ts
    module D = Strung g (true ∷ false ∷ [])

    whole = repeat (suc times) s
    chain = concatᵒ s t

    at-end : ∀ d {vs u} → Over t vs u → Clear t (d + u) (d + u)
    at-end d {u = u} ov = side (0 <? d + u)
      where
        side : Dec (0 < d + u) → Clear t (d + u) (d + u)
        side (yes pos) = inj₂ (pos , refl)
        side (no ge)   = inj₁ (now (subst (Over t _) (n≤0⇒n≡0 (≤-trans (m≤n+m u d) (≮⇒≥ ge))) ov))

    alike : ∀ {vs d} → Over s vs d → ∀ {ws e} → Over s ws e → e ≡ d
    alike ov ov′ = proj₂ (over-fun s ov′ ov)

    -- A run to the end, told by the other's.
    ended : ∀ (p q : Unbatched [] A) {ys k bs u} → Met (events p) (ys ++ [ (k , end) ]) → timed (ys ++ [ (k , end) ]) ≡ bs → tick k ≡ u → Over q bs u
          → Σ _ λ rs′ → Met (events q) rs′ × heard (ys ++ [ (k , end) ]) ≡ heard rs′
    ended p q {ys} m told at (zs , l , m′ , told′ , at′) = zs ++ [ (l , end) ] , m′ , same-over ys zs m m′ (trans told (sym told′)) (trans at (sym at′))

  ------------------------------------------------------------------------
  -- Counted from the first subscription, then from the last end

  module _ {rs} (m : Met (events whole) rs) where
    private
      Goal : Set
      Goal = Σ _ λ rs′ → Met (events chain) rs′ × heard rs ≡ heard rs′

      both : ∀ {vs d bs u} → Over s vs d → Clear s d u → Kept (λ _ → s) u d ts bs u → Over chain (later 0 vs ++ bs) u
      both {vs} {d} {bs} {u} ov cl ps = go (kept-earlier 0 (alike ov) (subst (λ v → Kept (λ _ → s) u v ts bs u) (sym (+-identityʳ d)) ps))
        where
          go : (Σ _ λ bs′ → Σ ℕ λ u′ → bs ≡ later d bs′ × u ≡ d + u′ × (∀ {K′} → u ≡ d + K′ → Kept (λ _ → s) K′ 0 ts bs′ u′)) → Over chain (later 0 vs ++ bs) u
          go (bs′ , u′ , refl , refl , ks) = D.to-whole (subst (λ z → Kept g (d + u′) 0 (true ∷ false ∷ []) (later 0 vs ++ z) (d + u′)) (++-identityʳ (later d bs′))
            ((ov , cl) ∷ ((rest , at-end d rest) ∷ [])))
            where
              rest : Over t bs′ u′
              rest = over-⊑ (repeat times s) t (proj₁ same) (E.to-whole (ks refl))

      open-first : ¬ Ends rs → (∀ {r k₀ b} → Met (events s) (r ++ [ (k₀ , out b) ]) → timed rs ≡ later 0 (timed (r ++ [ (k₀ , out b) ])) → Goal)
      open-first n {r} mr told = let (rs′ , m′ , n′ , told′) = D.to-within {as = []} {true} {false ∷ []} {r = r} refl mr [] in rs′ , m′ , same-open m n m′ n′ (trans told (sym told′))

      open-later : ∀ {as a zs vs d bs u r k₀ b} → ¬ Ends rs → ts ≡ as ++ a ∷ zs → Over s vs d → Clear s d (u + tick k₀) → Kept (λ _ → s) (u + tick k₀) d as bs u
                 → Met (events s) (r ++ [ (k₀ , out b) ]) → timed rs ≡ (later 0 vs ++ bs) ++ later u (timed (r ++ [ (k₀ , out b) ])) → Goal
      open-later {as} {a} {zs} {vs} {d} {bs} {u} {r} {k₀} {b} n eq ov cl ps mr told =
        go (kept-earlier 0 (alike ov) (subst (λ v → Kept (λ _ → s) (u + tick k₀) v as bs u) (sym (+-identityʳ d)) ps))
        where
          own = timed (r ++ [ (k₀ , out b) ])

          go : (Σ _ λ bs′ → Σ ℕ λ u′ → bs ≡ later d bs′ × u ≡ d + u′ × (∀ {K′} → u + tick k₀ ≡ d + K′ → Kept (λ _ → s) K′ 0 as bs′ u′)) → Goal
          go (bs′ , u′ , refl , refl , ks) = begun (E.to-within {as = as} {a} {zs} {r = r} eq mr (ks (+-assoc d u′ (tick k₀))))
            where
              begun : (Σ _ λ zs → Met (events (repeat times s)) zs × ¬ Ends zs × timed zs ≡ bs′ ++ later u′ own) → Goal
              begun (zs , mz , nz , tz) = cut (last-open mz nz (trans tz (trans (cong (λ l → bs′ ++ later u′ l) (timed-snoc r))
                (trans (cong (bs′ ++_) (later-++ u′ (timed r) _)) (sym (++-assoc bs′ (later u′ (timed r)) _))))))
                where
                  cut : (Σ _ λ ys → Σ Pos λ k → zs ≡ ys ∷ʳ (k , out b) × tick k ≡ u′ + tick k₀) → Goal
                  cut (ys , k , refl , at) = shown (carry (repeat times s) t (proj₁ same) ys mz)
                    where
                      shown : (Σ _ λ r′ → Σ Pos λ k′ → Met (events t) (r′ ++ [ (k′ , out b) ]) × tick k′ ≡ tick k × timed (r′ ++ [ (k′ , out b) ]) ≡ timed (ys ++ [ (k , out b) ])) → Goal
                      shown (r′ , k′ , m′ , at′ , same-told) = close (D.to-within {as = true ∷ []} {false} {[]} {r = r′} refl m′
                        ((ov , subst (Clear s d) (trans (+-assoc d u′ (tick k₀)) (cong (d +_) (sym (trans at′ at)))) cl) ∷ []))
                        where
                          close : (Σ _ λ rs′ → Met (events chain) rs′ × ¬ Ends rs′ × timed rs′ ≡ (later 0 vs ++ []) ++ later d (timed (r′ ++ [ (k′ , out b) ]))) → Goal
                          close (rs′ , mc , nc , tc) = rs′ , mc , same-open m n mc nc (trans told (sym (trans tc
                            (trans (cong₂ (λ l z → l ++ later d z) (++-identityʳ (later 0 vs)) (trans same-told tz))
                              (trans (cong (later 0 vs ++_) (later-chain d u′ bs′ own)) (sym (++-assoc (later 0 vs) (later d bs′) _)))))))

      apart : ∀ as {a zs} → tt ∷ ts ≡ as ++ a ∷ zs → ∀ {bs u r k₀ b} → ¬ Ends rs → Met (events s) (r ++ [ (k₀ , out b) ]) → Kept (λ _ → s) (u + tick k₀) 0 as bs u
            → timed rs ≡ bs ++ later u (timed (r ++ [ (k₀ , out b) ])) → Goal
      apart []       eq n mr []               told = open-first n mr told
      apart (_ ∷ as) eq n mr ((ov , cl) ∷ ps) told = open-later n (proj₂ (∷-injective eq)) ov cl ps mr told

    forward : Goal
    forward = go (R.read m)
      where
        go : R.Reading rs → Goal
        go (R.none refl)                         = [] , [] , refl
        go (R.within {as} eq n mr ks told)       = apart as eq n mr ks told
        go (R.whole refl ((ov , cl) ∷ ps) told at) = ended whole chain m told at (both ov cl ps)

  ------------------------------------------------------------------------
  -- And back

  module _ {rs} (m : Met (events chain) rs) where
    private
      Goal : Set
      Goal = Σ _ λ rs′ → Met (events whole) rs′ × heard rs ≡ heard rs′

      both : ∀ {vs d ws e} → Over s vs d → Clear s d (d + e) → Over t ws e → Over whole (later 0 vs ++ later d ws) (d + e)
      both {vs} {d} {ws} {e} ov cl rest = R.to-whole ((ov , cl) ∷
        subst (λ v → Kept (λ _ → s) (d + e) v ts (later d ws) (d + e)) (+-identityʳ d) (kept-later d (E.whole-kept (over-⊑ t (repeat times s) (proj₂ same) rest))))

      open-later : ∀ {vs d r k₀ b} → ¬ Ends rs → Over s vs d → Clear s d (d + tick k₀) → Met (events t) (r ++ [ (k₀ , out b) ])
                 → timed rs ≡ (later 0 vs ++ []) ++ later d (timed (r ++ [ (k₀ , out b) ])) → Goal
      open-later {vs} {d} {r} {k₀} {b} n ov cl mr told = begun (carry t (repeat times s) (proj₂ same) r mr)
        where
          own = timed (r ++ [ (k₀ , out b) ])

          begun : (Σ _ λ r′ → Σ Pos λ k′ → Met (events (repeat times s)) (r′ ++ [ (k′ , out b) ]) × tick k′ ≡ tick k₀ × timed (r′ ++ [ (k′ , out b) ]) ≡ own) → Goal
          begun (r′ , k′ , m′ , at′ , same-told) = go (E.read m′)
            where
              go : E.Reading (r′ ++ [ (k′ , out b) ]) → Goal
              go (E.none eq)                             = ⊥-elim (nonempty r′ eq)
              go (E.whole {ys = ys} eq _ _ _)            = ⊥-elim (end-last r′ m′ (subst Ends (sym eq) (ends-snoc ys)))
              go (E.within {as} {a} {zs} {bs} {u} {r₁} {k₁} {b₁} eq _ mr₁ ks told₁) = close (R.to-within {as = tt ∷ as} {a} {zs} {r = r₁} (cong (tt ∷_) eq) mr₁
                ((ov , subst (Clear s d) place cl) ∷ subst₃ (sym (+-assoc d u (tick k₁))) (+-identityʳ d) (kept-later d ks)))
                where
                  own₁ = timed (r₁ ++ [ (k₁ , out b₁) ])

                  subst₃ : ∀ {K K′ v v′} → K ≡ K′ → v ≡ v′ → Kept (λ _ → s) K v as (later d bs) (d + u) → Kept (λ _ → s) K′ v′ as (later d bs) (d + u)
                  subst₃ refl refl k = k

                  told₂ : timed r′ ∷ʳ (tick k′ , b) ≡ (bs ++ later u (timed r₁)) ∷ʳ (u + tick k₁ , b₁)
                  told₂ = trans (sym (timed-snoc r′)) (trans told₁ (trans (cong (λ l → bs ++ later u l) (timed-snoc r₁))
                    (trans (cong (bs ++_) (later-++ u (timed r₁) _)) (sym (++-assoc bs (later u (timed r₁)) _)))))

                  place : d + tick k₀ ≡ (d + u) + tick k₁
                  place = trans (cong (d +_) (trans (sym at′) (cong proj₁ (proj₂ (∷ʳ-injective _ _ told₂))))) (sym (+-assoc d u (tick k₁)))

                  close : (Σ _ λ rs′ → Met (events whole) rs′ × ¬ Ends rs′ × timed rs′ ≡ (later 0 vs ++ later d bs) ++ later (d + u) own₁) → Goal
                  close (rs′ , mw , nw , tw) = rs′ , mw , same-open m n mw nw (trans told (sym (trans tw
                    (trans (++-assoc (later 0 vs) (later d bs) _) (trans (cong (later 0 vs ++_) (trans (sym (later-chain d u bs own₁)) (cong (later d) (trans (sym told₁) same-told))))
                      (cong (_++ later d own) (sym (++-identityʳ (later 0 vs)))))))))

      apart : ∀ as {a zs} → true ∷ false ∷ [] ≡ as ++ a ∷ zs → ∀ {bs u r k₀ b} → ¬ Ends rs → Met (events (g a)) (r ++ [ (k₀ , out b) ]) → Kept g (u + tick k₀) 0 as bs u
            → timed rs ≡ bs ++ later u (timed (r ++ [ (k₀ , out b) ])) → Goal
      apart [] refl {r = r} n mr [] told = let (rs′ , m′ , n′ , told′) = R.to-within {as = []} {tt} {ts} {r = r} refl mr [] in rs′ , m′ , same-open m n m′ n′ (trans told (sym told′))
      apart (_ ∷ []) refl n mr ((ov , cl) ∷ []) told = open-later n ov cl mr told
      apart (_ ∷ _ ∷ []) ()
      apart (_ ∷ _ ∷ _ ∷ _) ()

    backward : Goal
    backward = go (D.read m)
      where
        go : D.Reading rs → Goal
        go (D.none refl)                   = [] , [] , refl
        go (D.within {as} eq n mr ks told) = apart as eq n mr ks told
        go (D.whole refl (_∷_ {vs = vs} (ov , cl) ((rest , _) ∷ [])) told at) =
          ended chain whole m (trans told (cong (later 0 vs ++_) (++-identityʳ _))) at (both ov cl rest)

------------------------------------------------------------------------
-- However many times

repeat-concats : ∀ {A} n (s : Unbatched [] A) → repeat n s ≈ foldr concatᵒ empty (replicate n s)
repeat-concats n s = proj₁ (all n)
  where
    chained : ℕ → Unbatched [] _
    chained n = foldr concatᵒ empty (replicate n s)

    ending : ∀ {A : Set} {t : Unbatched [] A} {vs} → Over t vs 0 → Σ Pos λ k → events t k end × tick k ≡ 0
    ending (_ , c , run , _ , at) = c , proj₁ (run-row run (ends-row _)) , at
      where
        ends-row : ∀ {X : Set} (ys : List X) {y} → y ∈ (ys ++ [ y ])
        ends-row ys = ∈-++⁺ʳ ys (here refl)

    all : ∀ n → repeat n s ≈ chained n × (∀ {vs} → Over (chained n) vs 0 → Spent (chained n))
    all zero    = now-≈ (repeat zero s) empty (now-concat (λ _ → s) (λ _ → []) (of []) (now-of []) []) now-empty , λ _ → Now.rows now-empty
    all (suc n) = (Once.forward n s (chained n) (proj₁ (all n)) (proj₂ (all n)) , Once.backward n s (chained n) (proj₁ (all n)) (proj₂ (all n))) ,
      λ ov → let (k , x , at) = ending {t = chained (suc n)} ov in Lanes.now-spent (λ b → if b then s else chained n) (true ∷ false ∷ []) {k} x at
