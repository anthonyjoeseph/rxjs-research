{-# OPTIONS --safe --guardedness #-}

-- A `concatMap` OVER A LIST, RUN BY RUN.  Every run of one is some of its
-- programs run to their ends, one after another, and one more so far; and
-- any such chain is a run of it, as long as no program done with hides
-- what is met.  Nothing is asked of the programs, which may hang.
module composite.proof.repeat.Strung where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++; ∷ʳ-injective)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; _<_; _≤_; _+_; _⊔_; z≤n)
open import Data.Nat.Properties using (n<1+n; m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; ≤-trans; ≤-reflexive; ≤-antisym; ⊔-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Tree using (of)
open import denotation.Position using (Pos; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; Few; module Bounded; module Values; module Joining) renaming (After to Past)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.Modulus using (≼-refl)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (InvAt; world-after)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Read using (Visible; [])
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import sobs.proof.common.Layers using (seen-at; run-row; snoc-view)
open import library.Stamps using (Met; outs; outs-++; values; Ends)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.buffer.Buffers using (instantly; of-values)
open import composite.proof.common.Chain using (Firsts; []; _▹_; firsts; later; at; Over; over-fun; moved-tick; end-last; ends-snoc; module Chain)
open import composite.proof.common.Merged using (reached; few-visible)
open import composite.proof.common.Now using (now-of; now-over)
open import composite.proof.common.Onto using (parts-end; seat-for; last-first; unsnoc; same-run; onto-whole)
open import composite.implementation.Operators using (concatMap)
open import composite.proof.merge.Pair using (tick-≼)
open import composite.proof.common.Reading using (at-root; module Elsewhere)
open import composite.proof.Runs using (timed)
open import composite.proof.common.Shifted using (Moved; turned; module Image)
open import composite.proof.repeat.Spent using (Clear; module Lanes)
open import composite.proof.oneSource.Through using (of-run; of-ends)
open import composite.proof.flatMap.Turns using (upto)

-- These values' programs run to their ends in turn from tick `u`, the
-- last over by `w`, none hiding anything at tick `K`.
data Kept {A B : Set} (f : A → Unbatched [] B) (K : ℕ) : ℕ → List A → List (ℕ × B) → ℕ → Set where
  []  : ∀ {u} → Kept f K u [] [] u
  _∷_ : ∀ {u a as vs d bs w} → Over (f a) vs d × Clear (f a) (u + d) K → Kept f K (u + d) as bs w → Kept f K u (a ∷ as) (later u vs ++ bs) w

module _ {A B : Set} {f : A → Unbatched [] B} where

  kept-snoc : ∀ {K u as bs w a vs d} → Kept f K u as bs w → Over (f a) vs d → Clear (f a) (w + d) K → Kept f K u (as ∷ʳ a) (bs ++ later w vs) (w + d)
  kept-snoc {u = u} {vs = vs} [] ov cl = subst (λ z → Kept f _ _ _ z _) (++-identityʳ (later u vs)) ((ov , cl) ∷ [])
  kept-snoc (_∷_ {u} {vs = vs} {bs = bs} p ps) ov cl = subst (λ z → Kept f _ _ _ z _) (sym (++-assoc (later u vs) bs _)) (p ∷ kept-snoc ps ov cl)

  -- The last of them.
  kept-last : ∀ {K u} as {a bs w} → Kept f K u (as ∷ʳ a) bs w
            → Σ _ λ bs₀ → Σ ℕ λ w₀ → Σ _ λ vs → Σ ℕ λ d → Kept f K u as bs₀ w₀ × Over (f a) vs d × Clear (f a) (w₀ + d) K × w ≡ w₀ + d
  kept-last []       ((ov , cl) ∷ []) = _ , _ , _ , _ , [] , ov , cl , refl
  kept-last (_ ∷ as) (p ∷ ps)         = let (_ , w₀ , vs , d , qs , ov , cl , eq) = kept-last as ps in _ , w₀ , vs , d , p ∷ qs , ov , cl , eq

nonempty : ∀ {X : Set} (ys : List X) {y} → ys ++ [ y ] ≡ [] → ⊥
nonempty []      ()
nonempty (_ ∷ _) ()

module Strung {A B : Set} (f : A → Unbatched [] B) (xs : List A) where
  open Chain f (of xs)
  open Lanes f xs
  open Bounded 1 F o using (Sub; JoinT; Done; Starts; Sched)
  open Values o using (Nth)
  open Nths o using (nth-val; nth-fun)
  open BoundedI at-root 1 F fi io using (okS; LI)

  kept-parts : ∀ {K u as bs w} → Kept f K u as bs w → Parts u (instantly as) bs w
  kept-parts [] = []
  kept-parts {u = u} (_∷_ {a = a} {as} {vs} {d} {bs} {w} (ov , _) ps) = as-at (⊔-identityʳ u) (kept-parts ps)
    where
      as-at : ∀ {v} → v ⊔ 0 ≡ u → Parts (u + d) (instantly as) bs w → Parts v ((0 , a) ∷ instantly as) (later u vs ++ bs) w
      as-at refl qs = ov ∷ qs

  at-now : ∀ {i vs} → Firsts o i vs → at vs ≡ instantly (L.map proj₂ vs)
  at-now []                          = refl
  at-now (_▹_ {vs = vs} {q} {a} fs N) = trans (map-++ _ vs [ (q , a) ]) (trans (cong₂ _++_ (at-now fs) (cong (λ t → [ (t , a) ]) (still (nth-val N))))
    (trans (sym (map-++ (0 ,_) (L.map proj₂ vs) [ a ])) (cong instantly (sym (map-++ proj₂ vs [ (q , a) ])))))

  -- The same as the lanes that ran them.
  matches : ∀ {K i vs bs w} → Firsts o i vs → (T : Through i vs) → Kept f K 0 (L.map proj₂ vs) bs w → at (Through.rows T) ≡ bs × Through.clock T ≡ w
  matches fs T ks = parts-fun (subst (λ z → Parts 0 z _ _) (at-now fs) (Through.parts T)) (kept-parts ks)

  kept-ends : ∀ {K i vs bs w} → Firsts o i vs → Kept f K 0 (L.map proj₂ vs) bs w → ∀ {j} → j < i → Σ Pos (LaneEnd j)
  kept-ends fs ks = parts-end f (of xs) fs (subst (λ z → Parts 0 z _ _) (sym (at-now fs)) (kept-parts ks))

  -- What each lane, once over, must hide nothing at.
  Clears : ℕ → ℕ → Set
  Clears K i = ∀ {j} → j < i → ∀ {q s₁ a c} → Sub j q s₁ a → Past (F a) s₁ c end → Clear (f a) (tick c) K

  -- One lane's end, by the clock of the lanes before.
  module Step {K i vs q a s₁ c bs w} (fs : Firsts o i vs) (h : ∀ {j} → j < i → Σ Pos (LaneEnd j)) (sb : Sub i q s₁ a) (z : Past (F a) s₁ c end)
              (ks : Kept f K 0 (L.map proj₂ vs) bs w) where
    T = first-lanes fs h
    module M = More T sb z tt

    over : Over (f a) (timed (M.own₀ ++ [ (M.k₀ , end) ])) (tick M.k₀)
    over = M.own₀ , M.k₀ , M.own , refl , refl

    when : tick c ≡ w + tick M.k₀
    when = trans (Whole.ends-at T sb z) (cong (_+ tick M.k₀) (trans (cong₂ _⊔_ (proj₂ (matches fs T ks)) (still (nth-val (proj₁ sb)))) (⊔-identityʳ w)))

  kept-of : ∀ {K i vs} → Firsts o i vs → (∀ {j} → j < i → Σ Pos (LaneEnd j)) → Clears K i → Σ _ λ bs → Σ ℕ λ w → Kept f K 0 (L.map proj₂ vs) bs w
  kept-of []                              h cl = _ , _ , []
  kept-of {K} (_▹_ {i} {vs} {q} {a} fs N) h cl = go (h (n<1+n i)) (kept-of fs (λ lt → h (m<n⇒m<1+n lt)) (λ lt → cl (m<n⇒m<1+n lt)))
    where
      go : Σ Pos (LaneEnd i) → (Σ _ λ bs → Σ ℕ λ w → Kept f K 0 (L.map proj₂ vs) bs w) → Σ _ λ bs → Σ ℕ λ w → Kept f K 0 (L.map proj₂ (vs ∷ʳ (q , a))) bs w
      go (c , q′ , a′ , s₁ , N′ , St , z) (bs , w , ks) = as (nth-fun N N′) N′ St z
        where
          as : ∀ {q′ a′ s₁} → q ≡ q′ → Nth i q′ a′ → Starts i q′ (Sched i) s₁ → Past (F a′) s₁ c end → Σ _ λ bs → Σ ℕ λ w → Kept f K 0 (L.map proj₂ (vs ∷ʳ (q , a))) bs w
          as refl N′ St z = as₂ (out-inj (InvAt.func io (nth-val N) (nth-val N′))) N′ St z
            where
              as₂ : ∀ {a′ s₁} → a ≡ a′ → Nth i q a′ → Starts i q (Sched i) s₁ → Past (F a′) s₁ c end → Σ _ λ bs → Σ ℕ λ w → Kept f K 0 (L.map proj₂ (vs ∷ʳ (q , a))) bs w
              as₂ refl N′ St z = _ , _ , subst (λ l → Kept f K 0 l (bs ++ later w (timed (St.M.own₀ ++ [ (St.M.k₀ , end) ]))) (w + tick St.M.k₀)) (sym (map-++ proj₂ vs [ (q , a) ])) (kept-snoc ks St.over (subst (λ t → Clear (f a) t K) St.when (cl (n<1+n i) (N′ , St) z)))
                where module St = Step fs (λ lt → h (m<n⇒m<1+n lt)) (N′ , St) z ks

  clears : ∀ {K i vs bs w} → Firsts o i vs → Kept f K 0 (L.map proj₂ vs) bs w → Clears K i
  clears                [] _ ()
  clears {K} (_▹_ {i} {vs} {q} {a} fs N) ks {j} lt {q′} {s₁} {a′} {c} sb z = go (kept-last (L.map proj₂ vs) (subst (λ l → Kept f K 0 l _ _) (map-++ proj₂ vs [ (q , a) ]) ks))
    where
      go : (Σ _ λ bs₀ → Σ ℕ λ w₀ → Σ _ λ ws → Σ ℕ λ d → Kept f K 0 (L.map proj₂ vs) bs₀ w₀ × Over (f a) ws d × Clear (f a) (w₀ + d) K × _) → Clear (f a′) (tick c) K
      go (_ , w₀ , ws , d , ks₀ , ov , cl , _) = side (m<1+n⇒m<n∨m≡n lt)
        where
          side : j < i ⊎ j ≡ i → Clear (f a′) (tick c) K
          side (inj₁ lt′)  = clears fs ks₀ lt′ sb z
          side (inj₂ refl) = as (nth-fun N (proj₁ sb)) sb z
            where
              as : ∀ {q′} → q ≡ q′ → Sub i q′ s₁ a′ → Past (F a′) s₁ c end → Clear (f a′) (tick c) K
              as refl sb z = as₂ (out-inj (InvAt.func io (nth-val N) (nth-val (proj₁ sb)))) sb z
                where
                  as₂ : ∀ {a′} → a ≡ a′ → Sub i q s₁ a′ → Past (F a′) s₁ c end → Clear (f a′) (tick c) K
                  as₂ refl sb z = subst (λ t → Clear (f a) t K) (sym (trans St.when (cong (w₀ +_) (proj₂ (over-fun (f a) St.over ov))))) cl
                    where module St = Step fs (kept-ends fs ks₀) sb z ks₀

  ------------------------------------------------------------------------
  -- Every run is such a chain

  data Reading (rs : List (Pos × Ev B)) : Set where
    none   : rs ≡ [] → Reading rs
    within : ∀ {as a zs bs u r k₀ b} → xs ≡ as ++ a ∷ zs → ¬ Ends rs → Met (events (f a)) (r ++ [ (k₀ , out b) ]) → Kept f (u + tick k₀) 0 as bs u
           → timed rs ≡ bs ++ later u (timed (r ++ [ (k₀ , out b) ])) → Reading rs
    whole  : ∀ {bs u ys k} → rs ≡ ys ++ [ (k , end) ] → Kept f u 0 xs bs u → timed rs ≡ bs → tick k ≡ u → Reading rs

  read : ∀ {rs} → Met K rs → Reading rs
  read {rs} run = from (snoc-view rs) run
    where
      to-value : ∀ ys {k b} → Met K (ys ++ [ (k , out b) ]) → JoinT k (out b) → Few JoinT k → Reading (ys ++ [ (k , out b) ])
      to-value ys {k} {b} run x fw = met (of-row x)
        where
          met : (Σ ℕ λ j → LaneAt j k (out b)) → Reading (ys ++ [ (k , out b) ])
          met (i , q , a , s₁ , sb , y) = at-lane (reach (plain (of xs)) (simulated (plain (of xs))) [] (seen-at (plain (of xs)) (nth-val (proj₁ sb)) tt) tt tt)
            where
              at-lane : (Σ (List (Pos × Ev A)) λ rx → Met o (rx ++ [ (q , out a) ])) → Reading (ys ++ [ (k , out b) ])
              at-lane (rx , m) = chained (kept-of V.before-it over (λ lt → value-clear fw (q , a , s₁ , sb , y) lt))
                where
                  module V = Value.Of {ys = ys} run sb y m

                  over : ∀ {j} → j < i → Σ Pos (LaneEnd j)
                  over lt = let (c , e , _) = ended-before sb lt in c , e

                  shape : Σ (List A) λ zs → xs ≡ L.map proj₂ (outs rx) ++ a ∷ zs
                  shape = go (of-values xs m)
                    where
                      go : (Σ (List A) λ ws → xs ≡ values (rx ++ [ (q , out a) ]) ++ ws × _) → Σ (List A) λ zs → xs ≡ L.map proj₂ (outs rx) ++ a ∷ zs
                      go (ws , eq , _) = ws , trans eq (trans (cong (_++ ws) (trans (cong (L.map proj₂) V.outs-rx) (map-++ proj₂ (outs rx) [ (q , a) ]))) (++-assoc (L.map proj₂ (outs rx)) [ a ] ws))

                  chained : (Σ _ λ bs → Σ ℕ λ u → Kept f (tick k) 0 (L.map proj₂ (outs rx)) bs u) → Reading (ys ++ [ (k , out b) ])
                  chained (bs , u , ks) = within (proj₂ shape) (end-last ys run) V.M.own (subst (λ t → Kept f t 0 _ bs u) when ks)
                    (trans V.shown (cong₂ _++_ (proj₁ same) (cong (λ t → later t (timed (V.M.own₀ ++ [ (V.M.k₀ , out b) ]))) seat)))
                    where
                      same = matches V.before-it V.T ks

                      seat : Through.clock V.T ⊔ tick q ≡ u
                      seat = trans (cong₂ _⊔_ (proj₂ same) (still (nth-val (proj₁ sb)))) (⊔-identityʳ u)

                      when : tick k ≡ u + tick V.M.k₀
                      when = trans V.M.when (cong (_+ tick V.M.k₀) (trans V.M.seated seat))

      to-end : ∀ ys {k} → Met K (ys ++ [ (k , end) ]) → JoinT k end → Few JoinT k → Reads (ys ++ [ (k , end) ]) → Reading (ys ++ [ (k , end) ])
      to-end ys run x fw (Reads.none eq)            = ⊥-elim (nonempty ys eq)
      to-end ys run x fw (Reads.within n _ _ _ _ _) = ⊥-elim (n (ends-snoc ys))
      to-end ys {k} run x fw (Reads.whole {ys = zs} eq (rx , e₀ , m , refl , refl) ps told at-k) = counted (firsts o m)
        where
          counted : (Σ ℕ λ n → Firsts o n (outs (rx ++ [ (e₀ , end) ]))) → Reading (ys ++ [ (k , end) ])
          counted (n , fs) = chained (kept-of fs (parts-end f (of xs) fs ps) (λ _ → end-clear fw x))
            where
              chained : (Σ _ λ bs → Σ ℕ λ u → Kept f (tick k) 0 (L.map proj₂ (outs (rx ++ [ (e₀ , end) ]))) bs u) → Reading (ys ++ [ (k , end) ])
              chained (bs , u , ks) = whole refl (subst (λ l → Kept f u 0 l bs u) all (subst (λ t → Kept f t 0 _ bs u) when ks)) (trans told (proj₁ same)) when
                where
                  same = parts-fun (subst (λ z → Parts 0 z _ _) (at-now fs) ps) (kept-parts ks)

                  all : L.map proj₂ (outs (rx ++ [ (e₀ , end) ])) ≡ xs
                  all = proj₂ (proj₂ (of-values xs m)) (ends-snoc rx)

                  when : tick k ≡ u
                  when = trans (cong tick (cong proj₁ (proj₂ (∷ʳ-injective ys zs eq))))
                    (trans at-k (trans (cong₂ _⊔_ (proj₂ same) (still (proj₁ (run-row m (∈-++⁺ʳ rx (here refl)))))) (⊔-identityʳ u)))

      from : ∀ {rs} → rs ≡ [] ⊎ (Σ _ λ ys → Σ _ λ y → rs ≡ ys ++ [ y ]) → Met K rs → Reading rs
      from (inj₁ eq) _ = none eq
      from (inj₂ (ys , (k , e) , refl)) run = at-last e run (run-row run (∈-++⁺ʳ ys (here refl)))
        where
          at-last : ∀ e → Met K (ys ++ [ (k , e) ]) → K k e × Visible e → Reading (ys ++ [ (k , e) ])
          at-last (out _) run (x , vi) = to-value ys run (proj₁ x) (few-visible x vi)
          at-last end     run (x , vi) = to-end ys run (proj₁ x) (few-visible x vi) (chain run)
          at-last skip    run (_ , ())
          at-last (pin _) run (_ , ())

  ------------------------------------------------------------------------
  -- Every such chain is a run

  to-within : ∀ {as a zs bs u r k₀ b} → xs ≡ as ++ a ∷ zs → Met (events (f a)) (r ++ [ (k₀ , out b) ]) → Kept f (u + tick k₀) 0 as bs u
            → Σ _ λ rs → Met K rs × ¬ Ends rs × timed rs ≡ bs ++ later u (timed (r ++ [ (k₀ , out b) ]))
  to-within {as} {a} {zs} {bs} {u} {r} {k₀} {b} eq mr ks = cut (upto (of xs) (as ∷ʳ a) {zs} (of-run xs) (trans (proj₂ (proj₂ (of-values xs (of-run xs))) (of-ends 0 xs)) (trans eq (sym (++-assoc as [ a ] zs)))))
    where
      Goal : Set
      Goal = Σ _ λ rs → Met K rs × ¬ Ends rs × timed rs ≡ bs ++ later u (timed (r ++ [ (k₀ , out b) ]))

      cut : (Σ _ λ rx → Met o rx × values rx ≡ as ∷ʳ a) → Goal
      cut (rx , mx , vals) = located (unsnoc proj₂ (outs rx) vals) ks
        where
          located : ∀ {as₀} → (Σ _ λ vs → Σ _ λ z → outs rx ≡ vs ∷ʳ z × L.map proj₂ vs ≡ as₀ × proj₂ z ≡ a) → Kept f (u + tick k₀) 0 as₀ bs u → Goal
          located (vs , (q , a) , eq , refl , refl) ks = numbered (last-first f (of xs) (proj₂ (firsts o mx)) eq)
            where
              numbered : (Σ ℕ λ i → Firsts o i vs × Nth i q a) → Goal
              numbered (i , fs , N) = seated (seat-for f (of xs) i N ends)
                where
                  ends : ∀ {j} → j < i → Σ Pos (LaneEnd j)
                  ends = kept-ends fs ks

                  T : Through i vs
                  T = first-lanes fs ends

                  known : at (Through.rows T) ≡ bs × Through.clock T ≡ u
                  known = matches fs T ks

                  seated : (Σ Pos λ s₁ → Sub i q s₁ a) → Goal
                  seated (s₁ , sb) = placed (Elsewhere.to-there (f a) at-root (okS sb) (proj₁ (run-row mr (∈-++⁺ʳ r (here refl)))) tt)
                    where
                      placed : (Σ Pos λ k → Moved root s₁ k₀ k × _) → Goal
                      placed (k , mk , y) = shown (reach (plain (concatMap f (of xs))) (simulated (plain (concatMap f (of xs)))) [] (seen-at (plain (concatMap f (of xs))) (reached fw (≼-refl {k}) (to-row lane-at)) tt) tt tt)
                        where
                          py : Past (F a) s₁ k (out b)
                          py = y , world-after (InvAt.world (LI sb) y) (InvAt.real (LI sb) y)

                          lane-at : LaneAt i k (out b)
                          lane-at = q , a , s₁ , sb , py

                          seat : Through.clock T ⊔ tick q ≡ u
                          seat = trans (cong₂ _⊔_ (proj₂ known) (still (nth-val N))) (⊔-identityʳ u)

                          module M = More T sb py tt

                          when : tick k ≡ u + tick k₀
                          when = trans (moved-tick mk) (cong (_+ tick k₀) (trans M.seated seat))

                          fw : Few JoinT k
                          fw = value-few lane-at ends (clears fs (subst (λ t → Kept f t 0 _ bs u) (sym when) ks))

                          one-place : M.k₀ ≡ k₀
                          one-place = trans (sym (Image.image-of s₁ root (turned M.from-root))) (Image.image-of s₁ root (turned mk))

                          own-run : M.own₀ ++ [ (M.k₀ , out b) ] ≡ r ++ [ (k₀ , out b) ]
                          own-run = one one-place M.own
                            where
                              one : ∀ {k′} → k′ ≡ k₀ → Met (events (f a)) (M.own₀ ++ [ (k′ , out b) ]) → M.own₀ ++ [ (k′ , out b) ] ≡ r ++ [ (k₀ , out b) ]
                              one refl m = same-run (f a) M.own₀ r m mr

                          rows : Through.rows T ++ M.mine ≡ (Through.rows T ++ outs M.lane₀) ∷ʳ (k , b)
                          rows = trans (cong (Through.rows T ++_) (outs-++ M.lane₀ [ (k , out b) ])) (sym (++-assoc (Through.rows T) (outs M.lane₀) [ (k , b) ]))

                          shown : (Σ _ λ ys → Met K (ys ++ [ (k , out b) ])) → Goal
                          shown (ys , run) = ys ++ [ (k , out b) ] , run , end-last ys run ,
                            trans (cong at (region-run M.region rows {ys = ys} run)) (trans M.shown (cong₂ _++_ (proj₁ known) (cong₂ later seat (cong timed own-run))))

  to-whole : ∀ {bs u} → Kept f u 0 xs bs u → Over (concatMap f (of xs)) bs u
  to-whole {bs} {u} ks = start (now-over (of xs) (now-of xs))
    where
      start : Over (of xs) (instantly xs) 0 → Over (concatMap f (of xs)) bs u
      start ov@(rx , e₀ , m , told , _) = counted (firsts o m) (proj₂ (proj₂ (of-values xs m)) (ends-snoc rx))
        where
          counted : (Σ ℕ λ n → Firsts o n (outs (rx ++ [ (e₀ , end) ]))) → values (rx ++ [ (e₀ , end) ]) ≡ xs → Over (concatMap f (of xs)) bs u
          counted (n , fs) all = subst (Over (concatMap f (of xs)) bs) (⊔-identityʳ u) (onto-whole f (of xs) few ov (kept-parts ks))
            where
              ks′ : Kept f u 0 (L.map proj₂ (outs (rx ++ [ (e₀ , end) ]))) bs u
              ks′ = subst (λ l → Kept f u 0 l bs u) (sym all) ks

              ends : ∀ {j} → j < n → Σ Pos (LaneEnd j)
              ends = kept-ends fs ks′

              T = first-lanes fs ends

              clock : Through.clock T ≡ u
              clock = proj₂ (matches fs T ks′)

              -- The whole ends as its last lane does.
              when : ∀ {k} → JoinT k end → tick k ≡ u
              when {k} jk = trans (≤-antisym (late jk) (early (Through.is T))) clock
                where
                  late : JoinT k end → tick k ≤ Through.clock T
                  late (Joining.oend x _) = ≤-trans (≤-reflexive (still x)) z≤n
                  late (Joining.lend _ _ (j , s₁ , (N , St) , z) _ _ _) = Through.by T (few-values {rx = rx} m fs N) (_ , _ , s₁ , N , St , z)
                  late (Joining.lane _ _ _ _ ())
                  late (Joining.run _ ())
                  late (Joining.rend () _ _)

                  early : Through.clock T ≡ 0 ⊎ (Σ ℕ λ j → Σ Pos λ c → j < n × LaneEnd j c × tick c ≡ Through.clock T) → Through.clock T ≤ tick k
                  early (inj₁ eq) = ≤-trans (≤-reflexive eq) z≤n
                  early (inj₂ (_ , c , _ , (_ , _ , _ , N , St , z) , eq)) = ≤-trans (≤-reflexive (sym eq)) (tick-≼ {c} {k} (lane-over jk (N , St) z))

              few : ∀ {k} → JoinT k end → Few JoinT k
              few jk = end-few jk (few-values {rx = rx} m fs) ends (clears fs (subst (λ t → Kept f t 0 _ bs u) (sym (when jk)) ks′))

  whole-kept : ∀ {bs u} → Over (concatMap f (of xs)) bs u → Kept f u 0 xs bs u
  whole-kept (ys , c , run , refl , refl) = go (read run)
    where
      go : Reading (ys ++ [ (c , end) ]) → Kept f (tick c) 0 xs (timed (ys ++ [ (c , end) ])) (tick c)
      go (none eq)            = ⊥-elim (nonempty ys eq)
      go (within _ n _ _ _)   = ⊥-elim (n (ends-snoc ys))
      go (whole {ys = zs} eq ks refl at-k) = subst (λ t → Kept f t 0 xs _ t) (trans (sym at-k) (cong tick (sym (cong proj₁ (proj₂ (∷ʳ-injective ys zs eq)))))) ks
