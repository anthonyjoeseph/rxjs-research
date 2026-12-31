{-# OPTIONS --safe --guardedness #-}

-- A `concatMap` BUILT FROM ITS PARTS.  Where the programs of a source's
-- first values complete, each lane has a place to start and an end; so a
-- run of the source, those programs' runs to their ends and one more's so
-- far are together a run of the whole, as long as the whole has few rows
-- up to there.
module composite.proof.common.Onto where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; _∷ʳ_; [_])
import Data.List as L
open import Data.List.Properties using (++-identityʳ; map-++; ∷ʳ-injective)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix; []; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _+_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; m<n⇒m<1+n; n<1+n; ≤-trans; ≤-reflexive; +-monoʳ-≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; ix; _⊕_; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; enter; EmissionSet; _≺_; _≼_; Few; Truncate; Ended; ⟦_⟧;
  module Joining; module Bounded; module Values) renaming (After to Past)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.Count using (em)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.JoinInv using (module Join)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-irrefl; ≺-trans; ≼-trans; ≼-≺-≺; ≺-ext; ≼-or-≻; ≼-split)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Shows using (∈-stable; k-shows; Step)
open import denotation.Laws.ShowsEv using (sk-⟦⟧)
open import denotation.Laws.ShowsJoin using (module Flat)
open import denotation.Laws.Worlds using (InvAt; Shows; nest; world-after)
open import denotation.Simultaneity using (effect-tick)
open import denotation.Up using (up; up-⊕)
open import denotation.Read using (Visible; [])
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import composite.proof.common.Ticks using (tick-≺)
open import sobs.proof.common.Layers using (at-func; seen-at; run-row; snoc-view)
open import library.Stamps using (Met; outs)
open import sobs.proof.Relations using (events)
open import sobs.implementation.SObs using (Unbatched; plain)
open import composite.proof.common.Chain using (Firsts; []; _▹_; firsts; ends-snoc; later; at; Over; over-fun; moved-tick; module Chain)
open import composite.proof.flatMap.Flatten using (live-at)
open import composite.proof.common.Layout using (through)
open import composite.proof.common.Merged using (reached; val-end) renaming (whole to few-all)
open import composite.implementation.Operators using (concatMap)
open import composite.proof.common.Reading using (at-root; module Elsewhere)
open import composite.proof.Runs using (timed; Live)
open import composite.proof.common.Shifted using (Moved; turned; under; elsewhere; module Image)
open import composite.proof.common.Transfer using (EvR; forth)

------------------------------------------------------------------------
-- Runs to one row

prefix-anti : ∀ {X : Set} {xs ys : List X} → Prefix _≡_ xs ys → Prefix _≡_ ys xs → xs ≡ ys
prefix-anti []         []         = refl
prefix-anti (refl ∷ p) (_ ∷ q)    = cong (_ ∷_) (prefix-anti p q)

same-run : ∀ {X} (s : Unbatched [] X) xs ys {r} → Met (events s) (xs ++ [ r ]) → Met (events s) (ys ++ [ r ]) → xs ++ [ r ] ≡ ys ++ [ r ]
same-run s xs ys m m′ = prefix-anti (through (at-func (plain s)) xs m m′ (∈-++⁺ʳ ys (here refl))) (through (at-func (plain s)) ys m′ m (∈-++⁺ʳ xs (here refl)))

-- A list's last item, read off its image.
unsnoc : ∀ {X Y : Set} (g : X → Y) xs {ys y} → L.map g xs ≡ ys ∷ʳ y → Σ (List X) λ zs → Σ X λ z → xs ≡ zs ∷ʳ z × L.map g zs ≡ ys × g z ≡ y
unsnoc g xs {ys} eq with snoc-view xs
unsnoc g _ {[]}    () | inj₁ refl
unsnoc g _ {_ ∷ _} () | inj₁ refl
unsnoc g _ {ys} eq | inj₂ (zs , z , refl) = let (a , b) = ∷ʳ-injective (L.map g zs) ys (trans (sym (map-++ g zs [ z ])) eq) in zs , z , refl , a , b

module _ {A B : Set} (f : A → Unbatched [] B) (s : Unbatched [] A) where
  open Chain f s
  open Bounded 1 F o using (Kth; Starts; room; freed; queued; Sched; Sub; Lane; JoinT; Done)
  open Values o using (Nth)
  open Nths o using (nth-val; nth-fun)
  open BoundedI at-root 1 F fi io using (seat*; seat′; row-w; sub-fun; okS; LI)
  open Join at-root F fi io using (o-lane)

  shows : Shows JoinT
  shows = k-shows λ n → Flat.Bnd.sk-bounded {n = n} (⟦ plain s ⟧ []) F (inv-⟦⟧ (plain s) [] (λ ())) (λ a → inv-⟦⟧ (plain (f a)) [] (λ ())) root at-root
    (sk-⟦⟧ n (plain s) [] (λ ()) root at-root) (λ a q okq → sk-⟦⟧ n (plain (f a)) [] (λ ()) q okq) 1

  live-few : Live (concatMap f s) → ∀ v → Few JoinT v
  live-few lv v = few-all {v = v} shows (let (ks , h) = lv (tick v) in ks , λ {k} x lt → h x (tick-≺ {k} {v} lt))

  ----------------------------------------------------------------------
  -- What never hangs has parts that never hang

  -- A lane's row is one of the whole's, or its first child is.
  lane-row : ∀ {j q s₁ a k e} → Sub j q s₁ a → Past (F a) s₁ k e → ¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z
  lane-row {j} {q} {s₁} {a} {k} {e} sb y = go e y
    where
      x : o q (out a)
      x = nth-val (proj₁ sb)

      runs : Σ ℕ λ i → Σ A λ a → Nth i q a
      runs = j , a , proj₁ sb

      at-end : Past (F a) s₁ k end → ¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z
      at-end y = em {P = Bounded.Queued 1 F o k}
        (λ h ¬r → ¬r (_ , (_ , Joining.hand x runs (j , s₁ , sb , y) (λ ()) h) , inj₂ refl))
        (λ nh → em {P = Done k} (λ d ¬r → ¬r (_ , (_ , Joining.lend x runs (j , s₁ , sb , y) (λ ()) nh d) , inj₁ refl))
                                (λ nd ¬r → ¬r (_ , (_ , Joining.lpass x runs (j , s₁ , sb , y) (λ ()) nh nd) , inj₁ refl)))

      go : ∀ e → Past (F a) s₁ k e → ¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z
      go (out _) y ¬r = ¬r (_ , (_ , Joining.lane x runs (j , s₁ , sb , y) (λ ()) tt) , inj₁ refl)
      go skip    y ¬r = ¬r (_ , (_ , Joining.lane x runs (j , s₁ , sb , y) (λ ()) tt) , inj₁ refl)
      go (pin _) y ¬r = ¬r (_ , (_ , Joining.lane x runs (j , s₁ , sb , y) (λ ()) tt) , inj₁ refl)
      go end     y    = at-end y

  private
    source-row : ∀ {k e} → o k e → ¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z
    source-row {e = out _} x ¬r = ¬r (_ , (_ , Joining.val x) , inj₂ refl)
    source-row {e = skip}  x ¬r = ¬r (_ , (_ , Joining.step x) , inj₁ refl)
    source-row {e = pin _} x ¬r = ¬r (_ , (_ , Joining.opin x) , inj₁ refl)
    source-row {k} {e = end} x = em {P = Done k} (λ d ¬r → ¬r (_ , (_ , Joining.oend x d) , inj₁ refl)) (λ nd ¬r → ¬r (_ , (_ , Joining.opass x nd) , inj₁ refl))

    module _ (lv : Live (concatMap f s)) where
      -- Up to a tick, the rows a listed row could stand for.
      near : ℕ → List Pos
      near T = proj₁ (lv T) ++ L.map up (proj₁ (lv T))

      in-near : ∀ {T k} → tick k ≤ T → (¬ ¬ Σ Pos λ z → Σ (Ev B) (JoinT z) × Step k z) → k ∈ near T
      in-near {T} {k} le r = ∈-stable λ ¬i → r λ (z , (_ , y) , st) → ¬i (place st y)
        where
          listed : ∀ {z e} → tick z ≤ T → JoinT z e → z ∈ proj₁ (lv T)
          listed {z} le y = proj₂ (lv T) (reached (live-few lv z) (≼-refl {z}) y) le

          place : ∀ {z e} → Step k z → JoinT z e → k ∈ near T
          place (inj₁ refl) y = ∈-++⁺ˡ (listed le y)
          place (inj₂ refl) y = ∈-++⁺ʳ (proj₁ (lv T)) (subst (_∈ L.map up (proj₁ (lv T))) (up-⊕ k (ix 0)) (∈-map⁺ up (listed (≤-trans (≤-reflexive (effect-tick k [ ix 0 ])) le) y)))

  outer-live : Live (concatMap f s) → Live s
  outer-live lv T = near lv T , λ x le → in-near lv le (source-row x)

  -- A lane whose turn comes.
  lane-live : Live (concatMap f s) → ∀ {j q s₁ a} → Sub j q s₁ a → Live (f a)
  lane-live lv {s₁ = s₁} {a} sb T = L.map (Image.image s₁ root) (near lv (tick s₁ + T)) , λ x le → go le (forth (elsewhere (f a) at-root (okS sb)) x)
    where
      go : ∀ {k e} → tick k ≤ T → (Σ Pos λ k′ → Σ _ λ e′ → Moved root s₁ k k′ × EvR (under root s₁) _≡_ e e′ × enter (F a) s₁ k′ e′) → k ∈ L.map (Image.image s₁ root) (near lv (tick s₁ + T))
      go {k} le (k′ , _ , m , _ , y) = subst (_∈ L.map (Image.image s₁ root) (near lv (tick s₁ + T))) (Image.image-of s₁ root (turned m)) (∈-map⁺ (Image.image s₁ root)
        (in-near lv (≤-trans (≤-reflexive (moved-tick m)) (+-monoʳ-≤ (tick s₁) le)) (lane-row sb (y , world-after (InvAt.world (LI sb) y) (InvAt.real (LI sb) y)))))

  ----------------------------------------------------------------------
  -- Every lane whose turn comes has a place to start

  full : ∀ {P} m → (∀ {j} → j < suc m → Σ Pos λ c → LaneEnd j c × P c) → Kth P (Sched (suc m)) m
  full zero    h = inj₁ (h (s≤s z≤n))
  full (suc m) h = inj₁ (h (n<1+n (suc m)) , full m (λ lt → h (m<n⇒m<1+n lt)))

  prior : ∀ {m c} → LaneEnd m c → ∀ {j} → j < suc m → Σ Pos λ c′ → LaneEnd j c′ × c′ ≼ c
  prior {m} {c} e@(_ , _ , s′ , N , St , z) {j} lt = side (m<1+n⇒m<n∨m≡n lt)
    where
      side : j < m ⊎ j ≡ m → Σ Pos λ c′ → LaneEnd j c′ × c′ ≼ c
      side (inj₂ refl) = c , e , ≼-refl {c}
      side (inj₁ lt′)  = let (c′ , e′ , c′s) = ended-before (N , St) lt′ in c′ , e′ , ≺→≼ {c′} {c} (≺-trans {c′} {s′} {c} c′s (proj₂ z))

  -- No lane ends where a value comes.
  end-apart : ∀ {j c q a} → LaneEnd j c → o q (out a) → q ≡ c → ⊥
  end-apart (_ , _ , _ , N , St , z) x refl = go (seat* (N , St))
    where
      go : BoundedI.Seat at-root 1 F fi io _ _ → ⊥
      go (seat′ _ _ _ nr rw) = o-lane x (nth-val nr) (nest rw (row-w (N , St) z))

  seat-for : ∀ i {q a} → Nth i q a → (∀ {j} → j < i → Σ Pos (LaneEnd j)) → Σ Pos λ s₁ → Sub i q s₁ a
  seat-for zero    N _ = _ , N , room (s≤s z≤n)
  seat-for (suc m) {q} {a} N h = go (h (n<1+n m))
    where
      go : Σ Pos (LaneEnd m) → Σ Pos λ s₁ → Sub (suc m) q s₁ a
      go (c , e) = place (≼-or-≻ q c)
        where
          place : q ≼ c ⊎ c ≺ q → Σ Pos λ s₁ → Sub (suc m) q s₁ a
          place (inj₂ cq) = _ , N , freed (s≤s z≤n) (full m (λ lt → let (c′ , e′ , le) = prior e lt in c′ , e′ , ≼-≺-≺ {c′} {c} {q} le cq))
          place (inj₁ qc) = wait (≼-split {q} {c} qc)
            where
              wait : q ≺ c ⊎ q ≡ c → Σ Pos λ s₁ → Sub (suc m) q s₁ a
              wait (inj₂ eq) = ⊥-elim (end-apart e (nth-val N) eq)
              wait (inj₁ lt) = _ , N , queued (s≤s z≤n) lt (inj₁ (c , e , refl)) (full m (prior e)) (λ K → earlier (every m K (n<1+n m)))
                where
                  earlier : (Σ Pos λ c′ → LaneEnd m c′ × c′ ≺ c) → ⊥
                  earlier (c′ , e′ , c′c) = ≺-irrefl {c} (subst (_≺ c) (ends-fun e′ e) c′c)

  -- And an end, if its value's program completes.
  end-for : ∀ {i q s₁ a vs d} → Sub i q s₁ a → Over (f a) vs d → Σ Pos (LaneEnd i)
  end-for {s₁ = s₁} {a} sb@(N , St) (rs , c , m , _) = go (Elsewhere.to-there (f a) at-root (okS sb) (proj₁ (run-row m (∈-++⁺ʳ rs (here refl)))) tt)
    where
      go : (Σ Pos λ c′ → Moved root s₁ c c′ × _) → Σ Pos (LaneEnd _)
      go (c′ , _ , y) = c′ , _ , a , s₁ , N , St , y , world-after (InvAt.world (LI sb) y) (InvAt.real (LI sb) y)

  all-end : ∀ {i vs} → Firsts o i vs → (∀ {q a} → (q , a) ∈ vs → Σ _ λ ws → Σ ℕ λ d → Over (f a) ws d) → ∀ {j} → j < i → Σ Pos (LaneEnd j)
  all-end []                 _ ()
  all-end (_▹_ {i} {vs} fs N) h {j} lt = side (m<1+n⇒m<n∨m≡n lt)
    where
      before-it : ∀ {j} → j < i → Σ Pos (LaneEnd j)
      before-it = all-end fs (λ m → h (∈-++⁺ˡ m))

      side : j < i ⊎ j ≡ i → Σ Pos (LaneEnd j)
      side (inj₁ lt′)  = before-it lt′
      side (inj₂ refl) = end-for (proj₂ (seat-for i N before-it)) (proj₂ (proj₂ (h (∈-++⁺ʳ vs (here refl)))))

  part-of : ∀ {u as bs w t a} → Parts u as bs w → (t , a) ∈ as → Σ _ λ ws → Σ ℕ λ d → Over (f a) ws d
  part-of (h ∷ _)  (here refl) = _ , _ , h
  part-of (_ ∷ ps) (there i)   = part-of ps i

  parts-end : ∀ {i vs u bs w} → Firsts o i vs → Parts u (at vs) bs w → ∀ {j} → j < i → Σ Pos (LaneEnd j)
  parts-end fs ps = all-end fs (λ m → part-of ps (∈-map⁺ _ m))

  last-first : ∀ {n us vs q a} → Firsts o n us → us ≡ vs ∷ʳ (q , a) → Σ ℕ λ i → Firsts o i vs × Nth i q a
  last-first {vs = []}    [] ()
  last-first {vs = _ ∷ _} [] ()
  last-first {vs = vs} (_▹_ {i} {ws} fs N) eq with ∷ʳ-injective ws vs eq
  ... | refl , refl = i , fs , N

  -- The program of a value whose turn comes never hangs, if the whole never does.
  turn-live : Live (concatMap f s) → ∀ {rx as t a bs u} → Met o rx → timed rx ≡ as ∷ʳ (t , a) → Parts 0 as bs u → Live (f a)
  turn-live lv {rx} mx eq ps = located (unsnoc _ (outs rx) eq) ps
    where
      located : ∀ {as t a bs u} → (Σ _ λ vs → Σ _ λ z → outs rx ≡ vs ∷ʳ z × at vs ≡ as × (tick (proj₁ z) , proj₂ z) ≡ (t , a)) → Parts 0 as bs u → Live (f a)
      located (_ , _ , eq , refl , refl) ps = let (i , fs , N) = last-first (proj₂ (firsts o mx)) eq in lane-live lv (proj₂ (seat-for i N (parts-end fs ps)))

  ----------------------------------------------------------------------
  -- The whole to its end

  ending-at : ∀ {k vs u bs d} → Few JoinT k → JoinT k end → Over s vs d → Parts 0 vs bs u → Over (concatMap f s) bs (u ⊔ d)
  ending-at {k} {vs} {u} {bs} {d} fe j ov ps =
    go (reach (plain (concatMap f s)) (simulated (plain (concatMap f s))) [] (seen-at (plain (concatMap f s)) (reached fe (≼-refl {k}) j) tt) tt tt)
    where
      go : (Σ _ λ ys → Met K (ys ++ [ (k , end) ])) → Over (concatMap f s) bs (u ⊔ d)
      go (ys , m) = read (chain m)
        where
          read : Reads (ys ++ [ (k , end) ]) → Over (concatMap f s) bs (u ⊔ d)
          read (none eq)             = ⊥-elim (nonempty ys eq)
            where
              nonempty : ∀ {X : Set} (ys : List X) {y} → ys ++ [ y ] ≡ [] → ⊥
              nonempty []      ()
              nonempty (_ ∷ _) ()
          read (within n _ _ _ _ _)  = ⊥-elim (n (ends-snoc ys))
          read (Reads.whole {ys = zs} eq ov′ ps′ e ek) = as (over-fun s ov′ ov) ps′ e (trans (cong tick (cong proj₁ (proj₂ (∷ʳ-injective ys zs eq)))) ek)
            where
              as : ∀ {vs′ bs′ u′ d′} → vs′ ≡ vs × d′ ≡ d → Parts 0 vs′ bs′ u′ → timed (ys ++ [ (k , end) ]) ≡ bs′ → tick k ≡ u′ ⊔ d′ → Over (concatMap f s) bs (u ⊔ d)
              as (refl , refl) ps′ e ek with parts-fun ps′ ps
              ... | refl , refl = ys , k , m , e , ek

  onto-whole : ∀ {vs u bs d} → (∀ {k} → JoinT k end → Few JoinT k) → Over s vs d → Parts 0 vs bs u → Over (concatMap f s) bs (u ⊔ d)
  onto-whole fe ov@(rx , e₀ , m , refl , refl) ps = counted (firsts o m)
    where
      y₀ : o e₀ end
      y₀ = proj₁ (run-row m (∈-++⁺ʳ rx (here refl)))

      counted : (Σ ℕ λ n → Firsts o n (outs (rx ++ [ (e₀ , end) ]))) → Over (concatMap f s) _ (_ ⊔ tick e₀)
      counted (n , fs) = let j = proj₂ (top n (parts-end fs ps) (few-values {rx = rx} m fs)) in ending-at (fe j) j ov ps
        where
          top : ∀ n → (∀ {j} → j < n → Σ Pos (LaneEnd j)) → (∀ {j q a} → Nth j q a → j < n) → Σ Pos λ k → JoinT k end
          top zero    _ no = e₀ , Joining.oend y₀ ((e₀ , y₀ , ≼-refl {e₀}) , λ { _ (_ , _ , N) → ⊥-elim (nil (no N)) })
            where
              nil : ∀ {j} → j < 0 → ⊥
              nil ()
          top (suc n) h few = go (h (n<1+n n))
            where
              go : Σ Pos (LaneEnd n) → Σ Pos λ k → JoinT k end
              go (c , e@(q , a , s₁ , N , St , z)) = pick (≼-or-≻ e₀ c)
                where
                  over : ∀ {k} → c ≼ k → e₀ ≼ k → Done k
                  over {k} ck e₀k = (e₀ , y₀ , e₀k) , λ { x (j , a′ , N′) _ _ → lane-done x (prior e (few N′)) N′ }
                    where
                      lane-done : ∀ {j q a a′} → o q (out a) → (Σ Pos λ c′ → LaneEnd j c′ × c′ ≼ c) → Nth j q a′ → Ended (Lane q a) k
                      lane-done x (c′ , (_ , _ , s₂ , N₂ , St₂ , z₂) , le) N′ = as (nth-fun N′ N₂) x N₂ St₂ z₂
                        where
                          as : ∀ {q q₂ a a₂ s₂} → q ≡ q₂ → o q (out a) → Nth _ q₂ a₂ → Starts _ q₂ (Sched _) s₂ → Past (F a₂) s₂ c′ end → Ended (Lane q a) k
                          as refl x N₂ St₂ z₂ with InvAt.func io x (nth-val N₂)
                          ... | refl = c′ , (_ , _ , (N₂ , St₂) , z₂) , ≼-trans {c′} {c} {k} le ck

                  unqueued : Bounded.Queued 1 F o c → ⊥
                  unqueued (j , q′ , a′ , sb) = side (m<1+n⇒m<n∨m≡n (few (proj₁ sb)))
                    where
                      side : j < n ⊎ j ≡ n → ⊥
                      side (inj₁ lt)   = let (c′ , e′ , c′s) = ended-before (N , St) lt in
                        ≺-irrefl {c} (≺-trans {c} {c′} {c} (≺-trans {c} {c ⊕ [ ix 1 ]} {c′} (≺-ext c []) (after-seat sb e′)) (≺-trans {c′} {s₁} {c} c′s (proj₂ z)))
                      side (inj₂ refl) = ≺-irrefl {c} (≺-trans {c} {c ⊕ [ ix 1 ]} {c} (≺-ext c []) (after-seat sb e))

                  pick : e₀ ≼ c ⊎ c ≺ e₀ → Σ Pos λ k → JoinT k end
                  pick (inj₁ le) = c , Joining.lend (nth-val N) (n , a , N) (n , s₁ , (N , St) , z) (λ ()) unqueued (over (≼-refl {c}) le)
                  pick (inj₂ lt) = e₀ , Joining.oend y₀ (over (≺→≼ {c} {e₀} lt) (≼-refl {e₀}))

  ----------------------------------------------------------------------
  -- The whole, as far as it has few rows

  module Whole-run (fe : ∀ v → Few JoinT v) where

    region-all : ∀ {rows} → Region rows → Σ _ λ rs → Met K rs × outs rs ≡ rows
    region-all {rows} R = go (snoc-view rows)
      where
        go : rows ≡ [] ⊎ (Σ _ λ zs → Σ _ λ z → rows ≡ zs ++ [ z ]) → Σ _ λ rs → Met K rs × outs rs ≡ rows
        go (inj₁ eq)                  = [] , [] , sym eq
        go (inj₂ (zs , (k , b) , eq)) = region-met R eq (fe k)

    onto-within : ∀ {rx as t a bs u r} → Met o rx → timed rx ≡ as ∷ʳ (t , a) → Parts 0 as bs u → Met (events (f a)) r
                → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ t) (timed r)
    onto-within {rx} {bs = bs} {u} {r} mx eq ps mr = located (unsnoc _ (outs rx) eq) ps mr
      where
        located : ∀ {as t a} → (Σ _ λ vs → Σ _ λ z → outs rx ≡ vs ∷ʳ z × at vs ≡ as × (tick (proj₁ z) , proj₂ z) ≡ (t , a)) → Parts 0 as bs u → Met (events (f a)) r
                → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ t) (timed r)
        located (vs , (q , a) , eq , refl , refl) ps mr = numbered (last-first (proj₂ (firsts o mx)) eq)
          where
            numbered : (Σ ℕ λ i → Firsts o i vs × Nth i q a) → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ tick q) (timed r)
            numbered (i , fs , N) = seated (seat-for i N (parts-end fs ps))
              where
                T : Through i vs
                T = first-lanes fs (parts-end fs ps)

                known : at (Through.rows T) ≡ bs × Through.clock T ≡ u
                known = parts-fun (Through.parts T) ps

                seated : (Σ Pos λ s₁ → Sub i q s₁ a) → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ tick q) (timed r)
                seated (s₁ , sb) = shown (snoc-view r)
                  where
                    shown : r ≡ [] ⊎ (Σ _ λ ys → Σ _ λ z → r ≡ ys ++ [ z ]) → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ tick q) (timed r)
                    shown (inj₁ refl) = let (rs , m , e) = region-all (through-region T) in rs , m , trans (cong at e) (trans (proj₁ known) (sym (++-identityʳ bs)))
                    shown (inj₂ (ys , (k₀ , e) , refl)) = placed (proj₂ row) (Elsewhere.to-there (f a) at-root (okS sb) (proj₁ row) (proj₂ row))
                      where
                        row = run-row mr (∈-++⁺ʳ ys (here refl))

                        placed : Visible e → (Σ Pos λ k → Moved root s₁ k₀ k × _) → Σ _ λ rs → Met K rs × timed rs ≡ bs ++ later (u ⊔ tick q) (timed (ys ++ [ (k₀ , e) ]))
                        placed vi (k , mk , y) = let (rs , m , eq′) = region-all M.region in rs , m , trans (cong at eq′) (trans M.shown (cong₂ _++_ (proj₁ known) (cong₂ later (cong (_⊔ tick q) (proj₂ known)) (cong timed own-run))))
                          where
                            module M = More T sb (y , world-after (InvAt.world (LI sb) y) (InvAt.real (LI sb) y)) vi

                            one-place : M.k₀ ≡ k₀
                            one-place = trans (sym (Image.image-of s₁ root (turned M.from-root))) (Image.image-of s₁ root (turned mk))

                            own-run : M.own₀ ++ [ (M.k₀ , e) ] ≡ ys ++ [ (k₀ , e) ]
                            own-run = as one-place M.own
                              where
                                as : ∀ {k′} → k′ ≡ k₀ → Met (events (f a)) (M.own₀ ++ [ (k′ , e) ]) → M.own₀ ++ [ (k′ , e) ] ≡ ys ++ [ (k₀ , e) ]
                                as refl m = same-run (f a) M.own₀ ys m mr

  ----------------------------------------------------------------------
  -- Where nothing hangs, few rows

  module _ (lvs : Live s) (lvf : ∀ {q a} → o q (out a) → Live (f a)) where
    private
      Seated : ℕ → Set
      Seated j = Σ Pos λ q → Σ Pos λ s₁ → Σ A λ a → Sub j q s₁ a

      by-tick : ℕ → ∀ {j} → Seated j → List Pos
      by-tick T (_ , _ , a , sb) = proj₁ (live-at (f a) (lvf (nth-val (proj₁ sb))) (okS sb) T)

      first-by : ℕ → ∀ n → (∀ {j} → j < n → Seated j) → List Pos
      first-by T zero    h = []
      first-by T (suc n) h = by-tick T (h (n<1+n n)) ++ first-by T n (λ lt → h (m<n⇒m<1+n lt))

      among : ∀ T n (h : ∀ {j} → j < n → Seated j) {j q a k e} → j < n → (Σ Pos λ s₁ → Sub j q s₁ a × Past (F a) s₁ k e) → tick k ≤ T → k ∈ first-by T n h
      among T (suc n) h {j} {q} {a} {k} {e} lt (s₁ , sb , y , y′) le = side (m<1+n⇒m<n∨m≡n lt)
        where
          here-in : (z : Seated n) → j ≡ n → k ∈ by-tick T z
          here-in (q′ , s′ , a′ , sb′) refl = as (sub-fun sb sb′) sb′
            where
              as : ∀ {q′ s′ a′} → q ≡ q′ × a ≡ a′ × s₁ ≡ s′ → (sb′ : Sub n q′ s′ a′) → k ∈ proj₁ (live-at (f a′) (lvf (nth-val (proj₁ sb′))) (okS sb′) T)
              as (refl , refl , refl) sb′ = proj₂ (live-at (f a) (lvf (nth-val (proj₁ sb′))) (okS sb′) T) y le

          side : j < n ⊎ j ≡ n → k ∈ first-by T (suc n) h
          side (inj₁ lt′) = ∈-++⁺ʳ (by-tick T (h (n<1+n n))) (among T n (λ l → h (m<n⇒m<1+n l)) lt′ (s₁ , sb , y , y′) le)
          side (inj₂ eq)  = ∈-++⁺ˡ (here-in (h (n<1+n n)) eq)

    -- Every lane there is has a place to start.
    live-chain : ∀ {n} → (∀ {j} → j < n → Seated j) → (∀ {j q a} → Nth j q a → j < n)
               → ∀ T → Σ (List Pos) λ ks → ∀ {k e} → JoinT k e → tick k ≤ T → k ∈ ks
    live-chain {n} h few T = os ++ L.map (_⊕ [ ix 0 ]) os ++ ls ++ L.map (_⊕ [ ix 0 ]) ls , row
      where
        os = proj₁ (live-at s lvs at-root T)
        ls = first-by T n h

        src : ∀ {k e} → o k e → tick k ≤ T → k ∈ os
        src x le = proj₂ (live-at s lvs at-root T) x le

        in-lane : ∀ {q a k e} → Lane q a k e → tick k ≤ T → k ∈ ls
        in-lane (j , s₁ , sb , y) le = among T n h (few (proj₁ sb)) (s₁ , sb , y) le

        same-tick : ∀ q → tick q ≡ tick (q ⊕ [ ix 0 ])
        same-tick q = sym (effect-tick q [ ix 0 ])

        row : ∀ {k e} → JoinT k e → tick k ≤ T → k ∈ os ++ L.map (_⊕ [ ix 0 ]) os ++ ls ++ L.map (_⊕ [ ix 0 ]) ls
        row (Joining.val {q = q} x) le = ∈-++⁺ʳ os (∈-++⁺ˡ (∈-map⁺ (_⊕ [ ix 0 ]) (src x (≤-trans (≤-reflexive (same-tick q)) le))))
        row (Joining.step x) le             = ∈-++⁺ˡ (src x le)
        row (Joining.opin x) le             = ∈-++⁺ˡ (src x le)
        row (Joining.oend x _) le           = ∈-++⁺ˡ (src x le)
        row (Joining.opass x _) le          = ∈-++⁺ˡ (src x le)
        row (Joining.lane _ _ l _ _) le     = ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (∈-++⁺ˡ (in-lane l le)))
        row (Joining.lend _ _ l _ _ _) le   = ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (∈-++⁺ˡ (in-lane l le)))
        row (Joining.lpass _ _ l _ _ _) le  = ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (∈-++⁺ˡ (in-lane l le)))
        row (Joining.left _ _ l _ _) le     = ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (∈-++⁺ˡ (in-lane l le)))
        row (Joining.hand {c = c} _ _ l _ _) le =
          ∈-++⁺ʳ os (∈-++⁺ʳ (L.map (_⊕ [ ix 0 ]) os) (∈-++⁺ʳ ls (∈-map⁺ (_⊕ [ ix 0 ]) (in-lane l (≤-trans (≤-reflexive (same-tick c)) le)))))
        row (Joining.run () _) _
        row (Joining.rend () _ _) _
        row (Joining.rpass () _ _) _
        row (Joining.rhand () _) _

    -- Where every part completes, the whole does.
    chain-over : ∀ {vs u bs d} → Over s vs d → Parts 0 vs bs u → Over (concatMap f s) bs (u ⊔ d)
    chain-over ov@(rx , e₀ , m , refl , refl) ps = counted (firsts o m)
      where
        counted : (Σ ℕ λ n → Firsts o n (outs (rx ++ [ (e₀ , end) ]))) → Over (concatMap f s) _ (_ ⊔ tick e₀)
        counted (n , fs) = onto-whole (λ {v} _ → let (ks , h) = live-chain seats (few-values {rx = rx} m fs) (tick v) in ks , λ {k} x lt → h x (tick-≺ {k} {v} lt)) ov ps
          where
            seats : ∀ {j} → j < n → Seated j
            seats lt = let (_ , q , a , s₁ , N , St , _) = parts-end fs ps lt in q , s₁ , a , N , St
