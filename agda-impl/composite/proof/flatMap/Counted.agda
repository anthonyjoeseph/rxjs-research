{-# OPTIONS --safe --guardedness #-}

-- HOW MANY LANES RUN AT ONCE, and in what order they start.  A program
-- `announced` reports where it opens and where it closes, so what a
-- subscriber to a join of such programs is shown tells of its lanes: the
-- tallies of `composite.proof.flatMap.Ledger`, read off where the join subscribes each.
module composite.proof.flatMap.Counted where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_; _∷ʳ_; [_])
import Data.List as Listᵇ
open import Data.List.Properties using (++-identityʳ; ++-assoc; map-++)
open import Data.List.Relation.Binary.Prefix.Heterogeneous using (Prefix)
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (<-cmp; <-irrefl; ≤-reflexive; +-suc; +-identityʳ; m+[n∸m]≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (mergeᶠ; flatMap)
open import denotation.EmissionSet using (Den; out; end; EmissionSet; LaneOf; Superseded; After; _≺_; _≼_; enter; ⟦_⟧; module Joining;
  module Bounded; module Values; module ExhaustOn)
open import denotation.Position using (Pos; ix; root; _⊕_; _≟ᵖ_)
open import denotation.Laws using (inv-⟦⟧)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.BoundedOrder using (module Order)
open import denotation.Laws.JoinInv using (module Kids)
open import denotation.Laws.Modulus using (≼-or-≻; ≼-split; ≺-irrefl; ≺-trans; ≺-≼-≺; ≼-≺-≺; ≺-absurd; ≺→≼; ≺-ext)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.Worlds using (InvAt; InvD; Ok; W⁼; plain-ix; inW; ok-in; ok-step; _⊑_; ⊑-≼; ⊑-trans; ⊑-snoc⁺; ⊕-injˡ)
open import denotation.Laws.Worlds.Leaves using (out-inj)
open import denotation.Read using (Visible; [])
open import adequacy.Complete using (reach)
open import adequacy.Simulated using () renaming (cursor to simulated)
open import library.Layers using (at-func; seen-at; module EachLayer)
open import library.Prefixes using (prefix-≡)
open import library.Stamps using (Met; outs-++; values)
open import library.Programs using (steady; events; Unbatched; plain)
open import composite.proof.flatMap.Announced using (module Told)
open import library.SameList using (Firsts; []; _▹_; firsts; firsts-last)
open import composite.proof.flatMap.Ledger using (Reports; Some; none; miss; hit; Given; []; _∷_; module Numbered; module Lone; module Newest)
open import library.Merged using (few-visible; reached)
open import library.OneByOne using (spaced)
open import composite.implementation.Operators using (Report; opened; said; closed; announced; exhaustMap; switchMap)
open import library.Reading using (at-root)
open import composite.proof.Shapes using (AtMost; Latest; started)

------------------------------------------------------------------------
-- Lanes wherever they are subscribed

-- Where a lane subscribed at `s` reports that it opened.
place : Pos → Pos
place s = ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

in-place : ∀ s → s ⊑ place s
in-place s = ⊑-trans {s} (⊑-snoc⁺ s) (⊑-trans {s ⊕ [ ix 0 ]} (⊑-snoc⁺ (s ⊕ [ ix 0 ])) (⊑-snoc⁺ ((s ⊕ [ ix 0 ]) ⊕ [ ix 1 ])))

module Lanes {A B : Set} (f : A → Unbatched steady [] B) {I : Set} (Sub : I → A → Pos → Set) (Shows : I → Pos → Set)
  (sub-ok : ∀ {i a s} → Sub i a s → Ok (λ _ → ⊥) s) (sub-fun : ∀ {i a a′ s s′} → Sub i a s → Sub i a′ s′ → a ≡ a′ × s ≡ s′) where

  F : A → Den (Report A B)
  F a = ⟦ plain (announced f a) ⟧ []ᴬ

  -- A lane's own reports.
  module Of {i a s} (sb : Sub i a s) = Told {ρ = []ᴬ} (λ ()) f a (sub-ok sb)

  Row : I → Pos → Report A B → Set
  Row i k r = Σ A λ a → Σ Pos λ s → Sub i a s × After (F a) s k (out r) × Shows i k

  -- Any report of a lane, read where it is subscribed.
  read : ∀ {i a s k r} (sb : Sub i a s) → Row i k r → Of.At sb k r
  read sb (_ , _ , sb′ , (y , _) , _) = by {sb = sb} (sub-fun sb sb′) sb′ y
    where
      by : ∀ {i a s a′ s′ k r} {sb : Sub i a s} → a ≡ a′ × s ≡ s′ → Sub i a′ s′ → enter (F a′) s′ k (out r) → Of.At sb k r
      by {sb = sb} (refl , refl) _ y = Of.told sb y

  -- Where a lane opens.
  opens-at : ∀ {i a s k a′} → Sub i a s → Row i k (opened a′) → a′ ≡ a × k ≡ place s
  opens-at sb w = Of.open-at sb (read sb w)

  opens : ∀ {i a s} → Sub i a s → Shows i (place s) → Row i (place s) (opened a)
  opens {i} {a} {s} sb sh = a , s , sb , Of.in-lane sb {place s} {opened a} (Of.opens sb) , sh

  module _ (down : ∀ {i x k} → x ≺ k → Shows i k → Shows i x) where

    -- A lane that ends has reported that it closed.
    closes : ∀ {i a s c} → Sub i a s → After (F a) s c end → (∀ {x} → x ≺ c → Shows i x) → Σ Pos λ x → Row i x (closed a) × x ≺ c
    closes {i} {a} {s} {c} sb (y , _) sh = by (Of.ended sb y)
      where
        by : (Σ Pos λ x → Of.Rows sb x (out (closed a)) × x ≺ c) → Σ Pos λ x → Row i x (closed a) × x ≺ c
        by (x , z , lt) = x , (a , s , sb , Of.in-lane sb {x} {closed a} z , sh lt) , lt

    reports : {t : EmissionSet (Report A B)} → (∀ {k e} → t k e → ∀ {e′} → t k e′ → e ≡ e′)
            → (∀ {k r} → t k (out r) → Σ I λ i → Row i k r)
            → (∀ {k e i x r} → t k e → Visible e → Row i x r → x ≼ k → t x (out r))
            → (∀ {i j k r r′} → Row i k r → Row j k r′ → i ≡ j) → Reports I t
    reports fu of sh one = record
      { Row = Row
      ; row-of = of
      ; shown = sh
      ; one-at = λ x y → out-inj (fu x y)
      ; one-row = one
      ; open-fun = open-fun
      ; close-fun = close-fun
      ; said-open = said-open
      ; closed-open = closed-open
      ; said-close = said-close
      }
      where
        open-fun : ∀ {i x y} → (Σ A λ a → Row i x (opened a)) → (Σ A λ a → Row i y (opened a)) → x ≡ y
        open-fun (_ , w@(_ , _ , sb , _)) (_ , w′) = trans (proj₂ (opens-at sb w)) (sym (proj₂ (opens-at sb w′)))

        close-fun : ∀ {i x y} → (Σ A λ a → Row i x (closed a)) → (Σ A λ a → Row i y (closed a)) → x ≡ y
        close-fun (_ , w@(_ , _ , sb , _)) (_ , w′) = Of.close-one sb (read sb w) (read sb w′)

        said-close : ∀ {i k a b y} → Row i k (said a b) → (Σ A λ a → Row i y (closed a)) → k ≺ y
        said-close w@(_ , _ , sb , _) (_ , w′) = Of.says-first sb (read sb w) (read sb w′)

        earlier : ∀ {i a s k a′} → Sub i a s → Shows i k → a′ ≡ a × place s ≺ k → Σ Pos λ x → Row i x (opened a′) × x ≺ k
        earlier {s = s} sb sh (refl , lt) = place s , opens sb (down lt sh) , lt

        said-open : ∀ {i k a b} → Row i k (said a b) → Σ Pos λ x → Row i x (opened a) × x ≺ k
        said-open w@(_ , _ , sb , _ , sh) = earlier sb sh (Of.says-after sb (read sb w))

        closed-open : ∀ {i k a} → Row i k (closed a) → Σ Pos λ x → Row i x (opened a) × x ≺ k
        closed-open w@(_ , _ , sb , _ , sh) = earlier sb sh (Of.closes-after sb (read sb w))

------------------------------------------------------------------------
-- A merge, `n` at a time

module Merges {A B : Set} (n : ℕ) (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) where
  private
    o : EmissionSet A
    o = events s

    io : InvAt (λ _ → ⊥) root o
    io = inv-⟦⟧ (plain s) []ᴬ (λ ()) root at-root

    G : A → Den (Report A B)
    G a = ⟦ plain (announced f a) ⟧ []ᴬ

    fi : ∀ a → InvD (λ _ → ⊥) (G a)
    fi a = inv-⟦⟧ (plain (announced f a)) []ᴬ (λ ())

    open Bounded n G o using (Kth; Starts; room; freed; queued; Sched; Ends; Sub)
    open Values o using (Nth)
    open Nths o using (nth-val; nth-fun)
    open BoundedI at-root n G fi io using (okS; sub-fun)
    open Order at-root n G fi io using (row-before; row-lane; module Before)

    Seat : ℕ → A → Pos → Set
    Seat i a s = Σ Pos λ q → Sub i q s a

    module L = Lanes f Seat (λ _ _ → ⊤) (λ sb → okS (proj₂ sb)) (λ sb sb′ → proj₂ (sub-fun (proj₂ sb) (proj₂ sb′)))

    whole : Unbatched steady [] (Report A B)
    whole = flatMap (mergeᶠ (just n)) (announced f) s

    row-of : ∀ {k r} → events whole k (out r) → Σ ℕ λ i → L.Row i k r
    row-of (Joining.lane {q = q} {a} _ _ (i , s₁ , sb , y) _ _ , _) = i , a , s₁ , (q , sb) , y , tt
    row-of (Joining.run () _ , _)

    shown : ∀ {k e i x r} → events whole k e → Visible e → L.Row i x r → x ≼ k → events whole x (out r)
    shown {i = i} z vi (a , s₁ , (q , sb) , y , _) le = reached (few-visible z vi) le (Joining.lane (nth-val (proj₁ sb)) (i , a , proj₁ sb) (i , s₁ , sb , y) (λ ()) tt)

    one-row : ∀ {i j k r r′} → L.Row i k r → L.Row j k r′ → i ≡ j
    one-row {i} {j} (_ , _ , (_ , sb) , y , _) (_ , _ , (_ , sb′) , y′ , _) = by (<-cmp i j)
      where
        by : _ → i ≡ j
        by (tri≈ _ eq _) = eq
        by (tri< lt _ _) = ⊥-elim (row-lane lt sb y tt sb′ y′)
        by (tri> _ _ gt) = ⊥-elim (row-lane gt sb′ y′ tt sb y)

    R : Reports ℕ (events whole)
    R = L.reports (λ _ _ → tt) (λ x y → at-func (plain whole) x y) row-of shown one-row

    -- A lane before one that has opened has.
    order : ∀ {i j y} → Reports.Opens R j y → i < j → ¬ ¬ Σ Pos λ x → Reports.Opens R i x × x ≺ y
    order {i} {j} {y} (_ , _ , s₂ , (q₂ , sb) , w , _) lt κ = Before.begun-down sb w tt lt (_ , _ , _ , sb , proj₂ w) λ (q , a , s₁ , sb₁ , early) →
      by sb₁ (L.Of.in-lane (q , sb₁) {place s₁} {opened a} (L.Of.opens (q , sb₁))) early
      where
        by : ∀ {q a s₁} → Sub i q s₁ a → After (G a) s₁ (place s₁) (out (opened a)) → s₁ ≺ y → ⊥
        by {q} {a} {s₁} sb₁ af early = κ (place s₁ , (a , a , s₁ , (q , sb₁) , af , tt)
          , row-before {e = out (opened a)} {e₀ = out (opened _)} (λ eq → <-irrefl eq lt) sb₁ af tt (in-place s₁) sb w tt early)

    nowhere : ∀ {P} j → Some P j 0
    nowhere zero    = none
    nowhere (suc j) = miss (nowhere j)

    -- As many ends as a count of them, each a lane closed.
    some : ∀ {P : ℕ → Set} {Q : Pos → Set} → (∀ {i c} → Ends i (Sched i) c → Q c → P i) → ∀ j {k} → Kth Q (Sched j) k → Some P j (suc k)
    some g zero    ()
    some g (suc j) {zero}  (inj₁ (_ , e , q))       = hit (nowhere j) (g e q)
    some g (suc j) {zero}  (inj₂ K)                 = miss (some g j K)
    some g (suc j) {suc k} (inj₁ ((_ , e , q) , K)) = hit (some g j K) (g e q)
    some g (suc j) {suc k} (inj₂ K)                 = miss (some g j K)

    -- And one opens only with a place free.
    full : ∀ {j y} → Reports.Opens R j y → Σ ℕ λ d → Some (λ i → Σ Pos λ x → Reports.Closes R i x × x ≺ y) j d × j < n + d
    full {j} {y} (_ , _ , s₁ , (q , _ , St) , (_ , sy) , _) = by St sy
      where
        Shut : ℕ → Set
        Shut i = Σ Pos λ x → Reports.Closes R i x × x ≺ y

        shut : ∀ {i c} → Ends i (Sched i) c → c ≺ y → Shut i
        shut {i} {c} (q , a , s₁ , N , St , w) lt = closed-by (L.closes (λ _ _ → tt) (q , N , St) w (λ _ → tt))
          where
            closed-by : (Σ Pos λ x → L.Row i x (closed a) × x ≺ c) → Shut i
            closed-by (x , cl , xc) = x , (a , cl) , ≺-trans {x} {c} {y} xc lt

        fits : n ≤ j → j < n + suc (j ∸ n)
        fits le = ≤-reflexive (trans (cong suc (sym (m+[n∸m]≡n le))) (sym (+-suc n (j ∸ n))))

        by : ∀ {s₁} → Starts j q (Sched j) s₁ → s₁ ≺ y → Σ ℕ λ d → Some Shut j d × j < n + d
        by (room lt) _ = 0 , nowhere j , subst (j <_) (sym (+-identityʳ n)) lt
        by (freed le K) sy = suc (j ∸ n) , some (λ {_} {c} e cq → shut e (≺-trans {c} {q} {y} cq (≺-trans {q} {q ⊕ [ ix 1 ]} {y} (≺-ext q []) sy))) j K , fits le
        by (queued {c₁} le _ _ K _) sy = suc (j ∸ n) , some (λ {_} {c} e cc → shut e (≼-≺-≺ {c} {c₁} {y} cc (≺-trans {c₁} {c₁ ⊕ [ ix 1 ]} {y} (≺-ext c₁ []) sy))) j K , fits le

    module N = Numbered R n order full

  bounded : ∀ {rs} → Met (events whole) rs → AtMost n 0 (values rs)
  bounded m = N.bounded (N.walk N.start m)

  private
    -- One list to so many first values.
    firsts-fun : ∀ {i vs ws} → Firsts o i vs → Firsts o i ws → vs ≡ ws
    firsts-fun []       []       = refl
    firsts-fun (fs ▹ N) (gs ▹ M) = snoc (firsts-fun fs gs) (nth-fun N M) (nth-val N) (nth-val M)
      where
        snoc : ∀ {vs ws q q′} {a a′ : A} → vs ≡ ws → q ≡ q′ → o q (out a) → o q′ (out a′) → vs ∷ʳ (q , a) ≡ ws ∷ʳ (q′ , a′)
        snoc refl refl x x′ with out-inj (InvAt.func io x x′)
        ... | refl = refl

    -- The first of a source's values are met by some run of it.
    met : ∀ {i ws} → Firsts o i ws → Σ _ λ rs′ → Met o rs′ × Listᵇ.map proj₂ ws ≡ values rs′
    met [] = [] , [] , refl
    met (_▹_ {vs = vs} {q} {a} fs N) = to (reach (plain s) (simulated (plain s)) [] (seen-at (plain s) (nth-val N) tt) tt tt)
      where
        to : (Σ _ λ rx → Met o (rx ++ [ (q , out a) ])) → Σ _ λ rs′ → Met o rs′ × Listᵇ.map proj₂ (vs ∷ʳ (q , a)) ≡ values rs′
        to (rx , m) = rx ++ [ (q , out a) ] , m ,
          cong (Listᵇ.map proj₂) (trans (cong (_∷ʳ (q , a)) (firsts-fun fs (firsts-last o (proj₂ (firsts o m)) (outs-++ rx _) N))) (sym (outs-++ rx _)))

    -- Lane `i` is the `i`-th value's.
    listed : ∀ {m as vs} → Given (λ i a → Σ Pos λ x → L.Row i x (opened a)) m as → Firsts o m vs → Σ ℕ λ m′ → Σ _ λ ws → Firsts o m′ ws × Listᵇ.map proj₂ ws ≡ Listᵇ.map proj₂ vs ++ as
    listed {vs = vs} [] fs = _ , vs , fs , sym (++-identityʳ _)
    listed {as = a ∷ as} {vs} ((_ , w@(_ , _ , sb , _)) ∷ g) fs with L.opens-at sb w
    ... | refl , _ = let (m′ , ws , gs , eq) = listed g (fs ▹ proj₁ (proj₂ sb)) in
      m′ , ws , gs , trans eq (trans (cong (_++ as) (map-++ proj₂ vs _)) (++-assoc (Listᵇ.map proj₂ vs) (a ∷ []) as))

  in-order : ∀ {rs} → Met (events whole) rs → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (started (values rs)) (values rs′)
  in-order m = let (_ , ws , fs , eq) = listed (N.in-order (N.walk N.start m)) [] ; (rs′ , m′ , eq′) = met fs in rs′ , m′ , prefix-≡ (trans (sym eq) eq′)

------------------------------------------------------------------------
-- An exhaust or a switch: a lane at its value's second child

module Singles {A B : Set} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) where
  private
    o : EmissionSet A
    o = events s

    io : InvAt (λ _ → ⊥) root o
    io = inv-⟦⟧ (plain s) []ᴬ (λ ()) root at-root

    func : ∀ {q e e′} → o q e → o q e′ → e ≡ e′
    func = InvAt.func io

    G : A → Den (Report A B)
    G a = ⟦ plain (announced f a) ⟧ []ᴬ

    Seat : Pos → A → Pos → Set
    Seat q a s₁ = o q (out a) × s₁ ≡ q ⊕ [ ix 1 ]

    seat-ok : ∀ {q a s₁} → Seat q a s₁ → Ok (λ _ → ⊥) s₁
    seat-ok {q} (x , refl) = ok-step q (ok-in at-root (InvAt.world io x) (InvAt.real io x))

    seat-fun : ∀ {q a a′ s₁ s₂} → Seat q a s₁ → Seat q a′ s₂ → a ≡ a′ × s₁ ≡ s₂
    seat-fun (x , refl) (x′ , refl) = out-inj (func x x′) , refl

    module L (Shows : Pos → Pos → Set) = Lanes f Seat Shows seat-ok seat-fun

    -- Two values' lanes share no place.
    one-row : ∀ {Shows i j k r r′} → L.Row Shows i k r → L.Row Shows j k r′ → i ≡ j
    one-row {i = i} {j} {k} (a , _ , (x , refl) , (y , _) , _) (a′ , _ , (x′ , refl) , (y′ , _) , _) with i ≟ᵖ j
    ... | yes eq = eq
    ... | no ne  = ⊥-elim (Kids.kids at-root io x x′ plain-ix plain-ix (λ eq → ne (⊕-injˡ i j eq)) (world x y) (world x′ y′))
      where
        world : ∀ {q a k e} → o q (out a) → enter (G a) (q ⊕ [ ix 1 ]) k e → W⁼ (λ _ → ⊥) (q ⊕ [ ix 1 ]) k
        world {a = a} x y = inW (InvAt.world (inv-⟦⟧ (plain (announced f a)) []ᴬ (λ ()) _ (seat-ok (x , refl))) y)

    under-place : ∀ q → q ⊑ place (q ⊕ [ ix 1 ])
    under-place q = ⊑-trans {q} (⊑-snoc⁺ q) (in-place (q ⊕ [ ix 1 ]))

    -- A lane opens before every later value.
    opens-by : ∀ {q q′ a a′} → o q (out a) → o q′ (out a′) → q ≺ q′ → place (q ⊕ [ ix 1 ]) ≺ q′
    opens-by {q} {q′} x x′ lt = let (ys , eq) = under-place q in subst (_≺ q′) (sym eq) (EachLayer.past-under {Y = A} (λ _ → []) (⟦ plain s ⟧ []ᴬ) root io x x′ lt ys)

    -- So lanes open in the order of their values.
    of-order : ∀ {q q′ a a′} → o q (out a) → o q′ (out a′) → place (q ⊕ [ ix 1 ]) ≺ place (q′ ⊕ [ ix 1 ]) → q ≺ q′
    of-order {q} {q′} x x′ lt = [ (λ le → ⊥-elim (back (≼-split {q′} {q} le))) , (λ lt → lt) ]′ (≼-or-≻ q′ q)
      where
        back : q′ ≺ q ⊎ q′ ≡ q → ⊥
        back (inj₂ refl) = ≺-irrefl {place (q ⊕ [ ix 1 ])} lt
        back (inj₁ gt)   = ≺-absurd {place (q ⊕ [ ix 1 ])} {place (q′ ⊕ [ ix 1 ])} lt (≺-≼-≺ {place (q′ ⊕ [ ix 1 ])} {q} {place (q ⊕ [ ix 1 ])} (opens-by x′ x gt) (⊑-≼ {q} (under-place q)))

    -- A lane that opens later is a later value's, and lies past it.
    later : ∀ {Shows i j x y a a′} → L.Row Shows i x (opened a) → L.Row Shows j y (opened a′) → x ≺ y → i ≺ j × j ≼ y
    later {Shows} {i} {j} {x} {y} w@(_ , _ , sb , _) w′@(_ , _ , sb′ , _) lt =
      by (proj₁ sb) (proj₂ sb) (proj₁ sb′) (proj₂ sb′) (proj₂ (L.opens-at Shows sb w)) (proj₂ (L.opens-at Shows sb′ w′))
      where
        by : ∀ {a a′ s₁ s₂} → o i (out a) → s₁ ≡ i ⊕ [ ix 1 ] → o j (out a′) → s₂ ≡ j ⊕ [ ix 1 ] → x ≡ place s₁ → y ≡ place s₂ → i ≺ j × j ≼ y
        by v refl v′ refl e e′ = of-order v v′ (subst₂ _≺_ e e′ lt) , subst (j ≼_) (sym e′) (⊑-≼ {j} (under-place j))

  ----------------------------------------------------------------------
  -- Exhaust

  private
    exhausted : Unbatched steady [] (Report A B)
    exhausted = exhaustMap (announced f) s

    module X = ExhaustOn (LaneOf G) o
    module E = L (λ q _ → X.Run q)

    RE : Reports Pos (events exhausted)
    RE = E.reports (λ _ r → r) (λ x y → at-func (plain exhausted) x y) row-of shown one-row
      where
        row-of : ∀ {k r} → events exhausted k (out r) → Σ Pos λ q → E.Row q k r
        row-of (Joining.lane {q = q} {a} x r y _ _ , _) = q , a , q ⊕ [ ix 1 ] , (x , refl) , y , r
        row-of (Joining.run () _ , _)
        shown : ∀ {k e q x r} → events exhausted k e → Visible e → E.Row q x r → x ≼ k → events exhausted x (out r)
        shown z vi (_ , _ , (x , refl) , y , r) le = reached (few-visible z vi) le (Joining.lane x r y (λ ()) tt)

    -- The lane of the value at `q` has ended before `q′`.
    Over : Pos → Pos → Set
    Over q q′ = Σ A λ a → Σ Pos λ c → o q (out a) × LaneOf G q a c end × c ≺ q′

    over-join : ∀ {x y z} → Over x y → Over y z → Over x z
    over-join {x} {y} {z} (a , c , v , l , cy) (_ , c′ , _ , l′ , c′z) =
      a , c , v , l , ≺-trans {c} {y} {z} cy (≺-trans {y} {y ⊕ [ ix 1 ]} {z} (≺-ext y []) (≺-trans {y ⊕ [ ix 1 ]} {c′} {z} (proj₂ l′) c′z))

    lone : ∀ {i j x y} → Reports.Opens RE i x → Reports.Opens RE j y → x ≺ y → Σ Pos λ z → Reports.Closes RE i z × z ≺ y
    lone {i} {j} {x} {y} (_ , w@(_ , _ , _ , _ , r)) (_ , w′@(_ , _ , _ , _ , r′)) lt = by (later w w′ lt)
      where
        closed-by : ∀ {a c} → c ≺ y → (Σ Pos λ z → E.Row i z (closed a) × z ≺ c) → Σ Pos λ z → Reports.Closes RE i z × z ≺ y
        closed-by {a} {c} cy (z , cl , zc) = z , (a , cl) , ≺-trans {z} {c} {y} zc cy

        by : i ≺ j × j ≼ y → Σ Pos λ z → Reports.Closes RE i z × z ≺ y
        by (ij , jy) = go (spaced G o func Over (λ {a} {b} {c} → over-join {a} {b} {c}) (λ v l cz → _ , _ , v , l , cz) {j} {j} r′ {i} r (≺→≼ {i} {j} ij))
          where
            go : i ≡ j ⊎ Over i j → Σ Pos λ z → Reports.Closes RE i z × z ≺ y
            go (inj₁ refl) = ⊥-elim (≺-irrefl {i} ij)
            go (inj₂ (a , c , v , l , cj)) = closed-by {a} {c} (≺-≼-≺ {c} {j} {y} cj jy) (E.closes (λ _ r → r) (v , refl) l (λ _ → r))

    module N₁ = Lone RE lone

  exhaust-one : ∀ {rs} → Met (events exhausted) rs → AtMost 1 0 (values rs)
  exhaust-one = N₁.walk N₁.start

  ----------------------------------------------------------------------
  -- Switch

  private
    switched : Unbatched steady [] (Report A B)
    switched = switchMap (announced f) s

    module S = L (λ q k → ¬ Superseded o q k)

    below : ∀ {q x k} → x ≺ k → ¬ Superseded o q k → ¬ Superseded o q x
    below {x = x} {k} lt un (q′ , a , v , qq′ , q′x) = un (q′ , a , v , qq′ , ≺-trans {q′} {x} {k} q′x lt)

    RS : Reports Pos (events switched)
    RS = S.reports (λ {q} → below {q}) (λ x y → at-func (plain switched) x y) row-of shown (one-row {λ q k → ¬ Superseded o q k})
      where
        row-of : ∀ {k r} → events switched k (out r) → Σ Pos λ q → S.Row q k r
        row-of (Joining.lane {q = q} {a} x _ y un _ , _) = q , a , q ⊕ [ ix 1 ] , (x , refl) , y , un
        row-of (Joining.run () _ , _)
        shown : ∀ {k e q x r} → events switched k e → Visible e → S.Row q x r → x ≼ k → events switched x (out r)
        shown z vi (_ , _ , (x , refl) , y , un) le = reached (few-visible z vi) le (Joining.lane x tt y un tt)

    cut : ∀ {i j x y k r} → Reports.Opens RS i x → Reports.Opens RS j y → x ≺ y → Reports.Row RS i k r → y ≺ k → ⊥
    cut {i} {j} {x} {y} {k} (_ , w) (_ , w′@(_ , _ , (v′ , _) , _)) lt (_ , _ , _ , _ , un) yk = by (later w w′ lt)
      where
        by : i ≺ j × j ≼ y → ⊥
        by (ij , jy) = un (j , _ , v′ , ij , ≼-≺-≺ {j} {y} {k} jy yk)

    module N₂ = Newest RS cut

  switch-last : ∀ {rs} → Met (events switched) rs → Latest nothing (values rs)
  switch-last = N₂.walk N₂.start

------------------------------------------------------------------------
-- The laws

merge-bounded : ∀ {A B} n (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) {rs}
  → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs → AtMost n 0 (values rs)
merge-bounded n f s = Merges.bounded n f s

exhaust-bounded : ∀ {A B} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) {rs}
  → Met (events (exhaustMap (announced f) s)) rs → AtMost 1 0 (values rs)
exhaust-bounded f s = Singles.exhaust-one f s

switch-latest : ∀ {A B} (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) {rs}
  → Met (events (switchMap (announced f) s)) rs → Latest nothing (values rs)
switch-latest f s = Singles.switch-last f s

lanes-in-order : ∀ {A B} n (f : A → Unbatched steady [] B) (s : Unbatched steady [] A) {rs}
  → Met (events (flatMap (mergeᶠ (just n)) (announced f) s)) rs
  → Σ _ λ rs′ → Met (events s) rs′ × Prefix _≡_ (started (values rs)) (values rs′)
lanes-in-order n f s = Merges.in-order n f s
