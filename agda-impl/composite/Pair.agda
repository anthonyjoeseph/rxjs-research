{-# OPTIONS --safe --guardedness #-}

-- TWO PROGRAMS MERGED: `merge s t` shows the values of each at its own
-- slot, and ends where the later of them does.  Swapped, each program is
-- the same one in the other slot; where no tick has a value of both, the
-- slots decide nothing, so the merge does not depend on the order.
module composite.Pair where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (_≤_; _<_; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-antisym; ≤-reflexive; ≤∧≢⇒<; <-irrefl; <-≤-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; subst₂)

open import Tree using (of; merge)
open import denotation.Position using (Pos; ix; last; _⊕_; root; tick)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; at-out; on-out; at-end; _≺_; _≼_; Few; Ended; LaneOf;
  enter; ⟦_⟧; module Joining)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Modulus using (≼-split; ≺-irrefl; ≺-absurd; ≺-≼-≺; ≺→≼; ≼-refl; ≼-or-≻; ≼-trans)
open import denotation.Laws.Worlds using (Ok)
open import denotation.Laws.Worlds.Leaves using (of-reach)
open import denotation.Read using (Visible)
open import simultaneous.LaneHelp using (tick-≺)
open import simultaneous.Layers using (inv-at)
open import simultaneous.Relations using (events)
open import simultaneous.SObs using (SObs; plain)
open import composite.Living using (live-of; live-merged; few-by-tick)
open import composite.Merged using (module Merged; Covers; reached; val-end)
open import composite.Reading using (module Total; carries; at-root; module Elsewhere)
open import composite.Runs using (Live; _≈_)
open import composite.Shifted using (Moved; delayed; turned; under)
open import composite.Transfer using (module Shift)

tick-≼ : ∀ {k l} → k ≼ l → tick k ≤ tick l
tick-≼ {k} {l} le with ≼-split {k} {l} le
... | inj₁ lt   = tick-≺ {k} {l} lt
... | inj₂ refl = ≤-reflexive refl

≺-tick : ∀ {k l} → tick k < tick l → k ≺ l
≺-tick {k} {l} lt with ≼-or-≻ l k
... | inj₁ le  = ⊥-elim (<-irrefl refl (<-≤-trans lt (tick-≼ {l} {k} le)))
... | inj₂ lt′ = lt′

-- The later of two positions.
later : ∀ k l → Σ Pos λ m → k ≼ m × l ≼ m × (m ≡ k ⊎ m ≡ l)
later k l with ≼-or-≻ k l
... | inj₁ le = l , le , ≼-refl {l} , inj₂ refl
... | inj₂ lt = k , ≼-refl {k} , ≺→≼ {l} {k} lt , inj₁ refl

------------------------------------------------------------------------
-- The two slots

module Slots {A : Set} (s t : SObs [] A) where
  q₀ q₁ e₀ p₀ p₁ : Pos
  q₀ = root ⊕ [ ix 0 ]
  q₁ = root ⊕ [ ix 1 ]
  e₀ = root ⊕ [ last ]
  p₀ = q₀ ⊕ [ ix 1 ]
  p₁ = q₁ ⊕ [ ix 1 ]

  pick : Bool → SObs [] A
  pick b = if b then s else t

  src : SObs [] Bool
  src = of (true ∷ false ∷ [])

  open Merged pick src at-root public

  x₀ : o q₀ (out true)
  x₀ = at-out , of-reach root 0 _ {e = out true}

  x₁ : o q₁ (out false)
  x₁ = on-out at-out , of-reach root 0 _ {e = out false}

  y₀ : o e₀ end
  y₀ = on-out (on-out at-end) , of-reach root 0 _ {e = end}

  ok₀ : Ok (λ _ → ⊥) p₀
  ok₀ = ok-lane x₀
  ok₁ : Ok (λ _ → ⊥) p₁
  ok₁ = ok-lane x₁

  S T : Pos → Ev A → Set
  S = enter (⟦ plain s ⟧ []) p₀
  T = enter (⟦ plain t ⟧ []) p₁

  -- Each value, and what a value of the source is.
  split : ∀ {q b} → o q (out b) → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false)
  split (at-out , _)                 = inj₁ (refl , refl)
  split (on-out at-out , _)          = inj₂ (refl , refl)
  split (on-out (on-out ()) , _)

  covers : Covers src {root} ((q₀ , true , x₀) ∷ (q₁ , false , x₁) ∷ [])
  covers x with split x
  ... | inj₁ (refl , _) = _ , here refl , refl
  ... | inj₂ (refl , _) = _ , there (here refl) , refl

  few : Live s → Live t → ∀ v → Few JoinT v
  few ls lt = few-by-tick pick src at-root (live-merged pick src at-root (live-of _) (λ { {a = true} _ → ls ; {a = false} _ → lt }) _ covers)

  -- A value of the merge is one of a slot's.
  from-slot : ∀ {k a} → JoinT k (out a) → S k (out a) ⊎ T k (out a)
  from-slot (Joining.lane x _ (l , _) _ _) with split x
  ... | inj₁ (refl , refl) = inj₁ l
  ... | inj₂ (refl , refl) = inj₂ l
  from-slot (Joining.run () _)

  of-left : ∀ {k a} → S k (out a) → JoinT k (out a)
  of-left y = J.lane x₀ tt (past x₀ y) (λ ()) tt

  of-right : ∀ {k a} → T k (out a) → JoinT k (out a)
  of-right y = J.lane x₁ tt (past x₁ y) (λ ()) tt

  -- The merge is done where all three parts are.
  parts : ∀ {c} → Done c → Ended S c × Ended T c
  parts {c} ((e , y , le) , h) = part x₀ , part x₁
    where
      part : ∀ {q b} → o q (out b) → Ended (enter (⟦ plain (pick b) ⟧ []) (q ⊕ [ ix 1 ])) c
      part {q} x = let (d , (z , _) , dc) = h x tt (≺-≼-≺ {q} {e} {c} (val-end io x y) le) (λ ()) in d , z , dc

  whole-done : ∀ {c} → e₀ ≼ c → Ended S c → Ended T c → Done c
  whole-done {c} le (d , y , dc) (d′ , y′ , dc′) = (e₀ , y₀ , le) , λ x _ _ _ → by x
    where
      by : ∀ {q b} → o q (out b) → Ended (LaneOf F q b) c
      by x with split x
      ... | inj₁ (refl , refl) = d , past x₀ y , dc
      ... | inj₂ (refl , refl) = d′ , past x₁ y′ , dc′

  ends-by : ∀ {d d′ u} → S d end → T d′ end → tick d ≤ u → tick d′ ≤ u → Σ Pos λ k → JoinT k end × tick k ≤ u
  ends-by {d} {d′} {u} y y′ le le′ = close (finished (whole-done {n} en (d , y , ≼-trans {d} {m} {n} dm mn) (d′ , y′ , ≼-trans {d′} {m} {n} dm′ mn)))
    where
      m = proj₁ (later d d′)
      dm = proj₁ (proj₂ (later d d′))
      dm′ = proj₁ (proj₂ (proj₂ (later d d′)))
      is = proj₂ (proj₂ (proj₂ (later d d′)))
      n = proj₁ (later e₀ m)
      en = proj₁ (proj₂ (later e₀ m))
      mn = proj₁ (proj₂ (proj₂ (later e₀ m)))
      is′ = proj₂ (proj₂ (proj₂ (later e₀ m)))

      top : ∀ {m n} → (m ≡ d ⊎ m ≡ d′) → (n ≡ e₀ ⊎ n ≡ m) → tick n ≤ u
      top _           (inj₁ refl) = z≤n
      top (inj₁ refl) (inj₂ refl) = le
      top (inj₂ refl) (inj₂ refl) = le′

      close : Ended JoinT n → Σ Pos λ k → JoinT k end × tick k ≤ u
      close (k , z , kn) = k , z , ≤-trans (tick-≼ {k} {n} kn) (top is is′)

------------------------------------------------------------------------
-- Swapped

module Comm {A : Set} (s t : SObs [] A) (ls : Live s) (lt : Live t)
            (apart : ∀ {q r a b} → events s q (out a) → events t r (out b) → tick q ≢ tick r) where
  private
    module E = Slots s t
    module D = Slots t s

    open E using (p₀; p₁; ok₀; ok₁)

    X Y : Pos → Ev A → Set
    X = events (merge s t)
    Y = events (merge t s)

    data At : Pos → Pos → Set where
      left  : ∀ {k k′ a} → X k (out a) → Y k′ (out a) → E.S k (out a) → Moved p₀ p₁ k k′ → At k k′
      right : ∀ {k k′ a} → X k (out a) → Y k′ (out a) → E.T k (out a) → Moved p₁ p₀ k k′ → At k k′
      ends  : ∀ {k k′} → X k end → Y k′ end → At k k′

    -- Each slot is at tick 0, so a row keeps the tick it has at the root.
    same-tick : ∀ {b b′ k k′} → tick b ≡ 0 → tick b′ ≡ 0 → Moved b b′ k k′ → tick k ≡ tick k′
    same-tick e e′ m with delayed m
    ... | u , a , b rewrite e | e′ = trans a (sym b)

    never : ∀ {k l a b} → E.S k (out a) → E.T l (out b) → tick k ≢ tick l
    never {k} {l} x y eq = clash (Elsewhere.from-there s at-root ok₀ x tt) (Elsewhere.from-there t at-root ok₁ y tt)
      where
        clash : ∀ {a b} → (Σ Pos λ q → Moved root p₀ q k × events s q (out a)) → (Σ Pos λ r → Moved root p₁ r l × events t r (out b)) → ⊥
        clash (_ , m , x′) (_ , n , y′) = apart x′ y′ (trans (same-tick refl refl m) (trans eq (sym (same-tick refl refl n))))

    x-first : ∀ {k c a} → X k (out a) → X c end → k ≺ c
    x-first = val-end (inv-at (plain (merge s t)))
    y-first : ∀ {k c a} → Y k (out a) → Y c end → k ≺ c
    y-first = val-end (inv-at (plain (merge t s)))

    -- An end is matched with one no later.
    -- Two ends met by `k`, moved to the other slots, end the other merge by then.
    moved-by : ∀ {b b′ k} → tick b ≡ 0 → tick b′ ≡ 0 → ∀ {d c} → d ≼ k → Moved b b′ d c → tick c ≤ tick k
    moved-by {k = k} e e′ {d} le m = ≤-trans (≤-reflexive (sym (same-tick e e′ m))) (tick-≼ {d} {k} le)

    x-end : ∀ {k} → X k end → Σ Pos λ k′ → Y k′ end × tick k′ ≤ tick k
    x-end {k} (z , _) = go (E.parts (E.end-done z))
      where
        close : (Σ Pos λ k′ → D.JoinT k′ end × tick k′ ≤ tick k) → Σ Pos λ k′ → Y k′ end × tick k′ ≤ tick k
        close (k′ , z′ , le) = k′ , reached (D.few lt ls k′) (≼-refl {k′}) z′ , le

        both-ends : ∀ {d d′} → d ≼ k → d′ ≼ k → (Σ Pos λ c → Moved p₀ p₁ d c × D.T c end) → (Σ Pos λ c → Moved p₁ p₀ d′ c × D.S c end) → Σ Pos λ k′ → Y k′ end × tick k′ ≤ tick k
        both-ends dk dk′ (_ , m , w) (_ , m′ , w′) = close (D.ends-by w′ w (moved-by {k = k} refl refl dk′ m′) (moved-by {k = k} refl refl dk m))

        go : Ended E.S k × Ended E.T k → Σ Pos λ k′ → Y k′ end × tick k′ ≤ tick k
        go ((_ , y , dk) , (_ , y′ , dk′)) = both-ends dk dk′ (Elsewhere.to-there s ok₀ ok₁ y tt) (Elsewhere.to-there t ok₁ ok₀ y′ tt)

    y-end : ∀ {k} → Y k end → Σ Pos λ k′ → X k′ end × tick k′ ≤ tick k
    y-end {k} (z , _) = go (D.parts (D.end-done z))
      where
        close : (Σ Pos λ k′ → E.JoinT k′ end × tick k′ ≤ tick k) → Σ Pos λ k′ → X k′ end × tick k′ ≤ tick k
        close (k′ , z′ , le) = k′ , reached (E.few ls lt k′) (≼-refl {k′}) z′ , le

        both-ends : ∀ {d d′} → d ≼ k → d′ ≼ k → (Σ Pos λ c → Moved p₀ p₁ d c × E.T c end) → (Σ Pos λ c → Moved p₁ p₀ d′ c × E.S c end) → Σ Pos λ k′ → X k′ end × tick k′ ≤ tick k
        both-ends dk dk′ (_ , m , w) (_ , m′ , w′) = close (E.ends-by w′ w (moved-by {k = k} refl refl dk′ m′) (moved-by {k = k} refl refl dk m))

        go : Ended D.S k × Ended D.T k → Σ Pos λ k′ → X k′ end × tick k′ ≤ tick k
        go ((_ , y , dk) , (_ , y′ , dk′)) = both-ends dk dk′ (Elsewhere.to-there t ok₀ ok₁ y tt) (Elsewhere.to-there s ok₁ ok₀ y′ tt)

    on-time : ∀ {k k′} → At k k′ → tick k ≡ tick k′
    on-time (left _ _ _ m)  = same-tick refl refl m
    on-time (right _ _ _ m) = same-tick refl refl m
    on-time {k} {k′} (ends x y) = ≤-antisym (by-x (y-end y)) (by-y (x-end x))
      where
        by-x : (Σ Pos λ c → X c end × tick c ≤ tick k′) → tick k ≤ tick k′
        by-x (_ , x′ , le) = subst (λ c → tick c ≤ tick k′) (end-uniq (inv-at (plain (merge s t))) x′ x) le
        by-y : (Σ Pos λ c → Y c end × tick c ≤ tick k) → tick k′ ≤ tick k
        by-y (_ , y′ , le) = subst (λ c → tick c ≤ tick k) (end-uniq (inv-at (plain (merge t s))) y′ y) le

    -- Rows of two slots are a tick apart.
    across : ∀ {k k′ l l′} → tick k ≢ tick l → tick k ≡ tick k′ → tick l ≡ tick l′ → k ≺ l → k′ ≺ l′
    across {k} {k′} {l} {l′} ne e e′ lt = ≺-tick {k′} {l′} (subst₂ _<_ e e′ (≤∧≢⇒< (tick-≺ {k} {l} lt) ne))

    both : ∀ {k k′ l l′} → tick k ≢ tick l → tick k ≡ tick k′ → tick l ≡ tick l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    both {k} {k′} {l} {l′} ne e e′ = across {k} {k′} {l} {l′} ne e e′ , across {k′} {k} {l′} {l} (λ q → ne (trans e (trans q (sym e′)))) (sym e) (sym e′)

    ord : ∀ {k k′ l l′} → At k k′ → At l l′ → (k ≺ l → k′ ≺ l′) × (k′ ≺ l′ → k ≺ l)
    ord (left _ _ _ m)  (left _ _ _ n)  = Shift.cmp (under p₀ p₁) m n
    ord (right _ _ _ m) (right _ _ _ n) = Shift.cmp (under p₁ p₀) m n
    ord {k} {k′} {l} {l′} (left _ _ x m)  (right _ _ y n) = both {k} {k′} {l} {l′} (never x y) (same-tick refl refl m) (same-tick refl refl n)
    ord {k} {k′} {l} {l′} (right _ _ y m) (left _ _ x n)  = both {k} {k′} {l} {l′} (λ e → never x y (sym e)) (same-tick refl refl m) (same-tick refl refl n)
    ord (left x y _ _)  (ends z w) = (λ _ → y-first y w) , (λ _ → x-first x z)
    ord (right x y _ _) (ends z w) = (λ _ → y-first y w) , (λ _ → x-first x z)
    ord {k} {k′} {l} {l′} (ends z w) (left x y _ _)  = (λ lt → ⊥-elim (≺-absurd {k} {l} lt (x-first x z))) , (λ lt → ⊥-elim (≺-absurd {k′} {l′} lt (y-first y w)))
    ord {k} {k′} {l} {l′} (ends z w) (right x y _ _) = (λ lt → ⊥-elim (≺-absurd {k} {l} lt (x-first x z))) , (λ lt → ⊥-elim (≺-absurd {k′} {l′} lt (y-first y w)))
    ord {k} {k′} (ends z w) (ends z′ w′) = (λ lt → ⊥-elim (≺-irrefl {k} (subst (k ≺_) (sym (end-uniq (inv-at (plain (merge s t))) z z′)) lt)))
                                         , (λ lt → ⊥-elim (≺-irrefl {k′} (subst (k′ ≺_) (sym (end-uniq (inv-at (plain (merge t s))) w w′)) lt)))

    x-reached : ∀ {k e} → E.JoinT k e → X k e
    x-reached {k} = reached (E.few ls lt k) (≼-refl {k})
    y-reached : ∀ {k e} → D.JoinT k e → Y k e
    y-reached {k} = reached (D.few lt ls k) (≼-refl {k})

    there-on : ∀ {k e} → X k e → Visible e → Σ Pos λ k′ → At k k′ × Y k′ e
    there-on {k} {e = out a} x _ = go (E.from-slot (proj₁ x))
      where
        at-left : E.S k (out a) → (Σ Pos λ k′ → Moved p₀ p₁ k k′ × D.T k′ (out a)) → Σ Pos λ k′ → At k k′ × Y k′ (out a)
        at-left y (k′ , m , w) = k′ , left x (y-reached (D.of-right w)) y m , y-reached (D.of-right w)
        at-right : E.T k (out a) → (Σ Pos λ k′ → Moved p₁ p₀ k k′ × D.S k′ (out a)) → Σ Pos λ k′ → At k k′ × Y k′ (out a)
        at-right y (k′ , m , w) = k′ , right x (y-reached (D.of-left w)) y m , y-reached (D.of-left w)
        go : E.S k (out a) ⊎ E.T k (out a) → Σ Pos λ k′ → At k k′ × Y k′ (out a)
        go (inj₁ y) = at-left y (Elsewhere.to-there s ok₀ ok₁ y tt)
        go (inj₂ y) = at-right y (Elsewhere.to-there t ok₁ ok₀ y tt)
    there-on {e = end} x _ = let (k′ , y , _) = x-end x in k′ , ends x y , y
    there-on {e = skip} _ ()
    there-on {e = pin _} _ ()

    back-on : ∀ {k′ e} → Y k′ e → Visible e → Σ Pos λ k → At k k′ × X k e
    back-on {k′} {e = out a} x _ = go (D.from-slot (proj₁ x))
      where
        at-left : (Σ Pos λ k → Moved p₀ p₁ k′ k × E.T k (out a)) → Σ Pos λ k → At k k′ × X k (out a)
        at-left (k , m , w) = k , right (x-reached (E.of-right w)) x w (turned m) , x-reached (E.of-right w)
        at-right : (Σ Pos λ k → Moved p₁ p₀ k′ k × E.S k (out a)) → Σ Pos λ k → At k k′ × X k (out a)
        at-right (k , m , w) = k , left (x-reached (E.of-left w)) x w (turned m) , x-reached (E.of-left w)
        go : D.S k′ (out a) ⊎ D.T k′ (out a) → Σ Pos λ k → At k k′ × X k (out a)
        go (inj₁ y) = at-left (Elsewhere.to-there t ok₀ ok₁ y tt)
        go (inj₂ y) = at-right (Elsewhere.to-there s ok₁ ok₀ y tt)
    back-on {e = end} x _ = let (k′ , y , _) = y-end x in k′ , ends y x , y
    back-on {e = skip} _ ()
    back-on {e = pin _} _ ()

    module T = Total there-on back-on ord

  comm : merge s t ≈ merge t s
  comm = carries (merge s t) (merge t s) on-time T.there-on , carries (merge t s) (merge s t) (λ m → sym (on-time m)) T.back-on

merge-comm : ∀ {A} (s t : SObs [] A) → Live s → Live t
  → (∀ {q r a b} → events s q (out a) → events t r (out b) → tick q ≢ tick r) → merge s t ≈ merge t s
merge-comm s t ls lt apart = Comm.comm s t ls lt apart
