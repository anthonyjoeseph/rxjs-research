{-# OPTIONS --safe --guardedness #-}

-- A VALUE WAITING AT A LANE'S END: its lane begun before the end, or a
-- lane queued there.  The lanes before the first one not begun by the
-- end are counted (`Census`): the dead among them leave exactly the
-- slots, so the queue's head starts one step below the end (`head-at`).
-- Which lanes are begun, and which ended, is not decidable, so the count
-- is taken classically.
module adequacy.QueuedAt where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_]; length)
open import Data.List.Properties using (length-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; z≤n; s≤s; _≟_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; ≤-pred; <-cmp; m≤n⇒m<n∨m≡n; n<1+n; m<n⇒m<1+n; ≤-trans; m+n≤o⇒m≤o∸n;
  m+n∸n≡m; m≤n+m; <⇒≱; ∸-monoˡ-≤; +-∸-assoc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable.Core using (¬¬-excluded-middle)

open import denotation.Position using (Pos)
open import denotation.EmissionSet using (EmissionSet; Den; out; end; enter; Few; After; _≺_; _≼_; module Bounded; module Values)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-irrefl; ≺-trans; ≼-refl; ≼-≺-≺; ≼-split; few-ind)
open import denotation.Laws.Worlds using (Ok; InvAt; InvD; here; _⊑_; world-after; PinBy)
open import denotation.Laws.Fold using (latest)
open import denotation.Laws.Nth using (module Nths)
open import denotation.Laws.BoundedInv using (module BoundedI)
open import denotation.Laws.BoundedOrder using (module Order)
open import adequacy.Cursor using (bef) renaming (Nths to Listed)
open import adequacy.Census using (module Count)

------------------------------------------------------------------------
-- A value with few rows before it has an index.

module _ {A : Set} (t : EmissionSet A) where
  open Values t using (Nth; first; next)

  few-nth : ∀ {w} → Few t w → ∀ {a} → t w (out a) → ¬ ¬ Σ ℕ λ i → Nth i w a
  few-nth = few-ind (λ w → ∀ {a} → t w (out a) → ¬ ¬ Σ ℕ λ i → Nth i w a) by-latest
    where
      Val : Pos → Set
      Val k = Σ A λ a → t k (out a)
      by-latest : ∀ {w} → Few t w → (∀ {v e} → t v e → v ≺ w → ∀ {a} → t v (out a) → ¬ ¬ Σ ℕ λ i → Nth i v a)
           → ∀ {a} → t w (out a) → ¬ ¬ Σ ℕ λ i → Nth i w a
      by-latest {w} (ks , h) ih x ¬N = latest Val w ks λ
        { (inj₁ none) → ¬N (0 , first x λ y kw → none (h y kw) (_ , y) kw)
        ; (inj₂ (v , (_ , xv) , vw , mx)) → ih xv vw xv λ
            { (i , nv) → ¬N (suc i , next nv x vw λ y vk kw → mx (h y kw) (_ , y) kw vk) } }

module QueuedAt {A B H at} (ok : Ok H at) (m : ℕ) (F : A → Den B) (fi : ∀ a → InvD H (F a)) {O : EmissionSet A} (Io : InvAt H at O) where
  open Bounded m F O
  open Values O using (Nth; first; next)
  open Count ok m F fi Io using (Census; c-nil; c-dead; c-on; cen-lo; cen-hi; head-at; nths-snoc; ends-at; kth-le)
  open BoundedI ok m F fi Io using (kth-cons; sub-fun; LI)
  open Order ok m F fi Io using (Early; module Before; val-fun; nth-down; lt-or-ge) renaming (row-before to lane-before)
  open Nths O using (nth-val; nth-fun; nth-lt)

  private
    no-pin : ∀ {c} {b : B} → PinBy c (out b) → ⊥
    no-pin (_ , () , _)

    no-eo : ∀ {b : B} → end ≡ out b → ⊥
    no-eo ()

    -- A lane's value lies before its end.
    own-before : ∀ {i q a s y b c} → Sub i q s a → enter (F a) s y (out b) → enter (F a) s c end → y ≺ c
    own-before {a = a} {s} {y} {c = c} sb ry rc with ≼-or-≻ c y
    ... | inj₂ lt = lt
    ... | inj₁ le = ⊥-elim ([ (λ lt → no-pin (InvAt.quiet (LI sb) rc ry lt))
                            , (λ eq → no-eo (InvAt.func (LI sb) rc (subst (λ z → enter (F a) s z _) (sym eq) ry))) ]′ (≼-split {c} {y} le))

  -- A LANE'S VALUE UNDER ITS SUBSCRIPTION LIES BEFORE A LANE'S END PAST
  -- THAT SUBSCRIPTION: the end is the same lane's, or another's apart, or
  -- queued past the first lane's end.
  row-before : ∀ {i q a s y b j₀ q₀ a₀ s₀ c₀} → Sub i q s a → enter (F a) s y (out b) → s ⊑ y
             → Sub j₀ q₀ s₀ a₀ → After (F a₀) s₀ c₀ end → s ≺ c₀ → y ≺ c₀
  row-before {i} {j₀ = j₀} sb ry sy sb₀ af₀ sc with i ≟ j₀
  ... | no ne = lane-before ne sb (ry , world-after (InvAt.world (LI sb) ry) (InvAt.real (LI sb) ry)) tt sy sb₀ af₀ tt sc
  ... | yes refl with sub-fun sb sb₀
  ...   | refl , refl , refl = own-before sb ry (proj₁ af₀)

  ------------------------------------------------------------------------
  -- The values and lanes, by index

  private
    -- The value at a later index lies later.
    nth-le : ∀ {i j q q′ a a′} → j ≤ i → Nth j q′ a′ → Nth i q a → q′ ≼ q
    nth-le {q = q} {q′} le nj ni with m≤n⇒m<n∨m≡n le
    ... | inj₁ lt   = λ qq → ≺-irrefl {q} (≺-trans {q} {q′} {q} qq (nth-lt lt nj ni))
    ... | inj₂ refl with nth-fun nj ni
    ...   | refl = ≼-refl {q}

    -- A value listed between its first and last index is listed.
    in-ls : ∀ {i j q a} xs → Listed O i xs → i ≤ j → j < i + length xs → Nth j q a → (q , a) ∈ xs
    in-ls {i} {j} [] _ le lt _ = ⊥-elim (<⇒≱ lt (subst (_≤ j) (sym (+-identityʳ i)) le))
    in-ls {i} {j} ((q′ , a′) ∷ xs) (nx , ns) le lt nj with m≤n⇒m<n∨m≡n le
    ... | inj₂ refl with val-fun nx nj
    ...   | refl , refl = here refl
    in-ls {i} {j} ((q′ , a′) ∷ xs) (nx , ns) le lt nj | inj₁ i<j =
      there (in-ls xs ns i<j (subst (j <_) (+-suc′ i (length xs)) lt) nj)
      where
        +-suc′ : ∀ a b → a + suc b ≡ suc a + b
        +-suc′ zero    b = refl
        +-suc′ (suc a) b = cong suc (+-suc′ a b)

  -- Lane i begun by `c₀` is its value's.
  early-at : ∀ {c₀ i q a} → Early c₀ i → Nth i q a → Σ Pos λ s → Sub i q s a × s ≺ c₀
  early-at (_ , _ , s , (nq , st) , sc) n with val-fun nq n
  ... | refl , refl = s , (nq , st) , sc

  ------------------------------------------------------------------------
  -- The census before a lane's end.

  private
    -- The lanes before the first not begun.
    least : ∀ c₀ n → ¬ ¬ ((∀ {j} → j < n → Early c₀ j) ⊎ Σ ℕ λ h → h < n × ¬ Early c₀ h × (∀ {j} → j < h → Early c₀ j))
    least c₀ zero κ = κ (inj₁ λ ())
    least c₀ (suc n) κ = least c₀ n λ
      { (inj₂ (h , h<n , nh , bl)) → κ (inj₂ (h , m<n⇒m<1+n h<n , nh , bl))
      ; (inj₁ all) → ¬¬-excluded-middle {A = Early c₀ n} λ
          { (yes e) → κ (inj₁ λ {j} j<1+n → [ all , (λ { refl → e }) ]′ (m≤n⇒m<n∨m≡n (≤-pred j<1+n)))
          ; (no ne) → κ (inj₂ (n , n<1+n n , ne , all)) } }

    -- Their values, in order.
    listing : ∀ c₀ h → (∀ {j} → j < h → Early c₀ j) → Σ (List (Pos × A)) λ vs → Listed O 0 vs × length vs ≡ h
    listing c₀ zero _ = [] , _ , refl
    listing c₀ (suc h) bl =
      let (vs , Lv , eq) = listing c₀ h (λ lt → bl (m<n⇒m<1+n lt))
          (q , a , _ , (nq , _) , _) = bl (n<1+n h)
      in vs ++ [ (q , a) ] , nths-snoc vs Lv (subst (λ k → Nth k q a) (sym eq) nq)
       , trans (length-++ vs) (trans (+-comm (length vs) 1) (cong suc eq))

    -- Each lane dead, its end before `c₀`; or on, its end at or past it.
    census : ∀ c₀ vs N → (∀ {j q a} → j < N → Nth j q a → (q , a) ∈ vs) → ¬ ¬ Σ ℕ λ d → Census (bef c₀) vs N d
    census c₀ vs zero _ κ = κ (0 , c-nil)
    census c₀ vs (suc N) inv κ = census c₀ vs N (λ lt → inv (m<n⇒m<1+n lt)) λ (d , cs) →
      ¬¬-excluded-middle {A = Σ Pos λ c → Ends N (Sched N) c × c ≺ c₀} λ
        { (yes (c , e , cc)) → κ (suc d , c-dead cs e (λ o → o cc))
        ; (no ne) → κ (d , c-on cs λ {c} e@(q , a , s , nq , st , af) →
            c , (q , a , inv (n<1+n N) nq , ends-at nq e , (λ ()) , (λ cc → ne (c , e , cc))) , ≼-refl {c}) }

  ------------------------------------------------------------------------
  -- A VALUE BEFORE A LANE'S END IS BEGUN BY IT, OR A LANE IS QUEUED AT IT.

  queued-at : ∀ {q₀ a₀ c₀ iv qv av} → Lane q₀ a₀ c₀ end → Nth iv qv av → qv ≺ c₀ → ¬ ¬ (Early c₀ iv ⊎ Queued c₀)
  queued-at {q₀} {a₀} {c₀} {iv} {qv} {av} (j₀ , s₀ , sb₀ , af₀) nv qvc κ = least c₀ (suc iv) λ
    { (inj₁ all) → κ (inj₁ (all (n<1+n iv)))
    ; (inj₂ (h , h<iv , nh , bl)) → after h (≤-pred h<iv) nh bl }
    where
      e₀ : Early c₀ j₀
      e₀ = q₀ , a₀ , s₀ , sb₀ , proj₂ af₀

      -- Every lane before index `length vs` begun, that one not.
      fin : ∀ vs → Listed O 0 vs → ∀ {qh ah} → Nth (length vs) qh ah → qh ≺ c₀ → j₀ < length vs
          → ¬ Early c₀ (length vs) → (∀ {j} → j < length vs → Early c₀ j) → ⊥
      fin vs Lv {qh} {ah} nqh qhc j₀<h nh bl = census c₀ vs (length vs) (λ lt nj → in-ls vs Lv z≤n lt nj) λ (d , cs) →
        [ (λ full → κ (inj₂ (full-head d cs full))) , short d cs ]′ (count d)
        where
          count : ∀ d → d + m ≡ length vs ⊎ ¬ (d + m ≡ length vs)
          count d with d + m ≟ length vs
          ... | yes e = inj₁ e
          ... | no ne = inj₂ ne

          -- Every slot taken: the queue's head starts below the end.
          full-head : ∀ d → Census (bef c₀) vs (length vs) d → d + m ≡ length vs → Queued c₀
          full-head d cs full =
            let (i , sb) = head-at Lv cs full (λ o → o qhc) nqh {ws = []}
                             (q₀ , a₀ , in-ls vs Lv z≤n j₀<h (proj₁ sb₀) , (j₀ , s₀ , sb₀ , af₀) , (λ ()) , ≼-refl {c₀})
                             (λ (_ , _ , _ , _ , _ , o) → o)
            in i , qh , ah , sb

          -- More running than the slots: the latest lane began with the
          -- dead too few.  Fewer: lane `length vs` began by the end.
          short : ∀ d → Census (bef c₀) vs (length vs) d → ¬ (d + m ≡ length vs) → ⊥
          short d cs ne with <-cmp (d + m) (length vs)
          ... | tri≈ _ e _ = ne e
          ... | tri< dm<h _ _ = over (length vs) dm<h bl cs
            where
              over : ∀ h → d + m < h → (∀ {j} → j < h → Early c₀ j) → Census (bef c₀) vs h d → ⊥
              over zero () _ _
              over (suc h′) dm<h bl′ cs′ =
                let (q′ , a′ , s′ , (_ , st′) , sc′) = bl′ (n<1+n h′)
                    dm≤ = ≤-pred dm<h
                    m≤h′ = ≤-trans (m≤n+m m d) dm≤
                in cen-hi (λ {c′} {c} (_ , _ , _ , _ , _ , oc) le lt → oc (≼-≺-≺ {c′} {c} {c₀} le lt)) cs′
                     (kth-le (Sched (suc h′)) (m+n≤o⇒m≤o∸n d dm≤) (kth-cons (Before.ends-by sb₀ af₀ tt m≤h′ st′ sc′)))
          ... | tri> _ _ h<dm = [ (λ h<m → Before.start-by sb₀ af₀ tt nqh qhc (inj₁ h<m) nh)
                                , (λ m≤h → Before.start-by sb₀ af₀ tt nqh qhc (inj₂ (m≤h , dead d cs (subst₂ _≤_ (+-∸-assoc 1 m≤h) (m+n∸n≡m d m) (∸-monoˡ-≤ m h<dm)))) nh) ]′
                                (lt-or-ge (length vs) m)
            where
              dead : ∀ d′ → Census (bef c₀) vs (length vs) d′ → suc (length vs ∸ m) ≤ d′ → Kth (_≺ c₀) (Sched (length vs)) (length vs ∸ m)
              dead zero _ ()
              dead (suc d′) cs′ (s≤s le) = kth-le (Sched (length vs)) le (cen-lo (λ {c} nc → [ (λ le′ → ⊥-elim (nc le′)) , (λ lt → lt) ]′ (≼-or-≻ c₀ c)) cs′)

      at-len : ∀ {h} vs → Listed O 0 vs → length vs ≡ h → ∀ {qh ah} → Nth h qh ah → qh ≺ c₀ → j₀ < h
         → ¬ Early c₀ h → (∀ {j} → j < h → Early c₀ j) → ⊥
      at-len vs Lv refl = fin vs Lv

      after : ∀ h → h ≤ iv → ¬ Early c₀ h → (∀ {j} → j < h → Early c₀ j) → ⊥
      after h h≤iv nh bl with <-cmp j₀ h
      ... | tri≈ _ refl _ = nh e₀
      ... | tri> _ _ h<j₀ = Before.begun-down sb₀ af₀ tt h<j₀ e₀ nh
      ... | tri< j₀<h _ _ =
        let (vs , Lv , eq) = listing c₀ h bl
            (qh , ah , nqh) = nth-down h≤iv nv
        in at-len vs Lv eq nqh (≼-≺-≺ {qh} {qv} {c₀} (nth-le h≤iv nqh nv) qvc) j₀<h nh bl
