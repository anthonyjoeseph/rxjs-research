{-# OPTIONS --safe --guardedness #-}

-- `partition`, MERGED AGAIN, IS ITS SOURCE: each value is heard by both
-- halves and shown by the one that takes it, at once.
module composite.Halves where

open import Data.Bool using (Bool; T; true; false; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Tree using (connected; merge)
open import denotation.Position using (Pos; Path; ix; sub; last; _⊕_)
open import denotation.Events using (ofᴱ; <ᵖ-part)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; InE; at-out; on-out; at-end; Few; Ended; LaneOf; enter; ⟦_⟧; _≺_;
  _≼_; module Joining; module Connecting)
open import denotation.Laws.Modulus using (≼-refl; ≺→≼; ≺-trans; ≺-≼-≺)
open import denotation.Laws.BoundedInv using (end-uniq)
open import denotation.Laws.Worlds using (_⊑_; ⊑-≼; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-end)
open import denotation.Read using (Visible)
open import simultaneous.SObs using (SObs; plain)
open import composite.Heard using (module Each)
open import composite.Merged using (whole; reached; few-part)
open import composite.Operators using (filter; halves)
open import composite.Runs using (_≈_)
open import composite.Shared using (module Shared; module Follow)
open import composite.Sides using (module Sides)
open import composite.Strewn using (Strewn; strewn-merge; strewnˡ; strewnʳ)

-- A list of one, or none.
one-row : ∀ {A : Set} b {a : A} {s k e} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k e → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ]
one-row true  at-out          = inj₁ refl
one-row true  (on-out at-end) = inj₂ refl
one-row false at-end          = inj₂ refl

one-val : ∀ {A : Set} b {a c : A} {s k} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k (out c) → b ≡ true × c ≡ a × k ≡ s ⊕ [ ix 0 ]
one-val true  at-out      = refl , refl , refl
one-val true  (on-out ())
one-val false ()

module _ {A : Set} (p : A → Bool) (s : SObs [] A) where
  private
    heardˢ : SObs (A ∷ []) A
    heardˢ = connected (here refl)

    yes no both : SObs (A ∷ []) A
    yes  = filter p heardˢ
    no   = filter (λ a → not (p a)) heardˢ
    both = merge yes no

    open Shared s both
    module Si = Sides {ρ = ρ} good yes no okP
    open Si using (p₀; p₁; e₀; q₀; q₁)
    module Y = Each s both (λ a → if p a then a ∷ [] else []) Si.ok₀
    module N = Each s both (λ a → if not (p a) then a ∷ [] else []) Si.ok₁

    laneOf : A → Pos
    laneOf a = if p a then p₀ else p₁

    spot : Pos → Ev A → Pos
    spot q (out a) = ((q ⊕ [ sub (laneOf a) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]
    spot q _       = q ⊕ [ sub p₁ ]

    below : ∀ q e → q ⊑ spot q e
    below q (out a) = _ , trans (⊕-assoc (q ⊕ _) _ _) (⊕-assoc q _ _)
    below q skip    = _ , refl
    below q end     = _ , refl
    below q (pin _) = _ , refl

    -- Both halves have joined, and the merge has nothing more to start,
    -- before the source shows anything.
    e₀-R : e₀ ≺ R
    e₀-R = tt
    p₀-e₀ : p₀ ≺ e₀
    p₀-e₀ = tt
    p₁-e₀ : p₁ ≺ e₀
    p₁-e₀ = tt

    -- The halves hear in the order they joined.
    yes-no : ∀ d → (d ⊕ [ sub p₀ ]) ≺ (d ⊕ [ sub p₁ ])
    yes-no d = subst T (sym (<ᵖ-part d [] [] refl)) tt

    past-e₀ : ∀ {q e} → H q e → e₀ ≺ q
    past-e₀ {q} h = ≺-trans {e₀} {R} {q} e₀-R (from-R h)
    past₀ : ∀ {q e} → H q e → p₀ ≺ q
    past₀ {q} h = ≺-trans {p₀} {e₀} {q} p₀-e₀ (past-e₀ h)
    past₁ : ∀ {q e} → H q e → p₁ ≺ q
    past₁ {q} h = ≺-trans {p₁} {e₀} {q} p₁-e₀ (past-e₀ h)

    ----------------------------------------------------------------------
    -- What is shown is a source row

    value-from : ∀ {k a} → Si.JoinT k (out a) → Σ Pos λ q → H q (out a) × k ≡ spot q (out a)
    value-from {k} {a} x = go (Si.from-slot x)
      where
        go : Si.S k (out a) ⊎ Si.T k (out a) → Σ Pos λ q → H q (out a) × k ≡ spot q (out a)
        go (inj₁ y) = at-yes (Y.value-of y)
          where
            at-yes : (Σ Pos λ q → Σ A λ a′ → H q (out a′) × p₀ ≺ q × InE (ofᴱ (Y.seat q) 0 (if p a′ then a′ ∷ [] else [])) k (out a)) → Σ Pos λ q → H q (out a) × k ≡ spot q (out a)
            at-yes (q , a′ , h , _ , i) with one-val (p a′) i
            ... | eq , refl , refl = q , h , cong (λ c → ((q ⊕ [ sub (if c then p₀ else p₁) ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (sym eq)
        go (inj₂ y) = at-no (N.value-of y)
          where
            at-no : (Σ Pos λ q → Σ A λ a′ → H q (out a′) × p₁ ≺ q × InE (ofᴱ (N.seat q) 0 (if not (p a′) then a′ ∷ [] else [])) k (out a)) → Σ Pos λ q → H q (out a) × k ≡ spot q (out a)
            at-no (q , a′ , h , _ , i) with one-val (not (p a′)) i
            ... | eq , refl , refl = q , h , cong (λ c → ((q ⊕ [ sub c ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (sym (else (p a′) eq))
              where
                else : ∀ b → not b ≡ true → (if b then p₀ else p₁) ≡ p₁
                else false _ = refl
                else true  ()

    -- The end each half has, under the source's.
    yes-end : ∀ {c} → Si.S c end → Σ Pos λ d → H d end × c ≡ d ⊕ [ sub p₀ ]
    yes-end x = go (Y.ends-of x)
      where
        go : ∀ {c} → (Σ Pos λ d → H d end × (p₀ ≺ d × c ≡ d ⊕ [ sub p₀ ] ⊎ d ≼ p₀ × c ≡ p₀ ⊕ [ last ])) → Σ Pos λ d → H d end × c ≡ d ⊕ [ sub p₀ ]
        go (d , h , inj₁ (_ , eq)) = d , h , eq
        go (d , h , inj₂ (le , _)) = ⊥-elim (le (past₀ h))

    no-end : ∀ {c} → Si.T c end → Σ Pos λ d → H d end × c ≡ d ⊕ [ sub p₁ ]
    no-end x = go (N.ends-of x)
      where
        go : ∀ {c} → (Σ Pos λ d → H d end × (p₁ ≺ d × c ≡ d ⊕ [ sub p₁ ] ⊎ d ≼ p₁ × c ≡ p₁ ⊕ [ last ])) → Σ Pos λ d → H d end × c ≡ d ⊕ [ sub p₁ ]
        go (d , h , inj₁ (_ , eq)) = d , h , eq
        go (d , h , inj₂ (le , _)) = ⊥-elim (le (past₁ h))

    end-from : ∀ {k} → Si.JoinT k end → Σ Pos λ q → H q end × k ≡ spot q end
    end-from (Joining.lane _ _ _ _ ())
    end-from (Joining.run _ ())
    end-from (Joining.rend () _ _)
    end-from {k} z@(Joining.oend x _) = ⊥-elim (early (of-end P 0 (true ∷ false ∷ []) (proj₁ x)) (proj₂ (Si.parts (Si.end-done z))))
      where
        early : k ≡ e₀ → Ended Si.T k → ⊥
        early refl (c , y , le) = at-c (no-end y) le
          where
            at-c : ∀ {c} → (Σ Pos λ d → H d end × c ≡ d ⊕ [ sub p₁ ]) → c ≼ e₀ → ⊥
            at-c (d , h , refl) le = le (≺-≼-≺ {e₀} {d} {d ⊕ [ sub p₁ ]} (past-e₀ h) (⊑-≼ {d} {d ⊕ [ sub p₁ ]} (_ , refl)))
    end-from {k} z@(Joining.lend x _ (y , _) _ _ _) = last-of (Si.split x) y
      where
        last-of : ∀ {q b} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → enter (⟦ plain (Si.pick b) ⟧ ρ) (q ⊕ [ ix 1 ]) k end → Σ Pos λ q → H q end × k ≡ spot q end
        last-of (inj₂ (refl , refl)) y = no-end y
        last-of (inj₁ (refl , refl)) y = ⊥-elim (behind (yes-end y) (proj₂ (Si.parts (Si.end-done z))))
          where
            behind : (Σ Pos λ d → H d end × k ≡ d ⊕ [ sub p₀ ]) → Ended Si.T k → ⊥
            behind (d , h , refl) (c , y′ , le) = at-c (no-end y′) le
              where
                at-c : ∀ {c} → (Σ Pos λ d′ → H d′ end × c ≡ d′ ⊕ [ sub p₁ ]) → c ≼ (d ⊕ [ sub p₀ ]) → ⊥
                at-c (d′ , h′ , refl) le = le (subst (λ z → (d ⊕ [ sub p₀ ]) ≺ (z ⊕ [ sub p₁ ])) (end-uniq iσ (proj₁ h) (proj₁ h′)) (yes-no d))

    from : ∀ {k e} → ConnT k e → Visible e → Σ Pos λ q → H q e × k ≡ spot q e
    from {e = out _} x vi = value-from (proj₁ (of-body x vi))
    from {e = end}   x vi = end-from (proj₁ (of-body x vi))
    from {e = skip}  _ ()
    from {e = pin _} _ ()

    ----------------------------------------------------------------------
    -- Every source row is shown

    lie : ∀ b {a : A} {k e} {s : Pos} → InE (ofᴱ s 0 (if b then a ∷ [] else [])) k e → Σ Path λ zs → zs ∈ [ ix 0 ] ∷ [ last ] ∷ [] × k ≡ s ⊕ zs
    lie b i = go (one-row b i)
      where
        go : ∀ {k s} → k ≡ s ⊕ [ ix 0 ] ⊎ k ≡ s ⊕ [ last ] → Σ Path λ zs → zs ∈ [ ix 0 ] ∷ [ last ] ∷ [] × k ≡ s ⊕ zs
        go (inj₁ eq) = _ , here refl , eq
        go (inj₂ eq) = _ , there (here refl) , eq

    few : ∀ {q e} → H q e → Visible e → ∀ ys → Few ConnT (q ⊕ ys)
    few = few-laid _ _ (strewn-conn λ (x , _) → strewn-merge {f = Si.F} {fs = q₀ ∷ q₁ ∷ e₀ ∷ [] ++ proj₁ sy ++ proj₁ sn} {ps = proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)} outer lanes x)
      where
        sy = Y.strewn ([ ix 0 ] ∷ [ last ] ∷ []) (λ a → lie (p a))
        sn = N.strewn ([ ix 0 ] ∷ [ last ] ∷ []) (λ a → lie (not (p a)))

        outer : ∀ {q e} → Si.o q e → Strewn Sources (q₀ ∷ q₁ ∷ e₀ ∷ [] ++ proj₁ sy ++ proj₁ sn) (proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)) q
        outer (at-out , _)                 = inj₁ (here refl)
        outer (on-out at-out , _)          = inj₁ (there (here refl))
        outer (on-out (on-out at-end) , _) = inj₁ (there (there (here refl)))

        push : ∀ {k} → Strewn Sources (proj₁ sy ++ proj₁ sn) (proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)) k
             → Strewn Sources (q₀ ∷ q₁ ∷ e₀ ∷ [] ++ proj₁ sy ++ proj₁ sn) (proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)) k
        push (inj₁ i) = inj₁ (there (there (there i)))
        push (inj₂ r) = inj₂ r

        lanes : ∀ {q b k e} → Si.o q (out b) → LaneOf Si.F q b k e → Strewn Sources (q₀ ∷ q₁ ∷ e₀ ∷ [] ++ proj₁ sy ++ proj₁ sn) (proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)) k
        lanes x (l , _) = by (Si.split x) l
          where
            by : ∀ {q b k e} → (q ≡ q₀ × b ≡ true) ⊎ (q ≡ q₁ × b ≡ false) → enter (⟦ plain (Si.pick b) ⟧ ρ) (q ⊕ [ ix 1 ]) k e
               → Strewn Sources (q₀ ∷ q₁ ∷ e₀ ∷ [] ++ proj₁ sy ++ proj₁ sn) (proj₁ (proj₂ sy) ++ proj₁ (proj₂ sn)) k
            by (inj₁ (refl , refl)) l = push (strewnˡ (proj₂ (proj₂ sy) l))
            by (inj₂ (refl , refl)) l = push (strewnʳ {f = proj₁ sy} {p = proj₁ (proj₂ sy)} (proj₂ (proj₂ sn) l))

    -- The body has few rows before anything a source row causes.
    few-merge : ∀ {q e} → H q e → Visible e → ∀ ys → Few Si.JoinT (q ⊕ ys)
    few-merge h vi ys = whole Si.shows (few-body (few h vi ys))

    -- Then so has each half.
    few-yes : ∀ {v} → Few Si.JoinT v → Few Si.S v
    few-yes = few-part λ y ¬r → Si.lane-row Si.x₀ (Si.past Si.x₀ y) λ r → ¬r (_ , r , inj₁ refl)
    few-no : ∀ {v} → Few Si.JoinT v → Few Si.T v
    few-no = few-part λ y ¬r → Si.lane-row Si.x₁ (Si.past Si.x₁ y) λ r → ¬r (_ , r , inj₁ refl)

    to : ∀ {q e} → H q e → Visible e → ConnT (spot q e) e
    to {q} {out a} h vi = Connecting.body (reached fm (≼-refl {spot q (out a)}) (by (p a) refl))
      where
        fm : Few Si.JoinT (spot q (out a))
        fm = let (ys , eq) = below q (out a) in subst (Few Si.JoinT) (sym eq) (few-merge h vi ys)

        In : (A → Bool) → Pos → Set
        In r w = InE (ofᴱ ((q ⊕ [ sub w ]) ⊕ [ ix 1 ]) 0 (if r a then a ∷ [] else [])) (((q ⊕ [ sub w ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out a)

        Out : Pos → Set
        Out w = Si.JoinT (((q ⊕ [ sub w ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out a)

        at : Pos → Pos
        at w = ((q ⊕ [ sub w ]) ⊕ [ ix 1 ]) ⊕ [ ix 0 ]

        by : ∀ b → p a ≡ b → Out (laneOf a)
        by true  eq = subst (λ c → Out (if c then p₀ else p₁)) (sym eq)
          (Si.of-left (Y.value-to {v = at p₀} (few-yes (subst (λ c → Few Si.JoinT (at (if c then p₀ else p₁))) eq fm)) (≼-refl {at p₀}) h (past₀ h)
            (subst (λ c → InE (ofᴱ (Y.seat q) 0 (if c then a ∷ [] else [])) (at p₀) (out a)) (sym eq) at-out)))
        by false eq = subst (λ c → Out (if c then p₀ else p₁)) (sym eq)
          (Si.of-right (N.value-to {v = at p₁} (few-no (subst (λ c → Few Si.JoinT (at (if c then p₀ else p₁))) eq fm)) (≼-refl {at p₁}) h (past₁ h)
            (subst (λ c → InE (ofᴱ (N.seat q) 0 (if not c then a ∷ [] else [])) (at p₁) (out a)) (sym eq) at-out)))
    to {c} {end} h vi = Connecting.body (reached fm (≼-refl {v}) (Si.J.lend Si.x₁ tt (Si.past Si.x₁ last-end) (λ ()) (λ ()) (Si.whole-done {v} e₀-v (_ , first-end , before) (_ , last-end , ≼-refl {v}))))
      where
        v : Pos
        v = c ⊕ [ sub p₁ ]
        fm = few-merge h vi [ sub p₁ ]
        before = ≺→≼ {c ⊕ [ sub p₀ ]} {v} (yes-no c)
        first-end = Y.end-to {v} (few-yes fm) before h (past₀ h)
        last-end = N.end-to {v} (few-no fm) (≼-refl {v}) h (past₁ h)
        e₀-v : e₀ ≼ v
        e₀-v = ≺→≼ {e₀} {v} (≺-≼-≺ {e₀} {c} {v} (past-e₀ h) (⊑-≼ {c} {v} (_ , refl)))
    to {e = skip}  _ ()
    to {e = pin _} _ ()

  partition-merges : halves p s ≈ s
  partition-merges = Follow.follows s both spot below from to few
