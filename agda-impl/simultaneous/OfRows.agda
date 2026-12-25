{-# OPTIONS --guardedness #-}

-- THE ROWS OF A TAKE, AND OF A MERGE OVER AN `of`, listed at any cut.
-- A take's are the operator's over its source's (`take-tr`); an `of`'s,
-- one per item and an end (`of-rows`); a merge over an `of`, one marker
-- per item, the `of`'s end as a skip where some lane ends past it, and
-- every lane's row, an end showing where every lane has ended
-- (`MergeOf.mo-to`, `MergeOf.mo-fr`).
module simultaneous.OfRows where

open import Data.Bool using (Bool; true; false)
open import Data.Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_]; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Function using (_⇔_; mk⇔; Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; flatMap; of; takeWhile)
open import denotation.Position using (Pos; ix; last; _⊕_)
open import denotation.Events using (Timeline; ofᴱ)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; EmissionSet; Work; LaneOf; Ended; _≺_; _≼_; module Merge; module TakeWhile)
open import denotation.Laws.Modulus using (≺-≼-≺; ≺-irrefl; ≺→≼)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled.Exact using (take-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete; bind⁻)
open import simultaneous.Listing using (listC; listC-is; listC-ok; of-is; UncutEnv; walkN)
open import simultaneous.ListTR using (laneD; ent; tr-at; at-tr; merge-tr; self-exact)
open import simultaneous.TableKit using (TR)
open import simultaneous.TableRows using (part-≺)

------------------------------------------------------------------------
-- A take

opaque
  take-tr : ∀ {Γ} {X : Set} K n (i : Bool) (keep : X → Bool) (s : Obs Timeline Γ X) {ρ : All Tb.Listed Γ} → UncutEnv ρ → ∀ p {k e}
    → TR (listC K n (takeWhile i keep s) ρ p) k e ⇔ TakeWhile.TakeT i keep (TR (listC K n s ρ p)) k e
  take-tr K n i keep s {ρ} uρ p with listC-ok K n (takeWhile i keep s) uρ p
  ... | L , eq , u with bind⁻ {m = listC K n s ρ p} (trans (sym (listC-is K n (takeWhile i keep s) ρ p)) eq)
  ... | o , eo , refl = mk⇔ (λ x → sound ex (tr-at eq x)) (λ x → at-tr eq (complete ex x))
    where
      ex : Exact (Tb.takeRows i keep o) (TakeWhile.TakeT i keep (TR (listC K n s ρ p)))
      ex = take-exact i keep o (self-exact eo) u

------------------------------------------------------------------------
-- An `of`

data OfRow {X : Set} (p : Pos) (xs : List X) : Pos → Ev X → Set where
  oi : (i : Fin (length xs)) → OfRow p xs (p ⊕ [ ix (toℕ i) ]) (out (lookup xs i))
  oe : OfRow p xs (p ⊕ [ last ]) end

private
  -- The same, its items numbered from `j`.
  data OfFrom {X : Set} (p : Pos) (j : ℕ) (xs : List X) : Pos → Ev X → Set where
    fi : ∀ {m} (i : Fin (length xs)) → m ≡ j + toℕ i → OfFrom p j xs (p ⊕ [ ix m ]) (out (lookup xs i))
    fe : OfFrom p j xs (p ⊕ [ last ]) end

  walk→ : ∀ {X : Set} p j (xs : List X) {k e} → (k , e) ∈ walkN (suc (length xs)) (ofᴱ p j xs) → OfFrom p j xs k e
  walk→ p j []       (here refl) = fe
  walk→ p j (x ∷ xs) (here refl) = fi fz (sym (+-identityʳ j))
  walk→ p j (x ∷ xs) (there m) with walk→ p (suc j) xs m
  ... | fi i eq = fi (fs i) (trans eq (sym (+-suc j (toℕ i))))
  ... | fe      = fe

  walk← : ∀ {X : Set} p j (xs : List X) {k e} → OfFrom p j xs k e → (k , e) ∈ walkN (suc (length xs)) (ofᴱ p j xs)
  walk← p j []       fe          = here refl
  walk← p j (x ∷ xs) (fi fz eq) with trans eq (+-identityʳ j)
  ... | refl = here refl
  walk← p j (x ∷ xs) (fi (fs i) eq) = there (walk← p (suc j) xs (fi i (trans eq (+-suc j (toℕ i)))))
  walk← p j (x ∷ xs) fe          = there (walk← p (suc j) xs fe)

  from→ : ∀ {X : Set} {p} {xs : List X} {k e} → OfFrom p 0 xs k e → OfRow p xs k e
  from→ (fi i refl) = oi i
  from→ fe          = oe

  from← : ∀ {X : Set} {p} {xs : List X} {k e} → OfRow p xs k e → OfFrom p 0 xs k e
  from← (oi i) = fi i refl
  from← oe     = fe

of-rows : ∀ {Γ} {X : Set} K n (xs : List X) {ρ : All Tb.Listed Γ} p {k e} → TR (listC K n (of xs) ρ p) k e ⇔ OfRow p xs k e
of-rows K n xs p = mk⇔ (λ r → from→ (walk→ p 0 xs (tr-at (of-is K n xs p) r))) (λ o → at-tr (of-is K n xs p) (walk← p 0 xs (from← o)))

------------------------------------------------------------------------
-- A merge over an `of`, some lane ending past the `of`'s end

module MergeOf {Γ : List Set} {X Y : Set} (K n : ℕ) (f : X → Obs Timeline Γ Y) (xs : List X) {ρ : All Tb.Listed Γ} (uρ : UncutEnv ρ) (p : Pos)
  (past : ∀ i {k e} → TR (listC K n (f (lookup xs i)) ρ (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 1 ])) k e → (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 1 ]) ≺ k)
  (long : Σ (Fin (length xs)) λ i → ∀ {c} → TR (listC K n (f (lookup xs i)) ρ (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 1 ])) c end → (p ⊕ [ last ]) ≺ c) where

  -- The i-th lane.
  L : Fin (length xs) → EmissionSet Y
  L i = TR (listC K n (f (lookup xs i)) ρ (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 1 ]))

  -- Every lane has ended by `c`.
  All-by : Pos → Set
  All-by c = ∀ i → Σ Pos λ c′ → L i c′ end × c′ ≼ c

  data MoRow : Pos → Ev Y → Set where
    m-val  : ∀ (i : Fin (length xs)) → MoRow (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 0 ]) skip
    m-cl   : MoRow (p ⊕ [ last ]) skip
    m-row  : ∀ i {k e} → L i k e → Work e → MoRow k e
    m-end  : ∀ i {c} → L i c end → All-by c → MoRow c end
    m-pass : ∀ i {c} → L i c end → ¬ All-by c → MoRow c skip

  private
    O : EmissionSet X
    O = TR (listC K n (of xs) ρ p)

    open Merge (laneD K n f ρ) O using (JoinT; Done; val; step; opin; oend; opass; lane; lend; lpass; hand; left; run; rend; rpass; rhand)

    o-to : ∀ {k e} → O k e → OfRow p xs k e
    o-to = Equivalence.to (of-rows K n xs p)

    o-fr : ∀ {k e} → OfRow p xs k e → O k e
    o-fr = Equivalence.from (of-rows K n xs p)

    -- The `of`'s end lies past every item.
    before-last : ∀ (i : Fin (length xs)) → (p ⊕ [ ix (toℕ i) ]) ≺ (p ⊕ [ last ])
    before-last i = part-≺ p {ix (toℕ i)} {last} [] [] refl

    -- Past the `of`'s end, as the longest lane is.
    past-last : ∀ {c} → All-by c → (p ⊕ [ last ]) ≺ c
    past-last {c} ab with ab (proj₁ long)
    ... | (c′ , y , le) = ≺-≼-≺ {p ⊕ [ last ]} {c′} {c} (proj₂ long y) le

    done→ : ∀ {c} → Done c → All-by c
    done→ {c} ((c₀ , x , le) , ls) i with o-to x
    ... | oe with ls (o-fr (oi i)) tt (≺-≼-≺ {p ⊕ [ ix (toℕ i) ]} {p ⊕ [ last ]} {c} (before-last i) le) (λ ())
    ...   | (c′ , ((y , _) , _) , le′) = c′ , y , le′

    -- A lane's row, as the merge takes it.
    Ln : Fin (length xs) → EmissionSet Y
    Ln i = LaneOf (laneD K n f ρ) (p ⊕ [ ix (toℕ i) ]) (lookup xs i)

    lane← : ∀ i {k e} → L i k e → Ln i k e
    lane← i y = ent K n (f (lookup xs i)) uρ (p ⊕ [ ix (toℕ i) ] ⊕ [ ix 1 ]) y , past i y

    done← : ∀ {c} → All-by c → Done c
    done← {c} ab = (p ⊕ [ last ] , o-fr oe , ≺→≼ {p ⊕ [ last ]} {c} (past-last ab)) , λ x _ _ _ → go (o-to x)
      where
        go : ∀ {q a} → OfRow p xs q (out a) → Ended (LaneOf (laneD K n f ρ) q a) c
        go (oi i) = proj₁ (ab i) , lane← i (proj₁ (proj₂ (ab i))) , proj₂ (proj₂ (ab i))

    to′ : ∀ {k e} → JoinT k e → MoRow k e
    to′ (val x) with o-to x
    ... | oi i = m-val i
    to′ (step x) with o-to x
    ... | ()
    to′ (opin x) with o-to x
    ... | ()
    to′ (oend x D) with o-to x
    ... | oe = ⊥-elim (≺-irrefl {p ⊕ [ last ]} (past-last (done→ D)))
    to′ (opass x _) with o-to x
    ... | oe = m-cl
    to′ (lane x _ ((y , _) , _) _ w) with o-to x
    ... | oi i = m-row i y w
    to′ (lend x _ ((y , _) , _) _ _ D) with o-to x
    ... | oi i = m-end i y (done→ D)
    to′ (lpass x _ ((y , _) , _) _ _ nD) with o-to x
    ... | oi i = m-pass i y (λ ab → nD (done← ab))
    to′ (hand x _ _ _ ())
    to′ (left x _ ((y , _) , _) _ _) with o-to x
    ... | oi i = m-row i y tt
    to′ (run () _)
    to′ (rend () _ _)
    to′ (rpass () _ _)
    to′ (rhand () _)

    fr′ : ∀ {k e} → MoRow k e → JoinT k e
    fr′ (m-val i)       = val (o-fr (oi i))
    fr′ m-cl            = opass (o-fr oe) (λ D → ≺-irrefl {p ⊕ [ last ]} (past-last (done→ D)))
    fr′ (m-row i y w)   = lane (o-fr (oi i)) tt (lane← i y) (λ ()) w
    fr′ (m-end i y ab)  = lend (o-fr (oi i)) tt (lane← i y) (λ ()) (λ ()) (done← ab)
    fr′ (m-pass i y na) = lpass (o-fr (oi i)) tt (lane← i y) (λ ()) (λ ()) (λ D → na (done→ D))

  mo-to : ∀ {k e} → TR (listC K n (flatMap (mergeᶠ nothing) f (of xs)) ρ p) k e → MoRow k e
  mo-to x = to′ (Equivalence.to (merge-tr K n f (of xs) uρ p) x)

  mo-fr : ∀ {k e} → MoRow k e → TR (listC K n (flatMap (mergeᶠ nothing) f (of xs)) ρ p) k e
  mo-fr r = Equivalence.from (merge-tr K n f (of xs) uρ p) (fr′ r)
