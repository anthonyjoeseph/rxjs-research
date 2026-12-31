{-# OPTIONS --safe --guardedness #-}

-- WHAT THE BATCHER HOLDS AS IT READS is what the meaning says is held
-- (`Held`): at an emit, the values of its instant so far; at an instant's
-- end, or the run's, nothing, all of them just released.  The fold over
-- what is read (`Acc`) and the meaning (`Folds`) are one, each from the
-- other (`folds`, `held-acc` and its two companions).
module sobs.proof.batchSimultaneous.Folded where

open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (zero; suc; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import denotation.Position using (Pos; instant; ix; last; sub; shut; shutAt; _⊕_; _≟ⁱ_)
open import denotation.Events using (Timeline; ending; ix-<; <ᵖ-part; <ᵖ-between)
open import denotation.EmissionSet using (Den; Ev; out; end; Few; enter; _≺_; _≼_; Superseded; module Scan; module Values;
  module TakeWhile)
open import denotation.Up using (up; up-⊕)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≺→≼; ≼-refl; ≼-split; ≼-or-≻; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Shows using (∈-stable)
open import denotation.Laws.Worlds using (InvAt; Shows; ⊕-assoc; ⊕-identityʳ)
open import sobs.proof.batchSimultaneous.Asking using (ahead)
open import sobs.proof.batchSimultaneous.Batch using (Held; first; more; fresh; held-val; Last; Goes)
open import sobs.proof.batchSimultaneous.Begun using (Ans)
open import sobs.proof.batchSimultaneous.BegunOps using (IsBegin)
open import sobs.proof.batchSimultaneous.Heeded using (module Reading)
open import sobs.implementation.InstEmit using (begin; value; valuesOf; IE)
open import library.Instants using (btw)
open import library.Keeps using (own-sub)
open import sobs.implementation.Operators using (module Operators)
open import library.Spread using (few-of; few-down)
open import sobs.proof.batchSimultaneous.Told using (module Tell)
open import sobs.proof.batchSimultaneous.Waited using (cmp; module Waiting)

open Operators {C = Timeline} ending using (Read; emit; over; done; Batching; bstep; release)

-- Nothing lies between a position and its first child.
first-child : ∀ {s k} → s ≼ k → k ≺ (s ⊕ [ ix 0 ]) → k ≡ s
first-child {s} {k} le lt with ≼-split {s} {k} le
... | inj₂ e = sym e
... | inj₁ h with <ᵖ-between s k [ ix 0 ] (Equivalence.to T-≡ h) (Equivalence.to T-≡ lt)
...   | [] , e       = trans e (⊕-identityʳ s)
...   | (l ∷ ws) , e = ⊥-elim (never l ws (subst (_≺ (s ⊕ [ ix 0 ])) e lt))
  where
    past : ∀ {l ws} → (s ⊕ [ ix 0 ]) ≺ (s ⊕ (l ∷ ws)) → ¬ (s ⊕ (l ∷ ws)) ≺ (s ⊕ [ ix 0 ])
    past {l} {ws} = ≺-absurd {s ⊕ [ ix 0 ]} {s ⊕ (l ∷ ws)}

    never : ∀ l ws → ¬ (s ⊕ (l ∷ ws)) ≺ (s ⊕ [ ix 0 ])
    never (ix zero)    []       = ≺-irrefl {s ⊕ [ ix 0 ]}
    never (ix zero)    (w ∷ ws) = past (subst ((s ⊕ [ ix 0 ]) ≺_) (⊕-assoc s [ ix 0 ] (w ∷ ws)) (≺-ext (s ⊕ [ ix 0 ]) (ws)))
    never (ix (suc j)) ws       = past (Equivalence.from T-≡ (<ᵖ-part s {ix 0} {ix (suc j)} [] ws (ix-< {0} {suc j} (s≤s z≤n))))
    never (sub q)      ws       = past (Equivalence.from T-≡ (<ᵖ-part s {ix 0} {sub q} [] ws refl))
    never last         ws       = past (Equivalence.from T-≡ (<ᵖ-part s {ix 0} {last} [] ws refl))
    never (shut n q)   ws       = past (Equivalence.from T-≡ (<ᵖ-part s {ix 0} {shut n q} [] ws refl))

module Folding {A : Set} (d : Den (IE A)) (p : Pos) {H : Pos → Set} (I : InvAt H (p ⊕ [ ix 1 ]) (enter d (p ⊕ [ ix 1 ])))
  (begun : ∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter d (p ⊕ [ ix 1 ])))
  (sh : Shows (enter d (p ⊕ [ ix 1 ]))) where
  open Tell d p I
  open Reading d p I
  open Waiting d p I begun
  open Values X using (Next)

  -- The batcher's fold over what it reads.
  open Scan bstep ([] , []) R using (Acc; acc₀; acc) public

  ----------------------------------------------------------------------
  -- What is read, against the run

  -- An end is read only before the run's.
  read-live : ∀ {k} → R k (out over) → Running k
  read-live (TakeWhile.pass _ _ nf , _) y lt = nf (_ , done , done-heard y , tt , lt)
  read-live (TakeWhile.fail _ () _ _ , _)

  -- An end read past an emit was asked for no earlier.
  asked-since : ∀ {q i s j} → X q (out i) → X s (out j) → ¬ Superseded O (tq s) (oq s) → rq q ≺ oq s → q ≼ s
  asked-since {q} {s = s} x y nc lt sq with instant q ≟ⁱ instant s
  ... | yes e = over-last y nc x e sq
  ... | no ne = ≺-absurd {rq q} {oq s} lt (oq-rq {s} {q} sq ne)

  few-row : ∀ {q e} → X q (out e) → Few X q
  few-row x = few-of d src x tt

  -- Few rows are read before an instant's end, so few are shown: each
  -- shown before it has one read before it.
  few-over : ∀ {q i} → X q (out i) → Goes X q → R (oq q) (out over) → Few X (oq q)
  few-over {q} x ne (r , (rs , h)) = ks , λ {k} y lt → ∈-stable λ ¬i → sh {v = oq q} (ks , near) λ F → ¬i (near y (few-down {v = k} {oq q} (≺→≼ {k} {oq q} lt) F) lt)
    where
      ks : List Pos
      ks = shutAt (U q) ∷ (L.map up rs ++ L.map (λ z → up (up z)) rs)

      later : ∀ {c} → X c end → oq q ≺ c
      later y = oq-row {q} (val-end x y) (ne y)

      told-in : ∀ {k} → k ≺ shutAt (U q) → tq k ≺ oq q
      told-in {k} l = ≺-trans {tq k} {shutAt (U q)} {oq q} (ahead {k} {U q} [] own-sub l) (shut-oq q)

      val-in : ∀ {k} → k ≺ shutAt (U q) → (tq k ⊕ [ ix 0 ]) ≺ oq q
      val-in {k} l = ≺-trans {tq k ⊕ [ ix 0 ]} {shutAt (U q)} {oq q}
        (subst (_≺ shutAt (U q)) (sym (⊕-assoc k [ sub g ] [ ix 0 ])) (ahead {k} {U q} [ ix 0 ] own-sub l)) (shut-oq q)

      near : ∀ {k e} → X k e → Few X k → k ≺ oq q → k ∈ ks
      near {k} y F lt = side (≼-or-≻ (shutAt (U q)) k)
        where
          listed : (Σ Pos λ y → Σ (Ev (Read A)) λ e → R y e × ReadAt k y) → k ≺ shutAt (U q) → k ∈ ks
          listed (_ , _ , z , as-told) l = there (∈-++⁺ˡ (subst (_∈ L.map up rs) (up-⊕ k (sub g)) (∈-map⁺ up (h (proj₁ z) (told-in {k} l) tt))))
          listed (_ , _ , z , as-val)  l = there (∈-++⁺ʳ (L.map up rs) (subst (_∈ L.map (λ z → up (up z)) rs) (trans (cong up (up-⊕ (tq k) (ix 0))) (up-⊕ k (sub g)))
            (∈-map⁺ (λ z → up (up z)) (h (proj₁ z) (val-in {k} l) tt))))

          side : shutAt (U q) ≼ k ⊎ k ≺ shutAt (U q) → k ∈ ks
          side (inj₁ le) = here (first-child {shutAt (U q)} {k} le lt)
          side (inj₂ l)  = listed (own-row y F (λ {c} z → ≺-trans {k} {oq q} {c} lt (later z))) l

  ----------------------------------------------------------------------
  -- The fold, met by the meaning

  data Folds : Pos → Batching A → Set where
    at-emit : ∀ {q vs} → Held X q vs → Folds (rq q) (vs , begin ∷ [])
    at-over : ∀ {q vs} → Held X q vs → Last X q → Goes X q → Few X (oq q) → Folds (oq q) ([] , release vs)
    at-done : ∀ {q vs c} → Held X q vs → Last X q → X c end → instant c ≡ instant q → Folds (dq c ⊕ [ ix 0 ]) ([] , release vs)
    at-bare : ∀ {c} → X c end → (∀ {q e} → X q (out e) → instant c ≢ instant q) → Folds (dq c ⊕ [ ix 0 ]) ([] , [])

  private
    -- An emit read adds its values.
    adds : ∀ (vs : List A) (xs : List (IE (List A))) (e : IE A) → (vs ++ valuesOf e , begin ∷ []) ≡ bstep (vs , xs) (emit e)
    adds vs xs begin     = cong (_, begin ∷ []) (++-identityʳ vs)
    adds vs xs (value a) = refl

    -- The first row read past `k`.
    After₁ : Pos → Pos → Set
    After₁ = Values.Next R

    val : ∀ {q vs} → Held X q vs → Σ (IE A) λ e → X q (out e)
    val = held-val X

    -- What an instant's end, read next after its last emit, leaves.
    module Past {q e} (x : X q (out e)) where
      -- An emit read next is the next shown.
      next-emit : ∀ {q′ e′} → X q′ (out e′) → After₁ (rq q) (rq q′) → Next q q′
      next-emit x′ nx y lt = rq-≼-back x′ y (nx (emit-read y) (rq-mono x y lt))

      -- No emit is shown past one whose end is read next.
      top : ∀ {k} → (∀ {q′ e′} → X q′ (out e′) → rq q′ ≺ k) → After₁ (rq q) k → ∀ {q′ e′} → X q′ (out e′) → ¬ q ≺ q′
      top all nx y lt = nx (emit-read y) (rq-mono x y lt) (all y)

    -- Nothing is read past the run's end.
    past-done : ∀ {c k r} {B : Set} → X c end → RRow k (out r) → R k (out r) → (dq c ⊕ [ ix 0 ]) ≺ k → B
    past-done {c} z (r-emit {q} y)   _ lt = ⊥-elim (≺-absurd {dq c ⊕ [ ix 0 ]} {rq q} lt (to-done y z))
    past-done {c} z (r-over {q} _ _) r lt = ⊥-elim (read-live r z (≺-trans {dq c} {dq c ⊕ [ ix 0 ]} {oq q} (≺-ext (dq c) []) lt))
    past-done {c} z (r-done {c′} y)  _ lt = ⊥-elim (≺-irrefl {dq c ⊕ [ ix 0 ]} (subst (λ c′ → (dq c ⊕ [ ix 0 ]) ≺ (dq c′ ⊕ [ ix 0 ])) (sym (one-end z y)) lt))

  folds : ∀ {k st} → Acc k st → Folds k st
  step  : ∀ {k st k′ r} → Folds k st → RRow k′ (out r) → R k′ (out r) → k ≺ k′ → After₁ k k′ → Folds k′ (bstep st r)

  folds (acc₀ x mn) = go (r-row x tt) mn
    where
      go : ∀ {k r} → RRow k (out r) → (∀ {k′ b} → R k′ (out b) → k ≼ k′) → Folds k (bstep ([] , []) r)
      go (r-emit {q} {e} y) mn = subst (Folds (rq q)) (adds [] [] e) (at-emit (first y λ z → rq-≼-back y z (mn (emit-read z))))
      go (r-over {q} y _)   mn = ⊥-elim (mn (emit-read y) (rq-oq q))
      go (r-done y)         mn = at-bare y λ z _ → mn (emit-read z) (to-done z y)
  folds (acc ac x lt nx) = step (folds ac) (r-row x tt) x lt nx

  -- An emit, after one.
  step {k′ = k′} (at-emit {q} {vs} h) (r-emit {q′} {e} y) _ lt nx = go (instant q′ ≟ⁱ instant q)
    where
      x  = proj₂ (val h)
      qq = rq-back x y lt
      nq = Past.next-emit x y nx

      -- Its instant's end would have been read between.
      told : instant q′ ≢ instant q → ⊥
      told ne = nx (over-read x (proj₁ hears) (few-down {v = oq q} {q′} (≺→≼ {oq q} {q′} (oq-row {q} {q′} qq ne)) (few-row y)) (proj₂ hears)) (rq-oq q) (oq-rq {q} {q′} qq ne)
        where
          between : ∀ {k} → q ≺ k → ¬ k ≺ q′ → instant k ≢ instant q
          between {k} l le e = at (≼-split {q′} {k} le)
            where
              at : q′ ≺ k ⊎ q′ ≡ k → ⊥
              at (inj₂ refl) = ne e
              at (inj₁ l′)   = ne (btw q q′ k qq l′ (sym e))
          hears = uncut x (λ {k} z l → between {k} l (nq z l)) λ {c} z → between {c} (val-end x z) λ l → ≺-absurd {c} {q′} l (val-end y z)

      go : Dec (instant q′ ≡ instant q) → Folds (rq q′) (bstep (vs , begin ∷ []) (emit e))
      go (yes same) = subst (Folds (rq q′)) (adds vs _ e) (at-emit (more h y qq nq same))
      go (no ne)    = ⊥-elim (told ne)
  -- An instant's end, after its last emit.
  step (at-emit {q} {vs} h) (r-over {s} y nc) r lt nx = go (≼-split {q} {s} (asked-since x y nc lt))
    where
      x = proj₂ (val h)

      go : q ≺ s ⊎ q ≡ s → Folds (oq s) ([] , release vs)
      go (inj₁ l)    = ⊥-elim (nx (emit-read y) (rq-mono x y l) (rq-oq s))
      go (inj₂ refl) = at-over h (λ z l e → over-last y nc z e l) goes (few-over y goes r)
        where
          goes : Goes X q
          goes z e = read-live r z (end-in-time y nc z e)
  -- The run's end, after an emit.
  step (at-emit {q} {vs} h) (r-done {c} y) _ lt nx = go (instant c ≟ⁱ instant q)
    where
      x   = proj₂ (val h)
      top : ∀ {k e} → X k (out e) → ¬ q ≺ k
      top = Past.top x (λ z → to-done z y) nx

      go : Dec (instant c ≡ instant q) → Folds (dq c ⊕ [ ix 0 ]) ([] , release vs)
      go (yes e) = at-done h (λ z l _ → top z l) y e
      go (no ne) = ⊥-elim (nx (over-read x (proj₁ hears) (few-down {v = oq q} {c} (≺→≼ {oq q} {c} before) (few-of d src y tt)) (proj₂ hears)) (rq-oq q)
                             (≺-trans {oq q} {c} {dq c ⊕ [ ix 0 ]} before (≺-trans {c} {dq c} {dq c ⊕ [ ix 0 ]} (c-dq c) (≺-ext (dq c) []))))
        where
          before : oq q ≺ c
          before = oq-row {q} {c} (val-end x y) ne
          hears = uncut x (λ z l _ → top z l) λ z e → ne (trans (cong instant (one-end y z)) e)
  -- An emit, after an instant's end.
  step (at-over {q} {vs} h la go F) (r-emit {q′} {e} y) _ lt nx = subst (Folds (rq q′)) (adds [] _ e) (at-emit (fresh h y qq nq (la y qq)))
    where
      x  = proj₂ (val h)
      qq = rq-back x y (≺-trans {rq q} {oq q} {rq q′} (rq-oq q) lt)
      nq : Next q q′
      nq {k} z l = rq-≼-back y z (nx (emit-read z) (oq-rq {q} {k} l (la z l)))
  -- An end, right after one: none.
  step (at-over {q} h la go F) (r-over {s} y nc) _ lt nx = ⊥-elim (at (≼-split {q} {s} (asked-since (proj₂ (val h)) y nc (≺-trans {rq q} {oq q} {oq s} (rq-oq q) lt))))
    where
      at : q ≺ s ⊎ q ≡ s → ⊥
      at (inj₂ refl) = ≺-irrefl {oq q} lt
      at (inj₁ l)    = nx (emit-read y) (oq-rq {q} {s} l (la y l)) (rq-oq s)
  step (at-over {q} h la go F) (r-done {c} y) _ lt nx = at-bare y bare
    where
      x = proj₂ (val h)
      bare : ∀ {k e} → X k (out e) → instant c ≢ instant k
      bare {k} z e = at (cmp q k)
        where
          at : q ≺ k ⊎ q ≡ k ⊎ k ≺ q → ⊥
          at (inj₁ l)           = nx (emit-read z) (oq-rq {q} {k} l (la z l)) (to-done z y)
          at (inj₂ (inj₁ refl)) = go y e
          at (inj₂ (inj₂ l))    = go y (trans e (sym (btw k q c l (val-end x y) (sym e))))
  -- Nothing, after the run's end.
  step (at-done _ _ z _) y r lt _ = past-done z y r lt
  step (at-bare z _)     y r lt _ = past-done z y r lt

  ----------------------------------------------------------------------
  -- The meaning, met by the fold

  private
    acc-as : ∀ {k st st′} → st ≡ st′ → Acc k st → Acc k st′
    acc-as refl a = a

  -- What is held at an emit.
  held-acc : ∀ {q vs} → Held X q vs → Acc (rq q) (vs , begin ∷ [])

  -- Nothing, once its instant is told over.
  over-acc : ∀ {q vs} → Held X q vs → Last X q → Goes X q → Few X (oq q) → Acc (oq q) ([] , release vs)

  held-acc (first {q} {e} x mn) = acc-as (sym (adds [] [] e)) (acc₀ (emit-read x) λ r → least (r-row r tt))
    where
      least : ∀ {k b} → RRow k (out b) → rq q ≼ k
      least (r-emit y)       = rq-≼ x y (mn y)
      least (r-over {s} y _) h = rq-≼ x y (mn y) (≺-trans {rq s} {oq s} {rq q} (rq-oq s) h)
      least (r-done {c} y) h = ≺-absurd {rq q} {dq c ⊕ [ ix 0 ]} (to-done x y) h
  held-acc (more {q} {vs} {q′} {e} h x′ qq nq same) = acc-as (sym (adds vs _ e)) (acc (held-acc h) (emit-read x′) (rq-mono x x′ qq) λ r → least (r-row r tt))
    where
      x = proj₂ (val h)

      least : ∀ {k b} → RRow k (out b) → rq q ≺ k → rq q′ ≼ k
      least (r-emit y) l = rq-≼ x′ y (nq y (rq-back x y l))
      least (r-over {s} y nc) l h = at (≼-split {q} {s} (asked-since x y nc l))
        where
          at : q ≺ s ⊎ q ≡ s → ⊥
          at (inj₁ qs)   = rq-≼ x′ y (nq y qs) (≺-trans {rq s} {oq s} {rq q′} (rq-oq s) h)
          at (inj₂ refl) = over-last y nc x′ same qq
      least (r-done {c} y) _ h = ≺-absurd {rq q′} {dq c ⊕ [ ix 0 ]} (to-done x′ y) h
  held-acc (fresh {q} {vs} {q′} {e} h x′ qq nq ne) = acc-as (sym (adds [] _ e)) (acc (over-acc h la go F) (emit-read x′) (oq-rq {q} {q′} qq ne) λ r → least (r-row r tt))
    where
      x = proj₂ (val h)

      apart-from : ∀ {k} → q′ ≼ k → instant k ≢ instant q
      apart-from {k} le e = at (≼-split {q′} {k} le)
        where
          at : q′ ≺ k ⊎ q′ ≡ k → ⊥
          at (inj₂ refl) = ne e
          at (inj₁ l)    = ne (btw q q′ k qq l (sym e))

      la : Last X q
      la {k} y l = apart-from {k} (nq y l)

      go : Goes X q
      go {c} z = apart-from {c} (≺→≼ {q′} {c} (val-end x′ z))

      F : Few X (oq q)
      F = few-down {v = oq q} {q′} (≺→≼ {oq q} {q′} (oq-row {q} {q′} qq ne)) (few-row x′)

      least : ∀ {k b} → RRow k (out b) → oq q ≺ k → rq q′ ≼ k
      least (r-emit {s} y) l = rq-≼ x′ y (nq y (rq-back x y (≺-trans {rq q} {oq q} {rq s} (rq-oq q) l)))
      least (r-over {s} y nc) l h = at (≼-split {q} {s} (asked-since x y nc (≺-trans {rq q} {oq q} {oq s} (rq-oq q) l)))
        where
          at : q ≺ s ⊎ q ≡ s → ⊥
          at (inj₁ qs)   = rq-≼ x′ y (nq y qs) (≺-trans {rq s} {oq s} {rq q′} (rq-oq s) h)
          at (inj₂ refl) = ≺-irrefl {oq q} l
      least (r-done {c} y) _ h = ≺-absurd {rq q′} {dq c ⊕ [ ix 0 ]} (to-done x′ y) h

  over-acc {q} h la go F = acc (held-acc h) (over-read x (proj₁ hears) F (proj₂ hears)) (rq-oq q) λ r → least (r-row r tt)
    where
      x  = proj₂ (val h)
      hears = uncut x la go

      least : ∀ {k b} → RRow k (out b) → rq q ≺ k → oq q ≼ k
      least (r-emit {s} y) l lt = ≺-absurd {oq q} {rq s} (oq-rq {q} {s} qs (la y qs)) lt
        where qs = rq-back x y l
      least (r-over {s} y nc) l lt = at (≼-split {q} {s} (asked-since x y nc l))
        where
          at : q ≺ s ⊎ q ≡ s → ⊥
          at (inj₁ qs)   = ≺-absurd {oq q} {oq s} (≺-trans {oq q} {rq s} {oq s} (oq-rq {q} {s} qs (la y qs)) (rq-oq s)) lt
          at (inj₂ refl) = ≺-irrefl {oq q} lt
      least (r-done {c} y) _ lt = ≺-absurd {oq q} {dq c ⊕ [ ix 0 ]}
        (≺-trans {oq q} {c} {dq c ⊕ [ ix 0 ]} (oq-row {q} {c} (val-end x y) (go y)) (≺-trans {c} {dq c} {dq c ⊕ [ ix 0 ]} (c-dq c) (≺-ext (dq c) []))) lt

  -- Nothing, once the run's end is told.
  done-acc : ∀ {q vs c} → Held X q vs → Last X q → X c end → instant c ≡ instant q → Acc (dq c ⊕ [ ix 0 ]) ([] , release vs)
  done-acc {q} {c = c} h la z same = acc (held-acc h) (done-read z) (to-done x z) λ r → least r (r-row r tt)
    where
      x = proj₂ (val h)

      -- No emit is shown between the last and the end.
      none : ∀ {k e} → X k (out e) → ¬ q ≺ k
      none {k} y l = la y l (btw q k c l (val-end y z) (sym same))

      least : ∀ {k b} → R k (out b) → RRow k (out b) → rq q ≺ k → (dq c ⊕ [ ix 0 ]) ≼ k
      least _ (r-emit y) l _ = none y (rq-back x y l)
      least r (r-over {s} y nc) l _ = at r (≼-split {q} {s} (asked-since x y nc l))
        where
          at : R (oq s) (out over) → q ≺ s ⊎ q ≡ s → ⊥
          at _ (inj₁ qs)   = none y qs
          at r (inj₂ refl) = read-live r z (end-in-time y nc z same)
      least _ (r-done y) _ with one-end z y
      ... | refl = ≼-refl {dq c ⊕ [ ix 0 ]}
