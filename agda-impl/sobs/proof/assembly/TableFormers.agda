{-# OPTIONS --safe --guardedness #-}

-- THE POSITION MAP OF THE SIMPLE FORMERS.  A one-to-one former and
-- `defer` carry their child's record through their own table, over any
-- child; a leaf's record reads no environment.
module sobs.proof.assembly.TableFormers where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Bool using (Bool; false)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_,_; proj₂)
open import Data.Sum using ([_,_])
open import Function using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Tree using (Obs; Later; LaterOf; cold; empty; of; map; scan; takeWhile; defer)
open import denotation.Position using (Pos; Time; ix; _⊕_; tick)
open import denotation.Events using (Timeline; From; fixed; ending; start)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (_⊣_; bind; scanRows; mapRows)
open import Data.Maybe using (Maybe; just)
open import sobs.implementation.Operators using (module Operators)
open import library.Listing using (UncutEnv; walkN; listC; listC-ok; listC-at)
open import sobs.proof.common.RelRecord using (Side; same; φ≡; nl→; lt→; put→)
open import library.HorizonTree using (bd)
open import library.TablePos using (Tab)
open import sobs.proof.common.ElabTab using (Ren; TabE; Elabs; Laters)
open import sobs.proof.takeWhile.TableTake using (take-tab; take-hears; take-cong)
open import library.TableDen using (dbd; Aligned; aligned-⊕; Admits; admits-step)
open import library.TableFair using (LinkedOn; linked-on)
open import sobs.proof.common.TableEnv using (out-at; same-at; Out; EnvR; maps; lw; lw*)
open import sobs.proof.common.Full using (Full; Coh)
open import sobs.proof.map.TableMap using (map-tab)
open import sobs.proof.map.PlaceRest using (map-order; scan-order)
open import sobs.proof.takeWhile.TakeRest using (take-order)
open import sobs.proof.scan.TableScan using (scan-tab)
open import library.Guarded using (Deferred)
open import sobs.proof.defer.TableDefer using (Guard; defer-tab; defer-cong)
open import sobs.proof.defer.DeferRest using (defer-guard; defer-order)
open import sobs.proof.common.TableSide using (tab-side; side-at)
open import sobs.proof.defer.TableSpin using (spin-tab; spin-order)
open import sobs.proof.leaves.TableOf using (of-tab)
open import sobs.proof.leaves.OfOrder using (of-order)
open import library.WalkRows using (linked-ticks)
open import sobs.proof.leaves.TableCold using (cold-tab; cold-order)
open import sobs.implementation.InstEmit using (value; begin; IE)

open Operators {C = Timeline} ending using (passes; mapIE; scanIE)

------------------------------------------------------------------------
-- The one-to-one formers and `defer`, over any child

-- An elaborated scan's listings: its state scanned, then read off.
scanned-at : ∀ {Δ A B} n (f : B → A → B) z (s : Obs Timeline Δ (IE A)) (ρ : ℕ → All Tb.Listed Δ) p
           → (λ N → listC (3 + N) n (map proj₂ (scan (scanIE f) (z , begin) s)) (ρ N) p)
             ≡ (λ N → bind (bind (listC (3 + N) n s (ρ N) p) λ l → just (scanRows (scanIE f) (z , begin) l)) λ l → just (mapRows proj₂ l))
scanned-at n f z s ρ p = trans (listC-at (3 +_) n (map proj₂ (scan (scanIE f) (z , begin) s)) ρ p)
  (cong (λ (L : ℕ → Maybe (Tb.Listed _)) N → bind (L N) λ l → just (mapRows proj₂ l)) (listC-at (3 +_) n (scan (scanIE f) (z , begin) s) ρ p))

opaque
  map-rel : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) {es : Elabs Γ A} → Full n s es → Full n (map f s) (λ ρι → map (mapIE f) (es ρι))
  map-rel n f s {es} Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (map f s) ρ p
        e* = listC-at (3 +_) n (map (mapIE f) (es ρι)) ρ* p*
        S  = side-at e refl (tab-side n (map f s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side n (map (mapIE f) (es ρι)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (map-tab f (Out.rel O) S S*) (map-order f (Out.rel O) S S* (Out.rest O)) (Out.hears O)

  map-coh : ∀ {Γ A B} n (f : A → B) (s : Obs Timeline Γ A) {es : Elabs Γ A} (Fs : Full n s es) → Coh n s Fs → Coh n (map f s) (map-rel n f s Fs)
  map-coh n f s {es} Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (map f s) ρ p) (listC-at (3 +_) n (map (mapIE f) (es ρι)) ρ* p*) refl refl refl refl (same (φ≡ c) (nl→ c) (lt→ c) (put→ c))

  scan-rel : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) {es : Elabs Γ A} → Full n s es → Full n (scan f z s) (λ ρι → map proj₂ (scan (scanIE f) (z , begin) (es ρι)))
  scan-rel n f z s {es} Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (scan f z s) ρ p
        e* = scanned-at n f z (es ρι) ρ* p*
        S  = side-at e refl (tab-side n (scan f z s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side n (map proj₂ (scan (scanIE f) (z , begin) (es ρι))) ρ* uρ* (lw* env) p* a*)
        uP = λ N → listC-ok (3 + N) n s (uρ N) p
        uQ = λ N → listC-ok (3 + N) n (es ρι) (uρ* N) p*
    in out-at e e* refl refl (scan-tab f z (Out.rel O) uP uQ S S*) (scan-order f z (Out.rel O) uP uQ S S* (Out.rest O)) (Out.hears O)

  scan-coh : ∀ {Γ A B} n (f : B → A → B) (z : B) (s : Obs Timeline Γ A) {es : Elabs Γ A} (Fs : Full n s es) → Coh n s Fs → Coh n (scan f z s) (scan-rel n f z s Fs)
  scan-coh n f z s {es} Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let c = cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y in
    same-at (listC-at (3 +_) n (scan f z s) ρ p) (scanned-at n f z (es ρι) ρ* p*) refl refl refl refl (same (φ≡ c) (nl→ c) (lt→ c) (put→ c))

  take-rel : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) {es : Elabs Γ A} → Full n s es → Full n (takeWhile i q s) (λ ρι → takeWhile i (passes q) (es ρι))
  take-rel n i q s {es} Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let O  = Fs ρ uρ ρι ρ* uρ* env p p* a a* al lk
        e  = listC-at (3 +_) n (takeWhile i q s) ρ p
        e* = listC-at (3 +_) n (takeWhile i (passes q) (es ρι)) ρ* p*
        S  = side-at e refl (tab-side n (takeWhile i q s) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side n (takeWhile i (passes q) (es ρι)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (take-tab i q (Out.rel O) S S*) (take-order i q (Out.rel O) S S* (Out.rest O)) (λ h → Out.hears O (take-hears i q (Out.rel O) S S* h))

  take-coh : ∀ {Γ A} n i (q : A → Bool) (s : Obs Timeline Γ A) {es : Elabs Γ A} (Fs : Full n s es) → Coh n s Fs → Coh n (takeWhile i q s) (take-rel n i q s Fs)
  take-coh n i q s {es} Fs cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (takeWhile i q s) ρ p) (listC-at (3 +_) n (takeWhile i (passes q) (es ρι)) ρ* p*) refl refl refl refl
    (take-cong i q (Out.rel (Fs ρ uρ ρι ρ* uρ* E p p* a a* al lk)) (Out.rel (Fs ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′))
      (cs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′) N y)

-- THE DEFER'S BODY, one label down, and what it owes the marker: the
-- defer's own table holds the marker, and no row of a tree's table lies
-- over a boundary of the tree's.
module DeferRel {Γ A} n (l : Later Timeline Γ A) (le : Laters Γ A) (Fl : Full n (LaterOf.force l) (λ ρι → LaterOf.force (le ρι)))
  (ρ : ℕ → All Tb.Listed Γ) (uρ : ∀ N → UncutEnv (ρ N)) {Δ} (ρι : Ren Γ Δ) (ρ* : ℕ → All Tb.Listed Δ) (uρ* : ∀ N → UncutEnv (ρ* N))
  (env : EnvR ρ ρι ρ*) (p p* : Pos) (a : Admits (lw env) p) (a* : Admits (lw* env) p*) {Sp} (al : Aligned (maps env) ρ Sp p p*) (lk : LinkedOn (maps env) ρ Sp p p*) where

  al₁ : Aligned (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  al₁ = aligned-⊕ {Ψ = maps env} {ρ = ρ} al (ix 1) (ix 1) (λ ())

  lk₁ : LinkedOn (maps env) ρ Sp (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  lk₁ = linked-on {Ψ = maps env} {y = p} {y* = p*} (ix 1 ∷ []) (ix 1 ∷ []) lk

  O : Out n (LaterOf.force l) (LaterOf.force (le ρι)) ρ uρ ρι ρ* uρ* (maps env) Sp (lw env) (lw* env) (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
  O = Fl ρ uρ ρι ρ* uρ* env (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ]) (admits-step (lw env) a) (admits-step (lw* env) a*) al₁ lk₁

  G : Guard p p* (Out.rel O)
  G = defer-guard p p* (Out.rel O) (Out.rest O) lk

  S : Side (Deferred p (Tab n (LaterOf.force l) ρ (p ⊕ [ ix 1 ]))) (bd n (LaterOf.force l) ρ uρ (dbd (lw env)) (p ⊕ [ ix 1 ])) p
  S = side-at (listC-at (3 +_) (suc n) (defer l) ρ p) refl (tab-side (suc n) (defer l) ρ uρ (lw env) p a)

  S* : Side (Deferred p* (TabE n (LaterOf.force (le ρι)) ρ* (p* ⊕ [ ix 1 ]))) (bd n (LaterOf.force (le ρι)) ρ* uρ* (dbd (lw* env)) (p* ⊕ [ ix 1 ])) p*
  S* = side-at (listC-at (3 +_) (suc n) (defer (le ρι)) ρ* p*) refl (tab-side (suc n) (defer (le ρι)) ρ* uρ* (lw* env) p* a*)

opaque
  defer-rel : ∀ {Γ A} n (l : Later Timeline Γ A) {le : Laters Γ A} → Full n (LaterOf.force l) (λ ρι → LaterOf.force (le ρι)) → Full (suc n) (defer l) (λ ρι → defer (le ρι))
  defer-rel n l {le} Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    out-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (defer (le ρι)) ρ* p*) refl refl (defer-tab p p* (Out.rel O) G S S*) (defer-order p p* (Out.rel O) G S S* (Out.rest O) lk) (Out.hears O)
    where open DeferRel n l le Fl ρ uρ ρι ρ* uρ* env p p* a a* al lk

  defer-coh : ∀ {Γ A} n (l : Later Timeline Γ A) {le : Laters Γ A} (Fl : Full n (LaterOf.force l) (λ ρι → LaterOf.force (le ρι))) → Coh n (LaterOf.force l) Fl → Coh (suc n) (defer l) (defer-rel n l {le} Fl)
  defer-coh n l {le} Fl cl ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y =
    let module D₁ = DeferRel n l le Fl ρ uρ ρι ρ* uρ* E p p* a a* al lk
        module D₂ = DeferRel n l le Fl ρ uρ ρι ρ* uρ* E′ p p* a′ a*′ al′ lk′
        r = defer-cong p p* (Out.rel D₁.O) (Out.rel D₂.O) D₁.G D₂.G
              (cl ρ uρ ρι ρ* uρ* E E′ ee (p ⊕ [ ix 1 ]) (p* ⊕ [ ix 1 ])
                (admits-step (lw E) a) (admits-step (lw E′) a′) (admits-step (lw* E) a*) (admits-step (lw* E′) a*′) D₁.al₁ D₂.al₁ D₁.lk₁ D₂.lk₁) {D₁.S} {D₁.S*} {D₂.S} {D₂.S*} N y
    in same-at (listC-at (3 +_) (suc n) (defer l) ρ p) (listC-at (3 +_) (suc n) (defer (le ρι)) ρ* p*) refl refl refl refl (same (φ≡ r) (nl→ r) (lt→ r) (put→ r))

------------------------------------------------------------------------
-- The leaves, whose maps read no environment

-- A cold with its values named lists the cold's own rows, named.
named-at : ∀ {Δ A} (c : Time → From A 0) n (ρ : ℕ → All Tb.Listed Δ) p
         → (λ N → listC (3 + N) n (map value (cold (fixed (c ∘ tick)))) (ρ N) p) ≡ (λ N → just (mapRows value (walkN (3 + N) (start p (c (tick p))) ⊣ false)))
named-at c n ρ p = trans (listC-at (3 +_) n (map value (cold (fixed (c ∘ tick)))) ρ p)
                         (cong (λ t N → bind (t N) λ l → just (mapRows value l)) (listC-at (3 +_) n (cold (fixed (c ∘ tick))) ρ p))

opaque
  cold-rel : ∀ {Γ A} n (c : Time → From A 0) → Full {Γ} n (cold (fixed (c ∘ tick))) (λ _ → map value (cold (fixed (c ∘ tick))))
  cold-rel n c ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (cold (fixed (c ∘ tick))) ρ p
        S  = side-at e refl (tab-side n (cold (fixed (c ∘ tick))) ρ uρ (lw env) p a)
        e* = named-at c n ρ* p*
        S* = side-at e* refl (tab-side n (map value (cold (fixed (c ∘ tick)))) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (cold-tab c p p* (linked-ticks {Ψ = maps env} {ρ} lk) S S*) (cold-order c (maps env) p p* al lk S S*) (λ ())

  cold-coh : ∀ {Γ A} n (c : Time → From A 0) → Coh {Γ} n (cold (fixed (c ∘ tick))) (cold-rel n c)
  cold-coh n c ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (cold (fixed (c ∘ tick))) ρ p) (named-at c n ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  of-rel : ∀ {Γ A} n (xs : List A) → Full {Γ} n (of xs) (λ _ → of (L.map value xs))
  of-rel n xs ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n (of xs) ρ p
        e* = listC-at (3 +_) n (of (L.map value xs)) ρ* p*
        S  = side-at e refl (tab-side n (of xs) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side n (of (L.map value xs)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (of-tab xs (λ x → value x) (λ _ → refl) p p* S S*) (of-order xs _ _ (maps env) ρ p p* S S* al lk) (λ ())

  of-coh : ∀ {Γ A} n (xs : List A) → Coh {Γ} n (of xs) (of-rel n xs)
  of-coh n xs ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n (of xs) ρ p) (listC-at (3 +_) n (of (L.map value xs)) ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  empty-rel : ∀ {Γ A} n → Full {Γ} {A} n empty (λ _ → empty)
  empty-rel n ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) n empty ρ p
        e* = listC-at (3 +_) n empty ρ* p*
        S  = side-at e refl (tab-side n empty ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side n empty ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (of-tab [] (λ x → value x) (λ _ → refl) p p* S S*) (of-order [] _ _ (maps env) ρ p p* S S* al lk) (λ ())

  empty-coh : ∀ {Γ A} n → Coh {Γ} {A} n empty (empty-rel n)
  empty-coh n ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) n empty ρ p) (listC-at (3 +_) n empty ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))

  spin-rel : ∀ {Γ A} (l : Later Timeline Γ A) {le : Laters Γ A} → Full zero (defer l) (λ ρι → defer (le ρι))
  spin-rel l {le} ρ uρ ρι ρ* uρ* env p p* a a* al lk =
    let e  = listC-at (3 +_) zero (defer l) ρ p
        e* = listC-at (3 +_) zero (defer (le ρι)) ρ* p*
        S  = side-at e refl (tab-side zero (defer l) ρ uρ (lw env) p a)
        S* = side-at e* refl (tab-side zero (defer (le ρι)) ρ* uρ* (lw* env) p* a*)
    in out-at e e* refl refl (spin-tab p p* S S*) (spin-order (maps env) ρ p p* S S* al lk) (λ ())

  spin-coh : ∀ {Γ A} (l : Later Timeline Γ A) {le : Laters Γ A} → Coh zero (defer l) (spin-rel l {le})
  spin-coh l {le} ρ uρ ρι ρ* uρ* E E′ ee p p* a a′ a* a*′ al al′ lk lk′ N y = same-at (listC-at (3 +_) zero (defer l) ρ p) (listC-at (3 +_) zero (defer (le ρι)) ρ* p*) refl refl refl refl (same refl (λ nl → nl) (λ l → l) (λ pl → pl))
