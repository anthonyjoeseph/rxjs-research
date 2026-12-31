{-# OPTIONS --safe --guardedness #-}

-- WHEN AN INSTANT IS TOLD OVER, against the run batched.  Whatever the
-- run shows in an emit's instant comes before that instant's end as told
-- to the emit, or a `begin` came in between and the batch asked again
-- (`in-time`).  So where the end is heard its emit is the instant's last
-- (`over-last`), and the last emit of an instant the run goes on from
-- does hear it (`uncut`).
module sobs.proof.batchSimultaneous.Waited where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; [_])
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)

open import denotation.Position using (Pos; instant; ix; sub; shutAt; _⊕_)
open import denotation.EmissionSet using (Den; out; end; enter; _≺_; _≼_; Superseded)
open import denotation.Read using (Visible)
open import denotation.Laws.Modulus using (≺-ext; ≺-trans; ≼-split; ≼-or-≻; ≺-irrefl; ≺-absurd)
open import denotation.Laws.Worlds using (InvAt; shut-after)
open import sobs.proof.batchSimultaneous.Asking using (asked; ahead)
open import sobs.proof.batchSimultaneous.Batch using (Last; Goes)
open import sobs.proof.batchSimultaneous.Begun using (Ans; Found; excused; answer; module Found)
open import sobs.proof.batchSimultaneous.BegunOps using (IsBegin)
open import sobs.proof.batchSimultaneous.Heeded using (module Reading)
open import sobs.implementation.InstEmit using (InstEmit)
open import library.Instants using (_≺ⁱ_; ≺-instant; instant-≺; btw)
open import library.Keeps using (own-sub)
open import sobs.proof.batchSimultaneous.Place using (up-lane)
open import library.Spread using (under-≺)
open import library.Readings using (inst-⊕)
open import sobs.proof.batchSimultaneous.Told using (module Tell)

-- Before, at, or after.
cmp : ∀ a b → a ≺ b ⊎ a ≡ b ⊎ b ≺ a
cmp a b with ≼-or-≻ a b
... | inj₂ h = inj₂ (inj₂ h)
... | inj₁ le with ≼-split {a} {b} le
...   | inj₁ h = inj₁ h
...   | inj₂ e = inj₂ (inj₁ e)

module Waiting {A : Set} (d : Den (InstEmit A)) (p : Pos) {H : Pos → Set} (I : InvAt H (p ⊕ [ ix 1 ]) (enter d (p ⊕ [ ix 1 ])))
  (begun : ∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter d (p ⊕ [ ix 1 ]))) where
  open Tell d p I
  open Reading d p I

  ----------------------------------------------------------------------
  -- Instants

  rq-inst : ∀ q → instant (rq q) ≡ instant q
  rq-inst q = trans (cong instant (rq-under q)) (inst-⊕ q _)

  dq-inst : ∀ c → instant (dq c) ≡ instant c
  dq-inst c = trans (cong instant (dq-under c)) (inst-⊕ c _)

  -- Where the end of an emit's instant is asked for.
  U : Pos → Pos
  U s = up-lane (tq s ⊕ [ ix 1 ])

  U-inst : ∀ s → instant (U s) ≡ instant s
  U-inst s = trans (inst-⊕ ((tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) [ ix 1 ]) (trans (inst-⊕ (tq s ⊕ [ ix 1 ]) [ ix 0 ]) (trans (inst-⊕ (tq s) [ ix 1 ]) (inst-⊕ s [ sub g ])))

  tq-U : ∀ s → tq s ≺ U s
  tq-U s = ≺-trans {tq s} {tq s ⊕ [ ix 1 ]} {U s} (≺-ext (tq s) [])
    (≺-trans {tq s ⊕ [ ix 1 ]} {(tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} {U s} (≺-ext (tq s ⊕ [ ix 1 ]) []) (≺-ext ((tq s ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) []))

  shut-oq : ∀ s → shutAt (U s) ≺ oq s
  shut-oq s = ≺-ext (shutAt (U s)) {ix 0} []

  ----------------------------------------------------------------------
  -- Order

  -- Below a row, before a later one.
  below : ∀ {q e q′ e′} zs → X q e → X q′ e′ → q ≺ q′ → (q ⊕ zs) ≺ q′
  below {q} {q′ = q′} zs = under-≺ {X = X} (InvAt.flat I) {q} {q′} zs

  rq-before : ∀ {q e q′ e′} → X q e → X q′ e′ → q ≺ q′ → rq q ≺ q′
  rq-before {q} {q′ = q′} x x′ h = subst (_≺ q′) (sym (rq-under q)) (below _ x x′ h)

  q-rq : ∀ q → q ≺ rq q
  q-rq q = subst (q ≺_) (sym (rq-under q)) (≺-ext q _)

  rq-mono : ∀ {q e q′ e′} → X q e → X q′ e′ → q ≺ q′ → rq q ≺ rq q′
  rq-mono {q} {q′ = q′} x x′ h = ≺-trans {rq q} {q′} {rq q′} (rq-before x x′ h) (q-rq q′)

  rq-back : ∀ {q e q′ e′} → X q e → X q′ e′ → rq q ≺ rq q′ → q ≺ q′
  rq-back {q} {q′ = q′} x x′ h with cmp q q′
  ... | inj₁ l           = l
  ... | inj₂ (inj₁ refl) = ⊥-elim (≺-irrefl {rq q} h)
  ... | inj₂ (inj₂ l)    = ⊥-elim (≺-absurd {rq q} {rq q′} h (rq-mono x′ x l))

  rq-≼ : ∀ {q e q′ e′} → X q e → X q′ e′ → q ≼ q′ → rq q ≼ rq q′
  rq-≼ x x′ le h = le (rq-back x′ x h)

  rq-≼-back : ∀ {q e q′ e′} → X q e → X q′ e′ → rq q ≼ rq q′ → q ≼ q′
  rq-≼-back x x′ le h = le (rq-mono x′ x h)

  -- Every value is read before the end is told.
  to-done : ∀ {q v c} → X q (out v) → X c end → rq q ≺ (dq c ⊕ [ ix 0 ])
  to-done {q} {c = c} x y =
    ≺-trans {rq q} {c} {dq c ⊕ [ ix 0 ]} (rq-before x y (val-end x y)) (≺-trans {c} {dq c} {dq c ⊕ [ ix 0 ]} (c-dq c) (≺-ext (dq c) []))

  rq-shut : ∀ {q} s → q ≺ shutAt (U s) → rq q ≺ oq s
  rq-shut {q} s h = ≺-trans {rq q} {shutAt (U s)} {oq s} (subst (_≺ shutAt (U s)) (sym (rq-under q)) (ahead {q} {U s} _ own-sub h)) (shut-oq s)

  rq-oq : ∀ s → rq s ≺ oq s
  rq-oq s = rq-shut {s} s (≺-trans {s} {U s} {shutAt (U s)} (≺-trans {s} {tq s} {U s} (≺-ext s []) (tq-U s)) (shut-after (U s)))

  -- What lies in a later instant is past all of an earlier.
  apart : ∀ {a b q q′} → instant a ≡ instant q → instant b ≡ instant q′ → q ≺ q′ → instant q′ ≢ instant q → a ≺ b
  apart {a} {b} {q} {q′} ea eb h ne = instant-≺ a b (subst₂ _≺ⁱ_ (sym ea) (sym eb) (≺-instant q q′ h λ e → ne (sym e)))

  oq-rq : ∀ {q q′} → q ≺ q′ → instant q′ ≢ instant q → oq q ≺ rq q′
  oq-rq {q} {q′} = apart {oq q} {rq q′} {q} {q′} (U-inst q) (rq-inst q′)

  oq-row : ∀ {q q′} → q ≺ q′ → instant q′ ≢ instant q → oq q ≺ q′
  oq-row {q} {q′} = apart {oq q} {q′} {q} {q′} (U-inst q) refl

  ----------------------------------------------------------------------
  -- The end of an instant

  -- Told over, an emit's instant has shown all it will.
  in-time : ∀ {s i q e} → X s (out i) → ¬ Superseded O (tq s) (oq s) → X q e → Visible e → instant q ≡ instant s → q ≺ shutAt (U s)
  in-time {s} {q = q} y nc x v same with ≼-or-≻ (shutAt (U s)) q
  ... | inj₂ h  = h
  ... | inj₁ le = ⊥-elim (begun u-past .Ans.answers x v (asked (trans (U-inst s) (sym same)) le) λ { (excused ()) ; (answer r) → again r })
    where
      u-past : src ≺ shutAt (U s)
      u-past = ≺-trans {src} {U s} {shutAt (U s)} (≺-trans {src} {tq s} {U s} (≺-trans {src} {s} {tq s} (past y) (≺-ext s [])) (tq-U s)) (shut-after (U s))

      -- A `begin` told in between would have had the batch ask again.
      again : Found IsBegin (U s) X → ⊥
      again r = nc (tq k , _ , emit-in (r .Found.row) , ≺-trans {tq s} {U s} {tq k} (tq-U s) (≺-trans {U s} {k} {tq k} (r .Found.from) (≺-ext k [])) ,
                    ≺-trans {tq k} {shutAt (U s)} {oq s} (ahead {k} {U s} [] own-sub (r .Found.to)) (shut-oq s))
        where k = r .Found.at

  over-last : ∀ {s i q j} → X s (out i) → ¬ Superseded O (tq s) (oq s) → X q (out j) → instant q ≡ instant s → q ≼ s
  over-last {s} {q = q} y nc x same h =
    nc (tq q , _ , emit-in x , ≺-trans {tq s} {q} {tq q} (below [ sub g ] y x h) (≺-ext q []) ,
        ≺-trans {tq q} {shutAt (U s)} {oq s} (ahead {q} {U s} [] own-sub (in-time y nc x tt same)) (shut-oq s))

  -- The run's end, in an instant told over, is told before.
  end-in-time : ∀ {s i c} → X s (out i) → ¬ Superseded O (tq s) (oq s) → X c end → instant c ≡ instant s → dq c ≺ oq s
  end-in-time {s} {c = c} y nc x same = ≺-trans {dq c} {shutAt (U s)} {oq s}
    (subst (_≺ shutAt (U s)) (sym (dq-under c)) (ahead {c} {U s} _ own-sub (in-time y nc x tt same))) (shut-oq s)

  -- An instant's last emit hears its end, where the run goes on.
  uncut : ∀ {s i} → X s (out i) → Last X s → Goes X s → ¬ Superseded O (tq s) (oq s) × Running (oq s)
  uncut {s} y top ne = nc , run
    where
      -- What lies between the emit and its instant's end is of it.
      within : ∀ {k} → tq s ≺ k → k ≺ oq s → instant k ≡ instant s
      within {k} l l′ = trans (btw (tq s) k (oq s) l l′ (trans (inst-⊕ s [ sub g ]) (sym (U-inst s)))) (inst-⊕ s [ sub g ])

      run : Running (oq s)
      run {c} z h = ne z (trans (sym (dq-inst c)) (within {dq c} (≺-trans {tq s} {c} {dq c} (below [ sub g ] y z (val-end y z)) (c-dq c)) h))

      nc : ¬ Superseded O (tq s) (oq s)
      nc (_ , _ , o , l , l′) with o-out o
      ... | c-emit {k} z = top z (told-back y z l) (trans (sym (inst-⊕ k [ sub g ])) (within {tq k} l l′))
      ... | c-done {c} z = ne z (trans (sym (trans (cong instant (dp-under c)) (inst-⊕ c _))) (within {dp c} l l′))
