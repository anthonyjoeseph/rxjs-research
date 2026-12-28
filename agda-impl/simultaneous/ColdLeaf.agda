{-# OPTIONS --safe --guardedness #-}

-- A COLD'S STEPS AND THE ELABORATED COLD'S.  The cold's stream at `p` and
-- the elaborated cold's at `c₀` step together, at one depth, their timers
-- created alike (`walk→`, `walk←`).  So each step's partner is a leaf's
-- row (`as-row`), and so is each row's image (`as-img`), at or past that
-- partner (`img-after`).
module simultaneous.ColdLeaf where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Properties using (∷ʳ-injectiveʳ)
open import Data.Nat using (_<_)
open import Data.Nat.Properties using (<-irrefl; ≤-<-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_; yes; no)

open import denotation.Position using (Pos; Label; ix; last; cascade; _∙_; _⊕_; instant; tick; _≟ⁱ_)
open import denotation.Events using (From; start; quiet)
open import denotation.EmissionSet using (Ev; out; skip; end; pin; InE; _≼_)
open import denotation.Laws.ColdInv using (depth)
open import denotation.Laws.Modulus using (≺→≼; ≼-refl; ≺-trans)
open import denotation.Laws.Worlds using (∙-inj)
open import denotation.Simultaneity using (effect-tick)
open import simultaneous.ColdOrder using (module Ord; ≺-flat; nest5; part; dn2; dn3) renaming (down to dn)
open import simultaneous.ColdRows using (module At; kind; kv; ks; ke)
open import simultaneous.ColdWalk using (Step; now; late; stop; module Walk; tick-at)
open import simultaneous.MadeOrd using (module Made)
open import simultaneous.TakeCut using (inst-⊕)

------------------------------------------------------------------------
-- A cold's steps and the elaborated cold's

cs : List Label
cs = ix 0 ∷ ix 1 ∷ ix 0 ∷ ix 1 ∷ []

-- A step is not the close.
step-off : ∀ x {i} → ¬ x ⊕ [ ix i ] ≡ x ⊕ [ last ]
step-off (_ ∙ xs) q with ∷ʳ-injectiveʳ xs xs (proj₂ (∙-inj q))
... | ()

module Steps {A : Set} (p p* : Pos) (tk : tick p* ≡ tick p) where
  open Made p p* cs hiding (now; late)
  private module M = Made p p* cs
  open At {A} p* using (c₀; sync; im; σ)
  open Ord {A} p* 0 quiet using (sync-at; c₀-in)

  tc : tick c₀ ≡ tick p
  tc = trans (effect-tick (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ] ⊕ [ ix 0 ]) [ ix 1 ]) (trans (effect-tick (p* ⊕ [ ix 0 ] ⊕ [ ix 1 ]) [ ix 0 ])
       (trans (effect-tick (p* ⊕ [ ix 0 ]) [ ix 1 ]) (trans (effect-tick p* [ ix 0 ]) tk)))

  St : Pos → Pos → Ev A → Set
  St = Step p c₀ Mk

  -- Each step at `p` has one at `c₀`, and each at `c₀` one at `p`.
  walk→ : ∀ (m : From A 0) {k e} (x : InE (start p m) k e) → Σ Pos λ k* → Σ (InE (start c₀ m) k* e) λ y → depth y ≡ depth x × St k k* e
  walk→ = Walk.walk p c₀ tc Mk base next

  walk← : ∀ (m : From A 0) {k* e} (y : InE (start c₀ m) k* e) → Σ Pos λ k → Σ (InE (start p m) k e) λ x → depth x ≡ depth y × St k k* e
  walk← m y = let (k , x , d , s) = Walk.walk c₀ p (sym tc) (λ a* a → Mk a a*) base (λ c h* h → next c h h*) m y in k , x , d , flip s
    where
      flip : ∀ {k* k e} → Step c₀ p (λ a* a → Mk a a*) k* k e → St k k* e
      flip (now i w)          = now i w
      flip (late i c h* h w)  = late i c h h* w
      flip (stop c)           = stop c

  -- Each step's partner stands at its tick.
  made-tick : ∀ {a a*} → Mk a a* → tick a ≡ tick a*
  made-tick base         = trans (effect-tick p [ last ]) (trans (sym tc) (sym (effect-tick c₀ [ last ])))
  made-tick (next _ _ _) = refl

  step-tick : ∀ {k k* e} → St k k* e → tick k ≡ tick k*
  step-tick (now i _)        = trans (effect-tick p [ ix i ]) (trans (sym tc) (sym (effect-tick c₀ [ ix i ])))
  step-tick (late _ _ _ _ _) = refl
  step-tick (stop mk)        = made-tick mk

  -- The subscription's tick before a timer's.
  before : ∀ {a a* T} → Mk a a* → tick a < T → tick a* < T → tick p < T × tick p* < T
  before mk h h* = ≤-<-trans (proj₁ (mk-tick mk)) h , ≤-<-trans (proj₂ (mk-tick mk)) h*

  -- A step of the burst is at no timer's.
  apart : ∀ {l a a* T l′} → Mk a a* → tick a < T → tick a* < T → ¬ p ⊕ [ l ] ≡ (cascade T a l′ ∙ [])
  apart {l} mk h h* q = <-irrefl (trans (sym (effect-tick p [ l ])) (cong tick q)) (proj₁ (before mk h h*))

  -- A step at what makes a timer is the end.
  is-end : ∀ {k k* e a a*} → St k k* e → Mk a a* → k ≡ a → e ≡ end
  is-end (now i _)           base           q  = ⊥-elim (step-off p q)
  is-end (now i _)           (next mk h h*) q  = ⊥-elim (apart mk h h* q)
  is-end (late i mk h h* _)  base           q  = ⊥-elim (apart mk h h* (sym q))
  is-end (late i _ _ _ _)    (next _ _ _)   ()
  is-end (stop _)            _              _  = refl

  ------------------------------------------------------------------------
  -- Each step, and its image, a leaf's row

  sync-now : ∀ i → sync (c₀ ⊕ [ ix i ]) ≡ true
  sync-now i = sync-at {c₀ ⊕ [ ix i ]} (trans (inst-⊕ c₀ [ ix i ]) c₀-in)

  sync-late : ∀ {l a a* T} → Mk a a* → tick a < T → tick a* < T → sync (cascade T a* l ∙ []) ≡ false
  sync-late {l} {a* = a*} {T} mk h h* with cascade T a* l ≟ⁱ instant p*
  ... | no _  = refl
  ... | yes q = ⊥-elim (<-irrefl (tick-at p* (sym q)) (proj₂ (before mk h h*)))

  σ-in : ∀ kd y → instant (σ kd false y) ≡ instant y
  σ-in kv y = trans (inst-⊕ (y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) [ ix 1 ]) (trans (inst-⊕ (y ⊕ [ ix 1 ] ⊕ [ ix 0 ]) [ ix 1 ])
                (trans (inst-⊕ (y ⊕ [ ix 1 ]) [ ix 0 ]) (inst-⊕ y [ ix 1 ])))
  σ-in ks y = refl
  σ-in ke y = trans (inst-⊕ (y ⊕ [ ix 1 ]) [ last ]) (inst-⊕ y [ ix 1 ])

  -- A step itself.
  as-row : ∀ {k k* e} → St k k* e → Rw k k*
  as-row (now i _)          = M.now (cs L.++ [ ix i ]) refl (stp i [])
  as-row (late i mk h h* _) = M.late (ix i) mk h h* refl
  as-row (stop mk)          = mk-rw mk

  -- Its image: an end of the burst's at the elaboration's own close.
  as-img : ∀ {k k* e} → St k k* e → Rw k (im k* e)
  as-img {e = out _} (now i _)  rewrite sync-now i = M.now (cs L.++ (ix i ∷ ix 1 ∷ ix 0 ∷ [])) refl (stp i (ix 1 ∷ ix 0 ∷ []))
  as-img {e = skip}  (now i w)  = as-row (now i {skip} w)
  as-img {e = pin r} (now i w)  = as-row (now i {pin r} w)
  as-img {e = end}   (now i ())
  as-img {e = e} (late i {a* = a*} {T} mk h h* _) rewrite sync-late {ix i} mk h h* = M.late (ix i) mk h h* (σ-in (kind e) (cascade T a* (ix i) ∙ []))
  as-img (stop base) rewrite sync-at {c₀ ⊕ [ last ]} (trans (inst-⊕ c₀ [ last ]) c₀-in) =
    M.now [ last ] refl (fin (λ i ys → part-of refl (λ ()) (λ ()) p* (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix i ∷ ys) []))
  as-img (stop (next {e* = a*} {T} mk h h*)) rewrite sync-late {last} mk h h* = M.late last mk h h* (σ-in (kind {A} end) (cascade T a* last ∙ []))

  -- And at or past the step it images.
  img-after : ∀ {k k* e} → St k k* e → k* ≼ im k* e
  img-after {k* = y} {out _} _ with sync y
  ... | true  = ≺→≼ {y} (dn2 y (ix 1) (ix 0))
  ... | false = ≺→≼ {y} {y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ]} (≺-trans {y} {y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]} {y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ] ⊕ [ ix 1 ]} (dn3 y (ix 1) (ix 0) (ix 1)) (dn (y ⊕ [ ix 1 ] ⊕ [ ix 0 ] ⊕ [ ix 1 ]) (ix 1)))
  img-after {k* = y} {skip}  _ = ≼-refl {y}
  img-after {k* = y} {pin _} _ = ≼-refl {y}
  img-after (stop base) rewrite sync-at {c₀ ⊕ [ last ]} (trans (inst-⊕ c₀ [ last ]) c₀-in) =
    ≺→≼ {c₀ ⊕ [ last ]} {p* ⊕ [ last ]} (≺-flat (nest5 p* (ix 0) (ix 1) (ix 0) (ix 1) last) refl (part p* (ix 1 ∷ ix 0 ∷ ix 1 ∷ last ∷ []) [] refl))
  img-after (stop (next {e* = a*} {T} mk h h*)) rewrite sync-late {last} mk h h* = ≺→≼ {cascade T a* last ∙ []} {(cascade T a* last ∙ []) ⊕ [ ix 1 ] ⊕ [ last ]} (dn2 (cascade T a* last ∙ []) (ix 1) last)
