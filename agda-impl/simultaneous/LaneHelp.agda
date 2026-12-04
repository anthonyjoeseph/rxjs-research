{-# OPTIONS --guardedness #-}

-- The lane-dead proofs' small facts: binder rows one binder at a time,
-- worlds, runs and counts.

module simultaneous.LaneHelp where

import Data.List as L
open import Data.List using (List; []; _∷_; _++_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (∷-injective)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary using (¬_; yes; no)

open import Tree using (empty)
open import denotation.Position using (Pos; root; _≟ᵖ_; sub; _∙_; path; tick; frame; cascade; fired; _▸_; last)
open import denotation.Simultaneity using (effect-tick; earlier-tick)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; DenEnv; enter; _≺_; at-end)
open import denotation.Laws.Worlds using (⊕-injˡ; W; W⁼; step; timer; join; inW)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; value; begin; over; stop; outerOpen; outerClose; laneStart; laneDone;
  burstEnd; outerDone; subscribed; completed)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Routed using (ExI; atI; pastI)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldComb using (ev; past)
open import simultaneous.FlatLanes using (BProj; module BProj; keep; drop; tagged; brTag)
open import denotation.Read using (Run)
open import simultaneous.Layers using (from≺; snoc≢[]; run-after) renaming (run-row to run-row∈)
open import denotation.Laws.Modulus using (≺-absurd)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Nat using () renaming (_≟_ to _ℕ≟_)
open import Data.Maybe using (nothing)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Routes; count; laneˢ; each; holds; anyHolds; annotate; opening; Input)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past)

-- A row of one of a scope's binders, one binder at a time.
Binders : ∀ (Γ′ : List Set) → (∀ {X} → X ∈ Γ′ → Pos → Set) → Pos → Set
Binders []       R h = ⊥
Binders (_ ∷ Γ′) R h = R (here refl) h ⊎ Binders Γ′ (λ i → R (there i)) h

binders : ∀ {P : Pos → Set} (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) → (∀ {X} (j : X ∈ Γ′) {h} → R j h → P h)
        → ∀ {h} → Binders Γ′ R h → P h
binders (_ ∷ Γ′) R k (inj₁ r) = k (here refl) r
binders (_ ∷ Γ′) R k (inj₂ b) = binders Γ′ (λ i → R (there i)) (λ i → k (there i)) b

binder : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (j : X ∈ Γ′) {h} → R j h → Binders Γ′ R h
binder (_ ∷ Γ′) R (here refl) r = inj₁ r
binder (_ ∷ Γ′) R (there j)   r = inj₂ (binder Γ′ (λ i → R (there i)) j r)

-- A WORLD'S POSITIONS LIE NO EARLIER IN TIME THAN THE WORLD, and a timer
-- it creates fires strictly later than its creator.
tick-≺ : ∀ {x y} → x ≺ y → tick x ℕ.≤ tick y
tick-≺ {frame ∙ _} _ = ℕ.z≤n
tick-≺ {cascade t e l ∙ q} {y} xy with tick y ℕ.<? t
... | yes lt = ⊥-elim (≺-absurd {cascade t e l ∙ q} {y} xy (subst T (sym (earlier-tick y e l q lt)) tt))
... | no ge  = ℕP.≮⇒≥ ge

mutual
  w-tick : ∀ {H p x} → W H p x → tick p ℕ.≤ tick x
  w-tick {p = p} (step {x} {l} v _)      = subst (tick p ℕ.≤_) (sym (effect-tick x [ l ])) (w-tick⁼ v)
  w-tick (timer t v lt _)                 = ℕP.≤-trans (w-tick⁼ v) (ℕP.<⇒≤ lt)
  w-tick {p = p} (join {h} {e} _ v eh)    = subst (tick p ℕ.≤_) (sym (effect-tick h [ sub e ])) (ℕP.≤-trans (w-tick⁼ v) (tick-≺ {e} {h} eh))

  w-tick⁼ : ∀ {H p x} → W⁼ H p x → tick p ℕ.≤ tick x
  w-tick⁼ W⁼.here = ℕP.≤-refl
  w-tick⁼ (inW w) = w-tick w

timer-inv : ∀ {H p x} → W H p x → ∀ {t e l} → x ≡ fired t e ▸ l → tick p ℕ.≤ tick e × tick e ℕ.< t
timer-inv (step {_ ∙ q} {l} _ _)    eq   = ⊥-elim (snoc≢[] q l (cong path eq))
timer-inv (timer t v lt _)          refl = w-tick⁼ v , lt
timer-inv (join {_ ∙ q} {e} _ _ _)  eq   = ⊥-elim (snoc≢[] q (sub e) (cong path eq))

timer-later : ∀ {H p t e l} → W H p (fired t e ▸ l) → rootOf p ≡ fired t e ▸ l → ⊥
timer-later {p = _ ∙ _} w refl = let (pe , et) = timer-inv w refl in ℕP.<-irrefl refl (ℕP.≤-<-trans pe et)

exI-root : ∀ {cs y y′} → rootOf y ≡ rootOf y′ → ExI cs y → ExI cs y′
exI-root e (atI r)   = atI (trans (sym e) r)
exI-root e (pastI x) = pastI (exI-root e x)

-- A projection of a cut run is the cut of its projection.
bproj-++ : ∀ {X Y : Set} {b} {h : IE X → IE Y} {J} xs {ys rs} → BProj b h J (xs ++ ys) rs
         → Σ _ λ rs₁ → Σ _ λ rs₂ → rs ≡ rs₁ ++ rs₂ × BProj b h J xs rs₁ × BProj b h J ys rs₂
bproj-++ []       pr           = [] , _ , refl , BProj.[] , pr
bproj-++ (_ ∷ xs) (keep pr)    = let (r₁ , r₂ , e , p₁ , p₂) = bproj-++ xs pr in _ ∷ r₁ , r₂ , cong (_ ∷_) e , keep p₁ , p₂
bproj-++ (_ ∷ xs) (drop nl pr) = let (r₁ , r₂ , e , p₁ , p₂) = bproj-++ xs pr in r₁ , r₂ , e , drop nl p₁ , p₂

-- A projection read off a functional source is a function of the run.
bproj-det : ∀ {X Y : Set} {b} {h : IE X → IE Y} {J} {t : EmissionSet (IE X)} → (∀ {y e e′} → t y e → t y e′ → e ≡ e′)
          → ∀ {rx rx′ rs rs′} → BProj b h J rx rs → BProj b h J rx′ rs′ → rx ≡ rx′
          → (∀ {y e} → (y , e) ∈ rs → t y e) → (∀ {y e} → (y , e) ∈ rs′ → t y e) → rs ≡ rs′
bproj-det fu BProj.[] BProj.[] _ _ _ = refl
bproj-det fu BProj.[] (keep _) () _ _
bproj-det fu BProj.[] (drop _ _) () _ _
bproj-det fu (keep _) BProj.[] () _ _
bproj-det fu (drop _ _) BProj.[] () _ _
bproj-det fu (keep {y} p) (keep {y′} p′) eq tr tr′ with ∷-injective eq
... | hd , tl with ⊕-injˡ y y′ (cong proj₁ hd)
...   | refl = cong₂ _∷_ (cong (y ,_) (fu (tr (here refl)) (tr′ (here refl)))) (bproj-det fu p p′ tl (λ i → tr (there i)) (λ i → tr′ (there i)))
bproj-det {b = b} fu (keep p) (drop t p′) eq _ _ = ⊥-elim (tagged b (trans (cong (λ r → brTag b (proj₂ r)) (proj₁ (∷-injective eq))) t))
bproj-det {b = b} fu (drop t p) (keep p′) eq _ _ = ⊥-elim (tagged b (trans (cong (λ r → brTag b (proj₂ r)) (sym (proj₁ (∷-injective eq)))) t))
bproj-det fu (drop _ p) (drop _ p′) eq tr tr′ = bproj-det fu p p′ (proj₂ (∷-injective eq)) tr tr′

-- A list with a row in it is a row and a list.
nonnil : ∀ {X : Set} (r₁ : List X) x r₂ → Σ X λ z → Σ (List X) λ w → r₁ ++ x ∷ r₂ ≡ z ∷ w
nonnil []       x r₂ = x , r₂ , refl
nonnil (z ∷ r₁) x r₂ = z , r₁ ++ x ∷ r₂ , refl

-- A run's rows past one lie past it.
run-in-order : ∀ {X : Set} {t : EmissionSet X} {c} xs {q e ys k e′} → Run t c (xs ++ (q , e) ∷ ys) → (k , e′) ∈ ys → q ≺ k
run-in-order []       (_ Run.∷ run) i = run-after run i
run-in-order (_ ∷ xs) (_ Run.∷ run) i = run-in-order xs run i

-- The outer's begins reach the source as themselves.
open-begin : ∀ {X Y : Set} {x : IE X} {n} → opening {X} {Y} x ≡ instEmit (mark begin) n → x ≡ instEmit (mark begin) n
open-begin {x = instEmit (value _) _} ()
open-begin {x = instEmit (mark _) _} refl = refl

-- A begin names its count.
begin-nm : ∀ {X : Set} (c : Routes) (v : IE X) {m} → v ≡ instEmit (mark begin) m → proj₁ (count c v) ≡ m
begin-nm (m′ , k) (instEmit (mark begin) m) refl with m ≟ᵖ m′
... | yes e = sym e
... | no _  = refl

-- A count's name is the last begin's.
nm-count : ∀ {X : Set} (c : Routes) (v : IE X) → (Σ Pos λ m → v ≡ instEmit (mark begin) m × proj₁ (count c v) ≡ m)
         ⊎ (proj₁ (count c v) ≡ proj₁ c × ∀ {m} → v ≡ instEmit (mark begin) m → ⊥)
nm-count (m′ , k) (instEmit (mark begin) m) with m ≟ᵖ m′
... | yes e = inj₁ (m , refl , sym e)
... | no _  = inj₁ (m , refl , refl)
nm-count (m′ , k) (instEmit (mark stop) _)          = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark over) _)          = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (value _) _)            = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark outerOpen) _)     = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark outerClose) _)    = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark laneStart) _)     = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark (laneDone _)) _)  = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark burstEnd) _)      = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark outerDone) _)     = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark subscribed) _)    = inj₂ (refl , λ ())
nm-count (m′ , k) (instEmit (mark completed) _)     = inj₂ (refl , λ ())

-- A count named for an instant keeps the name across begins of it alone.
name-fold : ∀ {X : Set} {n} (vs : List (IE X)) c → proj₁ c ≡ n → (∀ {m} → instEmit (mark begin) m ∈ vs → m ≡ n)
          → proj₁ (L.foldl count c vs) ≡ n
name-fold []       c e _  = e
name-fold (v ∷ vs) c e bg = name-fold vs (count c v) (nf-step c v e (λ { refl → bg (here refl) }) (nm-count c v)) (λ i → bg (there i))
  where
    nf-step : ∀ {X : Set} {n} c (v : IE X) → proj₁ c ≡ n → (∀ {m} → v ≡ instEmit (mark begin) m → m ≡ n)
            → (Σ Pos λ m → v ≡ instEmit (mark begin) m × proj₁ (count c v) ≡ m) ⊎ (proj₁ (count c v) ≡ proj₁ c × ∀ {m} → v ≡ instEmit (mark begin) m → ⊥)
            → proj₁ (count c v) ≡ n
    nf-step c v e b (inj₁ (m , vm , e′)) = trans e′ (b vm)
    nf-step c v e b (inj₂ (e′ , _))      = trans e′ e

-- An empty source's one row ends it where it is subscribed.
empty-at : ∀ m′ {Δ′} (ρ′ : DenEnv Δ′) q {h e} → enter (ev m′ (empty {A = ⊤}) ρ′) q h e → rootOf h ≡ rootOf q
empty-at nothing  _ q (at-end , _) = rootOf-ext q [ last ]
empty-at (just _) _ q (at-end , _) = rootOf-ext q [ last ]

-- A count's holding is decidable, so stable.
cnt-stable : (c : Routes) (n : Pos) → ¬ ¬ (Σ ℕ λ k → c ≡ (n , suc k)) → Σ ℕ λ k → c ≡ (n , suc k)
cnt-stable (n′ , zero)  n κ = ⊥-elim (κ λ { (_ , ()) })
cnt-stable (n′ , suc k) n κ with n′ ≟ᵖ n
... | yes refl = k , refl
... | no ne    = ⊥-elim (κ λ { (_ , refl) → ne refl })
