{-# OPTIONS --safe --guardedness #-}

module simultaneous.HeldConnEv where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; FlatOp; mergeᶠ; empty; of; map; takeWhile; flatMap; connect; connected)
open import denotation.Position using (Pos; ix; _⊕_)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; ⟦_⟧; DenEnv; approx; Few)
open import simultaneous.SObs using (Part)
open import simultaneous.Routed using (Held; Early; Placed)
open import denotation.Laws.Worlds using (here)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (module Connecting)
open import simultaneous.HeldIn using (HeldIn)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Shows)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (held-conn; early-inst)
open import denotation.Laws using (inv-⟦⟧; inv-approx; good-cons)
open import denotation.Laws.Worlds using (Ok; InvD; Lawful; _∪ʰ_)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-⟦⟧; sk-approx)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (valuesOf)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤)
open import simultaneous.HeldBase using (Bound)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl)
open import Tree using (Obs; FlatOp; mergeᶠ; empty; of; map; takeWhile; flatMap; connect; connected)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; ⟦_⟧; DenEnv; approx; Few)
open import simultaneous.SObs using (lone; Part; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed)
open import denotation.Laws.Worlds using (here)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (module Connecting)
open import simultaneous.HeldIn using (HeldIn)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Shows)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (held-conn; early-inst)
open import denotation.Laws using (inv-⟦⟧; inv-approx; good-cons)
open import denotation.Laws.Worlds using (Ok; InvD; Lawful; _∪ʰ_)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-⟦⟧; sk-approx)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (valuesOf)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤)
open import simultaneous.HeldComb using (ev)
import Relation.Nullary as Nl
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import denotation.EmissionSet using (out)
open import denotation.EmissionSet using (out)
open import denotation.Laws.Worlds using (ok-step)
open import Tree using (mergeᶠ)
open import Data.Bool using (true; false)
open import denotation.EmissionSet using (module TakeWhile)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (Bool)
import Data.List.Relation.Unary.Any as Any
open import Data.Sum using ([_,_]′)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl)
open import Tree using (Obs; empty; of; map; takeWhile)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; ⟦_⟧; DenEnv; approx)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early)
open import denotation.Laws.Worlds using (here)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (early-inst)
open import denotation.Laws using (inv-⟦⟧; inv-approx)
open import denotation.Laws.Worlds using (Ok; InvD; Lawful; _∪ʰ_)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤)
open import simultaneous.HeldComb using (ev)
import Relation.Nullary as Nl
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import denotation.EmissionSet using (out)
open import denotation.EmissionSet using (out)
open import denotation.Laws.Worlds using (ok-step)
open import denotation.EmissionSet using (module TakeWhile)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (Bool)
import Data.List.Relation.Unary.Any as Any
open import Data.Sum using ([_,_]′)
open import simultaneous.HeldComb using (ev)
open import simultaneous.SObs using (lone; module Elaborate)
open import denotation.Events using (fresh)
open import denotation.Position using (root; _≟ᵖ_)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; watch; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)

-- A binder held under `cs` is held under more.
widen : ∀ {X} {d : Den (AIE X)} {c cs} → Bound d cs → Bound d (c ∷ cs)
widen b = record
  { m = Bound.m b ; src = Bound.src b ; env = Bound.env b ; at = Bound.at b ; outer = Bound.outer b
  ; held = Bound.held b ; good = Bound.good b ; undone = Bound.undone b ; unsub = Bound.unsub b ; ok = Bound.ok b ; ep = Bound.ep b ; under = λ i → there (Bound.under b i) ; is = Bound.is b }

-- EVERY HANG SHOWS: past a position, a reader reaching few rows before
-- it finds few rows there, for every size of the reach.
shows-ev : ∀ m {Δ X} (A′ : Obs Timeline Δ X) (env : DenEnv Δ) → GoodEnv env → ∀ p → Ok (Hots env) p
         → Shows (enter (ev m A′ env) p)
shows-ev nothing  A′ env g p ok = k-shows λ n → sk-⟦⟧ n A′ env g p ok
shows-ev (just k) A′ env g p ok = k-shows λ n → sk-approx n k A′ env g p ok

-- A connect shows its body, read over its source made hot.
conn-ev : ∀ m {Δ X B} (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) cs → GoodEnv env
        → ∀ p → Ok (Hots env) p → Early p
        → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
           → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
           → HeldIn (Few (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
                    (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) ((p ⊕ [ ix 0 ]) ∷ p ∷ cs))
        → Held (enter (ev m (connect A′ B′) env) p) (p ∷ cs)
conn-ev nothing A′ B′ env cs g p ok ep k =
  held-conn (⟦ A′ ⟧ env) (λ h → ⟦ B′ ⟧ (h ∷ env)) Is IF p ok cs (shows-ev nothing A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok))
    (k L ok′ (early-inst [ ix 0 ] ep))
  where
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (⟦ B′ ⟧ (hot t ∷ env))
    IF L = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L g)
    L = src-lawful {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok
conn-ev (just n) A′ B′ env cs g p ok ep k =
  held-conn (approx n A′ env) (λ h → approx n B′ (h ∷ env)) Is IF p ok cs (shows-ev (just n) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok))
    (k L ok′ (early-inst [ ix 0 ] ep))
  where
    Is = inv-approx n A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (approx n B′ (hot t ∷ env))
    IF L = inv-approx n B′ (hot _ ∷ env) (good-cons L g)
    L = src-lawful {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok
    ok′ = body-ok {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok

-- A connect's rows are its body's, read past the source made hot.
placed-conn : ∀ m {Δ X B} (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
            → ∀ {F G : Pos → Set} → (∀ {y} → G y → F y) → ∀ p → Ok (Hots env) p
            → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
               → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ])
               → Placed G (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])))
            → Placed F (enter (ev m (connect A′ B′) env) p)
placed-conn nothing A′ B′ env g gf p ok k (Connecting.body x , _) sh =
  gf (k (src-lawful {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok) (body-ok {s = ⟦ A′ ⟧ env} {F = λ h → ⟦ B′ ⟧ (h ∷ env)} Is IF p ok) x sh)
  where
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (⟦ B′ ⟧ (hot t ∷ env))
    IF L = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L g)
placed-conn (just n) A′ B′ env g gf p ok k (Connecting.body x , _) sh =
  gf (k (src-lawful {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok)
        (body-ok {s = approx n A′ env} {F = λ h → approx n B′ (h ∷ env)} Is IF p ok) x sh)
  where
    Is = inv-approx n A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (approx n B′ (hot t ∷ env))
    IF L = inv-approx n B′ (hot _ ∷ env) (good-cons L g)

-- A FLATMAP'S SCAN HOLDS, read past the connects that share its outer:
-- the trigger at `p ⊕ [ ix 1 ]`, the outer as its lane, the closer,
-- then the real flatMap, each made hot.  What it reads: the connects in
-- scope, the outer, the lanes and the closer.
-- A source read while its items go on passes no `nothing`, under the
-- meaning and every approximant.
ev-none : ∀ m {Γ X} (s : Obs Timeline Γ (Maybe X)) (env : DenEnv Γ) P {q}
        → enter (ev m (takeWhile false going s) env) P q (out nothing) → ⊥
ev-none nothing  s env P (TakeWhile.pass _ () _ , _)
ev-none nothing  s env P (TakeWhile.fail _ _ _ () , _)
ev-none (just n) s env P (TakeWhile.pass _ () _ , _)
ev-none (just n) s env P (TakeWhile.fail _ _ _ () , _)

module FlatHots (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                (s : Obs Timeline Γ A) (env : DenEnv Δ) (p : Pos) where

  g : A → Part → Bool → Obs Timeline (⊤ ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
  g a k c = laneSrc (λ i → there (there (there (there (ρ i))))) (f a) k c

  tk : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (ℕ × Routes)
  tk = watch Γ (λ i → there (there (there (there (ρ i)))))

  real : Obs Timeline (IE B ∷ IE A ∷ ⊤ ∷ Δ) (IE B)
  real = flatMap op (λ a → laneˢ (g a)) (each valuesOf (connected (there (here refl))))

  -- The outer, queued past the trigger's lane.
  trig : Obs Timeline (⊤ ∷ Δ) (IE A)
  trig = flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))

  c p₀ p₀₀ : Pos
  c   = p ⊕ [ ix 0 ]
  p₀  = c ⊕ [ ix 0 ]
  p₀₀ = p₀ ⊕ [ ix 0 ]

  σ₀ : EmissionSet ⊤
  σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ]))

  env₀ : DenEnv (⊤ ∷ Δ)
  env₀ = hot σ₀ ∷ env

  σ₁ : EmissionSet (IE A)
  σ₁ = Proper (enter (ev m trig env₀) (c ⊕ [ ix 1 ]))

  σ₂ : EmissionSet (IE B)
  σ₂ = Proper (enter (ev m closer (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]))

  -- The real flatMap, read at its connect.
  R : EmissionSet (IE B)
  R = enter (ev m real (hot σ₂ ∷ hot σ₁ ∷ env₀)) (p₀₀ ⊕ [ ix 1 ])

  σ₃ : EmissionSet (IE B)
  σ₃ = Proper R

  env′ : DenEnv (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ)
  env′ = hot σ₃ ∷ hot σ₂ ∷ hot σ₁ ∷ env₀

  P : Pos
  P = p₀₀ ⊕ [ ix 0 ]

  -- What the scan reads: the connects in scope, then its own branches.
  src : Obs Timeline (IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) (Maybe (Input B))
  src = takeWhile false going (flatMap (mergeᶠ nothing) (fed tk) (of (true ∷ false ∷ [])))

  scanned : EmissionSet (IE B)
  scanned = enter (ev m (combined op tk) env′) P

  M : EmissionSet (Maybe (Input B))
  M = enter (ev m src env′) P
