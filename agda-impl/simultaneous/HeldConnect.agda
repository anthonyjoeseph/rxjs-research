{-# OPTIONS --safe --guardedness #-}

-- A CONNECT SHOWS ITS BODY.  Every row a reader of a connect meets is its
-- body's, in the same order: the source's rows show only silent, at their
-- first effects, and a body row the connect drops has a source past every
-- bound before it, which the next row met would wait on too.  So a connect
-- holds what its body holds, its body's burst lying in its own.
module simultaneous.HeldConnect where

open import Data.Bool using (T; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Relation.Nullary.Decidable using (decidable-stable)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Maybe using (nothing; just)
open import Data.List.Relation.Unary.Any using (here; there; any?)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)

open import denotation.Position using (Pos; ix; root; _≟ᵖ_; inside; _⊕_; _∙_; _<ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; end; skip; pin; Den; hot; enter; Proper; _≺_; _≼_; module Op;
  module Connect; module Connecting; Few; Reach; Dep; PDep; Unpinned)
open import Relation.Nullary using (¬_)
open import denotation.Read using (Run; []; _∷_; Visible; After; cursor)
open import denotation.Laws.Modulus using (≺-absurd; ≺-trans; ≺-≼-≺; ≼-≺-≺; ≼-refl; ≺→≼; ≺-ext; entered-few; entered-reach)
open import denotation.Laws.Worlds using (full; Ok; InvD; InvAt; Lawful; _∪ʰ_; ok-step; _⊑_; inside-⊑; ⊑-snoc⁺; ⊑-trans; ⊑-inside; world-after; world-after⁼; in-world; ⊕-assoc; ⊕-identityʳ)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import adequacy.Up using (conn-reach)
open import simultaneous.InstEmit using (instEmit; value; mark)
open import simultaneous.Readings using (rootOf; parent; parent-snoc)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Idle; Sync; Ex; ExI; atI; pastI; Early; Before; Valued; opos)
open import denotation.Events using (<ᵖ-apart; <ᵖ-shift; <ᵖ-next; <ᵖ-split; <ᵖ-step)
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open import simultaneous.Relabel using (held-same; Same; same-mark; same-value; Rows≈; []; _∷_; ev-out; ev-end)

open import simultaneous.SObs using (lone; module Elaborate)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE)

------------------------------------------------------------------------
-- Positions

-- An effect keeps its cause's instant.
rootOf-ext : ∀ p zs → rootOf (p ⊕ zs) ≡ rootOf p
rootOf-ext (_ ∙ _) _ = refl

-- What lies before an over, all it causes does.
before-ext : ∀ {y o} zs → Before y o → Before (y ⊕ zs) o
before-ext {y} {o} zs (lt , ns) =
  Equivalence.from T-≡ (<ᵖ-apart y o zs (Equivalence.to T-≡ lt) λ ys e → ns (ys , e)) ,
  λ { (ws , e) → ns (zs ++ ws , trans e (⊕-assoc y zs ws)) }

-- What an early position causes is as early.
early-inst : ∀ {p} zs → Early p → Early (p ⊕ zs)
early-inst {p} zs ep v =
  subst (λ I → Before (p ⊕ zs) (opos I)) (sym eq) (before-ext zs (ep (subst Valued eq v)))
  where eq = rootOf-ext p zs

⊑-≼ : ∀ {x y} → x ⊑ y → x ≼ y
⊑-≼ {x} ([] , refl) yx = ≼-refl {x} (subst (λ z → z ≺ x) (⊕-identityʳ x) yx)
⊑-≼ {x} (l ∷ ys , refl) = ≺→≼ {x} (≺-ext x ys)

-- The body's burst lies in the connect's.
sync-body : ∀ {p y} → Sync (p ⊕ [ ix 0 ]) y → Sync p y
sync-body {p} {y} (i , eq) =
  subst T (sym (inside⇒ (⊑-trans (⊑-snoc⁺ p) (inside-⊑ _ y i)))) tt , trans eq (rootOf-ext p [ ix 0 ])
  where
    inside⇒ : ∀ {x z} → x ⊑ z → inside x z ≡ true
    inside⇒ {x} {z} le with inside x z in e
    ... | true  = refl
    ... | false = ⊥-elim (subst T e (denotation.Laws.Worlds.⊑-inside le))

-- Fewer bursts exempt, the same stream holds.
held-ex : ∀ {A} {t : EmissionSet (IE A)} {cs cs′} → (∀ {y} → Ex cs′ y → Ex cs y) → (∀ {y} → ExI cs′ y → ExI cs y) → Held t cs′ → Held t cs
held-ex wd wdI H = record
  { named   = Held.named H
  ; covered = λ m r₁ r₂ e c nx → Held.covered H m r₁ r₂ e c (λ x → nx (wd x))
  ; exact   = Held.exact H
  ; routing = Held.routing H
  ; shut    = λ m r₁ r₂ e z bq vy iq nx → Held.shut H m r₁ r₂ e z bq vy iq (λ x → nx (wdI x))
  ; shut-end = λ m r₁ r₂ e z bq vy ce iq nx → Held.shut-end H m r₁ r₂ e z bq vy ce iq (λ x → nx (wdI x))
  ; early   = Held.early H
  ; ends    = Held.ends H
  ; done    = Held.done H
  ; late    = Held.late H
  ; idle    = Held.idle H }

------------------------------------------------------------------------
-- Runs

-- A visible row waits on every row before it.
vis-dep : ∀ {A} {q} {e : Ev A} → Visible e → ∀ {k e′} → denotation.EmissionSet.Dep q e k e′
vis-dep {e = out _} _ = tt
vis-dep {e = end}   _ = tt

-- One step past each keeps the order.
shift : ∀ z′ z → (z′ ⊕ [ ix 0 ]) ≺ (z ⊕ [ ix 0 ]) → z′ ≺ z
shift z′ z lt with z′ <ᵖ z in e
... | true  = tt
... | false = ⊥-elim (subst T (<ᵖ-shift z′ z e) lt)

next : ∀ z′ z → z′ ≺ z → (z′ ⊕ [ ix 0 ]) ≺ (z ⊕ [ ix 0 ])
next z′ z lt = Equivalence.from T-≡ (<ᵖ-next z′ z (ix 0) (Equivalence.to T-≡ lt))

module ConnRun {A B : Set} {H : Pos → Set} (s : Den A) (F : Den A → Den B)
               (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) (p : Pos) (ok : Ok H p)
               (fσ : ∀ {v} → Few (enter s (p ⊕ [ ix 1 ])) v) where
  open Connect s F p using (σ; β; r; ConnT; Alive; body; burst; echo; kept)

  C : EmissionSet B
  C = enter (Op.connect s F) p

  Iσ : InvAt H r σ
  Iσ = Is r (ok-step p ok)

  Iβ : InvAt (H ∪ʰ Proper σ) (p ⊕ [ ix 0 ]) β
  Iβ = IF (src-lawful {s = s} {F = F} Is IF p ok) (p ⊕ [ ix 0 ]) (body-ok {s = s} {F = F} Is IF p ok)

  -- Every body row is the connect's: few source rows lie before it.
  lift : ∀ {k e} → β k e → C k e
  lift {k} x = body x , conn-reach {r = p} {σ = σ} {β = β} before (entered-reach (F (hot (Proper σ))) (p ⊕ [ ix 0 ]) x)
    where
      before : Σ (List Pos) λ ys → ∀ {y e″} → σ y e″ → (y ⊕ [ ix 0 ]) ≺ k → y ∈ ys
      before = proj₁ (fσ {k}) , λ {y} sy lt → proj₂ (fσ {k}) sy (≺-trans {y} {y ⊕ [ ix 0 ]} {k} (≺-ext y []) lt)

  -- Every run met of the connect is met of its body.
  back : ∀ {c rs} → Run C c rs → Run β c rs
  back [] = []
  back ((((body y , pr) , _) , vi , aft , lst) ∷ run) =
    (((y , λ ce → pr (lift ce)) , entered-few (F (hot (Proper σ))) (p ⊕ [ ix 0 ]) (vis-dep vi) y) , vi , aft ,
      λ xk vk ak → lst (lift xk) vk ak) ∷ back run
  back (((((burst _ _ , _) , _) , _) , () , _) ∷ _)
  back (((((echo _ _ _ _ , _) , _) , _) , () , _) ∷ _)
  back (((((kept _ _ _ _ , _) , _) , _) , () , _) ∷ _)

------------------------------------------------------------------------
-- Held through a connect

same-refl : ∀ {A} (x : IE A) → Same x x
same-refl (instEmit (value _) _) = same-value
same-refl (instEmit (mark _) _)  = same-mark (λ _ → refl)

rows-refl : ∀ {A} {c} {t : EmissionSet (IE A)} {rs} → Run t c rs → Rows≈ rs rs
rows-refl []                                = []
rows-refl (_∷_ {e = out x} (_ , _ , _) run) = ev-out (same-refl x) ∷ rows-refl run
rows-refl (_∷_ {e = end}   (_ , _ , _) run) = ev-end ∷ rows-refl run
rows-refl (_∷_ {e = skip}  (_ , () , _) _)
rows-refl (_∷_ {e = pin _} (_ , () , _) _)

-- A CONNECT HOLDS WHAT ITS BODY HOLDS, where few of its source's rows
-- lie before any position: a reader of the connect meets the body's rows
-- and waits where the body does.
held-conn : ∀ {A B} {H : Pos → Set} (s : Den A) (F : Den A → Den (IE B))
            (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) p (ok : Ok H p) cs
          → (∀ {v} → Few (enter s (p ⊕ [ ix 1 ])) v)
          → Held (Connect.β s F p) ((p ⊕ [ ix 0 ]) ∷ p ∷ cs)
          → Held (enter (Op.connect s F) p) (p ∷ cs)
held-conn s F Is IF p ok cs fσ h =
  held-ex ex exI (held-same row end-row (λ m → _ , back m , rows-refl (back m)) (λ x v no → no (_ , lift x , v)) h)
  where
    open ConnRun s F Is IF p ok fσ

    ex : ∀ {y} → Ex ((p ⊕ [ ix 0 ]) ∷ p ∷ cs) y → Ex (p ∷ cs) y
    ex {y} (here sy) = here (sync-body {p} {y} sy)
    ex (there x) = x

    exI : ∀ {y} → ExI ((p ⊕ [ ix 0 ]) ∷ p ∷ cs) y → ExI (p ∷ cs) y
    exI (atI r)   = atI (trans r (rootOf-ext p [ ix 0 ]))
    exI (pastI x) = x

    row : ∀ {y x′} → C y (out x′) → Σ _ λ x → Connect.β s F p y (out x) × Same x′ x
    row (Connecting.body y , _) = _ , y , same-refl _

    end-row : ∀ {y} → C y end → Connect.β s F p y end
    end-row (Connecting.body y , _) = y
