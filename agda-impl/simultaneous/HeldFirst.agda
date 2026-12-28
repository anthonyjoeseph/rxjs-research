{-# OPTIONS --safe --guardedness #-}

module simultaneous.HeldFirst where

open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (Obs; map)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; enter; Proper; DenEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (HeldD; Early; PlacedD; Adm)
open import simultaneous.LaneLocal using (Fit)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import denotation.Laws.Worlds using (InvAt; W; step; here; inW; plain-ix; plain-last; Plain; ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊕-injˡ;
  ⊕-injʳ; ⊕-identityʳ; W⁼; ⊕-assoc)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (Ev; skip; pin)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws.Worlds using (Ok)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here)
open import simultaneous.InstEmit using (begin)
open import Data.Product using (_×_; _,_)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import denotation.EmissionSet using (_≺_; _≼_)
open import Data.Unit using (tt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past; holds to holdsʳ)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; watch; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)
open import simultaneous.HeldComb using (inv-ev; Cutoff; ev)
open import denotation.Laws.Worlds using (⊑-inside)
import Relation.Nullary as Nl
open import Data.Product using (Σ; proj₂)
open import simultaneous.InstEmit using (instEmit; value; mark)
open import simultaneous.Routed using (nameOf; ExI; atI; pastI)
open import simultaneous.Instants using (_≺ⁱ_; instant-≺; irrⁱ; triⁱ; transⁱ)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Position using (fired; _▸_)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import simultaneous.Readings using (rootOf)
open import denotation.Position using (sub)
open import denotation.EmissionSet using (out; end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (out; end)
open import denotation.Laws.Worlds using (ok-step; _⊑_)
open import denotation.Laws.Worlds using (Disj; ⊑-≼)
open import denotation.Laws.Modulus using (≼-split; ≼-trans; ≺-irrefl)
open import denotation.Events using (<ᵖ-between; <ᵖ-part)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import denotation.Read using (Visible)
open import Data.Sum using (inj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; subst; trans)
open import denotation.Read using (Run)
import denotation.Read as Run
open import denotation.Position using (Label)
import Data.List.Relation.Unary.Any as Any
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import simultaneous.Sends using (shape; ashape; NoWrap; Sort; plain-sort; own-clear; OwnRow)
open import Data.Sum using ([_,_]′)
open import simultaneous.HeldBase using (Ann; BEx; BeforeB; Binders; Bound; Clear; EnvHeld; Fits; FitsS; Fresh; Gap; GapIn; KeptTo; LateRowB; Leaves; Off; module OffAt; Opened; Outer; Outside; Rows; ShownByB; Src; ThroughB; UnlistedD; apart-all; apart-at; binder; binders; clear-pre; each-all; echo-sort; f-begin; f-mark; f-pin; f-skip; fits-or; outer-in; outer-ind; quiet; s-begin; s-mark; s-pin; s-skip)

-- A STREAM'S BEGIN OF A BINDER TIMER'S INSTANT, outside its own burst's
-- instant and the exempt ones, HAS A BEGIN OF ITS NAME AT OR BEFORE IT,
-- BEFORE THE BINDER'S END: the instant's first begin reached it from the
-- timer, ahead of the end.
FirstBegun : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
FirstBegun {Γ} {cs = cs} eh t p = ∀ {b n} → t b (out (instEmit (mark begin) n)) → Nl.¬ ExI (p ∷ cs) b
  → ∀ {Y} (J : Y ∈ Γ) {tm ev l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev ▸ l′)
  → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant b ≡ instant yE → instant yE ≡ cascade tm ev l′
  → Nl.¬ Nl.¬ Σ Pos λ w → t w (out (instEmit (mark begin) n)) × w ≼ b × w ≺ yE × instant w ≡ instant b

FirstD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
FirstD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → FirstBegun eh (enter d p) p

-- A STREAM SENDS ROWS OF A SORT where its binders' rows are of it, its
-- own world's rows are of it whatever they show short of a top-level
-- mark, and each of its world's positions no binder row lies strictly
-- below is clear.
SendsD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
SendsD {Γ} {env = env} eh d = ∀ (S : Sort) p → Ok (Hots env) p → Fresh eh p → Early p
  → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
  → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
  → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
  → ∀ {y e} → enter d p y e → Sort.Fit S y (shape e)

-- A binder's row of the shape a kind admits fits the kind.
fits-a : ∀ {X k} (e : Ev (AIE X)) → FitsS k (ashape e) → Fits k e
fits-a skip                                    s-skip  = f-skip
fits-a (pin _)                                 s-pin   = f-pin
fits-a (out (_ , just (instEmit (mark _) _)))  s-begin = f-begin
fits-a (out (_ , just (instEmit (mark _) _)))  (s-mark nw ne) = f-mark nw ne
fits-a (out (_ , just (instEmit (value _) _))) ()
fits-a (out (_ , nothing))                     ()
fits-a end                                     ()

-- UNDER A ROW ITS SOURCE DID NOT SUBSCRIBE UNDER, A BINDER'S ROWS FIT
-- what the binders bound outside it send there.  The row premise is
-- needed: under the value of `of` read as the outermost binder no
-- binder sends anything, and the value fits no mark.
echo-of : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) k {h}
        → Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i h → Nl.¬ (h ⊑ Bound.at (EnvHeld.bound eh i))
        → (∀ {y} → Outside Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) i y → ⊥)
        → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → h ⊑ y → Fits k e
echo-of {Γ} eh i k {h} hb nh off {e = e} a hy =
  fits-a e (EnvHeld.sends eh i (echo-sort k h) bo own (λ f → f hb) a hy)
  where
    bo : ∀ {Y} (j : Y ∈ Γ) → Outer i j → ∀ {y e} → Ann (EnvHeld.bound eh j) y e → h ⊑ y → FitsS k (ashape e)
    bo j o {e = e′} a′ hy′ = fits-or k e′ λ nf → off (outer-in Γ (Off (λ j′ → Ann (EnvHeld.bound eh j′)) k h) i j o (e′ , a′ , hy′ , nf))

    own : ∀ {y} s → NoWrap s → OwnRow (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i) (Bound.at (EnvHeld.bound eh i)) y → h ⊑ y → FitsS k s
    own _ _ (inj₁ w) hw = ⊥-elim (own-clear (proj₂ (Bound.ok (EnvHeld.bound eh i))) (EnvHeld.outside eh i hb) nh w hw)
    own _ _ (inj₂ o) hw = ⊥-elim (o hb hw)

-- A BINDER SENDS NO TOP-LEVEL MARK: nor do the ones outside it.
plain-of : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ)
         → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → NoWrap (ashape e)
plain-of eh = outer-ind (λ i → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → NoWrap (ashape e))
                        (λ i ih → EnvHeld.sends eh i plain-sort (λ j o {y} {e} → ih j o {y} {e}) (λ _ nw _ → nw) (λ _ → tt))

-- A binder's annotated row is a hot row: its hot is read past it.
ann-hot-vis : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n e}
            → Ann (EnvHeld.bound eh i) n e → Visible e → Hots env n
ann-hot-vis {ρ = ρ} {env} eh i a v =
  hots-at env (ρ (∈-map⁺ AIE i)) (Bound.is b) (a , λ ce cq → pinby-vis v (InvAt.quiet IA ce a cq))
  where
    b  = EnvHeld.bound eh i
    IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

ann-hot : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n x}
        → Ann (EnvHeld.bound eh i) n (out x) → Hots env n
ann-hot eh i a = ann-hot-vis eh i a tt

-- A position lies under its instant's root.
under-root : ∀ x {i} → instant x ≡ i → (i ∙ []) ⊑ x
under-root (i ∙ zs) refl = zs , refl

-- Between two positions of one instant lies that instant.
sandwich : ∀ {x f e} → x ≺ f → f ≺ e → instant e ≡ instant x → instant f ≡ instant x
sandwich {x} {f} {e} xf fe ex with triⁱ (instant x) (instant f)
... | inj₂ (inj₁ eq) = sym eq
... | inj₂ (inj₂ fx) = ⊥-elim (≺-absurd {x} {f} xf (instant-≺ f x fx))
... | inj₁ xf′ with triⁱ (instant f) (instant e)
...   | inj₁ fe′       = ⊥-elim (irrⁱ (subst (instant x ≺ⁱ_) ex (transⁱ xf′ fe′)))
...   | inj₂ (inj₁ eq) = ⊥-elim (irrⁱ (subst (instant x ≺ⁱ_) (trans eq ex) xf′))
...   | inj₂ (inj₂ ef) = ⊥-elim (≺-absurd {f} {e} fe (instant-≺ e f ef))

-- One instant, one root; and the instants an exemption covers.
root-inst : ∀ {y y′} → instant y ≡ instant y′ → rootOf y ≡ rootOf y′
root-inst {_ ∙ _} {_ ∙ _} refl = refl

exI-at : ∀ {cs y y′} → instant y ≡ instant y′ → ExI cs y′ → ExI cs y
exI-at {y = y} {y′} eq (atI r)   = atI (trans (root-inst {y} {y′} eq) r)
exI-at {y = y} {y′} eq (pastI x) = pastI (exI-at {y = y} {y′} eq x)

-- A binder's end is a hot row too.
ann-hot-end : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n}
            → Ann (EnvHeld.bound eh i) n end → Hots env n
ann-hot-end eh i a = ann-hot-vis eh i a tt

-- A CLEAR POSITION'S WORLD IS CLEAR: no hot row, a binder's end among
-- them, lies under a position of the world.
clear-world : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {q x}
            → Ok (Hots env) q → Clear eh q → W⁼ (Hots env) q x → Clear eh x
clear-world eh ok cq here = cq
clear-world eh ok cq (inW w) = each-all λ i {_} a (iy , _) → ⊥-elim (proj₂ ok (ann-hot-end eh i a) w iy)

-- A gap is entered at its own second child alone.
gap-bare : ∀ {X} (t : EmissionSet (AIE X)) {q l} → GapIn t (q ⊕ [ l ]) → (l ≡ ix 1 → ⊥) → GapIn t q
gap-bare t {q} (c , r , a , h , ne) nl with ⊑-snoc q h
... | inj₁ h′ = c , r , a , h′ , λ e → ne (⊑-trans e (⊑-snoc⁺ q))
... | inj₂ eq = ⊥-elim (nl (sym (⊕-injʳ c q eq)))

-- A GAP'S OWN SECOND CHILD IS NO ADMISSIBLE POSITION: the `nothing` row
-- below it is a hot row in its world.
fresh-step : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {q}
           → Ok (Hots env) q → Fresh eh q → Fresh eh (q ⊕ [ ix 1 ])
fresh-step eh {q} (_ , dj) fr@(fq , bq , cq , _) = apart-all (λ i → go i) , (λ {c} ci → ≺-trans {c} {q} {q ⊕ [ ix 1 ]} (bq ci) (≺-ext q [])) , clear-pre eh q [ ix 1 ] cq
                                                 , OffAt.fresh-ext eh fr [ ix 1 ]
  where
    go : ∀ {X} (i : X ∈ _) → Nl.¬ Gap (EnvHeld.bound eh i) (q ⊕ [ ix 1 ])
    go i (c , r , a , h , ne) with ⊑-snoc q h
    ... | inj₁ h′ = apart-at fq i (c , r , a , h′ , λ e → ne (⊑-trans e (⊑-snoc⁺ q)))
    ... | inj₂ eq with ⊕-injˡ c q eq
    ...   | refl = dj (ann-hot eh i a) (step (inW (step here plain-ix)) plain-ix) (⊑-inside {(q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} ([] , sym (⊕-identityʳ _)))

-- Formers keep admissibility under the binders.
fresh-adm : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) → Adm (Hots env) (Fresh eh)
fresh-adm eh = record { step = st ; bare = bare ; copy = λ fq → bare fq λ () }
  where
    bare : ∀ {q l} → Fresh eh q → (l ≡ ix 1 → ⊥) → Fresh eh (q ⊕ [ l ])
    bare {q} {l} fr@(fq , bq , cq , _) nl = apart-all (λ i g → apart-at fq i (gap-bare (Ann (EnvHeld.bound eh i)) g nl))
                                   , (λ {c} ci → ≺-trans {c} {q} {q ⊕ [ l ]} (bq ci) (≺-ext q [])) , clear-pre eh q [ l ] cq
                                   , OffAt.fresh-ext eh fr [ l ]
    st : ∀ {q l} → Ok _ q → Fresh eh q → Plain l → Fresh eh (q ⊕ [ l ])
    st ok fq (plain-ix {1})             = fresh-step eh ok fq
    st ok fq (plain-ix {0})             = bare fq λ ()
    st ok fq (plain-ix {suc (suc _)})   = bare fq λ ()
    st ok fq plain-last                 = bare fq λ ()

-- Past `s` and everything below it.
Prior : Pos → Pos → Set
Prior s y = ∀ zs → (s ⊕ zs) ≺ y

-- A HOT ROW AT OR BEFORE A SUBSCRIPTION'S CHILD IS AT OR BEFORE THE
-- SUBSCRIPTION: none lies in its world, and every row under it short of
-- the child lies under an earlier child.
late-up : ∀ {H : Pos → Set} {s s₁ yb} i → (s ⊕ [ ix i ]) ⊑ s₁ → Disj H s → H yb → yb ≼ s₁ → yb ≼ s
late-up {H} {s} {s₁} {yb} i (zs , refl) dj hy yt sy = go (subst (yb ≼_) (⊕-assoc s [ ix i ] zs) yt)
  where
    go : yb ≼ (s ⊕ (ix i ∷ zs)) → ⊥
    go yt′ with ≼-split {yb} {s ⊕ (ix i ∷ zs)} yt′
    ... | inj₂ refl = dj hy (step here plain-ix) (⊑-inside {s ⊕ [ ix i ]} {s ⊕ (ix i ∷ zs)} (zs , sym (⊕-assoc s [ ix i ] zs)))
    ... | inj₁ lt with <ᵖ-between s yb (ix i ∷ zs) (Equivalence.to T-≡ sy) (Equivalence.to T-≡ lt)
    ...   | [] , eq          = ≺-irrefl {s} (subst (s ≺_) (trans eq (⊕-identityʳ s)) sy)
    ...   | ix k ∷ ws , refl  = dj hy (step here plain-ix) (⊑-inside {s ⊕ [ ix k ]} {s ⊕ (ix k ∷ ws)} (ws , sym (⊕-assoc s [ ix k ] ws)))
    ...   | sub e ∷ ws , refl = ≺-absurd {s ⊕ (sub e ∷ ws)} {s ⊕ (ix i ∷ zs)} lt (Equivalence.from T-≡ (<ᵖ-part s {ix i} {sub e} zs ws refl))
    ...   | last ∷ ws , refl  = ≺-absurd {s ⊕ (last ∷ ws)} {s ⊕ (ix i ∷ zs)} lt (Equivalence.from T-≡ (<ᵖ-part s {ix i} {last} zs ws refl))

-- The same, over the binders `EnvHeld.bound` holds.
Through : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {X} → X ∈ Γ → Pos → Pos → Set
Through eh = ThroughB (EnvHeld.bound eh)

LateRow : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → ∀ {X} → X ∈ Γ → Pos → Set
LateRow eh = LateRowB (EnvHeld.bound eh)

ShownBy : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → Pos → Set
ShownBy eh = ShownByB (EnvHeld.bound eh)

Before : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → Pos → Pos → Set
Before eh = BeforeB (EnvHeld.bound eh)

-- Below a row, below every row above it.
shown-ext : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s w} zs → ShownBy eh s w → ShownBy eh s (w ⊕ zs)
shown-ext eh {w = w} zs (x , bx , xw) = x , bx , ⊑-trans {x} {w} {w ⊕ zs} xw (zs , refl)

-- Joined late by one subscription, joined late by another.
shown-late : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ w}
          → (∀ {X} (j : X ∈ Γ) {yb r n} → Ann (EnvHeld.bound eh j) yb (out (r , just (instEmit (mark begin) n))) → yb ≼ s′ → yb ≼ s)
          → ShownBy eh s′ w → ShownBy eh s w
shown-late {Γ} eh {s} {s′} f (x , bx , xw) =
  x , binders Γ (LateRow eh s′) (λ j (a , ax , yb , r , ab , np , va , th) → binder Γ (LateRow eh s) j (a , ax , yb , r , ab , f j ab np , va , th)) bx , xw

before-map : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ h w}
           → (∀ {X} (j : X ∈ Γ) {yb r n} → Ann (EnvHeld.bound eh j) yb (out (r , just (instEmit (mark begin) n))) → yb ≼ s′ → yb ≼ s)
           → Before eh s′ h w → Before eh s h w
before-map eh f (inj₁ lt) = inj₁ lt
before-map eh {s} {s′} f (inj₂ sb) = inj₂ (shown-late eh {s} {s′} f sb)

-- Joined late, joined late by every subscription after.
before-grow : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ h w}
            → s′ ≼ s → Before eh s′ h w → Before eh s h w
before-grow eh {s} {s′} le = before-map eh {s} {s′} λ j {yb} _ l → ≼-trans {yb} {s′} {s} l le

-- Below a begin before an end, before the end or below the same shown row.
before-past : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s h w} zs
            → (w ≺ h → (w ⊕ zs) ≺ h) → Before eh s h w → Before eh s h (w ⊕ zs)
before-past eh {s} zs f (inj₁ lt) = inj₁ (f lt)
before-past eh {s} {w = w} zs f (inj₂ sb) = inj₂ (shown-ext eh {s} {w} zs sb)

-- Joined late below a subscription's child, joined late by the
-- subscription: no binder row lies in its world.
before-up : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {H : Pos → Set} {s s′ h w} i
          → (∀ {q} → Hots env q → H q) → Disj H s → (s ⊕ [ ix i ]) ⊑ s′ → Before eh s′ h w → Before eh s h w
before-up eh {H} {s} {s′} i inj dj le = before-map eh {s} {s′} λ j a l → late-up {H} {s} {s′} i le dj (inj (ann-hot eh j a)) l

Begins : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → ∀ {A} → EmissionSet (IE A) → Pos → Ev (IE A) → Pos → Set
Begins eh s t y e h = Σ Pos λ yb → t yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × Before eh s h yb × KeptTo t yb y e

-- AN END A STREAM OWNS ROWS UNDER, outside the instants binder `Js` is
-- exempt for: an end of a binder `K` no listed subscription lies over
-- outside them, and either `Js`'s exemptions cover `K`'s, or `K`'s
-- source keeps a begin up to its own end.  `Js`'s own end is one
-- (`end-at`); so is a held binder's end below it, its source owning its
-- end (`HeldRow.owns`), though the end comes past the held binder's
-- subscription in an instant only `K` is exempt for.
record End {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} (Js : Y ∈ Γ) (h : Pos) : Set₁ where
  field
    {Z}   : Set
    K     : Z ∈ Γ
    ends  : Ann (EnvHeld.bound eh K) h end
    clear : ∀ {c} → c ∈ cs → c ⊑ h → ExI (BEx (EnvHeld.bound eh Js)) h
  Bk = EnvHeld.bound eh K
  Sk = Src Bk
  field
    via   : (∀ {y} → ExI (BEx Bk) y → ExI (BEx (EnvHeld.bound eh Js)) y)
          ⊎ (∀ {w} → w ⊑ h → Sk w end → Nl.¬ Nl.¬ Σ Pos λ yb → Sk yb (out (instEmit (mark begin) (nameOf w))) × yb ≺ w × KeptTo Sk yb w end)

-- Rows above one another share their instant's root.
rt : ∀ {a c} → a ⊑ c → rootOf c ≡ rootOf a
rt {a} (zs , refl) = rootOf-ext a zs

-- A binder's own end.
end-at : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} (Js : Y ∈ Γ) {h}
       → Ann (EnvHeld.bound eh Js) h end → End eh Js h
end-at eh Js {h} aH = record
  { K = Js ; ends = aH
  ; clear = λ ci ch → EnvHeld.clear eh ci Js aH (⊑-inside ch , rt ch)
  ; via = inj₁ (λ x → x) }

-- An end is a hot row.
end-hot : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} {Js : Y ∈ Γ} {h}
        → End eh Js h → Hots env h
end-hot eh E = ann-hot-end eh (End.K E) (End.ends E)

-- An end is a binder row.
end-bh : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} {Js : Y ∈ Γ} {h}
       → End eh Js h → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h
end-bh eh E = binder _ (λ j → Rows (EnvHeld.bound eh j)) (End.K E) (end , End.ends E , λ ce cq → pinby-vis tt (InvAt.quiet IA ce (End.ends E) cq))
  where
    b  = EnvHeld.bound eh (End.K E)
    IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

-- A STREAM OWNS WHAT A HELD BINDER GAVE IT IN ITS OWN INSTANT: a row it
-- leaves on under an end (`End`), read by a reader of its own world, in
-- its own instant, outside the instants the binder is exempt for,
-- follows a begin of its name before that end, and its count never
-- falls to nothing between the two — the binder holds the instant until
-- its end, and so does every stream it gave a begin to, and past the end
-- the row's own reader still holds what it relays.  A reader subscribed
-- past the binder's begin joins at the binder's next row, its end row at
-- the latest, which the binder holds the instant through.
-- The exemption is the binder's own, not the scope's: a body under a
-- connect is exempt for the connect's instant only for the connect's
-- own binder.
Own : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
Own {Γ} {env = env} {cs} eh t s = ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
  → ∀ {e₁} → W⁼ (Hots env) s e₁ → e₁ ≺ h
  → ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s → Leaves e → t y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
  → Nl.¬ Nl.¬ Begins eh s t y e h

OwnD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
OwnD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → Own eh (enter d p) p

-- A HELD BINDER'S ROW BELOW AN OLDER BINDER'S END: binder `k`'s row `g`
-- lies strictly below the end `h`, every listed subscription over it
-- lies over the end, and `k`'s source owns each leaving row `g` shows as
-- a stream owns the end's instant (`Own`).  The subscription `s` may lie
-- in the end's cascade: a begin past the end is then one shown.
record HeldRow {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) (s h : Pos) : Set₁ where
  field
    {X}    : Set
    k      : X ∈ Γ
    g      : Pos
    {ag}   : Ev (AIE X)
    row    : Proper (Ann (EnvHeld.bound eh k)) g ag
    g-hot  : Hots env g
    {l₀}   : Label
    under  : (h ⊕ [ l₀ ]) ⊑ g
    clear  : ∀ {c} → c ∈ cs → c ⊑ g → c ⊑ h
  Bk = EnvHeld.bound eh k
  Sk = Src Bk
  field
    owns   : ∀ {g₀ e} → g₀ ⊑ g → Sk g₀ e → Leaves e
           → Nl.¬ Nl.¬ (Σ Pos λ yb → Sk yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × Before eh s h yb × KeptTo Sk yb g₀ e)

-- A held row, for a subscription below.
row-sub : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} {eh : EnvHeld ρ env cs} {s h} ys
        → HeldRow eh s h → HeldRow eh (s ⊕ ys) h
row-sub {eh = eh} {s = s} {h} ys hr = record
  { k = HeldRow.k hr ; g = HeldRow.g hr ; row = HeldRow.row hr ; g-hot = HeldRow.g-hot hr ; l₀ = HeldRow.l₀ hr ; under = HeldRow.under hr
  ; clear  = HeldRow.clear hr
  ; owns   = λ gl sg lv k → HeldRow.owns hr gl sg lv λ (yb , a , b , c , e) → k (yb , a , b , before-grow eh {s ⊕ ys} {s} (⊑-≼ {s} (ys , refl)) c , e) }

-- A STREAM OWNS WHAT A HELD BINDER'S ROW GAVE IT IN ITS OWN INSTANT, the
-- row below an older binder's end and owned by its binder's source: a
-- row it leaves on under a join of the
-- row, read by a reader of its own world, outside the instants the older
-- binder is exempt for, follows a begin of its name before that end, and
-- its count never falls to nothing between the two.
OwnH : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
OwnH {Γ} {env = env} eh t s = ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh s h)
  → ∀ {e₁} → W⁼ (Hots env) s e₁ → e₁ ≺ HeldRow.g hr
  → ∀ {y e} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s → Leaves e → t y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
  → Nl.¬ Nl.¬ Begins eh s t y e h

OwnHD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
OwnHD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → OwnH eh (enter d p) p

-- Held under every environment of held binders, at every position
-- admissible under them, with every row a lane can hang on admissible.
-- A record, so that a statement about a former is compared by its
-- arguments, never by the elaborated tree its meaning unfolds to.
record IH (m : Cutoff) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) : Set₁ where
  constructor ih
  field
    holds  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → HeldD (Hots env) (Fresh eh) (ev m (elab ρ o) env) cs
    placed : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → PlacedD (Hots env) (Fresh eh) (ev m (elab ρ o) env)
    first  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ o) env)
    sends  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ o) env)
    own    : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ o) env)
    own-held : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ o) env)
    unlisted : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ o) env)
