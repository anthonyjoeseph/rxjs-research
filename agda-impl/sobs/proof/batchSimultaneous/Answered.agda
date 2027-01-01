{-# OPTIONS --safe --guardedness #-}

-- AN ELABORATED PROGRAM ANSWERS WHOEVER WAITS FOR ITS INSTANT'S END
-- (`begun-core`): one who asked before it shows a row at or past that end,
-- in that instant, has heard a `begin` since asking.  By the elaboration,
-- former by former: a plain operator never waits, a batch passes a `begin`
-- on as it asks, a reader of a shared run says one as it joins, and a
-- flatMap sends its outer's around itself.
module sobs.proof.batchSimultaneous.Answered where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
import Data.List as L
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using ([]; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

open import Tree using (Obs; ObsOf; LaterOf; mergeᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (Pos; ix; sub; last; shut; shutAt; instant; _∙_; _⊕_)
open import denotation.Simultaneity using (reflⁱ)
open import denotation.Events using (Timeline; ending; <ᵖ-part; <ᵖ-between)
open import denotation.EmissionSet using (out; EmissionSet; Den; DenEnv; hot; coldAt; Proper; enter; approx; _≺_; _≼_; at-out; module Op)
open import denotation.Laws using (inv-approx; good-cons)
open import denotation.Laws.Connect using (connect-inv)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.Modulus using (≺-trans; ≺-irrefl; ≺-≼-≺; ≼-≺-≺; ≺-ext; ≼-or-≻)
open import denotation.Laws.Worlds using (Ok; step; here; plain-ix; ⊑-inside; Hots; GoodEnv; Lawful; InvD; _∪ʰ_; ok-step; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-inv; of-reach; empty-inv)
open import library.Begun using (Found; Ans; At; before-down; vac-at; widen; map-at; scan-at; take-at; defer-at; hot-at;
  module BoundAt; flat-at; Leads; each-at; found; leads)
open import library.SrcAt using (widen-at; Or; Src; src-at)
open import sobs.proof.batchSimultaneous.BegunOps using (IsBegin; of-at; module Pair; conn-at; batch-at; is-begin; begin-read)
open import library.Spread using (before-source)
open import sobs.implementation.InstEmit using (begin; value; valuesOf; IE)
open import library.Keeps using (empty-keep; spin-keep; cold-keep; map-keep)
open import library.Programs using (Fixed; fixedˢ; timed)
open import sobs.implementation.SObs using (module Elaborate)
open import sobs.implementation.Operators using (ext)

open Elaborate {C = Timeline} ending using (both; beginsOf; begins; values; blockˢ; joined; elab; srcLane; outLane)

open Found
open Ans
open At

------------------------------------------------------------------------
-- A child shared by a body

lead-begins : ∀ {A B} {e : IE A} → IsBegin e → Leads (IsBegin {B}) (beginsOf e)
lead-begins is-begin = leads is-begin

module Share {H : Pos → Set} {X Y : Set} (K : Den ⊤ → Bool → Den X) (B : Den X → Den ⊤ → Den Y)
             (IK : ∀ {t} → Lawful t → ∀ c → InvD (H ∪ʰ t) (K (hot t) c)) (IB : ∀ {t t′} → Lawful t → Lawful t′ → InvD ((H ∪ʰ t) ∪ʰ t′) (B (hot t′) (hot t)))
             {C : Pos → Set} {Pₖ : X → Set} {P : Y → Set} {p : Pos} (ok : Ok H p) where
  p₁ : Pos
  p₁ = p ⊕ [ ix 0 ]

  kids : Den ⊤ → Den X
  kids h = Op.flatMap (mergeᶠ (just 1)) (K h) (Op.of both)

  Trigger : EmissionSet ⊤ → Set
  Trigger = Src H Op.empty (p ⊕ [ ix 1 ]) (Or C p) (λ _ → ⊥)

  Child : EmissionSet ⊤ → EmissionSet X → Set
  Child t = Src (H ∪ʰ t) (kids (hot t)) (p₁ ⊕ [ ix 1 ]) (Or (Or C p) p₁) Pₖ

  shared : Den ⊤ → Den Y
  shared h = Op.connect (kids h) (λ h′ → B h′ h)

  shared-inv : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (shared (hot t))
  shared-inv {t} L = connect-inv {s = kids (hot t)} {F = λ h → B h (hot t)} (flatMap-inv (mergeᶠ (just 1)) {K (hot t)} {Op.of both} (of-inv both) (IK L)) (IB L)

  trigger-at : At {A = ⊤} Op.empty C (λ _ → ⊥) (p ⊕ [ ix 1 ])
  trigger-at = vac-at λ {u} _ → inj₂ (empty-keep (λ {q} {l} → before-down u {q} {l}))

  -- The trigger, and the child, as the body reads them.
  trigger : Trigger (Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ])))
  trigger = src-at {s = Op.empty} {F = shared} empty-inv (λ {t} → shared-inv {t}) ok trigger-at

  child : ∀ {t} → Trigger t → Ok (H ∪ʰ t) p₁ → (∀ c {q} → Ok (H ∪ʰ t) q → At (K (hot t) c) (Or C p) Pₖ q)
        → Child t (Proper (enter (kids (hot t)) (p₁ ⊕ [ ix 1 ])))
  child {t} src ok₁ gk = src-at {s = kids (hot t)} {F = λ h → B h (hot t)} (flatMap-inv (mergeᶠ (just 1)) {K (hot t)} {Op.of both} (of-inv both) (IK (Src.law src))) (IB (Src.law src)) ok₁
    (BoundAt.bound-at (ok-step p₁ ok₁) 1 {f = K (hot t)} (of-inv both) (IK (Src.law src)) (of-at both) λ {_} {_} {_} {c} _ → gk c)

  module _ (gk : ∀ {t} → Trigger t → ∀ c {q} → Ok (H ∪ʰ t) q → At (K (hot t) c) (Or C p) Pₖ q)
           (gb : ∀ {t t′} → Trigger t → Child t t′ → Ok ((H ∪ʰ t) ∪ʰ t′) (p₁ ⊕ [ ix 0 ]) → At (B (hot t′) (hot t)) (Or (Or C p) p₁) P (p₁ ⊕ [ ix 0 ])) where
    module _ {t : EmissionSet ⊤} (src : Trigger t) (ok₁ : Ok (H ∪ʰ t) p₁) where
      kids-inv : InvD (H ∪ʰ t) (kids (hot t))
      kids-inv = flatMap-inv (mergeᶠ (just 1)) {K (hot t)} {Op.of both} (of-inv both) (IK (Src.law src))

      kids-at : At (kids (hot t)) (Or C p) Pₖ (p₁ ⊕ [ ix 1 ])
      kids-at = BoundAt.bound-at (ok-step p₁ ok₁) 1 {f = K (hot t)} (of-inv both) (IK (Src.law src)) (of-at both) λ {_} {_} {_} {c} _ → gk src c

      inner : At (Op.connect (kids (hot t)) (λ h → B h (hot t))) (Or C p) P p₁
      inner = conn-at {s = kids (hot t)} {F = λ h → B h (hot t)} kids-inv (IB (Src.law src)) ok₁ kids-at (gb src)

    share-at : At (Op.connect Op.empty shared) C P p
    share-at = conn-at {s = Op.empty} {F = shared} empty-inv (λ {t} → shared-inv {t}) ok trigger-at inner

-- The trigger's lane shows no value.
block-at : ∀ {n Δ X} {ρ : DenEnv Δ} (g : GoodEnv ρ) {t : EmissionSet ⊤} {r C P} → Src (Hots ρ) Op.empty r C (λ _ → ⊥) t → ∀ {q} → Ok (Hots (hot t ∷ ρ)) q
         → At (approx n (blockˢ {X = X}) (hot t ∷ ρ)) C P q
block-at {n} {ρ = ρ} g {t} src ok = flat-at ok (mergeᶠ nothing) (inv-approx n (connected (here refl)) (hot t ∷ ρ) (good-cons (Src.law src) g)) (λ _ → of-inv [])
    (hot-at (λ _ → Src.says src) (λ c → c) λ _ r → ⊥-elim (r .is)) (λ _ _ → of-at [])

------------------------------------------------------------------------
-- What reads a flatMap's outer

module Outer {A B : Set} {H : Pos → Set} {t : EmissionSet (IE A)} {s : Den (IE A)} {C : Pos → Set} {q : Pos}
             (src : Src H s (q ⊕ [ ix 1 ]) C IsBegin t) (ok : Ok (H ∪ʰ t) (q ⊕ [ ix 0 ])) where
  p : Pos
  p = q ⊕ [ ix 0 ]

  -- Its begins, its values, and the real operator over them.
  beginsᵈ : Den (IE B)
  beginsᵈ = Op.flatMap (mergeᶠ nothing) (λ a → Op.of (beginsOf a)) (hot t)

  valuesᵈ : Den A
  valuesᵈ = Op.flatMap (mergeᶠ nothing) (λ a → Op.of (valuesOf a)) (hot t)

  module _ {M : Bool → Den (IE B)} (IM : ∀ c → InvD (H ∪ʰ t) (M c)) where
    private module PR = Pair ok M IM

    past-begins : ∀ {k} → (q ⊕ [ ix 1 ]) ≺ k → PR.s₁ ≺ k
    past-begins {k} h = ≺-trans {PR.s₁} {q ⊕ [ ix 1 ]} {k}
      (subst (_≺ (q ⊕ [ ix 1 ])) (sym (trans (⊕-assoc p [ ix 0 ] [ ix 1 ]) (⊕-assoc q [ ix 0 ] (ix 0 ∷ ix 1 ∷ [])))) (before-source q (ix 0 ∷ ix 1 ∷ []))) h

    begins-at : At beginsᵈ C IsBegin PR.s₁
    begins-at = each-at PR.ok₁ {g = beginsOf} {d = hot t} (lawful-hot (Src.law src)) (λ a → of-inv (beginsOf a)) lead-begins (λ xs → of-at xs)
      (hot-at (λ _ → Src.says src) (λ c → c) λ _ r → inj₂ (past-begins {r .at} (Src.past-r src (r .row)) , r .is))

    -- Excused where a begin went around.
    Around : Pos → Set
    Around u = C u ⊎ Found IsBegin u (enter beginsᵈ PR.s₁)

    values-at : At valuesᵈ Around (λ _ → ⊥) PR.s₂
    values-at = flat-at PR.ok₂ (mergeᶠ nothing) {f = λ a → Op.of (valuesOf a)} {d = hot t} (lawful-hot (Src.law src)) (λ a → of-inv (valuesOf a))
      (hot-at (λ _ → Src.says src) inj₁ λ _ r → inj₁ (inj₂ (begin-read {n = 0} [] (Src.law src) r (Src.few src (r .row) tt) (past-begins {r .at} (Src.past-r src (r .row))))))
      (λ a _ → of-at (valuesOf a))

    outer-at : ∀ op {f : A → Den (IE B)} → (∀ a → InvD (H ∪ʰ t) (f a)) → (∀ {C′ a z} → (∀ {u} → C u → C′ u) → Ok (H ∪ʰ t) z → At (f a) C′ IsBegin z)
             → M true ≡ beginsᵈ → M false ≡ Op.flatMap op f valuesᵈ → At (Op.flatMap (mergeᶠ nothing) M (Op.of both)) C IsBegin p
    outer-at op {f} If gf e₁ e₂ = PR.pair-at (widen-at inj₁ (subst (λ d → At d C IsBegin PR.s₁) (sym e₁) begins-at))
        (subst (λ d → At d (λ u → C u ⊎ Found IsBegin u (enter (M true) PR.s₁)) IsBegin PR.s₂) (sym e₂)
          (subst (λ d → At (Op.flatMap op f valuesᵈ) (λ u → C u ⊎ Found IsBegin u (enter d PR.s₁)) IsBegin PR.s₂) (sym e₁) flat))
      where
        flat : At (Op.flatMap op f valuesᵈ) Around IsBegin PR.s₂
        flat = flat-at PR.ok₂ op {f = f} {d = valuesᵈ} (flatMap-inv (mergeᶠ nothing) {λ a → Op.of (valuesOf a)} {hot t} (lawful-hot (Src.law src)) (λ a → of-inv (valuesOf a))) If values-at (λ a ok′ → gf inj₁ ok′)

------------------------------------------------------------------------
-- A reader of a shared run

hot-in : ∀ {Γ X} (ρ : DenEnv Γ) (i : X ∈ Γ) {t k e} → lookup ρ i ≡ hot t → t k e → Hots ρ k
hot-in (hot t ∷ ρ)    (here refl) refl x = inj₁ (_ , x)
hot-in (coldAt _ ∷ ρ) (here refl) ()   x
hot-in (hot _ ∷ ρ)    (there i)   e    x = inj₂ (hot-in ρ i e x)
hot-in (coldAt _ ∷ ρ) (there i)   e    x = hot-in ρ i e x

-- No hot row falls between a subscription and its second child's.
none-between : ∀ {H p k} → Ok H p → H k → p ≺ k → k ≼ ((p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) → ⊥
none-between {H} {p} {k} (_ , dj) hk pk le = by (<ᵖ-between p k (ix 1 ∷ ix 1 ∷ ix 0 ∷ []) (Equivalence.to T-≡ pk) (Equivalence.to T-≡ below))
  where
    s = (p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

    far : ∀ zs → s ⊕ zs ≡ p ⊕ (ix 1 ∷ ix 1 ∷ zs)
    far zs = trans (⊕-assoc (p ⊕ [ ix 1 ]) [ ix 1 ] zs) (⊕-assoc p [ ix 1 ] (ix 1 ∷ zs))

    below : k ≺ (p ⊕ (ix 1 ∷ ix 1 ∷ ix 0 ∷ []))
    below = subst (k ≺_) (far [ ix 0 ]) (≼-≺-≺ {k} {s} {s ⊕ [ ix 0 ]} le (≺-ext s []))

    past : ∀ l zs → k ≡ p ⊕ (l ∷ zs) → (p ⊕ (ix 1 ∷ ix 1 ∷ [])) ≺ (p ⊕ (l ∷ zs)) → ⊥
    past l zs refl h = le (subst (_≺ k) (sym (⊕-assoc p [ ix 1 ] [ ix 1 ])) h)

    by : Σ _ (λ zs → k ≡ p ⊕ zs) → ⊥
    by ([] , refl)          = ≺-irrefl {p} (subst (p ≺_) (⊕-[] p) pk)
      where
        ⊕-[] : ∀ p → p ⊕ [] ≡ p
        ⊕-[] (i ∙ x) rewrite ++-identityʳ x = refl
    by (ix j ∷ zs , e)      = dj hk (step here (plain-ix {j})) (⊑-inside (zs , trans e (sym (⊕-assoc p [ ix j ] zs))))
    by (sub a ∷ zs , e)     = past (sub a) zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {sub a} [ ix 1 ] zs refl))
    by (last ∷ zs , e)      = past last zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {last} [ ix 1 ] zs refl))
    by (shut r a ∷ zs , e)  = past (shut r a) zs e (Equivalence.from T-≡ (<ᵖ-part p {ix 1} {shut r a} [ ix 1 ] zs refl))

joined-at : ∀ {n Δ A} {ρ : DenEnv Δ} (g : GoodEnv ρ) (i : IE A ∈ Δ) {t C p} → lookup ρ i ≡ hot t → (∀ {u} → Ans C IsBegin u t) → Ok (Hots ρ) p → At (approx n (joined i) ρ) C IsBegin p
joined-at {n} {Δ} {A} {ρ} g i {t} {C} {p} e says ok = PR.pair-at (of-at (begin ∷ []))
    (subst (λ d → At d C⁺ IsBegin PR.s₂) (sym e) (hot-at (λ _ → says) inj₁ split))
  where
    lane : Bool → Obs Timeline Δ (IE A)
    lane c = if c then of (begin ∷ []) else connected i

    d : Bool → Den (IE A)
    d c = approx n (lane c) ρ

    module PR = Pair ok d (λ c → inv-approx n (lane c) ρ g)

    C⁺ : Pos → Set
    C⁺ u = C u ⊎ Found IsBegin u (enter (Op.of (begin ∷ [])) PR.s₁)

    b₀ = PR.s₁ ⊕ [ ix 0 ]

    p-b₀ : p ≺ b₀
    p-b₀ = ≺-trans {p} {PR.s₁} {b₀} (≺-trans {p} {p ⊕ [ ix 0 ]} {PR.s₁} (≺-ext p []) (≺-ext (p ⊕ [ ix 0 ]) [])) (≺-ext PR.s₁ [])

    split : ∀ {u} → PR.s₂ ≺ shutAt u → (r : Found IsBegin u t) → C⁺ u ⊎ (PR.s₂ ≺ r .at × IsBegin (r .val))
    split {u} lt r with ≼-or-≻ (r .at) PR.s₂
    ... | inj₂ h = inj₂ (h , r .is)
    ... | inj₁ le with ≼-or-≻ (r .at) p
    ...   | inj₂ pk = ⊥-elim (none-between ok (hot-in ρ i e (r .row)) pk le)
    ...   | inj₁ kp = inj₁ (inj₂ (found (at-out , of-reach PR.s₁ 0 (begin ∷ []) {b₀} {out begin}) is-begin
                        (≺-trans {u} {p} {b₀} (≺-≼-≺ {u} {r .at} {p} (r .from) kp) p-b₀)
                        (≺-trans {b₀} {PR.s₂} {shutAt u} (PR.first [ ix 0 ]) lt)))

------------------------------------------------------------------------
-- Every program

-- The runs a program's `connected`s read answer as it does.
record Told {Γ Δ} (ρ : DenEnv Δ) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (C : Pos → Set) : Set₁ where
  constructor told-by
  field runs : ∀ {X} (j : X ∈ Γ) → Σ (EmissionSet (IE X)) λ t → lookup ρ (r (∈-map⁺ IE j)) ≡ hot t × (∀ {u} → Ans C IsBegin u t)
open Told

more : ∀ {Γ Δ} {ρ : DenEnv Δ} {r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ} {C C′ : Pos → Set} → (∀ {u} → C u → C′ u) → Told {Γ} ρ r C → Told {Γ} ρ r C′
more w k .runs j with k .runs j
... | t , e , says = t , e , widen w says

-- A timer's burst is before its instant's end.
timer-before : ∀ {u i} → instant u ≡ i → (i ∙ []) ≺ shutAt u
timer-before {u} refl rewrite reflⁱ (instant u) = tt

elab-at : ∀ n {B Γ Δ A} (o : ObsOf B Fixed Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) → GoodEnv ρ → ∀ {C p} → Ok (Hots ρ) p → Told {Γ} ρ r C
        → At (approx n (elab r (timed o)) ρ) C IsBegin p
elab-at n (cold (fixedˢ m)) r ρ g ok k = vac-at λ {u} _ → inj₂ (map-keep (λ {q} {l} → before-down u {q} {l}) value (cold-keep (λ {q} {l} → before-down u {q} {l}) (λ {_} {_} {_} {_} _ _ _ e → timer-before {u} e) m))
elab-at n empty             r ρ g ok k = vac-at λ {u} _ → inj₂ (empty-keep (λ {q} {l} → before-down u {q} {l}))
elab-at n (of xs)           r ρ g ok k = of-at _
elab-at n (map f s)         r ρ g ok k = map-at (λ { is-begin → is-begin }) (elab-at n s r ρ g ok k)
elab-at n (scan f z s)      r ρ g ok k = map-at {P = λ b → IsBegin (proj₂ b)} (λ x → x) (scan-at {P = IsBegin} (λ { {_ , _} is-begin → is-begin }) (elab-at n s r ρ g ok k))
elab-at n (takeWhile i t s) r ρ g ok k = take-at (λ { is-begin → tt }) (elab-at n s r ρ g ok k)
elab-at n (flatMap op f s)  r ρ g {C} {p} ok k = SH.share-at lanes body
  where
    joins : Obs Timeline (IE _ ∷ ⊤ ∷ _) (IE _)
    joins = flatMap (mergeᶠ nothing) (outLane r op (λ a → timed (f a))) (of both)

    module SH = Share (λ h c → approx n (srcLane r (timed s) c) (h ∷ ρ)) (λ h′ h → approx n joins (h′ ∷ h ∷ ρ))
      (λ {t} L c → inv-approx n (srcLane r (timed s) c) (hot t ∷ ρ) (good-cons L g))
      (λ {t} {t′} L L′ → inv-approx n joins (hot t′ ∷ hot t ∷ ρ) (good-cons L′ (good-cons L g)))
      {C} {IsBegin} {IsBegin} ok

    lanes : ∀ {t} → SH.Trigger t → ∀ c {q} → Ok (Hots ρ ∪ʰ t) q → At (approx n (srcLane r (timed s) c) (hot t ∷ ρ)) (Or C p) IsBegin q
    lanes {t} src true  ok′ = block-at {n = n} {ρ = ρ} g src ok′
    lanes {t} src false ok′ = elab-at n s (λ i → there (r i)) (hot t ∷ ρ) (good-cons (Src.law src) g) ok′ (told-by (more inj₁ k .runs))

    body : ∀ {t t′} → SH.Trigger t → SH.Child t t′ → Ok ((Hots ρ ∪ʰ t) ∪ʰ t′) (SH.p₁ ⊕ [ ix 0 ])
         → At (approx n joins (hot t′ ∷ hot t ∷ ρ)) (Or (Or C p) SH.p₁) IsBegin (SH.p₁ ⊕ [ ix 0 ])
    body {t} {t′} src src′ ok′ = Outer.outer-at src′ ok′ {M = λ c → approx n (outLane r op (λ a → timed (f a)) c) ρ″} (λ c → inv-approx n (outLane r op (λ a → timed (f a)) c) ρ″ g″)
        op {f = λ a → approx n (elab r″ (timed (f a))) ρ″} (λ a → inv-approx n (elab r″ (timed (f a))) ρ″ g″)
        (λ {_} {a} w ok″ → elab-at n (f a) r″ ρ″ g″ ok″ (told-by (more (λ c → w (inj₁ (inj₁ c))) k .runs))) refl refl
      where
        ρ″ = hot t′ ∷ hot t ∷ ρ
        g″ = good-cons (Src.law src′) (good-cons (Src.law src) g)

        r″ : ∀ {Z} → Z ∈ L.map IE _ → Z ∈ _
        r″ i = there (there (r i))
elab-at n (connect s b)     r ρ g {p = p} ok k = conn-at {F = λ h → approx n (elab (ext r) (timed b)) (h ∷ ρ)} (inv-approx n (elab r (timed s)) ρ g)
  (λ {t} L → inv-approx n (elab (ext r) (timed b)) (hot t ∷ ρ) (good-cons L g)) ok (elab-at n s r ρ g (ok-step p ok) k)
  λ {t} src ok′ → elab-at n b (ext r) (hot t ∷ ρ) (good-cons (Src.law src) g) ok′ (told-by λ { (here refl) → t , refl , Src.says src ; (there j) → more inj₁ k .runs j })
elab-at n (connected i)     r ρ g ok k with k .runs i
... | t , e , says = joined-at {n} {ρ = ρ} g (r (∈-map⁺ IE i)) e says ok
elab-at zero    (defer l)   r ρ g ok k = vac-at λ {u} _ → inj₂ (spin-keep (λ {q} {l} → before-down u {q} {l}))
elab-at (suc n) (defer l)   r ρ g {p = p} ok k = defer-at (elab-at n (LaterOf.force l) r ρ g (ok-step p ok) k)
elab-at n (batch-simultaneous s) r ρ g {p = p} ok k = batch-at {n = n} {ρ = ρ} g {s = elab r (timed s)} ok (elab-at n s r ρ g (ok-step p ok) k)
