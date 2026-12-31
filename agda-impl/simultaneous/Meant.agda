{-# OPTIONS --safe --guardedness #-}

-- THE ELABORATION RUNS WHAT THE PROGRAM MEANS (`meant`): row for row, for
-- every program, its batches at any depth.  By the program, each operator
-- reading alike rows alike (`denotation.Laws.Alike`), and at a batch by
-- the batcher's rows being the batch's (`simultaneous.Batched`), whose
-- source answers whoever waits for an instant's end
-- (`simultaneous.Answered`).
module simultaneous.Meant where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (_∷_; lookup) renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (refl)

open import Tree using (Obs; ObsOf; LaterOf; mergeᶠ; switchᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
  connected; defer; batch-simultaneous)
open import denotation.Position using (Pos; ix; shutAt; _⊕_)
open import denotation.Events using (Timeline; ending)
open import denotation.EmissionSet using (EmissionSet; Den; DenEnv; hot; Proper; enter; approx; ⟦_⟧; _≺_; module Op)
open import denotation.Laws using (inv-approx; good-cons; settle) renaming (from to within)
open import denotation.Laws.Alike using (_≐_; rows; to; ≐-refl; ≐-sym; ≐-trans; ≐-cut; map-alike; scan-alike; take-alike;
  defer-alike; hot-alike; conn-alike; lim-alike; flat-alike; Subscribed; subscribed)
open import denotation.Laws.Connect using (ok₀)
open import denotation.Laws.Count using (agree-all; limit; ≈ᶜ-trans)
open import denotation.Laws.FlatInv using (flatMap-inv)
open import denotation.Laws.HotInv using (lawful-hot)
open import denotation.Laws.Modulus using (LimD; ≺-trans; ≺-ext; trunc-to)
open import denotation.Laws.Shows using (k-shows)
open import denotation.Laws.ShowsEv using (sk-approx)
open import denotation.Laws.Worlds using (Ok; InvD; GoodEnv; Hots; Lawful; Shows; ok-step; _∪ʰ_)
open import denotation.Laws.Worlds.Leaves using (of-inv; empty-inv)
open import simultaneous.Answered using (elab-at; Told; told-by; block-at; module Share) renaming (more to told-more)
open import simultaneous.Batch using (Held; first; more; fresh; BatchT; marks; leaves; closes; ends; quiet)
open import simultaneous.BatchMeant using (batcher-runs; batch-meant)
open import simultaneous.Batched using (batcherᴰ; module Rows)
open import simultaneous.Begun using (Ans; At; widen)
open import simultaneous.BegunOps using (IsBegin; Or; Src; src-at)
open import simultaneous.Heeded using (fH)
open import simultaneous.InstEmit using (begin; valuesOf)
open import simultaneous.Meaning using (eachᴰ; mergedᴰ; pairᴰ; batchᴰ; means; meaning)
open import simultaneous.SObs using (Fixed; fixedˢ; timed; ext; module Elaborate)
open import simultaneous.Told using (body)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; going; heed; bstep; both; beginsOf; mapIE; scanIE; passes;
  batchˢ; concatˢ; elab; elaborate; srcLane; outLane)

open At
open Told

------------------------------------------------------------------------
-- Every program

-- Nothing excused is asked past `p`.
Past : (Pos → Set) → Pos → Set
Past C p = ∀ {u} → p ≺ shutAt u → C u → ⊥

past-on : ∀ {C p z} → p ≺ z → Past C p → Past C z
past-on {p = p} {z} pz h {u} zu = h {u} (≺-trans {p} {z} {shutAt u} pz zu)

past-or : ∀ {C p z} → p ≺ z → Past C p → Past (Or C p) z
past-or {p = p} {z} pz h {u} zu (inj₁ c) = h {u} (≺-trans {p} {z} {shutAt u} pz zu) c
past-or {p = p} {z} pz h {u} zu (inj₂ l) = l (≺-trans {p} {z} {shutAt u} pz zu)

-- A shared run and its body alike, two lanes merged alike.
module _ {X Y : Set} (p : Pos) (K K′ : Den ⊤ → Bool → Den X) (B B′ : Den ⊤ → Den X → Den Y) where
  private
    kids : (Den ⊤ → Bool → Den X) → Den ⊤ → Den X
    kids K h = Op.flatMap (mergeᶠ (just 1)) (K h) (Op.of both)

    p₁ = p ⊕ [ ix 0 ]
    h  = hot (Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ])))
    t₂  = Proper (enter (kids K h) (p₁ ⊕ [ ix 1 ]))
    t₂′ = Proper (enter (kids K′ h) (p₁ ⊕ [ ix 1 ]))

  shared-alike : (∀ c {z} → Subscribed (mergeᶠ (just 1)) (K h) (enter (Op.of both) (p₁ ⊕ [ ix 1 ])) c z → enter (K h c) z ≐ enter (K′ h c) z)
               → (t₂ ≐ t₂′ → enter (B h (hot t₂)) (p₁ ⊕ [ ix 0 ]) ≐ enter (B′ h (hot t₂′)) (p₁ ⊕ [ ix 0 ]))
               → enter (Op.connect Op.empty (λ h → Op.connect (kids K h) (B h))) p ≐ enter (Op.connect Op.empty (λ h → Op.connect (kids K′ h) (B′ h))) p
  shared-alike a b = conn-alike p (Op.empty {A = ⊤}) Op.empty (λ h → Op.connect (kids K h) (B h)) (λ h → Op.connect (kids K′ h) (B′ h)) ≐-refl
    λ _ → conn-alike p₁ (kids K h) (kids K′ h) (B h) (B′ h) (flat-alike (mergeᶠ (just 1)) (K h) (K′ h) (Op.of both) (Op.of both) ≐-refl a) b

merged-alike : ∀ {X : Set} z (M M′ : Bool → Den X) → (∀ c {y} → Subscribed (mergeᶠ nothing) M (enter (Op.of both) z) c y → enter (M c) y ≐ enter (M′ c) y)
             → enter (Op.flatMap (mergeᶠ nothing) M (Op.of both)) z ≐ enter (Op.flatMap (mergeᶠ nothing) M′ (Op.of both)) z
merged-alike z M M′ a = flat-alike (mergeᶠ nothing) M M′ (Op.of both) (Op.of both) ≐-refl a

agree : ∀ n {B Γ Δ A} (o : ObsOf B Fixed Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) (ρ′ : DenEnv (L.map IE Γ)) → GoodEnv ρ
      → (∀ {X} (j : X ∈ L.map IE Γ) q → enter (lookup ρ (r j)) q ≐ enter (lookup ρ′ j) q)
      → ∀ {C p} → Ok (Hots ρ) p → Told {Γ} ρ r C → Past C p
      → enter (approx n (elab r (timed o)) ρ) p ≐ enter (means n o ρ′) p
agree n (cold (fixedˢ m)) r ρ ρ′ g e ok k h = ≐-refl
agree n empty             r ρ ρ′ g e ok k h = ≐-refl
agree n (of xs)           r ρ ρ′ g e ok k h = ≐-refl
agree n (map f s)         r ρ ρ′ g e {C} ok k h = map-alike (mapIE f) (approx n (elab r (timed s)) ρ) (means n s ρ′) (agree n s r ρ ρ′ g e {C} ok k h)
agree n (scan f z s)      r ρ ρ′ g e {C} ok k h = map-alike proj₂ (Op.scan (scanIE f) (z , _) (approx n (elab r (timed s)) ρ)) (Op.scan (scanIE f) (z , _) (means n s ρ′))
  (scan-alike (scanIE f) (z , _) (approx n (elab r (timed s)) ρ) (means n s ρ′) (agree n s r ρ ρ′ g e {C} ok k h))
agree n (takeWhile i t s) r ρ ρ′ g e {C} ok k h = take-alike i (passes t) (approx n (elab r (timed s)) ρ) (means n s ρ′) (agree n s r ρ ρ′ g e {C} ok k h)
agree n (flatMap op f s) r ρ ρ′ g e {C} {p} ok k h =
  shared-alike p (λ h c → approx n (srcLane r (timed s) c) (h ∷ ρ)) (λ h → pairᴰ (eachᴰ (λ _ → []) h) (means n s ρ′)) (λ h h′ → approx n joins (h′ ∷ h ∷ ρ)) (λ _ → joins′)
    (λ c {z} sb → let (okz , past) = subscribed (mergeᶠ (just 1)) {f = src n} {s = Op.of both} (of-inv both) src-inv (ok-step SH.p₁ ok₁) c sb in
      lane c okz (past-on {C} {p} {z} (≺-trans {p} {SH.p₁ ⊕ [ ix 1 ]} {z} (≺-trans {p} {SH.p₁} {SH.p₁ ⊕ [ ix 1 ]} (≺-ext p []) (≺-ext SH.p₁ [])) past) h))
    λ a → merged-alike (SH.p₁ ⊕ [ ix 0 ]) (out n) (pairᴰ (eachᴰ beginsOf (hot t₂′)) (values′ (hot t₂′)))
      λ c {z} sb → let (okz , past) = subscribed (mergeᶠ nothing) {f = out n} {s = Op.of both} (of-inv both) out-inv ok₂ c sb in
        onto a c okz (≺-trans {p} {SH.p₁ ⊕ [ ix 0 ]} {z} (≺-trans {p} {SH.p₁} {SH.p₁ ⊕ [ ix 0 ]} (≺-ext p []) (≺-ext SH.p₁ [])) past)
  where
    joins : Obs Timeline (IE _ ∷ ⊤ ∷ _) (IE _)
    joins = flatMap (mergeᶠ nothing) (outLane r op (λ a → timed (f a))) (of both)

    module SH = Share (λ h c → approx n (srcLane r (timed s) c) (h ∷ ρ)) (λ h′ h → approx n joins (h′ ∷ h ∷ ρ))
      (λ {t} L c → inv-approx n (srcLane r (timed s) c) (hot t ∷ ρ) (good-cons L g))
      (λ {t} {t′} L L′ → inv-approx n joins (hot t′ ∷ hot t ∷ ρ) (good-cons L′ (good-cons L g)))
      {C} {IsBegin} {IsBegin} ok

    -- What the program means, shared as the elaboration shares it.
    values′ : Den (IE _) → Den (IE _)
    values′ h = Op.flatMap op (λ a → means n (f a) ρ′) (eachᴰ valuesOf h)

    joins′ : Den (IE _) → Den (IE _)
    joins′ h = mergedᴰ (eachᴰ beginsOf h) (values′ h)

    kids′ : Den ⊤ → Den (IE _)
    kids′ h = Op.flatMap (mergeᶠ (just 1)) (pairᴰ (eachᴰ (λ _ → []) h) (means n s ρ′)) (Op.of both)

    -- The trigger.
    t   = Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ]))
    ok₁ : Ok (Hots (hot t ∷ ρ)) SH.p₁
    ok₁ = ok₀ {s = Op.empty {A = ⊤}} {F = SH.shared} empty-inv SH.shared-inv p ok
    g₁ : GoodEnv (hot t ∷ ρ)
    g₁ = good-cons (Src.law SH.trigger) g

    src : ∀ n → Bool → Den (IE _)
    src n c = approx n (srcLane r (timed s) c) (hot t ∷ ρ)

    src-inv : ∀ c → InvD (Hots (hot t ∷ ρ)) (src n c)
    src-inv c = inv-approx n (srcLane r (timed s) c) (hot t ∷ ρ) g₁

    lane : ∀ c {z} → Ok (Hots (hot t ∷ ρ)) z → Past C z → enter (src n c) z ≐ enter (pairᴰ (eachᴰ (λ _ → []) (hot t)) (means n s ρ′) c) z
    lane true  _   _  = ≐-refl
    lane false okz h′ = agree n s (λ i → there (r i)) (hot t ∷ ρ) ρ′ g₁ e {C} okz (told-by (k .runs)) h′

    -- The child.
    t₂ t₂′ : EmissionSet (IE _)
    t₂  = Proper (enter (SH.kids (hot t)) (SH.p₁ ⊕ [ ix 1 ]))
    t₂′ = Proper (enter (kids′ (hot t)) (SH.p₁ ⊕ [ ix 1 ]))

    child : SH.Child t t₂
    child = SH.child SH.trigger ok₁ λ
      { true  → block-at {n = n} {ρ = ρ} g SH.trigger
      ; false → λ okz → elab-at n s (λ i → there (r i)) (hot t ∷ ρ) g₁ okz (told-by (told-more inj₁ k .runs)) }

    ok₂ : Ok (Hots (hot t₂ ∷ hot t ∷ ρ)) (SH.p₁ ⊕ [ ix 0 ])
    ok₂ = ok₀ {s = SH.kids (hot t)} {F = λ h′ → approx n joins (h′ ∷ hot t ∷ ρ)} (flatMap-inv (mergeᶠ (just 1)) {src n} {Op.of both} (of-inv both) src-inv)
      (λ {t″} L → inv-approx n joins (hot t″ ∷ hot t ∷ ρ) (good-cons L g₁)) SH.p₁ ok₁
    g₂ : GoodEnv (hot t₂ ∷ hot t ∷ ρ)
    g₂ = good-cons (Src.law child) g₁

    out : ∀ n → Bool → Den (IE _)
    out n c = approx n (outLane r op (λ a → timed (f a)) c) (hot t₂ ∷ hot t ∷ ρ)

    out-inv : ∀ c → InvD (Hots (hot t₂ ∷ hot t ∷ ρ)) (out n c)
    out-inv c = inv-approx n (outLane r op (λ a → timed (f a)) c) (hot t₂ ∷ hot t ∷ ρ) g₂

    r₂ : ∀ {Z} → Z ∈ L.map IE _ → Z ∈ _
    r₂ i = there (there (r i))

    inner : _ → Den (IE _)
    inner a = approx n (elab r₂ (timed (f a))) (hot t₂ ∷ hot t ∷ ρ)

    values-inv : InvD (Hots (hot t₂ ∷ hot t ∷ ρ)) (eachᴰ valuesOf (hot t₂))
    values-inv = flatMap-inv (mergeᶠ nothing) {λ a → Op.of (valuesOf a)} {hot t₂} (lawful-hot (Src.law child)) (λ a → of-inv (valuesOf a))

    onto : t₂ ≐ t₂′ → ∀ c {z} → Ok (Hots (hot t₂ ∷ hot t ∷ ρ)) z → p ≺ z → enter (out n c) z ≐ enter (pairᴰ (eachᴰ beginsOf (hot t₂′)) (values′ (hot t₂′)) c) z
    onto a true  {z} _   _  = flat-alike (mergeᶠ nothing) (λ x → Op.of (beginsOf x)) (λ x → Op.of (beginsOf x)) (hot t₂) (hot t₂′) (hot-alike a z) λ _ _ → ≐-refl
    onto a false {z} okz pz = flat-alike op inner (λ x → means n (f x) ρ′) (eachᴰ valuesOf (hot t₂)) (eachᴰ valuesOf (hot t₂′))
      (flat-alike (mergeᶠ nothing) (λ x → Op.of (valuesOf x)) (λ x → Op.of (valuesOf x)) (hot t₂) (hot t₂′) (hot-alike a z) λ _ _ → ≐-refl)
      λ x {y} sb → let (oky , zy) = subscribed op {f = inner} {s = eachᴰ valuesOf (hot t₂)} values-inv (λ x → inv-approx n (elab r₂ (timed (f x))) (hot t₂ ∷ hot t ∷ ρ) g₂) okz x sb in
        agree n (f x) r₂ (hot t₂ ∷ hot t ∷ ρ) ρ′ g₂ e {C} oky (told-by (k .runs)) (past-on {C} {p} {y} (≺-trans {p} {z} {y} pz zy) h)
agree n (connect s b)     r ρ ρ′ g e {C} {p} ok k h =
  conn-alike p S (means n s ρ′) F (λ h → means n b (h ∷ ρ′)) (agree n s r ρ ρ′ g e {C} (ok-step p ok) k (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h)) λ a →
    agree n b (ext r) (hot _ ∷ ρ) (hot _ ∷ ρ′) (good-cons (Src.law src) g) (λ { (here refl) q → hot-alike a q ; (there j) q → e j q }) {Or C p} (ok₀ {s = S} {F} Is IF p ok)
      (told-by λ { (here refl) → _ , refl , Src.says src ; (there j) → told-more inj₁ k .runs j }) (past-or {C} {p} {p ⊕ [ ix 0 ]} (≺-ext p []) h)
  where
    S : Den (IE _)
    S = approx n (elab r (timed s)) ρ

    F : Den (IE _) → Den (IE _)
    F h = approx n (elab (ext r) (timed b)) (h ∷ ρ)

    Is : InvD (Hots ρ) S
    Is = inv-approx n (elab r (timed s)) ρ g

    IF : ∀ {t} → Lawful t → InvD (Hots ρ ∪ʰ t) (F (hot t))
    IF {t} L = inv-approx n (elab (ext r) (timed b)) (hot t ∷ ρ) (good-cons L g)

    src : Src (Hots ρ) S (p ⊕ [ ix 1 ]) (Or C p) IsBegin (Proper (enter S (p ⊕ [ ix 1 ])))
    src = src-at {s = S} {F} Is IF ok (elab-at n s r ρ g (ok-step p ok) k)
agree n (connected i)     r ρ ρ′ g e {p = p} ok k h =
  merged-alike p (λ c → approx n (if c then of (begin ∷ []) else connected (r (∈-map⁺ IE i))) ρ) (pairᴰ (Op.of (begin ∷ [])) (lookup ρ′ (∈-map⁺ IE i)))
    λ { true _ → ≐-refl ; false {z} _ → e (∈-map⁺ IE i) z }
agree zero    (defer l)   r ρ ρ′ g e ok k h = ≐-refl
agree (suc n) (defer l)   r ρ ρ′ g e {C} {p} ok k h = defer-alike (approx n (elab r (timed (LaterOf.force l))) ρ) (means n (LaterOf.force l) ρ′)
  (agree n (LaterOf.force l) r ρ ρ′ g e {C} (ok-step p ok) k (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h))
agree n (batch-simultaneous s) r ρ ρ′ g e {C} {p} ok k h = ≐-trans (batcher-runs n S ρ p)
  (batch-meant (approx n S ρ) (means n s ρ′) p (inv-approx n S ρ g) ok
    (λ {u} lt → widen (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h {u} lt) (elab-at n s r ρ g (ok-step p ok) k .reads lt))
    (k-shows λ m → sk-approx m n S ρ g (p ⊕ [ ix 1 ]) (ok-step p ok))
    (agree n s r ρ ρ′ g e {C} (ok-step p ok) k (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h)))
  where
    S : Obs Timeline _ (IE _)
    S = elab r (timed s)

-- THE ELABORATION RUNS WHAT THE PROGRAM MEANS: in the limit, at every
-- index.
meant : ∀ {B A} (o : ObsOf B Fixed [] A) p → Ok (Hots []ᴬ) p → enter (⟦ elaborate (timed o) ⟧ []ᴬ) p ≐ enter (meaning o) p
meant {A = A} o p ok = ≐-trans (rows (agree-all {R = Ok (Hots []ᴬ)} {⟦ E ⟧ []ᴬ} {LimD c} (λ k →
    ≈ᶜ-trans {R = Ok (Hots []ᴬ)} {k} {⟦ E ⟧ []ᴬ} {c k} {LimD c} (within k E []ᴬ λ ()) (limit {c = c} (λ n → settle n E []ᴬ λ ()) k)) p ok))
  (lim-alike c (λ n → means n o []ᴬ) λ n → agree n o (λ i → i) []ᴬ []ᴬ (λ ()) (λ ()) {λ _ → ⊥} ok (told-by λ ()) λ _ ())
  where
    E : Obs Timeline [] (IE A)
    E = elaborate (timed o)

    c : ℕ → Den (IE A)
    c n = approx n E []ᴬ
