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

open import Tree using (FlatOp; Obs; ObsOf; LaterOf; mergeᶠ; switchᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect;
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
open import simultaneous.BatchMeant using (batch-agree)
open import simultaneous.Batched using (batcherᴰ; module Rows)
open import simultaneous.Begun using (Ans; At; widen)
open import simultaneous.BegunOps using (IsBegin; Or; Src; src-at)
open import simultaneous.Heeded using (fH)
open import simultaneous.InstEmit using (begin; valuesOf)
open import simultaneous.Meaning using (eachᴰ; mergedᴰ; pairᴰ; batchᴰ; sharedᴰ; means; meaning)
open import simultaneous.SObs using (Fixed; fixedˢ; timed; ext; module Elaborate)

open Elaborate {C = Timeline} ending using (IE; Read; emit; over; done; going; heed; bstep; both; beginsOf; mapIE; scanIE; passes;
  batchˢ; flatMapˢ; elab; elaborate; srcLane; outLane)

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

-- Two lanes merged alike.
merged-alike : ∀ {X : Set} z (M M′ : Bool → Den X) → (∀ c {y} → Subscribed (mergeᶠ nothing) M (enter (Op.of both) z) c y → enter (M c) y ≐ enter (M′ c) y)
             → enter (Op.flatMap (mergeᶠ nothing) M (Op.of both)) z ≐ enter (Op.flatMap (mergeᶠ nothing) M′ (Op.of both)) z
merged-alike z M M′ a = flat-alike (mergeᶠ nothing) M M′ (Op.of both) (Op.of both) ≐-refl a

-- A connect's, given its source's and its body's.
connect-agree : ∀ n {Δ} {X Y : Set} (s : Obs Timeline Δ X) (b : Obs Timeline (X ∷ Δ) Y) (ρ : DenEnv Δ) (d : Den X) (F : Den X → Den Y) p
              → enter (approx n s ρ) (p ⊕ [ ix 1 ]) ≐ enter d (p ⊕ [ ix 1 ])
              → (Proper (enter (approx n s ρ) (p ⊕ [ ix 1 ])) ≐ Proper (enter d (p ⊕ [ ix 1 ]))
                 → enter (approx n b (hot (Proper (enter (approx n s ρ) (p ⊕ [ ix 1 ]))) ∷ ρ)) (p ⊕ [ ix 0 ]) ≐ enter (F (hot (Proper (enter d (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]))
              → enter (approx n (connect s b) ρ) p ≐ enter (Op.connect d F) p
connect-agree n s b ρ d F p = conn-alike p (approx n s ρ) d (λ h → approx n b (h ∷ ρ)) F

-- Two lanes merged on each side.
lanes-agree : ∀ n {Δ} {X : Set} (op : FlatOp) (k : Bool → Obs Timeline Δ X) (σ : DenEnv Δ) (K : Bool → Den X) q
            → (∀ c {z} → Subscribed op (λ c → approx n (k c) σ) (enter (Op.of both) q) c z → enter (approx n (k c) σ) z ≐ enter (K c) z)
            → enter (approx n (flatMap op k (of both)) σ) q ≐ enter (Op.flatMap op K (Op.of both)) q
lanes-agree n op k σ K q a = flat-alike op (λ c → approx n (k c) σ) K (Op.of both) (Op.of both) ≐-refl a

-- One pair of lanes shared by a second.
shared-agree : ∀ n {Δ} {X Y : Set} (k : Bool → Obs Timeline Δ X) (m : Bool → Obs Timeline (X ∷ Δ) Y) (σ : DenEnv Δ) (K : Bool → Den X) (M : Den X → Bool → Den Y) q →
               let t  = Proper (enter (approx n (flatMap (mergeᶠ (just 1)) k (of both)) σ) (q ⊕ [ ix 1 ]))
                   t′ = Proper (enter (Op.flatMap (mergeᶠ (just 1)) K (Op.of both)) (q ⊕ [ ix 1 ]))
               in (∀ c {z} → Subscribed (mergeᶠ (just 1)) (λ c → approx n (k c) σ) (enter (Op.of both) (q ⊕ [ ix 1 ])) c z → enter (approx n (k c) σ) z ≐ enter (K c) z)
                → (t ≐ t′ → ∀ c {z} → Subscribed (mergeᶠ nothing) (λ c → approx n (m c) (hot t ∷ σ)) (enter (Op.of both) (q ⊕ [ ix 0 ])) c z
                     → enter (approx n (m c) (hot t ∷ σ)) z ≐ enter (M (hot t′) c) z)
                → enter (approx n (connect (flatMap (mergeᶠ (just 1)) k (of both)) (flatMap (mergeᶠ nothing) m (of both))) σ) q
                  ≐ enter (Op.connect (Op.flatMap (mergeᶠ (just 1)) K (Op.of both)) (λ h → Op.flatMap (mergeᶠ nothing) (M h) (Op.of both))) q
shared-agree n k m σ K M q a b = connect-agree n (flatMap (mergeᶠ (just 1)) k (of both)) (flatMap (mergeᶠ nothing) m (of both)) σ
  (Op.flatMap (mergeᶠ (just 1)) K (Op.of both)) (λ h → Op.flatMap (mergeᶠ nothing) (M h) (Op.of both)) q
  (lanes-agree n (mergeᶠ (just 1)) k σ K (q ⊕ [ ix 1 ]) a)
  λ e → lanes-agree n (mergeᶠ nothing) m (_ ∷ σ) (M _) (q ⊕ [ ix 0 ]) (b e)

-- An elaborated flatMap's own operators against its meaning's, given its
-- outer's two lanes and its body's two.  Said of any trees and any lanes, so
-- a goal is never unfolded to meet it.
opaque
  unfolding sharedᴰ

  flat-agree : ∀ n {Δ} {X Y : Set} (k : Bool → Obs Timeline (⊤ ∷ Δ) X) (m : Bool → Obs Timeline (X ∷ ⊤ ∷ Δ) Y) (ρ : DenEnv Δ)
                 (K : Den ⊤ → Bool → Den X) (M : Den X → Bool → Den Y) (p : Pos) →
               let h  = hot (Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ])))
                   t  = Proper (enter (approx n (flatMap (mergeᶠ (just 1)) k (of both)) (h ∷ ρ)) ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                   t′ = Proper (enter (Op.flatMap (mergeᶠ (just 1)) (K h) (Op.of both)) ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
               in (∀ c {z} → Subscribed (mergeᶠ (just 1)) (λ c → approx n (k c) (h ∷ ρ)) (enter (Op.of both) ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ])) c z
                     → enter (approx n (k c) (h ∷ ρ)) z ≐ enter (K h c) z)
                → (t ≐ t′ → ∀ c {z} → Subscribed (mergeᶠ nothing) (λ c → approx n (m c) (hot t ∷ h ∷ ρ)) (enter (Op.of both) ((p ⊕ [ ix 0 ]) ⊕ [ ix 0 ])) c z
                     → enter (approx n (m c) (hot t ∷ h ∷ ρ)) z ≐ enter (M (hot t′) c) z)
                → enter (approx n (connect empty (connect (flatMap (mergeᶠ (just 1)) k (of both)) (flatMap (mergeᶠ nothing) m (of both)))) ρ) p
                  ≐ enter (sharedᴰ K M) p
  flat-agree n k m ρ K M p a b = connect-agree n empty (connect (flatMap (mergeᶠ (just 1)) k (of both)) (flatMap (mergeᶠ nothing) m (of both))) ρ Op.empty
    (λ h → Op.connect (Op.flatMap (mergeᶠ (just 1)) (K h) (Op.of both)) (λ h → Op.flatMap (mergeᶠ nothing) (M h) (Op.of both))) p ≐-refl
    λ _ → shared-agree n k m (hot (Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ]))) ∷ ρ) (K (hot (Proper (enter (Op.empty {A = ⊤}) (p ⊕ [ ix 1 ]))))) M (p ⊕ [ ix 0 ]) a b

-- An elaborated batch's, given its run's.  Named before it is matched, so
-- the goal is met as a tree and never as what the tree means.
batch-met : ∀ n {B Γ Δ A} b (s : ObsOf B Fixed Γ A) (r : ∀ {X} → X ∈ L.map IE Γ → X ∈ Δ) (ρ : DenEnv Δ) (d : Den (IE A)) p → GoodEnv ρ → Ok (Hots ρ) p
          → (∀ {u} → (p ⊕ [ ix 1 ]) ≺ shutAt u → Ans (λ _ → ⊥) IsBegin u (enter (approx n (elab r (timed s)) ρ) (p ⊕ [ ix 1 ])))
          → enter (approx n (elab r (timed s)) ρ) (p ⊕ [ ix 1 ]) ≐ enter d (p ⊕ [ ix 1 ])
          → enter (approx n (elab r (timed (batch-simultaneous {allowed = b} s))) ρ) p ≐ enter (batchᴰ d) p
batch-met n b s r ρ d p g ok begun a =
  let met = batch-agree n (elab r (timed s)) {elab r (timed (batch-simultaneous {allowed = b} s))} refl ρ d p g ok begun a in met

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
  flat-agree n (λ c → srcLane r (timed s) c) (λ c → outLane r op (λ a → timed (f a)) c) ρ (λ h → pairᴰ (eachᴰ (λ _ → []) h) (means n s ρ′)) (λ h → pairᴰ (eachᴰ beginsOf h) (Op.flatMap op (λ a → means n (f a) ρ′) (eachᴰ valuesOf h))) p
    (λ c {z} sb → let (okz , past) = subscribed (mergeᶠ (just 1)) {f = src n} {s = Op.of both} (of-inv both) src-inv (ok-step SH.p₁ ok₁) c sb in
      lane c okz (past-on {C} {p} {z} (≺-trans {p} {SH.p₁ ⊕ [ ix 1 ]} {z} (≺-trans {p} {SH.p₁} {SH.p₁ ⊕ [ ix 1 ]} (≺-ext p []) (≺-ext SH.p₁ [])) past) h))
    λ a c {z} sb → let (okz , past) = subscribed (mergeᶠ nothing) {f = out n} {s = Op.of both} (of-inv both) out-inv ok₂ c sb in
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
  connect-agree n (elab r (timed s)) (elab (ext r) (timed b)) ρ (means n s ρ′) (λ h → means n b (h ∷ ρ′)) p (agree n s r ρ ρ′ g e {C} (ok-step p ok) k (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h)) λ a →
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
agree n (batch-simultaneous {allowed = b} s) r ρ ρ′ g e {C} {p} ok k h =
  let met = batch-met n b s r ρ (means n s ρ′) p g ok
            (λ {u} lt → widen (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h {u} lt) (elab-at n s r ρ g (ok-step p ok) k .reads lt))
            (agree n s r ρ ρ′ g e {C} (ok-step p ok) k (past-on {C} {p} {p ⊕ [ ix 1 ]} (≺-ext p []) h))
  in met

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
