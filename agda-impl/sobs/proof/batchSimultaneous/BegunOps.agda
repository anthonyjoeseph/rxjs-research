{-# OPTIONS --safe --guardedness #-}

-- WHO ANSWERS AN INSTANT'S END, OPERATOR BY OPERATOR of the elaboration's
-- own: two readings merged answer for each other (`pair-at`), a connect's
-- source answers through what its body reads (`conn-at`), and a batch
-- answers for what it is told (`batch-at`): it asks at each emit, and
-- passes a `begin` on after it asked.
module sobs.proof.batchSimultaneous.BegunOps where

open import Data.Bool using (Bool; true; false; T; if_then_else_)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; mergeᶠ; switchᶠ; cold; of; map; connected)
open import denotation.Position using (Pos; ix; sub; last; shutAt; _⊕_)
open import denotation.Events using (Timeline; ending; <ᵖ-part)
open import denotation.EmissionSet using (out; EmissionSet; Few; Den; DenEnv; hot; Proper; Rejoin; shown; heard; ended; late; enter;
  approx; _≺_; _≼_; at-out; on-out; at-skip; on-skip; at-end; Superseded; module Op;
  module Joining; module Connecting; module Bounded)
open import denotation.Laws using (inv-approx; good-cons)
open import denotation.Laws.Connect using (lawful; ok₀)
open import denotation.Laws.Modulus using (≺-trans; ≺→≼; ≺-≼-≺; ≺-ext; ≼-or-≻; ≺-absurd)
open import denotation.Laws.Worlds using (Ok; Lawful; InvAt; InvD; Hots; GoodEnv; _∪ʰ_; ok-step; ⊕-assoc)
open import denotation.Laws.Worlds.Leaves using (of-inv; of-reach; of-rows; of-in)
open import denotation.Read using (Visible)
open import sobs.proof.batchSimultaneous.Asking using (Asked; ahead; passed-after)
open import sobs.proof.batchSimultaneous.Begun using (Found; Got; Ans; At; sooner; cut; later; before-down; vac-at; widen; map-at; scan-at;
  take-at; hot-at; kid-ok; joiner-ans; module LaneAt; module BoundAt; Leads; each-at; excused; answer; ans;
  at-p; found; leads)
open import library.ConcatTwo using (module Two; starts₀)
open import sobs.proof.batchSimultaneous.Heeded using (by-shut)
open import sobs.proof.batchSimultaneous.Place using (up-lane; low-lane)
open import library.Keeps using (own-ix; own-last; own-sub; of-keep)
open import sobs.implementation.Operators using (module Operators)
open import library.Spread using (before-source; By; by-ext; Spread; few-spread; few-of; few-down; few-beneath; under-≺; past-sub; reached;
  join-spread)

private module Elab = Operators {C = Timeline} ending
open Elab using (Read; emit; over; done; heed; going; told; Batching; bstep; batchˢ; both; beginsOf; begins)
open import sobs.implementation.InstEmit using (begin; value; IE)

open Found
open Ans
open At

data IsBegin {A : Set} : IE A → Set where
  is-begin : IsBegin begin

data IsEmit {A : Set} : Read A → Set where
  is-emit : ∀ {e} → IsEmit (emit e)

widen-at : ∀ {A : Set} {d : Den A} {C C′ : Pos → Set} {P : A → Set} {p} → (∀ {u} → C u → C′ u) → At d C P p → At d C′ P p
widen-at w g .reads lt = widen w (g .reads lt)

of-at : ∀ {A : Set} (xs : List A) {C P p} → At (Op.of xs) C P p
of-at xs = vac-at λ {u} _ → inj₂ (of-keep (λ {q} {l} → before-down u {q} {l}) xs)

few-list : ∀ {A : Set} (xs : List A) s {w} → Few (enter (Op.of xs) s) w
few-list xs s = of-rows s 0 xs , λ { (r , _) _ → of-in s 0 xs r }

------------------------------------------------------------------------
-- Two readings merged

module Pair {B : Set} {H p} (ok : Ok H p) (d : Bool → Den B) (Id : ∀ b → InvD H (d b)) where
  outer : EmissionSet Bool
  outer = enter (Op.of both) p

  s₁ s₂ : Pos
  s₁ = (p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]
  s₂ = (p ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

  o₁ : outer (p ⊕ [ ix 0 ]) (out true)
  o₁ = at-out , of-reach p 0 both {p ⊕ [ ix 0 ]} {out true}

  o₂ : outer (p ⊕ [ ix 1 ]) (out false)
  o₂ = on-out at-out , of-reach p 0 both {p ⊕ [ ix 1 ]} {out false}

  ok₁ : Ok H s₁
  ok₁ = kid-ok ok (of-inv both p ok) o₁

  ok₂ : Ok H s₂
  ok₂ = kid-ok ok (of-inv both p ok) o₂

  first : ∀ zs → (s₁ ⊕ zs) ≺ s₂
  first zs = subst (_≺ s₂) (sym (trans (⊕-assoc (p ⊕ [ ix 0 ]) [ ix 1 ] zs) (⊕-assoc p [ ix 0 ] (ix 1 ∷ zs))))
               (subst ((p ⊕ (ix 0 ∷ ix 1 ∷ zs)) ≺_) (sym (⊕-assoc p [ ix 1 ] [ ix 1 ])) (Equivalence.from T-≡ (<ᵖ-part p {ix 0} {ix 1} (ix 1 ∷ zs) [ ix 1 ] refl)))

  module _ {C : Pos → Set} {P : B → Set} where
    pair-at : At (d true) (λ u → C u ⊎ Found P u (enter (d false) s₂)) P s₁ → At (d false) (λ u → C u ⊎ Found P u (enter (d true) s₁)) P s₂
            → At (Op.flatMap (mergeᶠ nothing) d (Op.of both)) C P p
    pair-at g h .reads {u} lt = joiner-ans
      (λ { (on-out (on-out at-end) , _) a → λ _ → Asked.past a (ahead {p} {u} [] own-last lt) })
      (λ { (at-out , _) _ (z , _) _ v a k → g .reads lt₁ .answers z v a λ
             { (excused (inj₁ c)) → k (excused c) ; (excused (inj₂ r)) → k (answer (put₂ r)) ; (answer r) → k (answer (put₁ r)) }
         ; (on-out at-out , _) _ (z , _) _ v a k → h .reads lt₂ .answers z v a λ
             { (excused (inj₁ c)) → k (excused c) ; (excused (inj₂ r)) → k (answer (put₁ r)) ; (answer r) → k (answer (put₂ r)) }
         ; (on-out (on-out ()) , _) })
      where
        lt₁ : s₁ ≺ shutAt u
        lt₁ = ahead {p ⊕ [ ix 0 ]} {u} [] own-ix (ahead {p} {u} [] own-ix lt)

        lt₂ : s₂ ≺ shutAt u
        lt₂ = ahead {p ⊕ [ ix 1 ]} {u} [] own-ix (ahead {p} {u} [] own-ix lt)

        put₁ : Found P u (enter (d true) s₁) → Found P u _
        put₁ r = found (Joining.lane o₁ tt (r .row , past-sub (Id true s₁ ok₁) (r .row)) (λ ()) tt) (r .is) (r .from) (r .to)

        put₂ : Found P u (enter (d false) s₂) → Found P u _
        put₂ r = found (Joining.lane o₂ tt (r .row , past-sub (Id false s₂ ok₂) (r .row)) (λ ()) tt) (r .is) (r .from) (r .to)

------------------------------------------------------------------------
-- A connect

-- Excused too: whoever is told by the connect's subscription.
Or : (Pos → Set) → Pos → Pos → Set
Or C p u = C u ⊎ shutAt u ≼ p

-- What a connect's body may know of its source's rows `t`, read at `r`.
record Src {A : Set} (H : Pos → Set) (s : Den A) (r : Pos) (C : Pos → Set) (P : A → Set) (t : EmissionSet A) : Set where
  field
    law     : Lawful t
    of-s    : ∀ {k e} → t k e → enter s r k e
    past-r  : ∀ {k e} → t k e → r ≺ k
    few     : ∀ {k e} → t k e → Visible e → Few t k
    says    : ∀ {u} → Ans C P u t

-- A connect's source, as its body reads it.
src-at : ∀ {A B : Set} {H p} {s : Den A} {F : Den A → Den B} (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) (ok : Ok H p)
       → ∀ {C} {Pₛ : A → Set} → At s C Pₛ (p ⊕ [ ix 1 ]) → Src H s (p ⊕ [ ix 1 ]) (Or C p) Pₛ (Proper (enter s (p ⊕ [ ix 1 ])))
src-at {p = p} {s} {F} Is IF ok {C} {Pₛ} g = record
  { law    = lawful {s = s} {F} Is IF p ok
  ; of-s   = proj₁
  ; past-r = λ x → past-sub Iσ (proj₁ x)
  ; few    = λ x v → let (ks , h) = few-of s r₀ (proj₁ x) v in ks , λ y → h (proj₁ y)
  ; says   = λ {w} → ans λ {y} x v a k → by (≼-or-≻ (shutAt w) p) {y} x v a k }
  where
    r₀ = p ⊕ [ ix 1 ]
    Iσ = Is r₀ (ok-step p ok)

    by : ∀ {w} → (shutAt w ≼ p) ⊎ (p ≺ shutAt w) → ∀ {y e} → Proper (enter s r₀) y e → Visible e → Asked w y → ¬ ¬ Got (Or C p) Pₛ w (Proper (enter s r₀))
    by     (inj₁ h) x v a k = k (excused (inj₂ h))
    by {w} (inj₂ l) {y} x v a k = g .reads (ahead {p} {w} [] own-ix l) .answers (proj₁ x) v a λ
      { (excused c) → k (excused (inj₁ c))
      ; (answer r)  → k (answer (found (r .row , λ {c} e → ≺→≼ {r .at} {c} (≺-≼-≺ {r .at} {y} {c} (sooner r a) (proj₂ x e))) (r .is) (r .from) (r .to))) }

conn-at : ∀ {A B : Set} {H p} {s : Den A} {F : Den A → Den B} (Is : InvD H s) (IF : ∀ {t} → Lawful t → InvD (H ∪ʰ t) (F (hot t))) (ok : Ok H p)
        → ∀ {C} {Pₛ : A → Set} {P : B → Set} → At s C Pₛ (p ⊕ [ ix 1 ])
        → (∀ {t} → Src H s (p ⊕ [ ix 1 ]) (Or C p) Pₛ t → Ok (H ∪ʰ t) (p ⊕ [ ix 0 ]) → At (F (hot t)) (Or C p) P (p ⊕ [ ix 0 ]))
        → At (Op.connect s F) C P p
conn-at {p = p} {s} {F} Is IF ok {C} {Pₛ} {P} g body .reads {u} lt = cut λ
  { (Connecting.body x , _) v a k → body (src-at {s = s} {F} Is IF ok g) (ok₀ {s = s} {F} Is IF p ok) .reads (ahead {p} {u} [] own-ix lt) .answers x v a λ
    { (excused (inj₁ c)) → k (excused c)
    ; (excused (inj₂ h)) → h lt
    ; (answer r)         → k (answer (found (Connecting.body (r .row)) (r .is) (r .from) (r .to))) } }

------------------------------------------------------------------------
-- A batch

-- What an emit is heeded by: its instant's end, asked for, then itself.
heed-lane : ∀ {Γ A} → IE A → Bool → Obs Timeline Γ (Read A)
heed-lane e b = if b then cold (ending over) else of (emit e ∷ [])

few-heed : ∀ {A : Set} n {Δ} (ρ : DenEnv Δ) (e : IE A) s {w} → Few (Joining.JoinT _ (enter (Op.of both) s) _ _ (λ _ → ⊤) _ _) w
few-heed n ρ e s = few-spread (join-spread d (enter (Op.of both) s) _ (λ _ _ → ⊥) shape (λ {_} {b} _ → in-shape b)) (few-list both s)
  where
    d : Bool → Den _
    d b = approx n (heed-lane e b) ρ

    shape : Pos → List Pos
    shape s = (shutAt s ⊕ [ ix 0 ]) ∷ (shutAt s ⊕ [ ix 1 ]) ∷ (shutAt s ⊕ [ last ]) ∷ (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ last ]) ∷ []

    in-shape : ∀ b s {k e′} → enter (d b) s k e′ → k ∈ shape s × By s k
    in-shape true  s (at-out , _)                  = here refl , by-shut s [ ix 0 ]
    in-shape true  s (on-out at-skip , _)          = there (here refl) , by-shut s [ ix 1 ]
    in-shape true  s (on-out (on-skip at-end) , _) = there (there (here refl)) , by-shut s [ last ]
    in-shape false s (at-out , _)                  = there (there (there (here refl))) , by-ext s [ ix 0 ]
    in-shape false s (on-out at-end , _)           = there (there (there (there (here refl)))) , by-ext s [ last ]

module _ {n : ℕ} {Δ : List Set} {ρ : DenEnv Δ} (g : GoodEnv ρ) where
  private
    H = Hots ρ

  -- Asked at an emit, told at its instant's end, and the emit in between.
  heed-at : ∀ {A : Set} (r : Read A) {C p} → Ok H p → At (approx n (heed r) ρ) C IsEmit p
  heed-at over     ok = of-at _
  heed-at done     ok = of-at _
  heed-at {A} (emit e) {C} {p} ok = PR.pair-at (at-p λ {u} lt → ans λ { x v a k → k (excused (inj₂ (told-late lt x v a))) }) (of-at _)
    where
      module PR = Pair ok (λ b → approx n (heed-lane e b) ρ) (λ b → inv-approx n (heed-lane e b) ρ g)

      passed : ∀ {u l} → Asked u (shutAt (up-lane p) ⊕ [ l ]) → u ≺ (low-lane p ⊕ [ ix 0 ]) → up-lane p ≺ shutAt u → Found IsEmit u (enter (Op.of (emit e ∷ [])) PR.s₂)
      passed {u} a h lt = found (at-out , of-reach PR.s₂ 0 (emit e ∷ []) {PR.s₂ ⊕ [ ix 0 ]} {out (emit e)}) is-emit h
        (ahead {low-lane p} {u} [] own-ix (ahead {p ⊕ [ ix 1 ]} {u} [] own-ix (ahead {p} {u} [] own-ix
          (≺-trans {p} {up-lane p} {shutAt u} (≺-trans {p} {p ⊕ [ ix 0 ]} {up-lane p} (≺-ext p []) (≺-ext (p ⊕ [ ix 0 ]) [])) lt))))

      told-late : ∀ {u} → PR.s₁ ≺ shutAt u → ∀ {y e′} → enter (Op.cold (ending over)) PR.s₁ y e′ → Visible e′ → Asked u y → Found IsEmit u (enter (Op.of (emit e ∷ [])) PR.s₂)
      told-late {u} lt (at-out , _) _ a                  = passed a (passed-after p u (ix 0) own-ix a) lt
      told-late {u} lt (on-out at-skip , _) () a
      told-late {u} lt (on-out (on-skip at-end) , _) _ a = passed a (passed-after p u last own-last a) lt

  -- The emit heeded, as its lane shows it.
  heeded : ∀ {A : Set} (e : IE A) s → enter (approx n (heed (emit e)) ρ) s (low-lane s ⊕ [ ix 0 ]) (out (emit e))
  heeded e s = reached (Joining.lane (on-out at-out , of-reach s 0 both {s ⊕ [ ix 1 ]} {out false}) tt
      ((at-out , of-reach (low-lane s) 0 (emit e ∷ []) {low-lane s ⊕ [ ix 0 ]} {out (emit e)}) , ≺-ext (low-lane s) []) (λ ()) tt)
    (few-heed n ρ e s)

  switch-at : ∀ {A : Set} {d : Den (Read A)} {C p} → Ok H p → InvD H d → At d C IsEmit p → At (Op.flatMap switchᶠ (λ r → approx n (heed r) ρ) d) C IsEmit p
  switch-at {A} {d} {C} {p} ok Id gd .reads = LaneAt.lanes-at ok Id (λ r → inv-approx n (heed r) ρ g) _ (Superseded (enter d p))
      (λ {_} {k} {k′} l → λ { (q , a , x , qq , qk) → q , a , x , qq , ≺-trans {q} {k} {k′} qk l }) gd turn (λ {_} {r} x → heed-at r (kid-ok ok (Id p ok) x))
    where
      turn : ∀ {u} → Found IsEmit u (enter d p) → Found IsEmit u _
      turn {u} r@(found {k} {emit e} x is-emit h l) = later r (Joining.lane x tt (heeded e s , sk) kept tt) is-emit (≺-trans {k} {s} {k′} (≺-ext k []) sk)
          (ahead {low-lane s} {u} [] own-ix (ahead {s ⊕ [ ix 1 ]} {u} [] own-ix (ahead {s} {u} [] own-ix (ahead {k} {u} [] own-ix l))))
        where
          s  = k ⊕ [ ix 1 ]
          k′ = low-lane s ⊕ [ ix 0 ]

          sk : s ≺ k′
          sk = ≺-trans {s} {s ⊕ [ ix 1 ]} {k′} (≺-ext s []) (≺-trans {s ⊕ [ ix 1 ]} {low-lane s} {k′} (≺-ext (s ⊕ [ ix 1 ]) []) (≺-ext (low-lane s) []))

          zs = ix 1 ∷ ix 1 ∷ ix 1 ∷ ix 0 ∷ []

          under : k ⊕ zs ≡ k′
          under = sym (trans (cong (_⊕ [ ix 0 ]) (trans (cong (_⊕ [ ix 1 ]) (⊕-assoc k [ ix 1 ] [ ix 1 ])) (⊕-assoc k (ix 1 ∷ ix 1 ∷ []) [ ix 1 ]))) (⊕-assoc k (ix 1 ∷ ix 1 ∷ ix 1 ∷ []) [ ix 0 ]))

          kept : ¬ Superseded (enter d p) k k′
          kept (q , _ , y , kq , qk′) = ≺-absurd {q} {k′} qk′ (subst (_≺ q) under (under-≺ {X = enter d p} (InvAt.flat (Id p ok)) {k} {q} zs x y kq))

  -- The run told on, each emit in place, then its end.
  told-at : ∀ {A : Set} {s : Obs Timeline Δ (IE A)} {C P p} → Ok H p → At (approx n s ρ) C P (p ⊕ [ ix 1 ]) → At (approx n (told s) ρ) C IsEmit p
  told-at {A} {s} {C} {P} {p} ok gs = conn-at {F = λ h → approx n body (h ∷ ρ)} (inv-approx n s ρ g) (λ {t} L → inv-approx n body (hot t ∷ ρ) (good-cons L g)) ok gs λ {t} src ok′ →
      BoundAt.bound-at ok′ 1 {f = lane t} (of-inv both) (λ b → inv-approx n (laneᵒ b) (hot t ∷ ρ) (good-cons (Src.law src) g)) (of-at both) (λ {i} {q} {s′} {b} → each-lane src {i} {q} {s′} {b})
    where
      p₀ = p ⊕ [ ix 0 ]

      laneᵒ : Bool → Obs Timeline (IE A ∷ Δ) (Read A)
      laneᵒ b = if b then map emit (connected (here refl)) else of (done ∷ [])

      body : Obs Timeline (IE A ∷ Δ) (Read A)
      body = Tree.flatMap (mergeᶠ (just 1)) laneᵒ (of both)

      lane : EmissionSet (IE A) → Bool → Den (Read A)
      lane t b = approx n (laneᵒ b) (hot t ∷ ρ)

      each-lane : ∀ {t} → Src H (approx n s ρ) (p ⊕ [ ix 1 ]) (Or C p) P t → ∀ {i q s′ b} → Bounded.Sub 1 (lane t) (enter (Op.of both) p₀) i q s′ b
                → Ok (H ∪ʰ t) s′ → At (lane t b) (Or C p) IsEmit s′
      each-lane {t} src {b = false} _  _ = of-at (done ∷ [])
      each-lane {t} src {b = true}  (nt , st) _ with Two.nth-c (lane t) (enter (Op.of both) p₀) p₀ true false (λ x → x) (λ x → x) nt
      ... | Two.n₀ with starts₀ st
      ...   | refl = map-at {P = λ _ → ⊤} (λ _ → is-emit) (hot-at (λ _ → Src.says src) (λ c → c) λ _ r → inj₂ (at-once (Src.past-r src (r .row)) , tt))
        where
          at-once : ∀ {k} → (p ⊕ [ ix 1 ]) ≺ k → ((p₀ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) ≺ k
          at-once {k} h = ≺-trans {(p₀ ⊕ [ ix 0 ]) ⊕ [ ix 1 ]} {p ⊕ [ ix 1 ]} {k}
            (subst (_≺ (p ⊕ [ ix 1 ])) (sym (trans (⊕-assoc p₀ [ ix 0 ] [ ix 1 ]) (⊕-assoc p [ ix 0 ] (ix 0 ∷ ix 1 ∷ [])))) (before-source p (ix 0 ∷ ix 1 ∷ []))) h

  -- A batch passes a `begin` on for each emit told it.
  batch-at : ∀ {A : Set} {s : Obs Timeline Δ (IE A)} {C P p} → Ok H p → At (approx n s ρ) C P (p ⊕ [ ix 1 ]) → At (approx n (batchˢ s) ρ) C IsBegin p
  batch-at {A} {s} {C} {P} {p} ok gs = each-at ok {g = proj₂} {d = Op.scan bstep ([] , []) (approx n (Elab.reads s) ρ)} (inv-approx n (Tree.scan bstep ([] , []) (Elab.reads s)) ρ g) (λ b → of-inv (proj₂ b)) (λ l → l) (λ xs → of-at xs) scans
    where
      Lead : Batching A → Set
      Lead b = Leads IsBegin (proj₂ b)

      switched : At (Op.flatMap switchᶠ (λ r → approx n (heed r) ρ) (approx n (told s) ρ)) C IsEmit p
      switched = switch-at {d = approx n (told s) ρ} ok (inv-approx n (told s) ρ g) (told-at {s = s} ok gs)

      stepped : ∀ {b r} → IsEmit r → Leads IsBegin (proj₂ (bstep {A} b r))
      stepped {r = emit begin}     is-emit = leads is-begin
      stepped {r = emit (value _)} is-emit = leads is-begin

      goes : ∀ {r : Read A} → IsEmit r → T (going r)
      goes is-emit = tt

      readsᵃ : At (approx n (Elab.reads s) ρ) C IsEmit p
      readsᵃ = take-at {d = Op.flatMap switchᶠ (λ r → approx n (heed r) ρ) (approx n (told s) ρ)} goes switched

      scans : At (Op.scan bstep ([] , []) (approx n (Elab.reads s) ρ)) C Lead p
      scans = scan-at {f = bstep} {z = [] , []} {d = approx n (Elab.reads s) ρ} {P = IsEmit} {P′ = Lead} (λ {b} {r} → stepped {b} {r}) readsᵃ

------------------------------------------------------------------------
-- A shared run's `begin`s, read in place

module _ {A B : Set} {n : ℕ} {Δ : List Set} (ρ : DenEnv Δ) {t : EmissionSet (IE A)} (L : Lawful t) where
  private
    shape : Pos → List Pos
    shape s = (s ⊕ [ ix 0 ]) ∷ (s ⊕ [ last ]) ∷ []

    in-shape : ∀ (e : IE A) s {k e′} → enter (Op.of (beginsOf {A} {B} e)) s k e′ → k ∈ shape s × By s k
    in-shape begin     s (at-out , _)        = here refl , by-ext s [ ix 0 ]
    in-shape begin     s (on-out at-end , _) = there (here refl) , by-ext s [ last ]
    in-shape (value _) s (at-end , _)        = there (here refl) , by-ext s [ last ]

    rejoin-spread : ∀ p → Spread t (Rejoin p t) [ p ⊕ [ last ] ] (λ q → [ q ⊕ [ sub p ] ])
    rejoin-spread p (shown {q} x _ _) = inj₂ (q , _ , x , here refl , by-ext q [ sub p ])
    rejoin-spread p (heard {q} x _)   = inj₂ (q , _ , x , here refl , by-ext q [ sub p ])
    rejoin-spread p (ended {q} x _)   = inj₂ (q , _ , x , here refl , by-ext q [ sub p ])
    rejoin-spread p (late _ _)        = inj₁ (here refl)

  begin-read : ∀ {u p} → (r : Found IsBegin u t) → Few t (r .at) → p ≺ r .at → Found IsBegin u (enter (approx n (begins {A = A} {B}) (hot t ∷ ρ)) p)
  begin-read {u} {p} r@(found {k} {begin} x is-begin _ l) F pk =
    later r (reached (Joining.lane (reached (shown x tt pk) (few-down (≺→≼ {q} {k′} (≺-trans {q} {s} {k′} (≺-ext q []) (≺-ext s []))) Fk′)) tt ((at-out , of-reach s 0 (begin ∷ []) {k′} {out begin}) , ≺-ext s []) (λ ()) tt)
              (few-spread (join-spread (λ e → Op.of (beginsOf {A} {B} e)) (enter (hot t) p) _ (λ _ _ → ⊥) shape (λ {_} {e} _ → in-shape e)) {k′} (proj₁ Fk′ , λ y → proj₂ Fk′ (proj₁ y))))
      is-begin (≺-trans {k} {q} {k′} (≺-ext k []) (≺-trans {q} {s} {k′} (≺-ext q []) (≺-ext s []))) (ahead {s} {u} [] own-ix (ahead {q} {u} [] own-ix (ahead {k} {u} [] own-sub l)))
    where
      q  = k ⊕ [ sub p ]
      s  = q ⊕ [ ix 1 ]
      k′ = s ⊕ [ ix 0 ]

      under : k ⊕ (sub p ∷ ix 1 ∷ ix 0 ∷ []) ≡ k′
      under = sym (trans (⊕-assoc q [ ix 1 ] [ ix 0 ]) (⊕-assoc k [ sub p ] (ix 1 ∷ ix 0 ∷ [])))

      Fk′ : Few (Rejoin p t) k′
      Fk′ = few-spread (rejoin-spread p) {k′} (subst (Few t) under (few-beneath {X = t} (Lawful.flat L) {k} _ x F))
