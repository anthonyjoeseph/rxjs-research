{-# OPTIONS --guardedness #-}

-- A FLATMAP KEEPS ITS FIRST BEGIN AHEAD OF A BINDER TIMER'S END: its
-- rows are its scan's, read past the four connects that share its outer
-- (`first-conn`), and each begin the scan sends of a binder timer's
-- instant follows one it sent before the binder's end (`first-comb`).
module simultaneous.FlatBegun where

open import Data.List using (List; []; _∷_; [_]; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
import Relation.Nullary as Nl
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (true; false; _∧_)
open import Relation.Nullary using (does; yes; no)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence; _|>′_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Product using (proj₁)
open import denotation.Events using (<ᵖ-apart)
open import simultaneous.SObs using (Flat)
open import simultaneous.Relations using (Met)
open import simultaneous.Reach using (module Reached)
open import simultaneous.HeldComb using (past; init; outRows; lay; laid-in; laid)
open import simultaneous.HeldScanned using (run-before)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.HeldIdle using (comb-in)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.FlatLanes using (end-last; bump-at; Tg)
open import simultaneous.ScanAbove using (at-same; unpark-keeps; Keeps)
open import simultaneous.TimerFirst using (name-inst)
open import simultaneous.InstEmit using (value; stop; over; outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed)
open import Data.Nat using (suc)
open import Data.List.Relation.Unary.Any using (there)

open import Tree using (Obs; FlatOp; connect; flatMap; mergeᶠ; empty; of)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; instant; cascade; fired; _▸_; frame)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step; W; InvAt; world-after; _⊑_; ⊑-inside; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-≼-≺; ≼-trans; ≼-split; ≼-refl; ≺-irrefl)
open import denotation.Laws.Truth using (instant-⊑; instant-⊕)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (Branch; outerB; laneB; closeB)
open import simultaneous.HeldSrc using (module CombSrc; open-mark)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.HeldLaneRoutes using (module LaneRoutes)
open import simultaneous.CombFirst using (module CombFirst)
open import simultaneous.CombSent using (closing-mark)
open import simultaneous.OpensHeld using (Opens; opens-held)
open import simultaneous.Routed using (exI-ext; nameOf; nm; c-value)
open import simultaneous.Readings using (rootOf)
open import simultaneous.Horizon using (past-sub)
open import Data.Unit using (tt)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst; module ConnRun; rootOf-ext)
open import simultaneous.FlatPlaced using (module ScanSent; comb-view)
open import simultaneous.FlatSim using (routed)
open import simultaneous.TimerFirst using (name-eq; inst-name)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Bound; Ann; Rows; Outside; Opened)
open import simultaneous.HeldFirst using (FirstBegun; exI-at; IH; ann-hot-vis; ann-hot-end; root-inst; FirstD; fresh-adm)
open import simultaneous.HeldBase using (echo-sort; FitsS; s-skip; s-pin; Binders; module Binds)
open import simultaneous.HeldFirst using (SendsD; End)
open import simultaneous.HeldBase using (UnlistedAt; UnlistedD; listed-ext; Listed; ⊑-between)
open import simultaneous.HeldTrigger using (≺-part)
open import simultaneous.LaneQueued using (module Queued)
open import simultaneous.CombSent using (assoc³)
open import denotation.Laws.Modulus using (≺-ext)
open import denotation.Laws.Worlds using (⊑-cmp)
open import denotation.Laws.Worlds using (⊕-assoc)
open import denotation.Laws.Modulus using (≼-≺-≺)
open import Relation.Binary.PropositionalEquality using (subst₂)
open import simultaneous.Sends using (shape; ashape; NoWrap; own-clear; OwnRow; own-in; Sort)
open import denotation.Laws.Worlds using (inW; step; join; plain-ix; plain-last; ⊑-snoc; ⊑-refl; W⁼) renaming (here to here⁼)
open import simultaneous.HeldConnEv using (module FlatHots; shows-ev)
open import simultaneous.HeldTrigger using (module Trig; module Cat; module Spots)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; elab; srcLane; annotate; begun; react; onMark; anew; setAt; Out)

-- A connect's body is exempt in the instants the connect is.
body-exI : ∀ p {cs y} → ExI ((p ⊕ [ ix 0 ]) ∷ cs) y → ExI (p ∷ cs) y
body-exI p (atI r)   = atI (trans r (rootOf-ext p [ ix 0 ]))
body-exI p (pastI e) = pastI e

-- A CONNECT THAT BINDS NO BINDER KEEPS ITS BODY'S FIRST BEGINS: its
-- begins are its body's, and a body row at or before a visible one is
-- the connect's.
first-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
             (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Early p
           → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
              → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
              → FirstBegun eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]))
           → FirstBegun eh (enter (ev m (connect A′ B′) env) p) p
first-conn nothing eh A′ B′ env g p ok ep k {b} {n} (Connecting.body xb , rr) nx J wt aE iy iE κ =
  k L ok′ (early-inst [ ix 0 ] ep) xb (λ e → nx (body-exI p e)) J wt aE iy iE
    λ (w , xw , wb , wE , iw) → κ (w , up wb xw , wb , wE , iw)
  where
    S = ⟦ A′ ⟧ env
    F : _ → _
    F h = ⟦ B′ ⟧ (h ∷ env)
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev nothing A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
    up : ∀ {w} → w ≼ b → enter (F (hot (Proper (enter S (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]) w (out (instEmit (mark begin) n))
       → enter (ev nothing (connect A′ B′) env) p w (out (instEmit (mark begin) n))
    up {w} wb xw with ≼-split {w} {b} wb
    ... | inj₁ lt   = ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt
    ... | inj₂ refl = Connecting.body xb , rr
first-conn (just m′) eh A′ B′ env g p ok ep k {b} {n} (Connecting.body xb , rr) nx J wt aE iy iE κ =
  k L ok′ (early-inst [ ix 0 ] ep) xb (λ e → nx (body-exI p e)) J wt aE iy iE
    λ (w , xw , wb , wE , iw) → κ (w , up wb xw , wb , wE , iw)
  where
    S = approx m′ A′ env
    F : _ → _
    F h = approx m′ B′ (h ∷ env)
    Is = inv-approx m′ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx m′ B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev (just m′) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
    up : ∀ {w} → w ≼ b → enter (F (hot (Proper (enter S (p ⊕ [ ix 1 ]))))) (p ⊕ [ ix 0 ]) w (out (instEmit (mark begin) n))
       → enter (ev (just m′) (connect A′ B′) env) p w (out (instEmit (mark begin) n))
    up {w} wb xw with ≼-split {w} {b} wb
    ... | inj₁ lt   = ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) tt xw lt
    ... | inj₂ refl = Connecting.body xb , rr

-- A CONNECT THAT BINDS NO BINDER BEGINS WHERE ITS BODY DOES, one step
-- below, and what is listed for it is listed there.
unlisted-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
                (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
              → ∀ p → Ok (Hots env) p → Early p
              → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
                 → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
                 → UnlistedAt eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]))
              → UnlistedAt eh (enter (ev m (connect A′ B′) env) p) p
unlisted-conn nothing eh A′ B′ env g p ok ep k (Connecting.body xb , _) ls cy =
  k (src-lawful {s = S} {F = F} Is IF p ok) (body-ok {s = S} {F = F} Is IF p ok) (early-inst [ ix 0 ] ep) xb (listed-ext eh [ ix 0 ] ls) cy
  where
    S = ⟦ A′ ⟧ env
    F : _ → _
    F h = ⟦ B′ ⟧ (h ∷ env)
    Is = inv-⟦⟧ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-⟦⟧ B′ (hot _ ∷ env) (good-cons L′ g)
unlisted-conn (just m′) eh A′ B′ env g p ok ep k (Connecting.body xb , _) ls cy =
  k (src-lawful {s = S} {F = F} Is IF p ok) (body-ok {s = S} {F = F} Is IF p ok) (early-inst [ ix 0 ] ep) xb (listed-ext eh [ ix 0 ] ls) cy
  where
    S = approx m′ A′ env
    F : _ → _
    F h = approx m′ B′ (h ∷ env)
    Is = inv-approx m′ A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx m′ B′ (hot _ ∷ env) (good-cons L′ g)

------------------------------------------------------------------------
-- The scan's instant

frame-not : ∀ {t e l} → frame ≡ cascade t e l → ⊥
frame-not ()

-- A begin keeps the scan's instant, or sends a begin of the new one.
begun-at : ∀ {B} b n s → Flat.at (proj₁ (begun {B} b n s)) ≡ Flat.at s
         ⊎ (n ≡ Flat.at (proj₁ (begun {B} b n s)) × proj₂ (begun {B} b n s) ≡ instEmit (mark begin) n ∷ [])
begun-at b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
... | true  = inj₁ refl
... | false with does (n ≟ᵖ Flat.at s)
...   | true  = inj₁ (bump-at b suc s)
...   | false = inj₂ (sym (bump-at b suc (anew n s)) , refl)

-- What a step sends a begin of when it moves the instant.
Moved : ∀ {B} → Flat Pos → Out B → Set
Moved s o = Flat.at (proj₁ o) ≡ Flat.at s ⊎ instEmit (mark begin) (Flat.at (proj₁ o)) ∈ proj₂ o

mark-at : ∀ {B} op b m n s → Moved s (onMark {B} op b s m n)
mark-at op b begin n s with begun-at b n s
... | inj₁ e        = inj₁ e
... | inj₂ (e , e₂) = inj₂ (subst (instEmit (mark begin) (Flat.at (proj₁ (begun b n s))) ∈_) (sym e₂) (here (cong (instEmit (mark begin)) (sym e))))
mark-at {B} op b stop          n s = inj₁ (at-same {B} op b stop n s (λ ()))
mark-at {B} op b over          n s = inj₁ (at-same {B} op b over n s (λ ()))
mark-at {B} op b outerDone     n s = inj₁ (at-same {B} op b outerDone n s (λ ()))
mark-at {B} op b outerOpen     n s = inj₁ (at-same {B} op b outerOpen n s (λ ()))
mark-at {B} op b outerClose    n s = inj₁ (at-same {B} op b outerClose n s (λ ()))
mark-at {B} op b laneStart     n s = inj₁ (at-same {B} op b laneStart n s (λ ()))
mark-at {B} op b (laneDone kd) n s = inj₁ (at-same {B} op b (laneDone kd) n s (λ ()))
mark-at {B} op b burstEnd      n s = inj₁ (at-same {B} op b burstEnd n s (λ ()))
mark-at {B} op b subscribed    n s = inj₁ (at-same {B} op b subscribed n s (λ ()))
mark-at {B} op b completed     n s = inj₁ (at-same {B} op b completed n s (λ ()))

react-at : ∀ {B} op (o : Out B) x → Moved (proj₁ o) (react op o x)
react-at op o (just (inj₁ (b , instEmit (value v) n))) = inj₁ refl
react-at op o (just (inj₁ (b , instEmit (mark m) n)))  = mark-at op b m n (proj₁ o)
react-at op o (just (inj₂ (i , r)))                    =
  inj₁ (Keeps.at≡ (unpark-keeps _ (record (proj₁ o) { live = setAt i r (Flat.live (proj₁ o)) })))
react-at op o nothing                                  = inj₁ refl

lay-at : ∀ {B} q j {v} (xs : List (IE B)) → v ∈ xs → Σ Pos λ w → (w , out v) ∈ lay q j xs
lay-at q j (x ∷ xs) (here refl) = _ , here refl
lay-at q j (x ∷ xs) (there i)   = let (w , wi) = lay-at q (suc j) xs i in w , there wi

-- THE SCAN'S INSTANT IS ITS FIRST, OR ONE IT SENT A BEGIN OF: only a
-- begin it sends moves it.
at-sent : ∀ {B} op (o : Out B) rx → Flat.at (proj₁ (past op o rx)) ≡ Flat.at (proj₁ o)
        ⊎ Σ Pos λ w → (w , out (instEmit (mark begin) (Flat.at (proj₁ (past op o rx))))) ∈ outRows op o rx
at-sent op o [] = inj₁ refl
at-sent op o ((q , out x) ∷ rx) with at-sent op (react op o x) rx
... | inj₂ (w , i) = inj₂ (w , ∈-++⁺ʳ (lay q 0 (proj₂ (react op o x))) i)
... | inj₁ e with react-at op o x
...   | inj₁ e′ = inj₁ (trans e e′)
...   | inj₂ i  =
  let (w , wi) = lay-at q 0 (proj₂ (react op o x)) (subst (λ a → instEmit (mark begin) a ∈ proj₂ (react op o x)) (sym e) i)
  in inj₂ (w , ∈-++⁺ˡ wi)
at-sent op o ((q , end) ∷ rx)   = inj₁ refl
at-sent op o ((q , skip) ∷ rx)  = at-sent op o rx
at-sent op o ((q , pin _) ∷ rx) = at-sent op o rx

------------------------------------------------------------------------
-- The outer

-- A stream's first begins survive dropping rows past its end.
first-proper : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (eh : EnvHeld ρ env cs) {A} {t : EmissionSet (IE A)} {p}
             → FirstBegun eh t p → FirstBegun eh (Proper t) p
first-proper eh T {b} (x , px) nx J wt aE iy iE κ =
  T x nx J wt aE iy iE λ (w , tw , wb , wE , iw) → κ (w , (tw , λ {c} ce → ≼-trans {w} {b} {c} wb (px ce)) , wb , wE , iw)

-- The binders, read past one more hot.
eh-there : ∀ {Γ Δ X} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ} {env : DenEnv Δ} {cs} (t : EmissionSet X) → EnvHeld ρ env cs
         → EnvHeld (λ i → there (ρ i)) (hot t ∷ env) cs
eh-there t eh = record { bound = EnvHeld.bound eh ; apart = EnvHeld.apart eh ; worlds = EnvHeld.worlds eh ; outside = EnvHeld.outside eh
                       ; src-worlds = EnvHeld.src-worlds eh ; above = EnvHeld.above eh
                       ; sends = EnvHeld.sends eh ; first = EnvHeld.first eh ; clear = EnvHeld.clear eh ; unlisted = EnvHeld.unlisted eh ; within = EnvHeld.within eh ; owned = EnvHeld.owned eh }

-- An end, read past one more hot.
end-there : ∀ {Γ Δ X} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ} {env : DenEnv Δ} {cs} (t : EmissionSet X) {eh : EnvHeld ρ env cs} {Y} {Js : Y ∈ Γ} {h}
          → End eh Js h → End (eh-there t eh) Js h
end-there t E = record { K = End.K E ; ends = End.ends E ; clear = End.clear E ; via = End.via E }

-- THE TRIGGER KEEPS ITS SOURCE'S FIRST BEGINS: its visible rows are its
-- second lane's, the source, subscribed in the share's own instant.
module TrigFirst (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
                 (g : GoodEnv env) (ok : Ok (Hots env) p) (ep : Early p) (eh : EnvHeld ρ env cs) (fr : Fresh eh p) where
  open Trig m ρ s env cs p g ok ep (fresh-adm eh) fr
  open Spots p

  module Ct = Cat G P cb Bk sb≺cb q₁≺cb e₁≺cb (λ y → world-after (InvAt.world I₁ y) (InvAt.real I₁ y)) (λ y → proj₂ (InvAt.pinned I₁ y))

  -- The trigger's source subscribes in `p`'s own world.
  ps₁ : W⁼ (λ _ → ⊥) p s₁
  ps₁ = inW (step (inW (join (inj₂ (step (inW (step here⁼ plain-ix)) plain-last))
                             (inW (step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix)) sb≺e₀)) plain-ix)

  ex₁ : ∀ {y} → ExI (s₁ ∷ cs) y → ExI (P ∷ cs) y
  ex₁ (atI e)   = atI (trans e (trans (cong rootOf eq-s₁) (trans (rootOf-ext p (ix 1 ∷ last ∷ sub sb ∷ ix 1 ∷ [])) (sym (trans (rootOf-ext (p ⊕ [ ix 0 ]) [ ix 1 ]) (rootOf-ext p [ ix 0 ]))))))
  ex₁ (pastI x) = pastI x

  -- What is listed for the trigger is listed for its source.
  unlisted : UnlistedD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → UnlistedAt eh Ct.C P
  unlisted ud {y} x {k} L ky = ud s₁ ok₁ fr₁ ep₁ (Ct.row x) lst ky
    where
      P≺s₁ : P ≺ s₁
      P≺s₁ = subst₂ _≺_ (sym (⊕-assoc p [ ix 0 ] [ ix 1 ])) (sym eq-s₁) (≺-part p (ix 1 ∷ []) (last ∷ sub sb ∷ ix 1 ∷ []) refl)
      s₁y : s₁ ≺ y
      s₁y = world-after (InvAt.world I₁ (Ct.row x)) (InvAt.real I₁ (Ct.row x))
      lst : Listed (eh-there σ₀ eh) s₁ k
      lst = [ inj₁ , (λ (kP , nh) → inj₂ (⊑-between (≼-≺-≺ {k} {P} {s₁} (⊑-≼ kP) P≺s₁) s₁y ky , λ {X} → nh {X})) ]′ L

  first : FirstD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → FirstBegun eh Ct.C P
  first fd x nx J wt aE iy iE κ =
    fd s₁ ok₁ fr₁ ep₁ (Ct.row x) (λ e → nx (ex₁ e)) J wt aE iy iE λ (w , iw , wb , wE , ii) → κ (w , Ct.lift iw , wb , wE , ii)

  -- THE TRIGGER SENDS EVERY SORT ITS SOURCE DOES: its visible rows are
  -- its second lane's, subscribed at `s₁`, a world position of `p`.
  sends : SendsD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′) → ∀ (S : Sort)
        → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
        → (∀ {y} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y sh)
        → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
        → ∀ {y e} → Ct.C y e → Sort.Fit S y (shape e)
  sends sd S bo own cl {e = out _} x = sd S s₁ ok₁ fr₁ ep₁ bo (λ sh nw w → own sh nw (own-in ps₁ w)) cl (Ct.row x)
  sends sd S bo own cl {e = end}   x = sd S s₁ ok₁ fr₁ ep₁ bo (λ sh nw w → own sh nw (own-in ps₁ w)) cl (Ct.end-row x)
  sends sd S bo own cl {e = skip}  _ = Sort.fit-skip S
  sends sd S bo own cl {e = pin _} _ = Sort.fit-pin S

  -- THE TRIGGER ECHOES ITS SOURCE under a binder row not at or above
  -- its subscription: its visible rows are its second lane's, subscribed
  -- at `s₁`, every position on the way there a world position of `p`.
  echo : SendsD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) env′)
       → ∀ k {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Nl.¬ (h ⊑ P)
       → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → h ⊑ y → FitsS k (ashape e))
       → ∀ {y e} → Ct.C y e → h ⊑ y → FitsS k (shape e)
  echo sd k {h} hh nh bo {y} {e} = go e
    where
      hv : Hots env h
      hv = Binds.bh-env eh hh

      off : ∀ {w} → W (Hots env) p w → Nl.¬ (h ≡ w)
      off w refl = proj₂ ok hv w (⊑-inside (⊑-refl h))

      w₁ : W (Hots env) p (p ⊕ [ ix 1 ])
      w₁ = step here⁼ plain-ix
      wₑ : W (Hots env) p ((p ⊕ [ ix 1 ]) ⊕ [ last ])
      wₑ = step (inW w₁) plain-last
      wb : W (Hots env) p sb
      wb = step (inW (step (inW (step (inW (step here⁼ plain-ix)) plain-ix)) plain-ix)) plain-ix
      wc : W (Hots env) p cb
      wc = join (inj₂ wₑ) (inW wb) sb≺e₀

      nh₁ : Nl.¬ (h ⊑ s₁)
      nh₁ hs with ⊑-snoc cb hs
      ... | inj₂ eq = off (step (inW wc) plain-ix) eq
      ... | inj₁ hc with ⊑-snoc ((p ⊕ [ ix 1 ]) ⊕ [ last ]) hc
      ...   | inj₂ eq = off wc eq
      ...   | inj₁ he with ⊑-snoc (p ⊕ [ ix 1 ]) he
      ...     | inj₂ eq = off wₑ eq
      ...     | inj₁ h1 with ⊑-snoc p h1
      ...       | inj₂ eq = off w₁ eq
      ...       | inj₁ hp = nh (⊑-trans {h} hp (⊑-trans {p} (⊑-snoc⁺ p) (⊑-snoc⁺ (p ⊕ [ ix 0 ]))))

      own : ∀ {y′} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) s₁ y′ → h ⊑ y′ → FitsS k sh
      own _ _ (inj₁ w) hw = ⊥-elim (own-clear (proj₂ ok₁) (inj₂ hv) nh₁ w hw)
      own _ _ (inj₂ o) hw = ⊥-elim (o hh hw)

      cl : ∀ {w y′} → (∀ {h′} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h′ → w ⊑ h′ → h′ ⊑ y′ → h′ ⊑ w) → w ⊑ h → h ⊑ y′ → h ⊑ w
      cl k′ = k′ hh

      go : ∀ e → Ct.C y e → h ⊑ y → FitsS k (shape e)
      go (out _) x = sd (echo-sort k h) s₁ ok₁ fr₁ ep₁ bo own cl (Ct.row x)
      go end     x = sd (echo-sort k h) s₁ ok₁ fr₁ ep₁ bo own cl (Ct.end-row x)
      go skip    _ _ = s-skip
      go (pin _) _ _ = s-pin

sends-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
              → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
              → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
                SendsD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
              → ∀ (S : Sort) → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
              → (∀ {y} sh → NoWrap sh → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y sh)
              → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
              → ∀ {y e} → enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                                ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) y e
              → Sort.Fit S y (shape e)
sends-trigger nothing  ρ s env cs p g ok ep eh fr sd = TrigFirst.sends nothing ρ s env cs p g ok ep eh fr sd
sends-trigger (just n) ρ s env cs p g ok ep eh fr sd = TrigFirst.sends (just n) ρ s env cs p g ok ep eh fr sd

first-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
              → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
              → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
                FirstD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
              → FirstBegun eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                                     ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                              ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ])
first-trigger nothing  ρ s env cs p g ok ep eh fr fd = TrigFirst.first nothing ρ s env cs p g ok ep eh fr fd
first-trigger (just n) ρ s env cs p g ok ep eh fr fd = TrigFirst.first (just n) ρ s env cs p g ok ep eh fr fd

-- THE TRIGGER BEGINS ONLY WHERE ITS SOURCE DOES, below its subscription.
unlisted-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
                 → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
                 → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
                   UnlistedD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
                 → UnlistedAt eh (enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                                        ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
                                 ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ])
unlisted-trigger nothing  ρ s env cs p g ok ep eh fr ud = TrigFirst.unlisted nothing ρ s env cs p g ok ep eh fr ud
unlisted-trigger (just n) ρ s env cs p g ok ep eh fr ud = TrigFirst.unlisted (just n) ρ s env cs p g ok ep eh fr ud

echo-trigger : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (s : Obs Timeline Γ A) (env : DenEnv Δ) cs p
             → (g : GoodEnv env) → Ok (Hots env) p → Early p → (eh : EnvHeld ρ env cs) → Fresh eh p
             → let σ₀ = Proper (enter (ev m empty env) (p ⊕ [ ix 1 ])) in
               SendsD (eh-there σ₀ eh) (ev m (elab (λ i → there (ρ i)) s) (hot σ₀ ∷ env))
             → ∀ k {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Nl.¬ (h ⊑ ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]))
             → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → h ⊑ y → FitsS k (ashape e))
             → ∀ {y e} → enter (ev m (flatMap (mergeᶠ (just 1)) (λ c → srcLane ρ s c) (of (true ∷ false ∷ []))) (hot σ₀ ∷ env))
                               ((p ⊕ [ ix 0 ]) ⊕ [ ix 1 ]) y e
             → h ⊑ y → FitsS k (shape e)
echo-trigger nothing  ρ s env cs p g ok ep eh fr sd = TrigFirst.echo nothing ρ s env cs p g ok ep eh fr sd
echo-trigger (just n) ρ s env cs p g ok ep eh fr sd = TrigFirst.echo (just n) ρ s env cs p g ok ep eh fr sd

------------------------------------------------------------------------
-- The scan

module CombLate (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; I₁; mq′; module OS; module LS; close-sent; close-marks)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; σ₃-lane; sub-at; I-RO)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-unlisted; sub-past)
  open Queued m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (module CH)

  -- An RO row lies past the lanes' outer's subscription, and so does a
  -- lane's subscription: its value's, or past a queued value's.
  ro-late : ∀ {Q a} → RO Q (out a) → (p₀₀ ⊕ [ ix 1 ]) ≺ Q
  ro-late r = world-after (InvAt.world I-RO r) (InvAt.real I-RO r)

  sub-late : ∀ {Q a k e₀} (xo : RO Q (out a)) (l : RV.Lane op Q a k e₀) → (p₀₀ ⊕ [ ix 1 ]) ≺ sub-at xo l
  sub-late {Q} xo l = go (sub-at xo l ≟ᵖ (Q ⊕ [ ix 1 ]))
    where
    go : Nl.Dec (sub-at xo l ≡ Q ⊕ [ ix 1 ]) → (p₀₀ ⊕ [ ix 1 ]) ≺ sub-at xo l
    go (yes eq) = subst ((p₀₀ ⊕ [ ix 1 ]) ≺_) (sym eq) (≺-trans {p₀₀ ⊕ [ ix 1 ]} {Q} {Q ⊕ [ ix 1 ]} (ro-late xo) (≺-ext Q []))
    go (no ne) =
      let B₀ = CH.base op xo l ne
      in ≺-≼-≺ {p₀₀ ⊕ [ ix 1 ]} {CH.Base.c₀ B₀} {sub-at xo l}
           (≺-trans {p₀₀ ⊕ [ ix 1 ]} {CH.Base.q₁ B₀} {CH.Base.c₀ B₀} (ro-late (CH.Base.x₁ B₀)) (CH.Base.before₁ B₀))
           (⊑-≼ (CH.chain-⊑ (CH.Base.chain B₀)))

  -- A BEGIN OF THE SCAN IS ONE A BRANCH'S BEGIN SENT, one lane below it.
  begin-src : ∀ {b n} → scanned b (out (instEmit (mark begin) n))
            → Σ Pos λ q → Σ Branch λ br → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) × q ⊑ b
  begin-src x = ScanSent.sent-at op (ev m src env′) P (comb-view m op tk env′ P x) |>′ λ where
    (q , _ , mq , routed _ refl , _ , eq) → q , _ , mq , subst (q ⊑_) (sym eq) (⊑-trans (⊑-snoc⁺ q) (⊑-snoc⁺ (q ⊕ [ ix 1 ])))

  tg-inj : ∀ {b} {x x′ : IE B} → Tg b x ≡ Tg b x′ → x ≡ x′
  tg-inj refl = refl

  -- THE SCAN BEGINS NO INSTANT UNDER A LISTED POSITION: its begins are
  -- its branches', an outer begin a trigger row's, a lane's begin its
  -- inner program's, both subscribed past the scan's subscription.  A
  -- listed position at or above the branch's row would lie at or above a
  -- row of the source, which lies past it.
  unlisted : UnlistedAt eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ]) → UnlistedAt eh scanned P
  unlisted U₁ {y} {n} x {k} L ky = go (begin-src x)
    where
      cP : c ⊑ P
      cP = ⊑-trans (⊑-trans (⊑-snoc⁺ c {ix 0}) (⊑-snoc⁺ p₀ {ix 0})) (⊑-snoc⁺ p₀₀ {ix 0})
      pP : p ≺ P
      pP = ≺-≼-≺ {p} {c} {P} (≺-ext p []) (⊑-≼ cP)
      kP : k ≼ P
      kP = [ (λ ci → ≺→≼ {k} {P} (≺-trans {k} {p} {P} (proj₁ (proj₂ fr) ci) pP)) , (λ (kp , _) → ⊑-≼ kp) ]′ L

      late : ∀ {q e} → M q e → q ≼ k → ⊥
      late {q} mq qk = ≺-irrefl {P} (≺-≼-≺ {P} {q} {P} (world-after (InvAt.world I-M mq) (InvAt.real I-M mq)) (≼-trans {q} {k} {P} qk kP))

      above : ∀ {q e} → M q e → q ⊑ y → k ⊑ q
      above {q} mq qy = [ (λ kq → kq) , (λ qk → ⊥-elim (late mq (⊑-≼ qk))) ]′ (⊑-cmp k q ky qy)

      under : ∀ {q y′ l e} → M q e → q ≡ y′ ⊕ [ l ] → k ⊑ q → (k ⊑ y′ → ⊥) → ⊥
      under {q} {y′} mq eq kq κ =
        [ κ , (λ k≡ → late mq (subst (q ≼_) (trans eq (sym k≡)) (≼-refl {q}))) ]′ (⊑-snoc y′ (subst (k ⊑_) eq kq))

      relist : ∀ {S z} → P ≺ S → S ≺ z → k ⊑ z → Listed eh S k
      relist {S} PS Sz kz = [ inj₁ , (λ (kp , nh) → inj₂ (⊑-between (≼-≺-≺ {k} {P} {S} (⊑-≼ kp) PS) Sz kz , λ {X} → nh {X})) ]′ L

      P≺c₁ : P ≺ (c ⊕ [ ix 1 ])
      P≺c₁ = subst (_≺ (c ⊕ [ ix 1 ])) (sym (assoc³ c (ix 0) (ix 0) (ix 0))) (≺-part c (ix 0 ∷ ix 0 ∷ []) [] refl)

      P≺s₃ : P ≺ (p₀₀ ⊕ [ ix 1 ])
      P≺s₃ = ≺-part p₀₀ [] [] refl

      go : Σ Pos (λ q → Σ Branch λ br → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) × q ⊑ y) → ⊥
      go (q , outerB , mq , qy) =
        OS.split (mq′ mq) |>′ λ (_ , ex , y′ , eq , σy , _) →
          let σb = subst (λ w → σ₁ y′ (out w)) (open-mark {A} {B} (tg-inj ex) (λ ())) σy in
          under mq eq (above mq qy) λ ky′ →
            U₁ (proj₁ σb) (relist P≺c₁ (world-after (InvAt.world I₁ (proj₁ σb)) (InvAt.real I₁ (proj₁ σb))) ky′) ky′
      go (q , laneB , mq , qy) =
        LS.split (mq′ mq) |>′ λ (_ , ex , y′ , eq , σy , _) →
          let (Q , a , xo , rn , l , nc) = σ₃-lane (subst (λ w → σ₃ y′ (out w)) (tg-inj ex) σy) in
          under mq eq (above mq qy) λ ky′ →
            lane-unlisted xo l l (relist (≺-trans {P} {p₀₀ ⊕ [ ix 1 ]} {sub-at xo l} P≺s₃ (sub-late xo l)) (sub-past xo l) ky′) ky′
      go (q , closeB , mq , qy) with close-sent mq
      ... | _ , _ , σc , _ = closing-mark (close-marks σc) (λ ()) (λ ())

module CombBegun (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
                 (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
                 (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
                 (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
                 (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                            ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs))
                 (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                                  (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                 (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p))
                 (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p))
                 (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p))
                 (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p))
                 (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p))
                           (FlatHots.p₀₀ m ρ op f s env p))
                 (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p))
                 (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (I-M; named; g₃; I₁; I₃; ok₀′; mq′; toM; outer-shown; lane-shown; module OS; module LS; close-sent; close-marks; rP)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (RO; module RV; σ₃-lane; sub-at; shown-at)
  open LaneRoutes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (σ₃-before)
  open CombFirst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (lane-first; sub-lean; sub-past; lane-named)
  open CombLate m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ public using (begin-src; tg-inj)

  -- Two begins of the scan of one name lie in one instant.
  begin-inst : ∀ {w b n} → scanned w (out (instEmit (mark begin) n)) → scanned b (out (instEmit (mark begin) n)) → instant w ≡ instant b
  begin-inst {w} {b} xw xb =
    let (qw , _ , mw , qww) = begin-src xw
        (qb , _ , mb , qbb) = begin-src xb
    in name-eq {w} {b} (trans (nameOf-rl qww) (trans (sym (named mw)) (trans (named mb) (sym (nameOf-rl qbb)))))

  -- A hot row lies under no row of the scan's source.
  off-M : ∀ {q a} → M q (out a) → ∀ {u} → Hots env u → Nl.¬ q ⊑ u
  off-M xq hu qE = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ hu)))) (InvAt.world I-M xq) (⊑-inside qE)

  ex-trig : ∀ {y} → ExI ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) y → ExI (P ∷ cs) y
  ex-trig (atI r)           = atI (trans r (trans (rootOf-ext c [ ix 1 ]) (trans (rootOf-ext p [ ix 0 ]) (sym rP))))
  ex-trig (pastI (atI r))   = atI (trans r (sym rP))
  ex-trig (pastI (pastI x)) = pastI x

  ex-σ₁ : ∀ {y} → ExI ((c ⊕ [ ix 1 ]) ∷ cs) y → ExI (P ∷ cs) y
  ex-σ₁ (atI r)   = ex-trig (atI r)
  ex-σ₁ (pastI x) = pastI x

  ex-σ₃ : ∀ {y} → ExI ((p₀₀ ⊕ [ ix 1 ]) ∷ cs) y → ExI (P ∷ cs) y
  ex-σ₃ (atI r)   = atI (trans r (trans (rootOf-ext p₀₀ [ ix 1 ]) (sym (rootOf-ext p₀₀ [ ix 0 ]))))
  ex-σ₃ (pastI x) = pastI x

  -- A hot row lies under no row of the outer or the lanes, a binder's end among them.
  off-σ₁ᵛ : ∀ {w a} → σ₁ w (out a) → ∀ {u} → Hots env u → Nl.¬ w ⊑ u
  off-σ₁ᵛ xw hu wE = proj₂ (ok-step c ok₀′) (inj₂ hu) (InvAt.world I₁ (proj₁ xw)) (⊑-inside wE)

  off-σ₁ : ∀ {w a} → σ₁ w (out a) → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ w ⊑ yE
  off-σ₁ xw J aE = off-σ₁ᵛ xw (ann-hot-end eh J aE)

  off-σ₃ : ∀ {w a} → σ₃ w (out a) → ∀ {u} → Hots env u → Nl.¬ w ⊑ u
  off-σ₃ xw hu wE = proj₂ (ok-step p₀₀ ok₂) (inj₂ (inj₂ (inj₂ hu))) (InvAt.world I₃ (proj₁ xw)) (⊑-inside wE)

  -- Two rows of the outer lie apart.
  apart₁ : ∀ {w v e e′} → σ₁ w e → σ₁ v e′ → w ≺ v → Nl.¬ w ⊑ v
  apart₁ {w} xw xv lt ([] , refl)    = ≺-irrefl {w} (subst (w ≺_) (⊕-identityʳ w) lt)
  apart₁ xw xv lt (_ ∷ _ , refl)     = Lawful.flat L₁ xw xv

  Before : Pos → Pos → Pos → Set
  Before n q yE = Σ Pos λ q′ → Σ Branch λ br′ → M q′ (out (just (inj₁ (br′ , instEmit (mark begin) n)))) × q′ ≼ q × q′ ≺ yE

  -- AN OUTER BEGIN BEFORE A SOURCE ROW, BEFORE A BINDER'S END, IS ONE THE
  -- SOURCE MET there.
  lift-o : ∀ {q a w n} → M q (out a) → σ₁ w (out (instEmit (mark begin) n)) → (w ⊕ [ sub OS.J ]) ≼ q
         → ∀ {Y} (J : Y ∈ Γ) {yE} → Opened (EnvHeld.bound eh J) yE → w ≺ yE → Nl.¬ Nl.¬ Before n q yE
  lift-o {w = w} mq σw wq J {yE} aE wE κ = outer-shown σw (mq′ mq) wq λ (_ , _ , mo , _ , _ , pn) →
    κ (w ⊕ [ sub OS.J ] , outerB , shown-at (toM mo) (pn refl) , wq , past-sub (⊑-snoc⁺ w) (≺→≼ {w} {yE} wE) (off-σ₁ᵛ σw (ann-hot-vis eh J (Opened.ann aE) (Opened.vis aE))))

  -- A LANE BEGIN BEFORE A SOURCE ROW, BEFORE A BINDER'S END, IS ONE THE
  -- SOURCE MET there.
  lift-l : ∀ {q a w n} → M q (out a) → σ₃ w (out (instEmit (mark begin) n)) → (w ⊕ [ sub LS.J ]) ≼ q
         → ∀ {Y} (J : Y ∈ Γ) {yE} → Opened (EnvHeld.bound eh J) yE → w ≺ yE → Nl.¬ Nl.¬ Before n q yE
  lift-l {w = w} mq σw wq J {yE} aE wE κ = lane-shown σw (mq′ mq) wq λ (_ , _ , mo , _ , _ , pn) →
    κ (w ⊕ [ sub LS.J ] , laneB , shown-at (toM mo) (pn refl) , wq , past-sub (⊑-snoc⁺ w) (≺→≼ {w} {yE} wE) (off-σ₃ σw (ann-hot-vis eh J (Opened.ann aE) (Opened.vis aE))))

  mono-o : ∀ {w y e e′} → σ₁ w e → σ₁ y e′ → w ≼ y → (w ⊕ [ sub OS.J ]) ≼ (y ⊕ [ sub OS.J ])
  mono-o {w} {y} σw σy wy with ≼-split {w} {y} wy
  ... | inj₁ lt   = ≺→≼ {w ⊕ [ sub OS.J ]} {y ⊕ [ sub OS.J ]} (OS.mono σw σy lt)
  ... | inj₂ refl = ≼-refl {w ⊕ [ sub OS.J ]}

  mono-l : ∀ {w y e e′} → σ₃ w e → σ₃ y e′ → w ≼ y → (w ⊕ [ sub LS.J ]) ≼ (y ⊕ [ sub LS.J ])
  mono-l {w} {y} σw σy wy with ≼-split {w} {y} wy
  ... | inj₁ lt   = ≺→≼ {w ⊕ [ sub LS.J ]} {y ⊕ [ sub LS.J ]} (LS.mono σw σy lt)
  ... | inj₂ refl = ≼-refl {w ⊕ [ sub LS.J ]}

  -- The trigger's carried rows follow a begin of their instant.
  opens₁ : Opens (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ]) (p ∷ cs)
  opens₁ = opens-held (ev m trig env₀) (c ⊕ [ ix 1 ]) I₁ H₁

  trig-first : FirstBegun eh σ₁ (c ⊕ [ ix 1 ])
  trig-first = first-proper eh {t = enter (ev m trig env₀) (c ⊕ [ ix 1 ])} T₁

  -- What a lanes' begin of a binder timer's instant leans on: a lanes'
  -- begin of its name no later, before the binder's end, or an outer value
  -- no later in its instant.
  Leans : Pos → Pos → Pos → Set
  Leans b n yE = (Σ Pos λ w → σ₃ w (out (instEmit (mark begin) n)) × w ≼ b × w ≺ yE)
                 ⊎ (Σ Pos λ v → Σ A λ a → Σ Pos λ k → σ₁ v (out (instEmit (value a) k)) × v ≼ b × instant v ≡ instant b)

  -- A LANES' BEGIN IN ITS LANE'S SUBSCRIBE INSTANT LEANS ON WHAT THE
  -- SUBSCRIPTION LEANS ON: an outer value of the instant, or a begin of its
  -- name in an earlier lane, which the lanes show below the begin.
  sub-first : ∀ {Q a b n} (xo : RO Q (out a)) (l : RV.Lane op Q a b (out (instEmit (mark begin) n))) → RV.Runs op Q
            → Nl.¬ RV.CutAt op Q b → σ₃ b (out (instEmit (mark begin) n)) → rootOf b ≡ rootOf (sub-at xo l)
            → Nl.¬ ExI ((p₀₀ ⊕ [ ix 1 ]) ∷ cs) b
            → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
            → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant b ≡ instant yE → instant yE ≡ cascade tm ev′ l′
            → Nl.¬ Nl.¬ Leans b n yE
  sub-first {Q} {a} {b} {n} xo l rn nc σb rb nx J wt {yE} aE iy iE κ =
    sub-lean xo l (λ e → nx (exI-at {y = b} {S} iSb′ e)) J wt aE (trans iSb iy) iE
      [ (λ (v , a′ , k , σv , vS , ivS) → κ (inj₂ (v , a′ , k , σv , ≺→≼ {v} {b} (≺-trans {v} {S} {b} vS Sb) , trans ivS iSb)))
      , (λ (q₀ , a₀ , w , x₀ , rn₀ , nc₀ , lw , wS , wE) → κ (inj₁
          ( w
          , σ₃-before x₀ rn₀ (subst (λ z → RV.Lane op q₀ a₀ w (out (instEmit (mark begin) z))) nmS lw) nc₀ (≺-trans {w} {S} {b} wS Sb) σb (λ ())
          , ≺→≼ {w} {b} (≺-trans {w} {S} {b} wS Sb)
          , wE))) ]′
    where
      S = sub-at xo l
      Sb : S ≺ b
      Sb = sub-past xo l
      iSb : instant S ≡ instant b
      iSb = sym (cong instant rb)
      iSb′ : instant b ≡ instant S
      iSb′ = cong instant rb
      nmS : nameOf S ≡ n
      nmS = trans (inst-name {S} {b} iSb) (sym (lane-named xo l))

  -- A LANES' BEGIN OF A BINDER TIMER'S INSTANT, outside the exempt
  -- instants, LEANS ON AN EARLIER ONE: its lane's first begin, where the
  -- lane was subscribed before the instant; else `sub-first`.
  real-first : ∀ {b n} → σ₃ b (out (instEmit (mark begin) n)) → Nl.¬ ExI ((p₀₀ ⊕ [ ix 1 ]) ∷ cs) b
             → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
             → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant b ≡ instant yE → instant yE ≡ cascade tm ev′ l′
             → Nl.¬ Nl.¬ Leans b n yE
  real-first {b} {n} σb nx J wt {yE} aE iy iE =
    let (Q , a , xo , rn , l , nc) = σ₃-lane σb in pick xo rn l nc (rootOf b ≟ᵖ rootOf (sub-at xo l))
    where
      pick : ∀ {Q a} (xo : RO Q (out a)) → RV.Runs op Q → (l : RV.Lane op Q a b (out (instEmit (mark begin) n))) → Nl.¬ RV.CutAt op Q b
           → Nl.Dec (rootOf b ≡ rootOf (sub-at xo l)) → Nl.¬ Nl.¬ Leans b n yE
      pick xo rn l nc (yes r) = sub-first xo l rn nc σb r nx J wt aE iy iE
      pick xo rn l nc (no ne) κ =
        lane-first xo l l (λ { (atI r) → ne r ; (pastI x) → nx (pastI x) }) J wt aE iy iE λ (w , lw , wb , wE , _) →
          κ (inj₁ (w , [ (λ lt → σ₃-before xo rn lw nc lt σb (λ ())) , (λ eq → subst (λ z → σ₃ z (out (instEmit (mark begin) n))) (sym eq) σb) ]′ (≼-split {w} {b} wb) , wb , wE))

  lane-branch-first : ∀ {q y n} → q ≡ y ⊕ [ sub LS.J ] → M q (out (just (inj₁ (laneB , instEmit (mark begin) n)))) → σ₃ y (out (instEmit (mark begin) n))
             → Nl.¬ ExI (P ∷ cs) q
             → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
             → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant q ≡ instant yE → instant yE ≡ cascade tm ev′ l′
             → Nl.¬ Nl.¬ Before n q yE

  outer-branch-first : ∀ {q y n} → q ≡ y ⊕ [ sub OS.J ] → M q (out (just (inj₁ (outerB , instEmit (mark begin) n)))) → σ₁ y (out (instEmit (mark begin) n))
             → Nl.¬ ExI (P ∷ cs) q
             → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
             → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant q ≡ instant yE → instant yE ≡ cascade tm ev′ l′
             → Nl.¬ Nl.¬ Before n q yE
  outer-branch-first {y = y} refl mq σy nx J wt aE iq iE κ =
    trig-first σy (λ e → nx (exI-ext [ sub OS.J ] (ex-σ₁ e))) J wt aE (trans (sym (instant-⊕ y [ sub OS.J ])) iq) iE
      λ (w , σw , wy , wE , _) → lift-o mq σw (mono-o σw σy wy) J aE wE κ

  -- A BRANCH'S BEGIN OF A BINDER TIMER'S INSTANT, outside the exempt
  -- instants, HAS A BRANCH'S BEGIN OF ITS NAME AT OR BEFORE IT, BEFORE THE
  -- BINDER'S END: the outer's first begin, or the lanes', or, for a lane
  -- subscribed in the instant, the outer's begin ahead of the value that
  -- subscribed it.  The closer sends no begin.
  branch-first : ∀ {q br n} → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) → Nl.¬ ExI (P ∷ cs) q
               → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
               → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant q ≡ instant yE → instant yE ≡ cascade tm ev′ l′
               → Nl.¬ Nl.¬ Before n q yE
  branch-first {br = outerB} mq nx J wt aE iq iE κ =
    OS.split (mq′ mq) |>′ λ (_ , ex , y , eq , σy , _) →
      outer-branch-first eq mq (subst (λ w → σ₁ y (out w)) (open-mark {A} {B} (tg-inj ex) (λ ())) σy) nx J wt aE iq iE κ
  branch-first {br = laneB} mq nx J wt aE iq iE κ =
    LS.split (mq′ mq) |>′ λ (_ , ex , y , eq , σy , _) →
      lane-branch-first eq mq (subst (λ w → σ₃ y (out w)) (tg-inj ex) σy) nx J wt aE iq iE κ
  branch-first {br = closeB} mq _ _ _ _ _ _ _ with close-sent mq
  ... | _ , _ , σy , _ = ⊥-elim (closing-mark (close-marks σy) (λ ()) (λ ()))

  lane-branch-first {y = y} {n} refl mq σy nx J wt {yE} aE iq iE κ =
    real-first σy (λ e → nx (exI-ext [ sub LS.J ] (ex-σ₃ e))) J wt aE iy iE
      [ (λ (w , σw , wy , wE) → lift-l mq σw (mono-l σw σy wy) J aE wE κ) , burst ]′
    where
      Q = y ⊕ [ sub LS.J ]
      iy : instant y ≡ instant yE
      iy = trans (sym (instant-⊕ y [ sub LS.J ])) iq
      burst : (Σ Pos λ v → Σ A λ a → Σ Pos λ k → σ₁ v (out (instEmit (value a) k)) × v ≼ y × instant v ≡ instant y) → ⊥
      burst (v , a , k , σv , vy , iv) =
        opens₁ (proj₁ σv) c-value (λ e → nx (exI-at {y = Q} {v} iQv (ex-trig e))) λ (w₁ , tw₁ , w₁v , iw₁) →
          trig-first (σw₁ tw₁ w₁v) (λ e → nx (exI-at {y = Q} {w₁} (trans iQv (sym iw₁)) (ex-σ₁ e))) J wt aE
            (trans iw₁ (trans iv iy)) iE λ (w , σw , ww₁ , wE , _) →
          lift-o mq σw (ord σw (σw₁ tw₁ w₁v) ww₁ w₁v) J aE wE κ
        where
          iQv : instant Q ≡ instant v
          iQv = trans (instant-⊕ y [ sub LS.J ]) (sym iv)
          nn : nameOf v ≡ n
          nn = trans (cong nm (root-inst {v} {Q} (sym iQv))) (sym (named mq))
          σw₁ : ∀ {w₁} → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) w₁ (out (instEmit (mark begin) (nameOf v))) → w₁ ≺ v
              → σ₁ w₁ (out (instEmit (mark begin) n))
          σw₁ {w₁} tw₁ w₁v = subst (λ z → σ₁ w₁ (out (instEmit (mark begin) z))) nn
                               (tw₁ , λ {c₁} ce → ≺→≼ {w₁} {c₁} (≺-≼-≺ {w₁} {v} {c₁} w₁v (proj₂ σv ce)))
          ord : ∀ {w w₁} → σ₁ w (out (instEmit (mark begin) n)) → σ₁ w₁ (out (instEmit (mark begin) n)) → w ≼ w₁ → w₁ ≺ v
              → (w ⊕ [ sub OS.J ]) ≼ Q
          ord {w} {w₁} σw _ ww₁ w₁v =
            let wv = [ (λ lt → ≺-trans {w} {w₁} {v} lt w₁v) , (λ eq → subst (_≺ v) (sym eq) w₁v) ]′ (≼-split {w} {w₁} ww₁)
            in ≺→≼ {w ⊕ [ sub OS.J ]} {Q}
                 (≺-≼-≺ {w ⊕ [ sub OS.J ]} {v} {Q} (past-sub (⊑-snoc⁺ w) (≺→≼ {w} {v} wv) (apart₁ σw σv wv))
                   (≼-trans {v} {y} {Q} vy (⊑-≼ (⊑-snoc⁺ y))))

  -- Two rows of the scan's source lie apart.
  m-apart : ∀ {q′ q a a′} → M q′ (out a′) → M q (out a) → q′ ≺ q → Nl.¬ q′ ⊑ q
  m-apart {q′} mq′ mq lt ([] , refl) = ≺-irrefl {q′} (subst (q′ ≺_) (⊕-identityʳ q′) lt)
  m-apart mq′ mq lt (_ ∷ _ , refl) = InvAt.flat I-M mq′ mq

  open Reached (ev m src env′) P I-M using (reach)

  -- A begin the scan reads is sent, unless it is spent at the name.
  begun-out : ∀ br n (st : Flat Pos) → (n ≡ Flat.at st × Flat.spent st ≡ true) ⊎ (proj₂ (begun {B} br n st) ≡ instEmit (mark begin) n ∷ [])
  begun-out br n st with does (n ≟ᵖ Flat.at st) ∧ Flat.spent st in e
  ... | false = inj₂ refl
  ... | true with n ≟ᵖ Flat.at st
  ...   | yes eq = inj₁ (eq , e)
  ...   | no _ with e
  ...     | ()

  -- A row laid out under a run of the source lies before what follows it.
  laid-before : ∀ {rx₁ q x w v} → Met M (rx₁ ++ (q , out x) ∷ []) → (w , out v) ∈ outRows op init rx₁ → M q (out x) → w ≺ q
  laid-before {rx₁} {q} {w = w} mt wi mq with laid-in op init rx₁ wi
  ... | laid r₁ {q₁} r₂ refl _ =
    Equivalence.from T-≡ (<ᵖ-apart q₁ q (ix 1 ∷ _ ∷ []) (Equivalence.to T-≡ lt) (λ ys eq → m-apart mq₁ mq lt (ys , eq)))
    where
      i₁ = ∈-++⁺ʳ r₁ (here refl)
      lt = run-before (r₁ ++ (q₁ , _) ∷ r₂) mt i₁
      mq₁ = proj₁ (run-row∈ mt (∈-++⁺ˡ i₁))

  snoc-nil : ∀ {X : Set} (r : List X) {x} → r ++ x ∷ [] ≡ [] → ⊥
  snoc-nil []      ()
  snoc-nil (_ ∷ _) ()

  -- THE SCAN SENDS A BRANCH'S BEGIN BELOW IT, OR SENT ONE OF ITS NAME
  -- BEFORE IT: it ignores a begin only of the instant it is spent at.
  comb-react : ∀ {q br n} → Nl.¬ n ≡ root → M q (out (just (inj₁ (br , instEmit (mark begin) n))))
             → Nl.¬ Nl.¬ Σ Pos λ w → scanned w (out (instEmit (mark begin) n)) × (q ⊑ w ⊎ w ≺ q)
  comb-react {q} {br} {n} nr mq k = reach mq tt λ (rx₁ , mt) →
    let st = proj₁ (past op init rx₁)
        rows = trans (outRows-++ op init rx₁ ((q , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ []) (noend rx₁ mt))
                     (cong (outRows op init rx₁ ++_) (++-identityʳ (lay q 0 (proj₂ (begun {B} br n st)))))
        sh = λ {w} {v} (i : (w , out v) ∈ outRows op init rx₁ ++ lay q 0 (proj₂ (begun {B} br n st))) →
               proj₁ (run-row∈ (comb-in m op src env′ P g₃ ok₃ mt) (subst ((w , out v) ∈_) (sym rows) i))
    in [ (λ (eq , _) → [ (λ ar → nr (trans eq ar))
                         , (λ (w , wi) → k (w , subst (λ n′ → scanned w (out (instEmit (mark begin) n′))) (sym eq) (sh (∈-++⁺ˡ wi))
                                           , inj₂ (laid-before mt wi mq)))
                         ]′ (at-sent op init rx₁))
       , (λ eo → k (q ⊕ (ix 1 ∷ ix 0 ∷ []) , sh (∈-++⁺ʳ (outRows op init rx₁) (subst (λ zs → (q ⊕ (ix 1 ∷ ix 0 ∷ []) , out (instEmit (mark begin) n)) ∈ lay q 0 zs) (sym eo) (here refl)))
                  , inj₁ (ix 1 ∷ ix 0 ∷ [] , refl)))
       ]′ (begun-out br n st)
    where
      noend : ∀ rx₁ → Met M (rx₁ ++ (q , out (just (inj₁ (br , instEmit (mark begin) n)))) ∷ []) → ∀ {c} → (c , end) ∈ rx₁ → ⊥
      noend rx₁ mt i with ∈-∃++ i
      ... | r₁ , r₂ , refl = snoc-nil r₂ (end-last I-M r₁ (subst (Met M) (++-assoc r₁ (_ ∷ r₂) _) mt))

  first : FirstBegun eh scanned P
  first {b} {n} x nx J wt {yE} aE ib iE κ = go (begin-src x)
    where
      go : Σ Pos (λ q → Σ Branch λ br → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) × q ⊑ b) → ⊥
      go (q , br , mq , qb) =
        branch-first mq (λ e → nx (exI-at {y = b} {q} (instant-⊑ qb) e)) J wt aE (trans (sym (instant-⊑ qb)) ib) iE λ (q′ , br′ , mq′ , q′q , q′E) →
        comb-react nr mq′ λ (w , sw , wq′) → pick q′q q′E mq′ sw wq′
        where
          nr : Nl.¬ n ≡ root
          nr e = frame-not (trans (cong instant (trans (sym e) (trans (named mq) (sym (nameOf-rl qb))))) (trans (name-inst b) (trans ib iE)))

          pick : ∀ {q′ br′ w} → q′ ≼ q → q′ ≺ yE → M q′ (out (just (inj₁ (br′ , instEmit (mark begin) n))))
               → scanned w (out (instEmit (mark begin) n)) → q′ ⊑ w ⊎ w ≺ q′ → ⊥
          pick {q′} {w = w} q′q q′E mq′ sw (inj₂ wq) =
            κ (w , sw , ≺→≼ {w} {b} (≺-≼-≺ {w} {q′} {b} wq (≼-trans {q′} {q} {b} q′q (⊑-≼ qb))) , ≺-trans {w} {q′} {yE} wq q′E , begin-inst sw x)
          pick {q′} {w = w} q′q q′E mq′ sw (inj₁ q′w) with ≼-split {q′} {q} q′q
          ... | inj₂ refl = κ (b , x , ≼-refl {b} , past-sub qb (≺→≼ {q} {yE} q′E) (off-M mq (ann-hot-vis eh J (Opened.ann aE) (Opened.vis aE))) , refl)
          ... | inj₁ lt   =
            κ ( w , sw , ≺→≼ {w} {b} (≺-≼-≺ {w} {q} {b} (past-sub q′w (≺→≼ {q′} {q} lt) (m-apart mq′ mq lt)) (⊑-≼ qb))
              , past-sub q′w (≺→≼ {q′} {yE} q′E) (off-M mq′ (ann-hot-vis eh J (Opened.ann aE) (Opened.vis aE))) , begin-inst sw x )

first-comb : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
             (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
           → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
           → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
           → let open FlatHots m ρ op f s env p in
             Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs)
           → FirstBegun eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ]) → Placed (Fresh eh) σ₁
           → Lawful σ₁ → Lawful σ₂ → Lawful σ₃ → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
           → Ok (Hots env′) P → Early P
           → FirstBegun eh scanned P
first-comb m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ =
  CombBegun.first m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃

-- THE SCAN BEGINS NO INSTANT UNDER A LISTED POSITION: its begins are its
-- branches', an outer begin a trigger row's, a lane's begin its inner
-- program's, below a value past the subscription.
unlisted-comb : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
                (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
              → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
              → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
              → let open FlatHots m ρ op f s env p in
                Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs)
              → UnlistedAt eh (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) (c ⊕ [ ix 1 ]) → Placed (Fresh eh) σ₁
              → Lawful σ₁ → Lawful σ₂ → Lawful σ₃ → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
              → Ok (Hots env′) P → Early P
              → UnlistedAt eh scanned P
unlisted-comb m ρ op f s env cs gd eh hf p ok fr ep H₁ U₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ =
  CombLate.unlisted m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ U₁
