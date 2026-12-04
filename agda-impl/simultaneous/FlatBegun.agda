{-# OPTIONS --guardedness #-}

-- A FLATMAP KEEPS ITS BEGINS AHEAD OF A BINDER TIMER'S END: its rows are
-- its scan's, read past the four connects that share its outer
-- (`begun-conn`), and the scan's carried row of a binder timer's instant
-- follows a begin it sent before the binder's end (`begun-comb`).
module simultaneous.FlatBegun where

open import Data.List using (List; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
import Relation.Nullary as Nl
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; instant; cascade; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting; out; end; _≺_)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step; W; InvAt; _⊑_; ⊑-inside)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; Carried; nameOf)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (Branch)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.Horizon using (past-sub)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import simultaneous.LaneLocal using (inv-ev)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Unit using (tt)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst; module ConnRun; rootOf-ext)
open import simultaneous.HeldBase using (EnvHeld; Fresh; Begun; IH; module FlatHots; carried-vis; shows-ev; Bound; Ann; Rows; Outside)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; annotate)

-- A connect's body is exempt in the instants the connect is.
body-exI : ∀ p {cs y} → ExI ((p ⊕ [ ix 0 ]) ∷ cs) y → ExI (p ∷ cs) y
body-exI p (atI r)   = atI (trans r (rootOf-ext p [ ix 0 ]))
body-exI p (pastI e) = pastI e

-- A CONNECT THAT BINDS NO BINDER KEEPS ITS BODY'S BEGINS: its carried rows
-- are its body's, and a body row before a visible one is the connect's.
begun-conn : ∀ m {Γ Δ′ Δ X B} {ρ : ∀ {Y} → Y ∈ L.map AIE Γ → Y ∈ Δ′} {env′ : DenEnv Δ′} {cs} (eh : EnvHeld ρ env′ cs)
             (A′ : Obs Timeline Δ X) (B′ : Obs Timeline (X ∷ Δ) (IE B)) (env : DenEnv Δ) → GoodEnv env
           → ∀ p → Ok (Hots env) p → Early p
           → (Lawful (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ])))
              → Ok (Hots env ∪ʰ Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) (p ⊕ [ ix 0 ]) → Early (p ⊕ [ ix 0 ])
              → Begun eh (enter (ev m B′ (hot (Proper (enter (ev m A′ env) (p ⊕ [ ix 1 ]))) ∷ env)) (p ⊕ [ ix 0 ])) (p ⊕ [ ix 0 ]))
           → Begun eh (enter (ev m (connect A′ B′) env) p) p
begun-conn nothing eh A′ B′ env g p ok ep k (Connecting.body xb , rr) c nx J wt aE iy iE κ =
  k L ok′ (early-inst [ ix 0 ] ep) xb c (λ e → nx (body-exI p e)) J wt aE iy iE
    λ (w , xw , wy , wE , iw) → κ (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) (carried-vis c) xw wy , wy , wE , iw)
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
begun-conn (just n) eh A′ B′ env g p ok ep k (Connecting.body xb , rr) c nx J wt aE iy iE κ =
  k L ok′ (early-inst [ ix 0 ] ep) xb c (λ e → nx (body-exI p e)) J wt aE iy iE
    λ (w , xw , wy , wE , iw) → κ (w , ConnRun.lift S F Is IF p ok sh (Connecting.body xb , rr) (carried-vis c) xw wy , wy , wE , iw)
  where
    S = approx n A′ env
    F : _ → _
    F h = approx n B′ (h ∷ env)
    Is = inv-approx n A′ env g
    IF : ∀ {t} → Lawful t → InvD (Hots env ∪ʰ t) (F (hot t))
    IF L′ = inv-approx n B′ (hot _ ∷ env) (good-cons L′ g)
    L = src-lawful {s = S} {F = F} Is IF p ok
    ok′ = body-ok {s = S} {F = F} Is IF p ok
    sh = shows-ev (just n) A′ env g (p ⊕ [ ix 1 ]) (ok-step p ok)
begun-conn nothing  eh A′ B′ env g p ok ep k (Connecting.burst _ _ , _) ()
begun-conn nothing  eh A′ B′ env g p ok ep k (Connecting.echo _ _ _ _ , _) ()
begun-conn nothing  eh A′ B′ env g p ok ep k (Connecting.kept _ _ _ _ , _) ()
begun-conn (just n) eh A′ B′ env g p ok ep k (Connecting.burst _ _ , _) ()
begun-conn (just n) eh A′ B′ env g p ok ep k (Connecting.echo _ _ _ _ , _) ()
begun-conn (just n) eh A′ B′ env g p ok ep k (Connecting.kept _ _ _ _ , _) ()

------------------------------------------------------------------------
-- The scan

module CombBegun (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M)

  postulate
    -- A CARRIED ROW OF THE SCAN IN A BINDER TIMER'S INSTANT, outside the
    -- exempt instants, FOLLOWS A BRANCH'S BEGIN OF IT BEFORE THE BINDER'S
    -- END: a lane subscribed before the instant began it before the end
    -- (`IH.begun`), and so did the outer for a lane it subscribed in the
    -- instant, for its own rows and for the closer's.
    m-begun : ∀ {y e} → scanned y e → Carried e → Nl.¬ ExI (P ∷ cs) y
            → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
            → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant y ≡ instant yE → instant yE ≡ cascade tm ev′ l′
            → Nl.¬ Nl.¬ Σ Pos λ q → Σ Branch λ b → M q (out (just (inj₁ (b , instEmit (mark begin) (nameOf y))))) × q ≺ yE × q ≺ y × Nl.¬ q ⊑ y

    -- THE SCAN SENDS A BRANCH'S BEGIN, OR HAS SENT ONE OF ITS INSTANT, when
    -- it goes on to carry a row of that instant outside the exempt ones:
    -- it ignores a begin only past its over of that instant, after which
    -- its count of it stays empty.
    comb-forward : ∀ {q b n y e} → M q (out (just (inj₁ (b , instEmit (mark begin) n)))) → scanned y e → Carried e → Nl.¬ ExI (P ∷ cs) y
                 → nameOf y ≡ n → q ≺ y → Nl.¬ q ⊑ y
                 → Nl.¬ Nl.¬ Σ Pos λ w → scanned w (out (instEmit (mark begin) n)) × (w ≺ q ⊎ q ⊑ w) × instant w ≡ instant y

  -- A binder's end is a hot row: its hot is read past it.
  end-hot : ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Hots env yE
  end-hot J aE =
    hots-at env (ρ (∈-map⁺ AIE J)) (Bound.is b) (aE , λ ce cq → pinby-vis tt (InvAt.quiet IA ce aE cq))
    where
      b  = EnvHeld.bound eh J
      IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

  -- A binder's end lies under no row of the scan's source.
  off-M : ∀ {q a} → M q (out a) → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ q ⊑ yE
  off-M xq J aE qE = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (end-hot J aE))))) (InvAt.world I-M xq) (⊑-inside qE)

  begun : Begun eh scanned P
  begun {y} x c nx J wt {yE} aE iy iE κ =
    m-begun x c nx J wt aE iy iE λ (q , b , mq , qE , qy , nqy) →
      comb-forward mq x c nx refl qy nqy λ (w , sw , wq , iw) →
        κ (w , sw , [ (λ lt → ≺-trans {w} {q} {y} lt qy) , (λ qw → past-sub qw (≺→≼ {q} {y} qy) nqy) ]′ wq
             , [ (λ lt → ≺-trans {w} {q} {yE} lt qE) , (λ qw → past-sub qw (≺→≼ {q} {yE} qE) (off-M mq J aE)) ]′ wq , iw)

begun-comb : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
             (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
           → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
           → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
           → let open FlatHots m ρ op f s env p in
             Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) → Placed (Fresh eh) σ₁
           → Lawful σ₁ → Lawful σ₂ → Lawful σ₃ → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
           → Ok (Hots env′) P → Early P
           → Begun eh scanned P
begun-comb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ =
  CombBegun.begun m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
