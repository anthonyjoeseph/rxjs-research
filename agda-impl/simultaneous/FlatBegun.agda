{-# OPTIONS --guardedness #-}

-- A FLATMAP KEEPS ITS FIRST BEGIN AHEAD OF A BINDER TIMER'S END: its
-- rows are its scan's, read past the four connects that share its outer
-- (`first-conn`), and each begin the scan sends of a binder timer's
-- instant follows one it sent before the binder's end (`first-comb`).
module simultaneous.FlatBegun where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
import Relation.Nullary as Nl
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)
open import Data.Empty using (⊥)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; instant; cascade; fired; _▸_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting; out; end; _≺_; _≼_)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step; W; InvAt; _⊑_; ⊑-inside; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-≼-≺; ≼-trans; ≼-split; ≼-refl; ≺-irrefl)
open import denotation.Laws.Truth using (instant-⊑)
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
open import simultaneous.FlatPlaced using (module ScanSent; comb-view)
open import simultaneous.FlatSim using (routed)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; exI-at; IH; module FlatHots; carried-vis; shows-ev; Bound; Ann; Rows; Outside; ann-hot-end)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; annotate)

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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; named)

  -- A BEGIN OF THE SCAN IS ONE A BRANCH'S BEGIN SENT, one lane below it.
  begin-src : ∀ {b n} → scanned b (out (instEmit (mark begin) n))
            → Σ Pos λ q → Σ Branch λ br → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) × q ⊑ b
  begin-src x with ScanSent.sent-at op (ev m src env′) P (comb-view m op tk env′ P x)
  ... | q , _ , mq , routed _ refl , j , refl = q , _ , mq , ⊑-trans (⊑-snoc⁺ q) (⊑-snoc⁺ (q ⊕ [ ix 1 ]))

  -- Two begins of the scan of one name lie in one instant.
  begin-inst : ∀ {w b n} → scanned w (out (instEmit (mark begin) n)) → scanned b (out (instEmit (mark begin) n)) → instant w ≡ instant b
  begin-inst {w} {b} xw xb =
    let (qw , _ , mw , qww) = begin-src xw
        (qb , _ , mb , qbb) = begin-src xb
    in name-eq {w} {b} (trans (nameOf-rl qww) (trans (sym (named mw)) (trans (named mb) (sym (nameOf-rl qbb)))))

  -- A binder's end lies under no row of the scan's source.
  off-M : ∀ {q a} → M q (out a) → ∀ {Y} (J : Y ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → Nl.¬ q ⊑ yE
  off-M xq J aE qE = proj₂ ok₃ (inj₂ (inj₂ (inj₂ (inj₂ (ann-hot-end eh J aE))))) (InvAt.world I-M xq) (⊑-inside qE)

  postulate
    -- A BRANCH'S BEGIN OF A BINDER TIMER'S INSTANT, outside the exempt
    -- instants, HAS A BRANCH'S BEGIN OF ITS NAME AT OR BEFORE IT, BEFORE
    -- THE BINDER'S END: a lane subscribed before the instant began it
    -- before the end (`IH.first`), and so did the outer, whose value
    -- subscribed a lane in the instant, for its own rows and the closer's.
    branch-first : ∀ {q br n} → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) → Nl.¬ ExI (P ∷ cs) q
                 → ∀ {Y} (J : Y ∈ Γ) {tm ev′ l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev′ ▸ l′)
                 → ∀ {yE} → Ann (EnvHeld.bound eh J) yE end → instant q ≡ instant yE → instant yE ≡ cascade tm ev′ l′
                 → Nl.¬ Nl.¬ Σ Pos λ q′ → Σ Branch λ br′ → M q′ (out (just (inj₁ (br′ , instEmit (mark begin) n)))) × q′ ≼ q × q′ ≺ yE

    -- THE SCAN SENDS A BRANCH'S BEGIN BELOW IT, OR SENT ONE OF ITS NAME
    -- BEFORE IT: it ignores a begin only of the instant it is at, which a
    -- begin it sent set it to.
    comb-react : ∀ {q br n} → M q (out (just (inj₁ (br , instEmit (mark begin) n))))
               → Nl.¬ Nl.¬ Σ Pos λ w → scanned w (out (instEmit (mark begin) n)) × (q ⊑ w ⊎ w ≺ q)

  -- Two rows of the scan's source lie apart.
  m-apart : ∀ {q′ q a a′} → M q′ (out a′) → M q (out a) → q′ ≺ q → Nl.¬ q′ ⊑ q
  m-apart {q′} mq′ mq lt ([] , refl) = ≺-irrefl {q′} (subst (q′ ≺_) (⊕-identityʳ q′) lt)
  m-apart mq′ mq lt (_ ∷ _ , refl) = InvAt.flat I-M mq′ mq

  first : FirstBegun eh scanned P
  first {b} {n} x nx J wt {yE} aE ib iE κ = go (begin-src x)
    where
      go : Σ Pos (λ q → Σ Branch λ br → M q (out (just (inj₁ (br , instEmit (mark begin) n)))) × q ⊑ b) → ⊥
      go (q , br , mq , qb) =
        branch-first mq (λ e → nx (exI-at {y = b} {q} (instant-⊑ qb) e)) J wt aE (trans (sym (instant-⊑ qb)) ib) iE λ (q′ , br′ , mq′ , q′q , q′E) →
        comb-react mq′ λ (w , sw , wq′) → pick q′q q′E mq′ sw wq′
        where
          pick : ∀ {q′ br′ w} → q′ ≼ q → q′ ≺ yE → M q′ (out (just (inj₁ (br′ , instEmit (mark begin) n))))
               → scanned w (out (instEmit (mark begin) n)) → q′ ⊑ w ⊎ w ≺ q′ → ⊥
          pick {q′} {w = w} q′q q′E mq′ sw (inj₂ wq) =
            κ (w , sw , ≺→≼ {w} {b} (≺-≼-≺ {w} {q′} {b} wq (≼-trans {q′} {q} {b} q′q (⊑-≼ qb))) , ≺-trans {w} {q′} {yE} wq q′E , begin-inst sw x)
          pick {q′} {w = w} q′q q′E mq′ sw (inj₁ q′w) with ≼-split {q′} {q} q′q
          ... | inj₂ refl = κ (b , x , ≼-refl {b} , past-sub qb (≺→≼ {q} {yE} q′E) (off-M mq J aE) , refl)
          ... | inj₁ lt   =
            κ ( w , sw , ≺→≼ {w} {b} (≺-≼-≺ {w} {q} {b} (past-sub q′w (≺→≼ {q′} {q} lt) (m-apart mq′ mq lt)) (⊑-≼ qb))
              , past-sub q′w (≺→≼ {q′} {yE} q′E) (off-M mq′ J aE) , begin-inst sw x )

first-comb : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) op (f : A → Obs Timeline Γ B) s
             (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
           → (∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a))
           → ∀ p → Ok (Hots env) p → Fresh eh p → Early p
           → let open FlatHots m ρ op f s env p in
             Held (enter (ev m trig env₀) (c ⊕ [ ix 1 ])) ((c ⊕ [ ix 1 ]) ∷ p ∷ cs) → Placed (Fresh eh) σ₁
           → Lawful σ₁ → Lawful σ₂ → Lawful σ₃ → Ok (Hots (hot σ₁ ∷ env₀)) p₀ → Ok (Hots (hot σ₂ ∷ hot σ₁ ∷ env₀)) p₀₀
           → Ok (Hots env′) P → Early P
           → FirstBegun eh scanned P
first-comb m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ =
  CombBegun.first m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
