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
open import Data.Empty using (⊥)
open import Data.Bool using (true; false; _∧_)
open import Relation.Nullary using (does; yes; no)
open import Data.Bool.Properties using (T-≡)
open import Function using (Equivalence)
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
open import simultaneous.FlatLanes using (end-last; bump-at)
open import simultaneous.ScanAbove using (at-same; unpark-keeps; Keeps)
open import simultaneous.TimerFirst using (name-inst)
open import simultaneous.InstEmit using (value; stop; over; outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed)
open import Data.Nat using (suc)
open import Data.List.Relation.Unary.Any using (there)

open import Tree using (Obs; FlatOp; connect)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; instant; cascade; fired; _▸_; frame)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; Proper; DenEnv; ⟦_⟧; approx; module Connecting; out; end; skip; pin; _≺_; _≼_)
open import denotation.Laws using (good-cons; inv-⟦⟧; inv-approx)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvD; _∪ʰ_; ok-step; W; InvAt; _⊑_; ⊑-inside; ⊑-trans; ⊑-snoc⁺; ⊑-≼; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≺→≼; ≺-trans; ≺-≼-≺; ≼-trans; ≼-split; ≼-refl; ≺-irrefl)
open import denotation.Laws.Truth using (instant-⊑)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.SObs using (Branch)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.Horizon using (past-sub)
open import Data.Unit using (tt)
open import simultaneous.HeldComb using (ev)
open import simultaneous.HeldConnect using (early-inst; module ConnRun; rootOf-ext)
open import simultaneous.FlatPlaced using (module ScanSent; comb-view)
open import simultaneous.FlatSim using (routed)
open import simultaneous.TimerFirst using (name-eq)
open import simultaneous.HeldRead using (nameOf-rl)
open import simultaneous.HeldBase using (EnvHeld; Fresh; FirstBegun; exI-at; IH; module FlatHots; shows-ev; Bound; Ann; Rows; Outside;
  ann-hot-end)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; annotate; begun; react; onMark; anew; setAt; Out)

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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (I-M; named; g₃)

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
