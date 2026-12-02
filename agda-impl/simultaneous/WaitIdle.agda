{-# OPTIONS --guardedness #-}

-- THE SCAN'S COUNTERS AT A WAIT ON ITS SOURCE (`CombWait`): where every
-- row of the source past a run lies past a wait with few rows of the
-- source and of the real flatMap before it, each counter is of the
-- wait's instant, or none; so is their sum, the routes the scan counts.
-- `flat-current` is the case of a wait at the source's next row.
module simultaneous.WaitIdle where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; DenEnv; Ev; out; end; skip; pin; Few; _≼_; _≺_)
open import denotation.Read using (After; Visible; cursor; Run; _∷_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; ⊑-≼)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-irrefl; ≼-≺-≺; ≺→≼)
open import simultaneous.SObs using (lone; module Elaborate; Flat)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; cnt)
open import simultaneous.HeldComb using (ev; outRows; init; past; inv-past; inv-at; exact-past; lay; laid-in; laid; ended)
open import simultaneous.FlatSim using (NoCB; tot)
open import simultaneous.Layers using (run-tail; run-after; run-has; cursor-in; cursor-++) renaming (run-row to run-row∈)
open import simultaneous.HeldLim using (run-below)
open import simultaneous.Project using (run-prefix)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldReal using (module CombReal)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Input; Out; react)

-- A RUN OF THE SOURCE WITH NO END LAYS OUT THE REST from where it stands.
outRows-++ : ∀ {B} op (o : Out B) rx zs → (∀ {c} → (c , end) ∈ rx → ⊥)
           → outRows op o (rx ++ zs) ≡ outRows op o rx ++ outRows op (past op o rx) zs
outRows-++ op o []                 zs ne = refl
outRows-++ op o ((q , out x) ∷ rx) zs ne =
  trans (cong (lay q 0 (proj₂ (react op o x)) ++_) (outRows-++ op (react op o x) rx zs (λ i → ne (there i))))
        (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) _))
outRows-++ op o ((q , end) ∷ rx)   zs ne = ⊥-elim (ne (here refl))
outRows-++ op o ((q , skip) ∷ rx)  zs ne = outRows-++ op o rx zs (λ i → ne (there i))
outRows-++ op o ((q , pin _) ∷ rx) zs ne = outRows-++ op o rx zs (λ i → ne (there i))

-- Where a nonempty list stands: one of its rows.
last-in : ∀ {X : Set} c (x : Pos × Ev X) xs → Σ Pos λ z → cursor c (x ∷ xs) ≡ just z × Σ (Ev X) λ e → (z , e) ∈ x ∷ xs
last-in c (q , e) []       = q , refl , e , here refl
last-in c (q , e) (x ∷ xs) = let (z , eq , e′ , i) = last-in (just q) x xs in z , eq , e′ , there i

-- A RUN CUT WHERE IT REACHES A POSITION: the rows before it, then the
-- rest, which starts at or past it.
split-at : ∀ {X : Set} (w : Pos) (rx : List (Pos × Ev X)) → Σ _ λ rx′ → Σ _ λ tl → rx ≡ rx′ ++ tl
         × (∀ {k e} → (k , e) ∈ rx′ → k ≺ w) × (tl ≡ [] ⊎ Σ Pos λ k → Σ (Ev X) λ e → Σ _ λ tl′ → tl ≡ (k , e) ∷ tl′ × w ≼ k)
split-at w [] = [] , [] , refl , (λ ()) , inj₁ refl
split-at w ((k , e) ∷ rx) with ≼-or-≻ w k
... | inj₁ wk = [] , (k , e) ∷ rx , refl , (λ ()) , inj₂ (k , e , rx , refl , wk)
... | inj₂ kw with split-at w rx
...   | rx′ , tl , refl , bl , hd = (k , e) ∷ rx′ , tl , refl , (λ { (here refl) → kw ; (there i) → bl i }) , hd

-- Rows all before a position stand before it.
below-aft : ∀ {X : Set} {w} (xs : List (Pos × Ev X)) → (∀ {k e} → (k , e) ∈ xs → k ≺ w) → After (cursor nothing xs) w
below-aft []       _  = tt
below-aft {w = w} (x ∷ xs) bl with last-in nothing x xs
... | z , cz , _ , zi = subst (λ c → After c w) (sym cz) (bl zi)

-- Past a run's rows, a rest that starts at or past a position lies there.
tail-past : ∀ {X : Set} {t : EmissionSet X} {c w} rx′ {tl} → Run t c (rx′ ++ tl)
          → (tl ≡ [] ⊎ Σ Pos λ k → Σ (Ev X) λ e → Σ _ λ tl′ → tl ≡ (k , e) ∷ tl′ × w ≼ k)
          → ∀ {k e} → (k , e) ∈ tl → w ≼ k
tail-past rx′ r (inj₁ refl) ()
tail-past rx′ r (inj₂ (k₀ , e₀ , tl′ , refl , wk₀)) (here refl) = wk₀
tail-past {w = w} rx′ r (inj₂ (k₀ , e₀ , tl′ , refl , wk₀)) {k} (there i) with run-tail rx′ r
... | _ ∷ rn = ≺→≼ {w} {k} (≼-≺-≺ {w} {k₀} {k} wk₀ (run-after rn i))

module CombWait (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (m-rows; I-M)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (no-cb; sum-current)

  St : List (Pos × Ev (Maybe (Input B))) → Flat Pos
  St rx = proj₁ (past op init rx)

  -- A run of the source with no end, and a wait past it: every row of the
  -- source past the run lies past the wait, which few rows of the source
  -- and of the real flatMap precede.
  record Wait (rx : List (Pos × Ev (Maybe (Input B)))) (w : Pos) : Set where
    field
      met   : Met M rx
      noend : ∀ {c} → (c , end) ∈ rx → ⊥
      fewR  : Few R w
      fewM  : Few M w
      aftS  : After (cursor nothing (outRows op init rx)) w
      aftM  : After (cursor nothing rx) w
      later : ∀ {q e} → M q e → Visible e → After (cursor nothing rx) q → w ≼ q

  postulate
    -- THE OUTER'S COUNTER IS OF THE WAIT'S INSTANT, OR NONE.
    -- DEAD ROUTE: through `flat-current` at the source's next visible row
    --   past the wait, named for the wait by the begin the count rose at.
    --   Few rows of the real flatMap before the wait say nothing of the rows
    --   between the wait and that row, where a lane may loop silently
    --   without end, so `flat-current`'s premise is not had there.
    outer-wait : ∀ rx {w} → Wait rx w → Flat.outer (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w

    -- THE LANES' COUNTER IS OF THE WAIT'S INSTANT, OR NONE.
    lanes-wait : ∀ rx {w} → Wait rx w → Flat.lanes (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w

    -- THE ROUTES HELD ARE OF THE WAIT'S INSTANT, OR NONE.
    held-wait : ∀ rx {w} → Wait rx w → Flat.held (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w

    -- THE ROUTES PARKED ARE OF THE WAIT'S INSTANT, OR NONE.
    parked-wait : ∀ rx {w} → Wait rx w → Flat.parked (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w

  flat-wait : ∀ rx {w} → Wait rx w → tot (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w
  flat-wait rx W = sum-current (Flat.outer (St rx)) (Flat.lanes (St rx)) (Flat.held (St rx)) (Flat.parked (St rx))
    (outer-wait rx W) (lanes-wait rx W) (held-wait rx W) (parked-wait rx W)

  -- No row the source meets is a closer's begin.
  met-nocb : ∀ {rx} → Met M rx → ∀ r₁ {q x} r₂ → rx ≡ r₁ ++ (q , out x) ∷ r₂ → NoCB x
  met-nocb mx r₁ r₂ refl refl = let (mq , vq) = run-row∈ mx (∈-++⁺ʳ r₁ (here refl)) in no-cb (m-rows mq vq)

  -- THE SCAN'S COUNT IS IDLE AT A WAIT ON ITS SOURCE, past which the run
  -- has met rows the source's past already laid out.
  idle-wait : ∀ rx {w} → Wait rx w → proj₂ (cnt (outRows op init rx)) ≡ 0 ⊎ proj₁ (cnt (outRows op init rx)) ≡ nameOf w
  idle-wait rx W with flat-wait rx W
  ... | inj₁ z = inj₁ (trans (exact-past op rx (met-nocb (Wait.met W))) z)
  ... | inj₂ a = inj₂ (trans (inv-at (inv-past op rx)) a)

  -- THE SCAN'S COUNT IS IDLE AT A WAIT ON ITS SOURCE: the run's rows at or
  -- past the wait lay out nothing, the scan standing before it, so the
  -- run cut at the wait leaves the same count.
  src-idle : ∀ rx → Met M rx → (∀ {c} → (c , end) ∈ rx → ⊥) → ∀ {w} → Few R w → Few M w
           → After (cursor nothing (outRows op init rx)) w
           → (∀ {q e} → M q e → Visible e → After (cursor nothing rx) q → w ≼ q)
           → proj₂ (cnt (outRows op init rx)) ≡ 0 ⊎ proj₁ (cnt (outRows op init rx)) ≡ nameOf w
  src-idle rx mx ne {w} fR fM aw lw with split-at w rx
  ... | rx′ , tl , refl , bl , hd = subst (λ r → proj₂ (cnt r) ≡ 0 ⊎ proj₁ (cnt r) ≡ nameOf w) rows≡ (idle-wait rx′ W′)
    where
      mx′ : Met M rx′
      mx′ = run-prefix rx′ mx

      ne′ : ∀ {c} → (c , end) ∈ rx′ → ⊥
      ne′ i = ne (∈-++⁺ˡ i)

      -- Every row of the rest lies at or past the wait.
      tl-past : ∀ {k e} → (k , e) ∈ tl → w ≼ k
      tl-past = tail-past rx′ mx hd

      -- What the rest lays out lies under its rows: past the scan's cursor.
      quiet : outRows op (past op init rx′) tl ≡ []
      quiet with outRows op (past op init rx′) tl in eq
      ... | [] = refl
      ... | x ∷ xs with last-in (cursor nothing (outRows op init rx′)) x xs
      ...   | z , cz , e , zi = ⊥-elim (z≺ (subst (λ c → After c w) (trans (cursor-++ nothing (outRows op init rx′) _) (trans (cong (cursor _) eq) cz))
                                         (subst (λ r → After (cursor nothing r) w) (outRows-++ op init rx′ tl ne′) aw)))
        where
          z≺ : z ≺ w → ⊥
          z≺ zw with laid-in op (past op init rx′) tl (subst ((z , e) ∈_) (sym eq) zi)
          ... | laid tl₁ {q} tl₂ {j} refl _ = tl-past (∈-++⁺ʳ tl₁ (here refl)) (≼-≺-≺ {q} {q ⊕ (ix 1 ∷ ix j ∷ [])} {w} (⊑-≼ {q} {q ⊕ (ix 1 ∷ ix j ∷ [])} (ix 1 ∷ ix j ∷ [] , refl)) zw)
          ... | ended tl₁ tl₂ refl = ne (∈-++⁺ʳ rx′ (∈-++⁺ʳ tl₁ (here refl)))

      rows≡ : outRows op init rx′ ≡ outRows op init (rx′ ++ tl)
      rows≡ = sym (trans (outRows-++ op init rx′ tl ne′) (trans (cong (outRows op init rx′ ++_) quiet) (++-identityʳ _)))

      aM : After (cursor nothing rx′) w
      aM = below-aft rx′ bl

      -- A row the source meets past the cut is the rest's, or past the run.
      later′ : ∀ {q e} → M q e → Visible e → After (cursor nothing rx′) q → w ≼ q
      later′ {q} {e} mq vq aq with cursor nothing (rx′ ++ tl) in ec
      ... | nothing = lw mq vq tt
      ... | just ℓ with ≼-or-≻ q ℓ
      ...   | inj₂ ℓq = lw mq vq ℓq
      ...   | inj₁ qℓ with cursor-in nothing (rx′ ++ tl) ec
      ...     | inj₁ ()
      ...     | inj₂ (_ , ℓ∈) with ∈-++⁻ rx′ (run-has (InvAt.func I-M) mx mq vq tt qℓ ℓ∈)
      ...       | inj₁ i′ = ⊥-elim (≺-irrefl {q} (run-below mx′ aq i′))
      ...       | inj₂ i′ = tl-past i′

      W′ : Wait rx′ w
      W′ = record { met = mx′ ; noend = ne′ ; fewR = fR ; fewM = fM
                  ; aftS = subst (λ r → After (cursor nothing r) w) (sym rows≡) aw ; aftM = aM ; later = later′ }
