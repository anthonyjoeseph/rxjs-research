{-# OPTIONS --guardedness #-}

-- WHERE A ROW OF THE FLATMAP'S SCAN TAKES A BINDER TIMER'S INSTANT FROM:
-- the derivation placing it in its world (`From`) climbs down the scan's
-- subscriptions, the lanes, the closer, the outer, its empty source, to a
-- binder's row.  Each subscription reads no hot of the environment but
-- the binders' (`Reads`), so the climb never leaves the flatMap's own
-- hots for another.  None of those subscriptions takes the instant off
-- its own: their instants are exempt.  None takes it off a timer of its
-- own world: the binder's end row of the instant is a row of a hot that
-- world reads, and no world reaches over one (`Disj`).
module simultaneous.OpenerHot where

import Data.List as L
open import Data.List using (List; []; _∷_; [_])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_; lookup)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp; empty; flatMap)
open import denotation.Position using (Pos; ix; sub; _⊕_; _∙_; cascade; fired; _▸_; instant)
open import denotation.Events using (Timeline)
open import denotation.EmissionSet using (DenEnv; enter; hot; end)
open import denotation.Laws.Truth using (instant-⊕)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Disj; ok-step; Lawful; W; _⊑_; ⊑-inside; InvAt; InvD; _∪ʰ_; inv-widen; ⊑-trans; ⊑-snoc⁺)
open import denotation.Laws.HotInv using (lawful-hot)
open import simultaneous.SObs using (module Elaborate)
open import simultaneous.Routed using (Held; Early; Placed; ExI; atI; pastI; exI-root)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh; Bound; Ann; Outside; module Binds; binder; under-root)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldComb using (ev)
open import simultaneous.WorldInst using (From; from; f-root; f-timer; f-hot; w-map)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldBack using (ann-proper)
open import simultaneous.InvReads using (inv-evʳ; src-reads; extᵛ; elab-reads)
open import denotation.Events using (fresh)
open import denotation.Position using (_≟ᵖ_; root)
open import simultaneous.SObs using (lone)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; closer)


module OpenerHot (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs) (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p) (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (tp : Placed (Fresh eh) (FlatHots.σ₁ m ρ op f s env p)) (L₁ : Lawful (FlatHots.σ₁ m ρ op f s env p)) (L₂ : Lawful (FlatHots.σ₂ m ρ op f s env p)) (L₃ : Lawful (FlatHots.σ₃ m ρ op f s env p)) (ok₁ : Ok (Hots (hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀ m ρ op f s env p)) (ok₂ : Ok (Hots (hot (FlatHots.σ₂ m ρ op f s env p) ∷ hot (FlatHots.σ₁ m ρ op f s env p) ∷ FlatHots.env₀ m ρ op f s env p)) (FlatHots.p₀₀ m ρ op f s env p)) (ok₃ : Ok (Hots (FlatHots.env′ m ρ op f s env p)) (FlatHots.P m ρ op f s env p)) (ep₃ : Early (FlatHots.P m ρ op f s env p)) where
  open FlatHots m ρ op f s env p
  open Binds eh using (BR; BH; bh-env; bind-inv)
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (L₀; cs′; pP; ok₀′)

  -- Fewer hots, the same subscription: still clear of them.
  narrow : ∀ {K H : Pos → Set} → (∀ {h} → K h → H h) → ∀ {q} → Ok H q → Ok K q
  narrow k (r , d) = r , λ hh w i → d (k hh) (w-map k w) i

  -- THE HOTS EACH LEVEL READS: the binders' rows, and the flatMap's own
  -- below it.
  HO : Pos → Set
  HO = BH ∪ʰ σ₀

  K₁ K₂ K₃ : Pos → Set
  K₁ = HO ∪ʰ σ₁
  K₂ = K₁ ∪ʰ σ₂
  K₃ = K₂ ∪ʰ σ₃

  ho-h : ∀ {h} → HO h → Hots env₀ h
  ho-h (inj₁ x) = inj₁ x
  ho-h (inj₂ b) = inj₂ (bh-env b)

  k₁ : ∀ {h} → K₁ h → Hots (hot σ₁ ∷ env₀) h
  k₁ (inj₁ x) = inj₁ x
  k₁ (inj₂ b) = inj₂ (ho-h b)

  k₂ : ∀ {h} → K₂ h → Hots (hot σ₂ ∷ hot σ₁ ∷ env₀) h
  k₂ (inj₁ x) = inj₁ x
  k₂ (inj₂ b) = inj₂ (k₁ b)

  k₃ : ∀ {h} → K₃ h → Hots env′ h
  k₃ (inj₁ x) = inj₁ x
  k₃ (inj₂ b) = inj₂ (k₂ b)

  ok-o : Ok (Hots env₀) (c ⊕ [ ix 1 ])
  ok-o = ok-step c ok₀′

  -- The environment's entries, kept under the binders' rows where read.
  U₀ : ∀ {X} → X ∈ Δ → Set
  U₀ i = InvD BH (lookup env i)

  gᵒ : ∀ {X} (i : X ∈ ⊤ ∷ Δ) → extᵛ U₀ i → InvD HO (lookup env₀ i)
  gᵒ (here refl) _ = lawful-hot {H = BH} L₀
  gᵒ (there i) u   = inv-widen {t = σ₀} {d = lookup env i} u

  g¹ : ∀ {X} (i : X ∈ IE A ∷ ⊤ ∷ Δ) → extᵛ (extᵛ U₀) i → InvD K₁ (lookup (hot σ₁ ∷ env₀) i)
  g¹ (here refl) _ = lawful-hot {H = HO} L₁
  g¹ (there i) u   = inv-widen {t = σ₁} {d = lookup env₀ i} (gᵒ i u)

  g² : ∀ {X} (i : X ∈ IE B ∷ IE A ∷ ⊤ ∷ Δ) → extᵛ (extᵛ (extᵛ U₀)) i → InvD K₂ (lookup (hot σ₂ ∷ hot σ₁ ∷ env₀) i)
  g² (here refl) _ = lawful-hot {H = K₁} L₂
  g² (there i) u   = inv-widen {t = σ₂} {d = lookup (hot σ₁ ∷ env₀) i} (g¹ i u)

  g³ : ∀ {X} (i : X ∈ IE B ∷ IE B ∷ IE A ∷ ⊤ ∷ Δ) → extᵛ (extᵛ (extᵛ (extᵛ U₀))) i → InvD K₃ (lookup env′ i)
  g³ (here refl) _ = lawful-hot {H = K₂} L₃
  g³ (there i) u   = inv-widen {t = σ₃} {d = lookup (hot σ₂ ∷ hot σ₁ ∷ env₀) i} (g² i u)

  -- THE TRIGGER'S WORLD JOINS ONLY THE BINDERS' ROWS.
  empty-reads : ∀ {y e} → enter (ev m (empty {A = ⊤}) env) (p ⊕ [ ix 1 ]) y e → W BH (p ⊕ [ ix 1 ]) y
  empty-reads = InvAt.world (inv-evʳ m (empty {A = ⊤}) env U₀ (λ n → tt) (λ i u → u) (p ⊕ [ ix 1 ]) (narrow bh-env (ok-step p ok)))

  -- THE OUTER'S WORLD JOINS ONLY ITS BINDERS' ROWS, and its trigger's.
  outer-reads : ∀ {y e} → enter (ev m trig env₀) (c ⊕ [ ix 1 ]) y e → W HO (c ⊕ [ ix 1 ]) y
  outer-reads = InvAt.world (inv-evʳ m trig env₀ (extᵛ U₀) (λ n → tt , λ b → src-reads n ρ s U₀ (λ j → bind-inv j) b) gᵒ
                               (c ⊕ [ ix 1 ]) (narrow ho-h ok-o))

  -- What the elaborated flatMap's parts read: the binders, and its own.
  -- (`elab-reads`, read part by part.)
  rd : ∀ n → _
  rd n = proj₂ (elab-reads n ρ (flatMap op f s) U₀ (λ j → bind-inv j))

  -- THE CLOSER'S, the outer's rows and those below.
  closer-reads : ∀ {y e} → enter (ev m closer (hot σ₁ ∷ env₀)) (p₀ ⊕ [ ix 1 ]) y e → W K₁ (p₀ ⊕ [ ix 1 ]) y
  closer-reads = InvAt.world (inv-evʳ m closer (hot σ₁ ∷ env₀) (extᵛ (extᵛ U₀)) (λ n → proj₁ (proj₂ (rd n))) g¹
                                (p₀ ⊕ [ ix 1 ]) (narrow k₁ (ok-step p₀ ok₁)))

  -- THE LANES', the closer's rows and those below.
  real-reads : ∀ {y e} → R y e → W K₂ (p₀₀ ⊕ [ ix 1 ]) y
  real-reads = InvAt.world (inv-evʳ m real (hot σ₂ ∷ hot σ₁ ∷ env₀) (extᵛ (extᵛ (extᵛ U₀)))
                              (λ n → proj₁ (proj₂ (proj₂ (rd n))))
                              g² (p₀₀ ⊕ [ ix 1 ]) (narrow k₂ (ok-step p₀₀ ok₂)))

  -- THE SCAN'S, the lanes' rows and those below.
  scan-reads : ∀ {y e} → M y e → W K₃ P y
  scan-reads = InvAt.world (inv-evʳ m src env′ (extᵛ (extᵛ (extᵛ (extᵛ U₀))))
                              (λ n → proj₁ (proj₂ (proj₂ (proj₂ (rd n)))))
                              g³ P (narrow k₃ ok₃))

  -- Under a binder's row, one step down.
  Under : Pos → Set
  Under y = ¬ ¬ Σ Pos λ h → Σ Pos λ e₂ → BH h × (h ⊕ [ sub e₂ ]) ⊑ y

  -- A binder's row, or under one.
  Climbs : Pos → Set
  Climbs y = ¬ ¬ (BH y ⊎ Σ Pos λ h → Σ Pos λ e₂ → BH h × (h ⊕ [ sub e₂ ]) ⊑ y)

  module Climb {X} (J : X ∈ Γ) {t e l} (w : W (Outside Γ BR J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired t e ▸ l))
               {yE} (aE : Ann (EnvHeld.bound eh J) yE end) (iE : instant yE ≡ cascade t e l) where
    bB : BH yE
    bB = binder Γ BR J (end , ann-proper (EnvHeld.bound eh J) aE tt)

    lift : ∀ {y} → Under y → Climbs y
    lift u κ = u (λ x → κ (inj₂ x))

    -- One subscription past the flatMap's, in its instant, whose hots
    -- hold the binder's end and climb.
    via : ∀ {H q} → Disj H q → H yE → p ⊑ q → instant q ≡ instant p
        → (∀ {h} → H h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h)
        → ∀ {y} → From H q y → instant y ≡ cascade t e l → ¬ ExI cs′ y → Under y
    via dj hE pq iq hq (f-root _ r) iy nx κ = nx (pastI (pastI (pastI (pastI (atI (cong (_∙ []) (trans r iq)))))))
    via dj hE pq iq hq (f-timer w′ r) iy nx κ = dj hE w′ (⊑-inside (under-root yE (trans iE (sym (trans (sym r) iy)))))
    via dj hE pq iq hq (f-hot {h} {e₂} hh _ _ hy r) iy nx κ =
      hq hh (trans (sym r) iy) (λ x → nx (exI-root (cong (_∙ []) (sym r)) x))
        [ (λ bh → κ (h , e₂ , bh , hy)) , (λ (h′ , e′ , bh′ , u) → κ (h′ , e′ , bh′ , ⊑-trans u (⊑-trans (⊑-snoc⁺ h) hy))) ]′

    climbᴮ : ∀ {h} → BH h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climbᴮ bh _ _ κ = κ (inj₁ bh)

    climb₀ : ∀ {h} → HO h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₀ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (narrow bh-env (ok-step p ok))) bB (⊑-snoc⁺ p) (instant-⊕ p [ ix 1 ]) climbᴮ
              (from (empty-reads r)) ih nx)
    climb₀ (inj₂ x) = climbᴮ x

    climb₁ : ∀ {h} → K₁ h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₁ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (narrow ho-h ok-o)) (inj₂ bB) (⊑-trans (⊑-snoc⁺ p) (⊑-snoc⁺ c))
              (trans (instant-⊕ c [ ix 1 ]) (instant-⊕ p [ ix 0 ])) climb₀ (from (outer-reads r)) ih nx)
    climb₁ (inj₂ x) = climb₀ x

    climb₂ : ∀ {h} → K₂ h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₂ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (narrow k₁ (ok-step p₀ ok₁))) (inj₂ (inj₂ bB)) (⊑-trans (⊑-snoc⁺ p) (⊑-trans (⊑-snoc⁺ c) (⊑-snoc⁺ p₀)))
              (trans (instant-⊕ p₀ [ ix 1 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ])))
              climb₁ (from (closer-reads r)) ih nx)
    climb₂ (inj₂ x) = climb₁ x

    climb₃ : ∀ {h} → K₃ h → instant h ≡ cascade t e l → ¬ ExI cs′ h → Climbs h
    climb₃ (inj₁ (_ , r , _)) ih nx =
      lift (via (proj₂ (narrow k₂ (ok-step p₀₀ ok₂))) (inj₂ (inj₂ (inj₂ bB)))
              (⊑-trans (⊑-snoc⁺ p) (⊑-trans (⊑-snoc⁺ c) (⊑-trans (⊑-snoc⁺ p₀) (⊑-snoc⁺ p₀₀))))
              (trans (instant-⊕ p₀₀ [ ix 1 ]) (trans (instant-⊕ p₀ [ ix 0 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ]))))
              climb₂ (from (real-reads r)) ih nx)
    climb₃ (inj₂ x) = climb₂ x

    -- A ROW OF THE SCAN IN THE BINDER TIMER'S INSTANT, outside the exempt
    -- instants, LIES UNDER A BINDER'S ROW.
    m-hot : ∀ {y e′} → M y e′ → instant y ≡ cascade t e l → ¬ ExI cs′ y → Under y
    m-hot z = via (proj₂ (narrow k₃ ok₃)) (inj₂ (inj₂ (inj₂ (inj₂ bB)))) pP
                (trans (instant-⊕ p₀₀ [ ix 0 ]) (trans (instant-⊕ p₀ [ ix 0 ]) (trans (instant-⊕ c [ ix 0 ]) (instant-⊕ p [ ix 0 ]))))
                climb₃ (from (scan-reads z))
