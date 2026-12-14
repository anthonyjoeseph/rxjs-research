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
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Bool using (T; not; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (decidable-stable; _⊎-dec_)

open import Tree using (Obs; FlatOp; mergeᶠ)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; sub; last; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; hot; enter; DenEnv; Ev; out; end; skip; pin; Few; _≼_; _≺_; module Op; module TakeWhile; Truncate)
open import denotation.Read using (After; Visible; cursor; Run; _∷_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; ⊑-≼; Shows; _⊑_; ⊕-cancelˡ; ⊕-identityʳ)
open import denotation.Laws.Modulus using (≼-or-≻; ≺-irrefl; ≼-≺-≺; ≺-≼-≺; ≺→≼; ≼-split; ≺-trans; entered-few; few-ind)
open import denotation.Laws.Shows using (k-shows; sk-trunc; few-down)
open import denotation.Laws.ShowsOps using (module Take)
open import denotation.Laws.Lift using (few-lift)
open import simultaneous.SObs using (lone; module Elaborate; Flat; closeB; laneB)
open import simultaneous.InstEmit using (instEmit; mark; outerDone)
open import simultaneous.Relations using (Met)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.HeldComb using (ev; outRows; init; past; inv-past; inv-at; exact-past; lay; laid-in; Laid; laid; ended)
open import simultaneous.FlatSim using (NoCB; tot)
open import simultaneous.Layers using (run-tail; run-after; run-has; cursor-in; cursor-++) renaming (run-row to run-row∈)
open import simultaneous.HeldLim using (run-below)
open import simultaneous.Project using (run-prefix)
open import simultaneous.HeldBase using (EnvHeld; IH; Fresh)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc; between-inst)
open import simultaneous.CombSent using (src-op)
open import simultaneous.FlatLanes using (bproj-end)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.HeldLanes using (module CombLanes)
open import simultaneous.LaneWait using (module LaneWait)
open import simultaneous.HeldBurst using (module CombBurst)
open import Data.List.Relation.Unary.Any using (Any) renaming (map to any-map)
open import simultaneous.InstEmit using (value)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; Input; Out; react; going; fed)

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

-- A position under another shares its name.
under-name : ∀ {u w} → u ⊑ w → nameOf u ≡ nameOf w
under-name {u} (zs , eq) = sym (cong nm (trans (cong rootOf eq) (rootOf-ext u zs)))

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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (m-rows; I-M; module FM2; module FM4; module FB3; module OS; module CS; module LS; I-fed; toM; mq′; outer-count; outer-idle; few-σ₁; close-done; sh-σ₁; sh-σ₃)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (no-cb; sum-current; done-met-at; src-ends-at; not-after; held-at; parked-at)
  open CombLanes m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (OpenMark; ro-at; Upto)
  open LaneWait m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Caught; lane-idle; lane-end-shut)
  open CombBurst m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Few₃; few-shown)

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
      aftM  : After (cursor nothing rx) w
      later : ∀ {q e} → M q e → Visible e → After (cursor nothing rx) q → w ≼ q

  -- THE TAKE THE SOURCE IS: of the merge of its two feeds, while they go.
  Fed′ : EmissionSet (Maybe (Input B))
  Fed′ = enter (Op.flatMap (mergeᶠ nothing) (λ b → ev m (fed tk b) env′) (Op.of (true ∷ false ∷ []))) P

  module TW = TakeWhile false going Fed′

  shTW : Shows TW.TakeT
  shTW = k-shows λ n → Take.sk-takeT false going (Op.flatMap (mergeᶠ nothing) (λ b → ev m (fed tk b) env′) (Op.of (true ∷ false ∷ [])))
           P I-fed (sk-trunc (FM2.sk-merge n))

  -- A FAILURE BEFORE A POSITION HAS A FIRST, no failure before it.
  first-fail : ∀ {w} → TW.Failed w
             → ¬ ¬ Σ Pos λ q₁ → Σ (Maybe (Input B)) λ b₁ → Fed′ q₁ (out b₁) × T (not (going b₁)) × ¬ TW.Failed q₁ × q₁ ≺ w
  first-fail {w} (q′ , b , x , nk , qw) κ =
    few-ind {t = Fed′} Pf stepF (entered-few (Op.flatMap (mergeᶠ nothing) (λ b → ev m (fed tk b) env′) (Op.of (true ∷ false ∷ []))) P
                                              (λ {k} {e′} → tt) x) b x nk qw
    where
      Pf : Pos → Set
      Pf v = ∀ b → Fed′ v (out b) → T (not (going b)) → v ≺ w → ⊥

      stepF : ∀ {v} → Few Fed′ v → (∀ {u e} → Fed′ u e → u ≺ v → Pf u) → Pf v
      stepF {v} _ ih b xv nkv vw = κ (v , b , xv , nkv , (λ (o , a , xo , nko , ov) → ih xo ov a xo nko (≺-trans {o} {v} {w} ov vw)) , vw)

  -- Two failures no failure precedes are one.
  first-at : ∀ {q q′ a a′} → Fed′ q (out a) → T (not (going a)) → ¬ TW.Failed q
           → Fed′ q′ (out a′) → T (not (going a′)) → ¬ TW.Failed q′ → q ≡ q′
  first-at {q} {q′} x nk nf x′ nk′ nf′ with ≼-or-≻ q q′
  ... | inj₂ lt = ⊥-elim (nf (q′ , _ , x′ , nk′ , lt))
  ... | inj₁ le with ≼-split {q} {q′} le
  ...   | inj₁ lt = ⊥-elim (nf′ (q , _ , x , nk , lt))
  ...   | inj₂ eq = eq

  both : ∀ b → T b → T (not b) → ⊥
  both true  _ ()
  both false () _

  -- No row of the merge lies under a failing value, nor at it but itself.
  fed-under : ∀ {q₁ b₁} → Fed′ q₁ (out b₁) → T (not (going b₁)) → ∀ zs {k e} → Fed′ k e → k ≡ q₁ ⊕ zs
            → (∀ {a} → e ≡ out a → T (going a)) → ⊥
  fed-under {q₁} {b₁} x₁ nk₁ [] x eq ok =
    both (going b₁) (ok (sym (InvAt.func I-fed x₁ (subst (λ k → Fed′ k _) (trans eq (⊕-identityʳ q₁)) x)))) nk₁
  fed-under x₁ nk₁ (l ∷ ls) x eq ok = InvAt.flat I-fed x₁ (subst (λ k → Fed′ k _) eq x)

  -- NO ROW OF THE TAKE LIES UNDER ITS FIRST FAILURE but the end it puts there.
  under-fail : ∀ {q₁ b₁} → Fed′ q₁ (out b₁) → T (not (going b₁)) → ¬ TW.Failed q₁
             → ∀ zs {k e} → TW.TakeT k e → k ≡ q₁ ⊕ zs → zs ≡ [ last ]
  under-fail x₁ nk₁ nF₁ zs (TW.pass x kp _) eq = ⊥-elim (fed-under x₁ nk₁ zs x eq λ { refl → kp })
  under-fail x₁ nk₁ nF₁ zs (TW.fail _ _ _ ()) eq
  under-fail x₁ nk₁ nF₁ zs (TW.stop {q₀} x₀ nk₀ nF₀) eq with first-at x₀ nk₀ nF₀ x₁ nk₁ nF₁
  ... | refl = sym (⊕-cancelˡ q₀ [ last ] zs eq)
  under-fail x₁ nk₁ nF₁ zs (TW.step x _) eq   = ⊥-elim (fed-under x₁ nk₁ zs x eq λ ())
  under-fail x₁ nk₁ nF₁ zs (TW.tend x _) eq   = ⊥-elim (fed-under x₁ nk₁ zs x eq λ ())
  under-fail x₁ nk₁ nF₁ zs (TW.left x _ _) eq = ⊥-elim (fed-under x₁ nk₁ zs x eq λ ())

  -- A WAIT NO FAILURE OF THE TAKE PRECEDES.
  record Clear (rx : List (Pos × Ev (Maybe (Input B)))) (v : Pos) : Set where
    field
      met   : Met M rx
      noend : ∀ {c} → (c , end) ∈ rx → ⊥
      fewR  : Few R v
      fewM  : Few M v
      aftM  : After (cursor nothing rx) v
      later : ∀ {q e} → M q e → Visible e → After (cursor nothing rx) q → v ≼ q
      nf    : ¬ TW.Failed v

  -- A WAIT IS CLEAR, OR LIES UNDER THE TAKE'S FIRST FAILURE, which is clear
  -- and of its instant: the source's end lies under that failure, at or
  -- past the wait, and no row of it lies between.
  clear-wait : ∀ rx {w} → Wait rx w → ¬ ¬ Σ Pos λ v → Clear rx v × nameOf v ≡ nameOf w
  clear-wait rx {w} W κ = here′ there′
    where
      open Wait W

      here′ : ¬ TW.Failed w → ⊥
      here′ nf′ = κ (w , record { met = met ; noend = noend ; fewR = fewR ; fewM = fewM ; aftM = aftM ; later = later ; nf = nf′ } , refl)

      F′ : Few (Truncate TW.TakeT) w
      F′ = proj₁ fewM , λ x lt → proj₂ fewM (toM x) lt

      unmet : ∀ {z} → M z end → After (cursor nothing rx) z
      unmet {z} mz with cursor nothing rx in ec
      ... | nothing = tt
      ... | just ℓ with ≼-or-≻ z ℓ
      ...   | inj₂ ℓz = ℓz
      ...   | inj₁ zℓ with cursor-in nothing rx ec
      ...     | inj₁ ()
      ...     | inj₂ (_ , ℓ∈) = ⊥-elim (noend (run-has (InvAt.func I-M) met mz tt tt zℓ ℓ∈))

      -- The take's end lies at or past the wait.
      under : ∀ {q₁ b₁} → Fed′ q₁ (out b₁) → T (not (going b₁)) → ¬ TW.Failed q₁ → ¬ ¬ (w ≼ (q₁ ⊕ [ last ]))
      under {q₁} x₁ nk₁ nF₁ κ′ with ≼-or-≻ (q₁ ⊕ [ last ]) w
      ... | inj₂ lt = κ′ (≺→≼ {w} {q₁ ⊕ [ last ]} lt)
      ... | inj₁ le = few-lift shTW F′ (TW.stop x₁ nk₁ nF₁) le λ m′ → κ′ (later (toM m′) tt (unmet (toM m′)))

      -- The source's last row met lies before the failure.
      aft₁ : ∀ {q₁ b₁} → Fed′ q₁ (out b₁) → T (not (going b₁)) → ¬ TW.Failed q₁ → w ≼ (q₁ ⊕ [ last ]) → After (cursor nothing rx) q₁
      aft₁ {q₁} x₁ nk₁ nF₁ wl with cursor nothing rx in ec
      ... | nothing = tt
      ... | just ℓ with ≼-or-≻ q₁ ℓ
      ...   | inj₂ ℓq = ℓq
      ...   | inj₁ qℓ with cursor-in nothing rx ec
      ...     | inj₁ ()
      ...     | inj₂ (eℓ , ℓ∈) with sub-between {q₁} {q₁ ⊕ [ last ]} {ℓ} ([ last ] , refl) qℓ (≺→≼ {ℓ} {q₁ ⊕ [ last ]} (≺-≼-≺ {ℓ} {w} {q₁ ⊕ [ last ]} (subst (λ c → After c w) ec aftM) wl))
      ...       | zs , ℓ≡ with under-fail x₁ nk₁ nF₁ zs (proj₁ (mq′ (proj₁ (run-row∈ met ℓ∈)))) ℓ≡
      ...         | refl = ⊥-elim (≺-irrefl {ℓ} (≺-≼-≺ {ℓ} {w} {ℓ} (subst (λ c → After c w) ec aftM) (subst (w ≼_) (sym ℓ≡) wl)))

      there′ : TW.Failed w → ⊥
      there′ fw = first-fail fw λ (q₁ , b₁ , x₁ , nk₁ , nF₁ , q₁w) → under x₁ nk₁ nF₁ λ wl →
        κ (q₁ , record { met = met ; noend = noend ; fewR = few-down fewR (≺→≼ {q₁} {w} q₁w) ; fewM = few-down fewM (≺→≼ {q₁} {w} q₁w)
                       ; aftM = aft₁ x₁ nk₁ nF₁ wl ; later = λ {q} mq vq aq → ≺→≼ {q₁} {q} (≺-≼-≺ {q₁} {w} {q} q₁w (later mq vq aq)) ; nf = nF₁ }
           , under-name (sub-between {q₁} {q₁ ⊕ [ last ]} {w} ([ last ] , refl) (≺→≼ {q₁} {w} q₁w) wl))

  -- A VISIBLE ROW OF THE SOURCE BEFORE A CLEAR WAIT WAS MET: past the
  -- run's cursor, it would lie past the wait.
  met-clear : ∀ rx {v} → Clear rx v → ∀ {z e} → M z e → Visible e → z ≺ v → (z , e) ∈ rx
  met-clear rx {v} C {z} {e} mz vz zv = go (cursor nothing rx) refl
    where
      open Clear C

      in-at : ∀ {ℓ} → z ≼ ℓ → nothing ≡ just ℓ ⊎ Σ _ (λ e′ → (ℓ , e′) ∈ rx) → (z , e) ∈ rx
      in-at zℓ (inj₁ ())
      in-at zℓ (inj₂ (_ , ℓ∈)) = run-has (InvAt.func I-M) met mz vz tt zℓ ℓ∈

      go : ∀ c → cursor nothing rx ≡ c → (z , e) ∈ rx
      go nothing  ec = ⊥-elim (later mz vz (subst (λ c → After c z) (sym ec) tt) zv)
      go (just ℓ) ec = [ (λ zℓ → in-at zℓ (cursor-in nothing rx ec)) , (λ ℓz → ⊥-elim (later mz vz (subst (λ c → After c z) (sym ec) ℓz) zv)) ]′
                         (≼-or-≻ z ℓ)

  -- THE OUTER'S COUNTER IS OF A CLEAR WAIT'S INSTANT, OR NONE.  The outer,
  -- idle, keeps the instant it last began up to its first visible row past
  -- its reader, or up to the wait.  A value before the wait shows at or
  -- past it, so lies under it; an end before it is of its instant, the
  -- closer's `outerDone` lying there or before it, where the source met it
  -- with the outer still counted.
  outer-busy : ∀ rx {v} → Clear rx v → ¬ Flat.outer (St rx) ≡ 0 → (R : OS.Runs nothing nothing rx)
             → ∀ {k} → proj₂ (cnt (proj₁ R)) ≡ ℕ.suc k → ¬ proj₁ (cnt (proj₁ R)) ≡ nameOf v → ⊥
  outer-busy rx {v} C nz (rs , pr , mr , iv) {k} ck ng = body ng
    where
      open Clear C

      Cr : Maybe Pos
      Cr = cursor nothing rs

      fv : Few CS.M′ v
      fv = proj₁ fewM , λ m′ lt → proj₂ fewM (toM m′) lt

      module SO = OS.Rows.Shown₀ OS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                    shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (OS.dshow sh-σ₁)

      gap : Few σ₁ v × After Cr v × (∀ {y x} → σ₁ y (out x) → After Cr y → v ≼ (y ⊕ [ sub OS.J ]))
      gap = SO.gap₀ iv aftM (λ m′ vk ak → later (toM m′) vk ak)

      idle-at : ∀ {u} → Few σ₁ u → After Cr u → (∀ {y e} → σ₁ y e → Visible e → After Cr y → u ≼ y) → proj₁ (cnt rs) ≡ nameOf u
      idle-at fu au lu = [ (λ z → ⊥-elim (ℕP.0≢1+n (trans (sym z) ck))) , (λ n → n) ]′ (outer-idle mr (λ i → bproj-end pr i) fu au lu)

      -- The closer's `outerDone` before the wait was met, the outer counted.
      done-at : ∀ {z n} → M z (out (just (inj₁ (closeB , instEmit (mark outerDone) n)))) → z ≺ v → instantOf z ≡ instantOf v
      done-at {z} {n} mz zv =
        let (r₁ , r₂ , eq) = ∈-∃++ (met-clear rx C mz tt zv)
        in done-met-at r₁ (subst (Met M) eq met) (subst (λ r → ¬ Flat.outer (proj₁ (past op init r)) ≡ 0) eq nz)
             fewR (src-ends-at nf fv) (not-after {z} {v} zv)

      -- An end of the outer before the wait is of its instant.
      end-named : ∀ {y} → σ₁ y end → y ≺ v → nameOf y ≡ nameOf v
      end-named {y} ry yv = decidable-stable (nameOf y ≟ᵖ nameOf v) λ ne →
        close-done ry nf fv λ where
          (z , zy , inj₁ vz)            → ne (cong (λ i → nm (i ∙ [])) (between-inst {y} {v} {z} yv vz zy))
          (z , zy , inj₂ (n , mz , zv)) → ne (cong (λ i → nm (i ∙ [])) (trans (sym zy) (done-at mz zv)))

      -- A visible row of the outer past its reader, before the wait, is of
      -- the wait's instant.
      named-before : ∀ {y e} → σ₁ y e → Visible e → After Cr y → y ≺ v → nameOf y ≡ nameOf v
      named-before {y} {out x} ry _ ay yv =
        under-name (sub-between {y} {y ⊕ [ sub OS.J ]} {v} ([ sub OS.J ] , refl) (≺→≼ {y} {v} yv) (proj₂ (proj₂ gap) ry ay))
      named-before {y} {end}   ry _ _  yv = end-named ry yv
      named-before {e = skip}  _  () _ _
      named-before {e = pin _} _  () _ _

      body : ¬ proj₁ (cnt rs) ≡ nameOf v → ⊥
      body ng = ng (idle-at (proj₁ gap) (proj₁ (proj₂ gap)) λ ry ve ay yv → none ry ve ay yv)
        where
          -- No visible row of the outer past its reader lies before the
          -- wait: the first would keep the counter at its instant, the wait's.
          none : ∀ {y e} → σ₁ y e → Visible e → After Cr y → y ≺ v → ⊥
          none {y} {e} ry ve ay yv = few-ind {t = σ₁} Pf stepF (few-σ₁ ry ve) e ry ve ay yv
            where
              Pf : Pos → Set
              Pf u = ∀ e → σ₁ u e → Visible e → After Cr u → u ≺ v → ⊥

              stepF : ∀ {u} → Few σ₁ u → (∀ {u′ e′} → σ₁ u′ e′ → u′ ≺ u → Pf u′) → Pf u
              stepF {u} fu ih e ru ve′ au uv = ng (trans (idle-at fu au lu) (named-before ru ve′ au uv))
                where
                  lu : ∀ {y′ e′} → σ₁ y′ e′ → Visible e′ → After Cr y′ → u ≼ y′
                  lu {y′} {e′} ry′ vy′ ay′ yu = ih ry′ yu e′ ry′ vy′ ay′ (≺-trans {y′} {u} {v} yu uv)

  outer-sum : ∀ rx {v} → Clear rx v → (R : OS.Runs nothing nothing rx)
            → Flat.outer (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ proj₁ (cnt (proj₁ R)) × Σ ℕ (λ k → proj₂ (cnt (proj₁ R)) ≡ ℕ.suc k)
            → Flat.outer (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
  outer-sum rx C R (inj₁ z) = inj₁ z
  outer-sum rx {v} C R (inj₂ (at≡ , k , ck)) = decidable-stable ((Flat.outer (St rx) ℕ.≟ 0) ⊎-dec (Flat.at (St rx) ≟ᵖ nameOf v)) λ ng →
    outer-busy rx C (λ z → ng (inj₁ z)) R ck (λ a → ng (inj₂ (trans at≡ a)))

  outer-run : ∀ rx {v} → Clear rx v → OS.Runs nothing nothing rx → Flat.outer (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
  outer-run rx C R = outer-sum rx C R (outer-count (Clear.met C) (proj₁ (proj₂ R)))

  -- Opaque: `idle-wait`'s `with` would otherwise run the source's scan.
  opaque
    outer-clear : ∀ rx {v} → Clear rx v → Flat.outer (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
    outer-clear rx C = outer-run rx C (OS.run′ (subst (λ d → Run (enter d P) nothing rx) (src-op tk env′ m) (Clear.met C)))

  -- A CLEAR WAIT CAUGHT THE OUTER: an outer value before it shows its
  -- `outerOpen` there, a visible row before the wait, so met.
  module ClearCaught rx {v} (C : Clear rx v) where
    open Clear C

    fv : Few CS.M′ v
    fv = proj₁ fewM , λ m′ lt → proj₂ fewM (toM m′) lt

    module SO = OS.Rows.Shown₀ OS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                  shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (OS.dshow sh-σ₁)

    mk : ∀ {r a n} → σ₁ r (out (instEmit (value a) n)) → (r ⊕ [ sub OS.J ]) ≺ v
       → ∀ {z e″} → z ≡ r ⊕ [ sub OS.J ] → e″ ≡ out (OS.g (instEmit (value a) n)) → OS.M′ z e″ → Any (OpenMark (ro-at r)) rx
    mk {r} {a} {n} σr Jv refl refl m′ = any-map (λ eq → subst (OpenMark (ro-at r)) eq (a , r , n , σr , refl , refl)) (met-clear rx C (toM m′) tt Jv)

  caught-clear : ∀ rx {v} → Clear rx v → Caught rx v
  caught-clear rx C σr Jv κ =
    ClearCaught.SO.shown-before rx C σr Jv λ (z , e″ , m′ , _ , _ , pr) → κ (ClearCaught.mk rx C σr Jv (proj₁ (pr refl)) (proj₂ (pr refl)) m′)

  -- THE LANES' COUNTER IS OF A CLEAR WAIT'S INSTANT, OR NONE.  Busy, the
  -- lanes are idle at the wait, or at their first visible row before it
  -- past their reader: a value there shows at or past the wait, so lies
  -- under it; an end there would have shut every lane.
  lanes-busy : ∀ rx {v} → Clear rx v → ¬ Flat.lanes (St rx) ≡ 0 → LS.Runs nothing nothing rx → ¬ Flat.at (St rx) ≡ nameOf v → ⊥
  lanes-busy rx {v} C nz (rs , pr , mr , iv) ng = ng (idle-at cw (proj₁ gap) (proj₁ (proj₂ gap)) λ ry ve ay yv → none ry ve ay yv)
    where
      open Clear C

      Cr : Maybe Pos
      Cr = cursor nothing rs

      fv : Few CS.M′ v
      fv = proj₁ fewM , λ m′ lt → proj₂ fewM (toM m′) lt

      module SL = LS.Rows.Shown₀ LS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                    shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (LS.dshow sh-σ₃)

      gap : Few σ₃ v × After Cr v × (∀ {y x} → σ₃ y (out x) → After Cr y → v ≼ (y ⊕ [ sub LS.J ]))
      gap = SL.gap₀ iv aftM (λ m′ vk ak → later (toM m′) vk ak)

      mt : Met M (rx ++ [])
      mt = subst (Met M) (sym (++-identityʳ rx)) met

      cw : Caught rx v
      cw = caught-clear rx C

      idle-at : ∀ {u} → Caught rx u → Few σ₃ u → After Cr u → (∀ {y e} → σ₃ y e → Visible e → After Cr y → u ≼ y) → Flat.at (St rx) ≡ nameOf u
      idle-at = lane-idle rx mt noend pr nz

      -- No visible row of the lanes past their reader lies before the wait.
      none : ∀ {y e} → σ₃ y e → Visible e → After Cr y → y ≺ v → ⊥
      none {y} {e} ry ve ay yv = few-ind {t = σ₃} Pf stepF (few-down (proj₁ gap) (≺→≼ {y} {v} yv)) e ry ve ay yv
        where
          Pf : Pos → Set
          Pf u = ∀ e → σ₃ u e → Visible e → After Cr u → u ≺ v → ⊥

          stepF : ∀ {u} → Few σ₃ u → (∀ {u′ e′} → σ₃ u′ e′ → u′ ≺ u → Pf u′) → Pf u
          stepF {u} fu ih (out x) ru _ au uv =
            ng (trans (idle-at (λ {r} σr Ju → cw σr (≺-trans {r ⊕ [ sub OS.J ]} {u} {v} Ju uv)) fu au lu)
                      (under-name (sub-between {u} {u ⊕ [ sub LS.J ]} {v} ([ sub LS.J ] , refl) (≺→≼ {u} {v} uv) (proj₂ (proj₂ gap) ru au))))
            where
              lu : ∀ {y′ e′} → σ₃ y′ e′ → Visible e′ → After Cr y′ → u ≼ y′
              lu {y′} {e′} ry′ vy′ ay′ yu = ih ry′ yu e′ ry′ vy′ ay′ (≺-trans {y′} {u} {v} yu uv)
          stepF {u} fu ih end ru _ au uv = nz (lane-end-shut rx mt noend pr mr ru all)
            where
              all : ∀ {k x} → σ₃ k (out x) → After Cr k → u ≼ k
              all {k} {x} rk ak ku = ih rk ku (out x) rk tt ak (≺-trans {k} {u} {v} ku uv)
          stepF _ _ skip  _ () _ _
          stepF _ _ (pin _) _ () _ _

  lanes-run : ∀ rx {v} → Clear rx v → LS.Runs nothing nothing rx → Flat.lanes (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
  lanes-run rx {v} C R = decidable-stable ((Flat.lanes (St rx) ℕ.≟ 0) ⊎-dec (Flat.at (St rx) ≟ᵖ nameOf v)) λ ng →
    lanes-busy rx C (λ z → ng (inj₁ z)) R (λ a → ng (inj₂ a))

  -- Opaque, as `outer-clear`.
  opaque
    lanes-clear : ∀ rx {v} → Clear rx v → Flat.lanes (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
    lanes-clear rx C = lanes-run rx C (LS.run′ (subst (λ d → Run (enter d P) nothing rx) (src-op tk env′ m) (Clear.met C)))

  -- A CLEAR WAIT IS WHERE THE SCAN STANDS: its rows lie before it, it met
  -- every visible row before it, and the source shows there each value of
  -- the outer and of the lanes before it.
  upto-clear : ∀ rx {v} → Clear rx v → Upto rx v
  upto-clear rx {v} C = record { met = mt ; below = run-below met aftM ; catch = met-clear rx C ; shows-o = ou ; shows-l = la }
    where
      open Clear C

      mt : Met M (rx ++ [])
      mt = subst (Met M) (sym (++-identityʳ rx)) met

      fv : Few CS.M′ v
      fv = proj₁ fewM , λ m′ lt → proj₂ fewM (toM m′) lt

      module SO = OS.Rows.Shown₀ OS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                    shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (OS.dshow sh-σ₁)
      module SL = LS.Rows.Shown₀ LS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                    shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (LS.dshow sh-σ₃)

      at : ∀ {z′ e″ k e} → M z′ e″ → z′ ≡ k × e″ ≡ e → M k e
      at mo (refl , refl) = mo

      ou : ∀ {r x} → σ₁ r (out x) → (r ⊕ [ sub OS.J ]) ≺ v → ¬ ¬ M (r ⊕ [ sub OS.J ]) (out (OS.g x))
      ou σr jv κ = SO.shown-before σr jv λ (_ , _ , mo , _ , _ , pn) → κ (at (toM mo) (pn refl))

      la : ∀ {y x} → σ₃ y (out x) → (y ⊕ [ sub LS.J ]) ≺ v → ¬ ¬ M (y ⊕ [ sub LS.J ]) (out (just (inj₁ (laneB , x))))
      la σy jv κ = SL.shown-before σy jv λ (_ , _ , mo , _ , _ , pn) → κ (at (toM mo) (pn refl))

  -- Few lane rows before each instant before a clear wait.
  few-clear : ∀ rx {v} → Clear rx v → Few₃ v
  few-clear rx {v} C = few-shown fewM λ σk kv κ → SL.shown-before σk kv λ (z , e″ , mo , st , zv , _) → κ (z , e″ , mo , st , zv)
    where
      open Clear C

      fv : Few CS.M′ v
      fv = proj₁ fewM , λ m′ lt → proj₂ fewM (toM m′) lt

      module SL = LS.Rows.Shown₀ LS.dpast (k-shows λ n → FM4.sk-merge n) (k-shows λ n → FB3.Bnd.sk-bounded n 1) (k-shows λ n → FM2.sk-merge n)
                    shTW (λ r → proj₂ (InvAt.pinned I-fed r)) nf fv (LS.dshow sh-σ₃)

  -- THE ROUTES HELD ARE OF A CLEAR WAIT'S INSTANT, OR NONE. Opaque, as
  -- `outer-clear`.
  opaque
    held-clear : ∀ rx {v} → Clear rx v → Flat.held (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
    held-clear rx {v} C = held-at rx (upto-clear rx C) (Clear.fewR C) (src-ends-at (Clear.nf C) fv) (few-clear rx C)
      where
        fv : Few CS.M′ v
        fv = proj₁ (Clear.fewM C) , λ m′ lt → proj₂ (Clear.fewM C) (toM m′) lt

  -- THE ROUTES PARKED ARE OF A CLEAR WAIT'S INSTANT, OR NONE. Opaque, as
  -- `outer-clear`.
  opaque
    parked-clear : ∀ rx {v} → Clear rx v → Flat.parked (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
    parked-clear rx C = parked-at rx (upto-clear rx C) (Clear.noend C) (Clear.nf C) (Clear.fewM C) (Clear.later C)

  flat-clear : ∀ rx {v} → Clear rx v → tot (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf v
  flat-clear rx C = sum-current (Flat.outer (St rx)) (Flat.lanes (St rx)) (Flat.held (St rx)) (Flat.parked (St rx))
    (outer-clear rx C) (lanes-clear rx C) (held-clear rx C) (parked-clear rx C)

  flat-wait : ∀ rx {w} → Wait rx w → tot (St rx) ≡ 0 ⊎ Flat.at (St rx) ≡ nameOf w
  flat-wait rx {w} W = decidable-stable ((tot (St rx) ℕ.≟ 0) ⊎-dec (Flat.at (St rx) ≟ᵖ nameOf w)) λ ng →
    clear-wait rx W λ (v , C , nv) → ng ([ inj₁ , (λ a → inj₂ (trans a nv)) ]′ (flat-clear rx C))

  -- No row the source meets is a closer's begin.
  met-nocb : ∀ {rx} → Met M rx → ∀ r₁ {q x} r₂ → rx ≡ r₁ ++ (q , out x) ∷ r₂ → NoCB x
  met-nocb mx r₁ r₂ refl refl = let (mq , vq) = run-row∈ mx (∈-++⁺ʳ r₁ (here refl)) in no-cb (m-rows mq vq)

  -- THE SCAN'S COUNT IS IDLE AT A WAIT ON ITS SOURCE, past which the run
  -- has met rows the source's past already laid out.
  idle-wait : ∀ rx {w} → Wait rx w → proj₂ (cnt (outRows op init rx)) ≡ 0 ⊎ proj₁ (cnt (outRows op init rx)) ≡ nameOf w
  idle-wait rx W with flat-wait rx W
  ... | inj₁ z = inj₁ (trans (exact-past op rx (met-nocb (Wait.met W))) z)
  ... | inj₂ a = inj₂ (trans (inv-at (inv-past op rx)) a)

  -- The body of `src-idle`, with the run cut at the wait.
  src-at : ∀ rx′ tl → Met M (rx′ ++ tl) → (∀ {c} → (c , end) ∈ rx′ ++ tl → ⊥) → ∀ {w} → Few R w → Few M w
         → After (cursor nothing (outRows op init (rx′ ++ tl))) w
         → (∀ {q e} → M q e → Visible e → After (cursor nothing (rx′ ++ tl)) q → w ≼ q)
         → (∀ {k e} → (k , e) ∈ rx′ → k ≺ w) → (tl ≡ [] ⊎ Σ Pos λ k → Σ _ λ e → Σ _ λ tl′ → tl ≡ (k , e) ∷ tl′ × w ≼ k)
         → proj₂ (cnt (outRows op init (rx′ ++ tl))) ≡ 0 ⊎ proj₁ (cnt (outRows op init (rx′ ++ tl))) ≡ nameOf w
  src-at rx′ tl mx ne {w} fR fM aw lw bl hd = subst (λ r → proj₂ (cnt r) ≡ 0 ⊎ proj₁ (cnt r) ≡ nameOf w) rows≡ (idle-wait rx′ W′)
    where
      mx′ : Met M rx′
      mx′ = run-prefix rx′ mx

      ne′ : ∀ {c} → (c , end) ∈ rx′ → ⊥
      ne′ i = ne (∈-++⁺ˡ i)

      -- Every row of the rest lies at or past the wait.
      tl-past : ∀ {k e} → (k , e) ∈ tl → w ≼ k
      tl-past = tail-past rx′ mx hd

      -- Nothing the rest lays out lies before the wait.
      laid-past : ∀ {z′ e′} → Laid op (past op init rx′) tl z′ e′ → z′ ≺ w → ⊥
      laid-past (laid tl₁ {q} {x} tl₂ {j} eq′ _) zw =
        tl-past (subst ((q , out x) ∈_) (sym eq′) (∈-++⁺ʳ tl₁ (here refl))) (≼-≺-≺ {q} {q ⊕ (ix 1 ∷ ix j ∷ [])} {w} (⊑-≼ {q} {q ⊕ (ix 1 ∷ ix j ∷ [])} (ix 1 ∷ ix j ∷ [] , refl)) zw)
      laid-past (ended tl₁ {q} tl₂ eq′) _ = ne (∈-++⁺ʳ rx′ (subst ((q , end) ∈_) (sym eq′) (∈-++⁺ʳ tl₁ (here refl))))

      -- What the rest lays out lies under its rows: past the scan's cursor.
      at-last : ∀ {x xs} → outRows op (past op init rx′) tl ≡ x ∷ xs
              → (Σ Pos λ z → cursor (cursor nothing (outRows op init rx′)) (x ∷ xs) ≡ just z × Σ _ λ e → (z , e) ∈ x ∷ xs) → ⊥
      at-last eq (z , cz , e , zi) =
        laid-past (laid-in op (past op init rx′) tl (subst ((z , e) ∈_) (sym eq) zi))
          (subst (λ c → After c w) (trans (cursor-++ nothing (outRows op init rx′) _) (trans (cong (cursor _) eq) cz))
            (subst (λ r → After (cursor nothing r) w) (outRows-++ op init rx′ tl ne′) aw))

      none : ∀ ys → outRows op (past op init rx′) tl ≡ ys → ys ≡ []
      none []       _  = refl
      none (x ∷ xs) eq = ⊥-elim (at-last eq (last-in (cursor nothing (outRows op init rx′)) x xs))

      quiet : outRows op (past op init rx′) tl ≡ []
      quiet = none _ refl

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
                  ; aftM = aM ; later = later′ }

  -- THE SCAN'S COUNT IS IDLE AT A WAIT ON ITS SOURCE: the run's rows at or
  -- past the wait lay out nothing, the scan standing before it, so the
  -- run cut at the wait leaves the same count.
  src-idle : ∀ rx → Met M rx → (∀ {c} → (c , end) ∈ rx → ⊥) → ∀ {w} → Few R w → Few M w
           → After (cursor nothing (outRows op init rx)) w
           → (∀ {q e} → M q e → Visible e → After (cursor nothing rx) q → w ≼ q)
           → proj₂ (cnt (outRows op init rx)) ≡ 0 ⊎ proj₁ (cnt (outRows op init rx)) ≡ nameOf w
  src-idle rx mx ne {w} fR fM aw lw with split-at w rx
  ... | rx′ , tl , refl , bl , hd = src-at rx′ tl mx ne fR fM aw lw bl hd
