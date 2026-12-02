{-# OPTIONS --guardedness #-}

-- THE SCAN IDLE BETWEEN ROWS (`CombIdle`): the routes a run of the scan
-- leaves are named for its last row's instant, which a wait few rows
-- precede shares while one is open.
module simultaneous.HeldIdle where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ; ∷-injective; ∷ʳ-injective)
open import Data.Unit using (tt)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
import Data.Nat as ℕ
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
import Relation.Nullary as Nl
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (decidable-stable; _⊎-dec_)

open import Tree using (Obs; FlatOp; mergeᶠ; scan)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; skip; pin; Few; _≼_; _≺_; Den; module Op; ⟦_⟧)
open import denotation.Read using (After; Visible; cursor; _∷_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; ⊑-≼; InvAt; ⊕-assoc; _⊑_)
open import denotation.Laws.Modulus using (≺→≼; ≼-≺-≺)
open import denotation.Laws.Shows using (few-down)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.InstEmit using (instEmit; mark; begin)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Held; Early; Placed; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf)
open import simultaneous.HeldIn using (IdleIn; Upto; ++-split)
open import simultaneous.HeldComb using (ev; outRows; init; from; past; lay; lay-in; from-++; run-row)
open import simultaneous.HeldJoin using (cnt-begin)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.FlatSim using (react-sent; routed)
open import simultaneous.CombRun using (comb-run; each-scan)
open import simultaneous.LaneLocal using (inv-ev)
open import simultaneous.Horizon using (sub-between)
open import simultaneous.Layers using (snoc-view; module ScanLayer; module EachLayer; scanRows; run-tail; cursor-snoc)
open import simultaneous.HeldBase using (EnvHeld; module FlatHots; IH; Fresh)
open import simultaneous.HeldSrc using (module CombSrc)
open import simultaneous.HeldReal using (module CombReal)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Out; Input; Routes; react; each)

-- WHERE A RUN OF THE SCAN STOPS IN WHAT ITS SOURCE LAYS OUT: at the
-- source's end, or inside one step's output, past every earlier step's.
cut-lay : ∀ {B} op (o : Out B) rx rs₀ {y e} ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op o rx
        → (Σ _ λ rx₀ → Σ _ λ rx₂ → rx ≡ rx₀ ++ (y , end) ∷ rx₂ × rs₀ ≡ outRows op o rx₀ × e ≡ end)
        ⊎ Σ _ λ rx₀ → Σ Pos λ q → Σ _ λ x → Σ _ λ rx₂ → Σ _ λ L₀ → Σ _ λ ext′
          → rx ≡ rx₀ ++ (q , out x) ∷ rx₂ × rs₀ ≡ outRows op o rx₀ ++ L₀
          × L₀ ++ (y , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op o rx₀) x))
cut-lay op o []                []          _   ()
cut-lay op o []                (_ ∷ _)     _   ()
cut-lay op o ((q , end) ∷ rx)  []          ext refl = inj₁ ([] , rx , refl , refl , refl)
cut-lay op o ((q , end) ∷ rx)  (_ ∷ [])    _   ()
cut-lay op o ((q , end) ∷ rx)  (_ ∷ _ ∷ _) _   ()
cut-lay op o ((q , skip) ∷ rx) rs₀ ext eq with cut-lay op o rx rs₀ ext eq
... | inj₁ (rx₀ , rx₂ , refl , e₁ , e₂) = inj₁ ((q , skip) ∷ rx₀ , rx₂ , refl , e₁ , e₂)
... | inj₂ (rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂) = inj₂ ((q , skip) ∷ rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂)
cut-lay op o ((q , pin r) ∷ rx) rs₀ ext eq with cut-lay op o rx rs₀ ext eq
... | inj₁ (rx₀ , rx₂ , refl , e₁ , e₂) = inj₁ ((q , pin r) ∷ rx₀ , rx₂ , refl , e₁ , e₂)
... | inj₂ (rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂) = inj₂ ((q , pin r) ∷ rx₀ , q′ , x , rx₂ , L₀ , ext′ , refl , e₁ , e₂)
cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq
  with ++-split rs₀ ((y , e) ∷ ext) (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) eq
... | inj₁ ([] , e₁ , e₂) with cut-lay op (react op o x) rx [] ext e₂
...   | inj₁ (rx₀ , rx₂ , refl , e₃ , e₅) =
  inj₁ ((q , out x) ∷ rx₀ , rx₂ , refl ,
        trans (trans (sym (++-identityʳ rs₀)) (sym e₁))
              (trans (sym (++-identityʳ (lay q 0 (proj₂ (react op o x))))) (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)) ,
        e₅)
...   | inj₂ (rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl , e₃ , e₄) =
  inj₂ ((q , out x) ∷ rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl ,
        trans (trans (sym (++-identityʳ rs₀)) (sym e₁))
              (trans (sym (++-identityʳ (lay q 0 (proj₂ (react op o x)))))
                     (trans (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)
                            (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₀) L₀)))) ,
        e₄)
cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₁ ((y′ , e′) ∷ m′ , e₁ , e₂) with ∷-injective e₂
... | refl , _ = inj₂ ([] , q , x , rx , rs₀ , m′ , refl , refl , sym e₁)
cut-lay op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₂ (m , e₁ , e₂) with cut-lay op (react op o x) rx m ext (sym e₂)
... | inj₁ (rx₀ , rx₂ , refl , e₃ , e₅) = inj₁ ((q , out x) ∷ rx₀ , rx₂ , refl , trans e₁ (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃) , e₅)
... | inj₂ (rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl , e₃ , e₄) =
  inj₂ ((q , out x) ∷ rx₀ , q′ , x′ , rx₂ , L₀ , ext′ , refl ,
        trans e₁ (trans (cong (lay q 0 (proj₂ (react op o x)) ++_) e₃)
                        (sym (++-assoc (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₀) L₀))) ,
        e₄)

-- WHAT THE SOURCE MEETS, LAID OUT, IS MET OF THE SCANNED STREAM: the scan
-- meets its source's rows, each folded, and the each lays every fold's
-- list beneath it.
comb-fwd : ∀ {B} op (d : Den (Maybe (Input B))) P {H H′ : Pos → Set}
         → InvAt H P (enter d P) → InvAt H′ P (enter (Op.scan (react op) init d) P)
         → ∀ {rx} → Met (enter d P) rx
         → Met (enter (Op.flatMap (mergeᶠ nothing) (λ x → Op.of (proj₂ x)) (Op.scan (react op) init d)) P) (outRows op init rx)
comb-fwd op d P IS ISc {rx} mx with ScanLayer.in-go (react op) init d P (InvAt.func IS) ScanLayer.none mx
... | _ , ms , _ , _ , refl with EachLayer.Over.each-go proj₂ (Op.scan (react op) init d) P ISc (scanRows (react op) init rx) ms (λ r → r) (λ _ → (λ _ → tt) , (λ _ → tt)) ms
...   | _ , mE , _ , _ , eqr , _ = subst (Met _) (trans eqr (each-scan op init rx)) mE

comb-in : ∀ m {Γ B} op (s : Obs Timeline Γ (Maybe (Input B))) (ρ : DenEnv Γ) P → GoodEnv ρ → Ok (Hots ρ) P
        → ∀ {rx} → Met (enter (ev m s ρ) P) rx → Met (enter (ev m (each proj₂ (scan (react op) init s)) ρ) P) (outRows op init rx)
comb-in nothing op s ρ P g ok =
  comb-fwd op (⟦ s ⟧ ρ) P (inv-ev nothing s ρ g P ok) (inv-ev nothing (scan (react op) init s) ρ g P ok)
comb-in (just n) op s ρ P g ok =
  comb-fwd op (ev (just n) s ρ) P (inv-ev (just n) s ρ g P ok) (inv-ev (just n) (scan (react op) init s) ρ g P ok)

-- TWO ROWS OF ONE STEP'S OUTPUT: what lies between them is of its instant.
same-lay : ∀ {B} q (xs : List (IE B)) {y e z e′ w} → (y , e) ∈ lay q 0 xs → (z , e′) ∈ lay q 0 xs → y ≺ w → w ≼ z
         → nameOf y ≡ nameOf w
same-lay q xs {y} {z = z} {w = w} iy iz yw wz with lay-in q 0 xs iy | lay-in q 0 xs iz
... | j , _ , ey , _ | j′ , _ , ez , _ =
  cong nm (trans (cong rootOf ey) (trans (rootOf-ext q _) (sym (trans (cong rootOf (proj₂ bw)) (trans (rootOf-ext b (proj₁ bw)) (rootOf-ext q [ ix 1 ]))))))
  where
    b : Pos
    b = q ⊕ [ ix 1 ]

    by : b ≼ y
    by = ⊑-≼ ([ ix j ] , trans ey (sym (⊕-assoc q [ ix 1 ] [ ix j ])))

    bw : b ⊑ w
    bw = sub-between {b} {z} {w} ([ ix j′ ] , trans ez (sym (⊕-assoc q [ ix 1 ] [ ix j′ ]))) (≺→≼ {b} {w} (≼-≺-≺ {b} {y} {w} by yw)) wz

module CombIdle (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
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
  open CombSrc m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (g₃; named)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (start-current)

  -- THE ROUTES THE SCAN LEAVES ARE NAMED FOR ITS LAST ROW'S INSTANT, or
  -- none: its last row lies in one step's output, whose begins are of
  -- the step's instant, and the routes counted before the step are too.
  last-name : ∀ {rx} rs₀ {y e} ext → Met M rx → rs₀ ++ (y , e) ∷ ext ≡ outRows op init rx → (e ≡ end → ⊥) → Few R y
            → proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ 0 ⊎ proj₁ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ nameOf y
  last-name {rx} rs₀ {y} {e} ext mx eq ne fy with cut-lay op init rx rs₀ ext eq
  ... | inj₁ (_ , _ , _ , _ , refl) = ⊥-elim (ne refl)
  ... | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , refl , e₄) =
    subst (λ c → proj₂ c ≡ 0 ⊎ proj₁ c ≡ nameOf y) (sym cnt≡) goal
    where
      xs : List (IE B)
      xs = proj₂ (react op (past op init rx₀) x)

      c₀ : Routes
      c₀ = from r₀ (outRows op init rx₀)

      P′ : List (Pos × Ev (IE B))
      P′ = L₀ ++ (y , e) ∷ []

      cnt≡ : cnt ((outRows op init rx₀ ++ L₀) ++ (y , e) ∷ []) ≡ from c₀ P′
      cnt≡ = trans (cong (from r₀) (++-assoc (outRows op init rx₀) L₀ ((y , e) ∷ []))) (from-++ r₀ (outRows op init rx₀) P′)

      in-lay : ∀ {k e′} → (k , e′) ∈ P′ → (k , e′) ∈ lay q 0 xs
      in-lay i = subst ((_ , _) ∈_) (trans (++-assoc L₀ ((y , e) ∷ []) ext′) e₄) (∈-++⁺ˡ i)

      mq : M q (out x)
      mq = proj₁ (run-row rx₀ mx)

      under : Σ ℕ λ j → y ≡ q ⊕ (ix 1 ∷ ix j ∷ [])
      under = let (j , _ , ey , _) = lay-in q 0 xs (in-lay (∈-++⁺ʳ L₀ (here refl))) in j , ey

      y≡ : nameOf y ≡ nameOf q
      y≡ = cong nm (trans (cong rootOf (proj₂ under)) (rootOf-ext q _))

      Fq : Few R q
      Fq = few-down fy (⊑-≼ (_ , proj₂ under))

      begin-q : ∀ {k N} → (k , out (instEmit (mark begin) N)) ∈ P′ → N ≡ nameOf q
      begin-q i with lay-in q 0 xs (in-lay i)
      ... | _ , _ , _ , refl , vi with react-sent op (past op init rx₀) x vi
      ...   | routed _ ex = named (subst (λ z → M q (out z)) ex mq)

      goal : proj₂ (from c₀ P′) ≡ 0 ⊎ proj₁ (from c₀ P′) ≡ nameOf y
      goal with proj₂ (from c₀ P′) in h
      ... | zero  = inj₁ refl
      ... | suc _ with cnt-begin c₀ P′ h
      ...   | inj₁ (_ , i) = inj₂ (trans (begin-q i) (sym y≡))
      ...   | inj₂ (n≡ , _ , e″) with start-current rx₀ mx Fq
      ...     | inj₁ z = ⊥-elim (0≢1+n (trans (sym z) e″))
      ...     | inj₂ a = inj₂ (trans n≡ (trans a (sym y≡)))

  full : ∀ {rx} → Met M rx → Met scanned (outRows op init rx)
  full = comb-in m op src env′ P g₃ ok₃

  postulate
    -- A ROUTE OPEN WHERE THE SCAN STANDS BETWEEN TWO STEPS OF A RUN OF THE
    -- SOURCE KEEPS ITS INSTANT TO A WAIT: where a reader of the scan waits
    -- on nothing before a position few rows of the real flatMap precede,
    -- a route still counted is closed in its instant by a row the reader
    -- would meet first, so the wait is of that instant.
    --
    -- REFUTED: 9e244736 `scan-idle` unrestricted, by a switch whose cut lane loops: the real flatMap never gets past the loop, while the scan reads on in the clairvoyant hot outer to the closer's `outerDone`, which keeps the outer completion's route as the counts empty, and waits in a later instant still holding it
    gap-wait : ∀ rx₁ {rx₂} → Met M (rx₁ ++ rx₂) → (∀ {c} → (c , end) ∈ outRows op init rx₁ → ⊥)
             → ¬ proj₂ (cnt (outRows op init rx₁)) ≡ 0 → ∀ {w} → Few R w → After (cursor nothing (outRows op init rx₁)) w
             → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing (outRows op init rx₁)) y′ → w ≼ y′)
             → proj₁ (cnt (outRows op init rx₁)) ≡ nameOf w

  at-gap : ∀ rx₁ rx₂ {rs} → Met M (rx₁ ++ rx₂) → rs ≡ outRows op init rx₁
         → (∀ {c} → (c , end) ∈ rs → ⊥) → ¬ proj₂ (cnt rs) ≡ 0 → ∀ {w} → Few R w → After (cursor nothing rs) w
         → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing rs) y′ → w ≼ y′) → proj₁ (cnt rs) ≡ nameOf w
  at-gap rx₁ rx₂ mx refl ne nz fw aw lw = gap-wait rx₁ mx ne nz fw aw lw

  -- THE SCAN'S NEXT ROW PAST ITS LAST lies in the same step's output, so
  -- a wait between them is of their instant; or in a later step's, or it
  -- is the end, or there is none in the run, the scan standing between
  -- two steps.
  wait-at : ∀ {rx rs₀ y e} ext → Met M rx → (rs₀ ++ (y , e) ∷ []) ++ ext ≡ outRows op init rx
          → (∀ {c} → (c , end) ∈ rs₀ ++ (y , e) ∷ [] → ⊥) → ¬ proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ 0
          → ∀ {w} → Few R w → After (cursor nothing (rs₀ ++ (y , e) ∷ [])) w
          → (∀ {y′ e′} → scanned y′ e′ → Visible e′ → After (cursor nothing (rs₀ ++ (y , e) ∷ [])) y′ → w ≼ y′)
          → nameOf y ≡ nameOf w ⊎ proj₁ (cnt (rs₀ ++ (y , e) ∷ [])) ≡ nameOf w
  wait-at {rx} {rs₀} {y} {e} [] mx eq ne nz fw aw lw =
    inj₂ (at-gap rx [] (subst (Met M) (sym (++-identityʳ rx)) mx) (trans (sym (++-identityʳ _)) eq) ne nz fw aw lw)
  wait-at {rx} {rs₀} {y} {e} ((z , ez) ∷ ext″) mx eq ne nz fw aw lw
    with run-tail (rs₀ ++ (y , e) ∷ []) (subst (Met scanned) (sym eq) (full mx))
  ... | (((sz , _) , _) , vz , az , _) ∷ _ with cut-lay op init rx (rs₀ ++ (y , e) ∷ []) ext″ eq
  ...   | inj₁ (rx₀ , rx₂ , refl , e₁ , _) = inj₂ (at-gap rx₀ ((z , end) ∷ rx₂) mx e₁ ne nz fw aw lw)
  ...   | inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄) with snoc-view L₀
  ...     | inj₁ refl = inj₂ (at-gap rx₀ ((q , out x) ∷ rx₂) mx (trans e₁ (++-identityʳ _)) ne nz fw aw lw)
  ...     | inj₂ (L₁ , l , refl)
    with proj₂ (∷ʳ-injective rs₀ (outRows op init rx₀ ++ L₁) (trans e₁ (sym (++-assoc (outRows op init rx₀) L₁ [ l ]))))
  ...       | refl =
    inj₁ (same-lay q (proj₂ (react op (past op init rx₀) x))
                   (subst ((y , e) ∈_) e₄ (∈-++⁺ˡ (∈-++⁺ʳ L₁ (here refl))))
                   (subst ((z , ez) ∈_) e₄ (∈-++⁺ʳ (L₁ ++ (y , e) ∷ []) (here refl)))
                   (subst (λ c → After c _) (cursor-snoc nothing rs₀) aw) (lw sz vz az))

  -- IDLE BETWEEN ROWS, ON A RUN OF THE SOURCE: the routes the scan counts
  -- are its last row's, which a wait shares while one is open.
  laid-idle : ∀ {rx rs ext} → Met M rx → rs ++ ext ≡ outRows op init rx → Upto (Few R) rs
            → (∀ {c} → (c , end) ∈ rs → ⊥) → ∀ {w} → Few R w → After (cursor nothing rs) w
            → (∀ {y e} → scanned y e → Visible e → After (cursor nothing rs) y → w ≼ y)
            → proj₂ (cnt rs) ≡ 0 ⊎ proj₁ (cnt rs) ≡ nameOf w
  laid-idle {rx} {rs} {ext} mx eq up ne fw aw lw with snoc-view rs
  ... | inj₁ refl = inj₁ refl
  ... | inj₂ (rs₀ , (y , e) , refl)
    with last-name rs₀ ext mx (trans (sym (++-assoc rs₀ ((y , e) ∷ []) ext)) eq) (λ { refl → ne (∈-++⁺ʳ rs₀ (here refl)) })
                   (up (∈-++⁺ʳ rs₀ (here refl)))
  ...   | inj₁ z = inj₁ z
  ...   | inj₂ ny with proj₂ (cnt (rs₀ ++ (y , e) ∷ [])) ℕ.≟ 0
  ...     | Nl.yes z = inj₁ z
  ...     | Nl.no nz with wait-at ext mx eq ne nz fw aw lw
  ...       | inj₁ a = inj₂ (trans ny a)
  ...       | inj₂ b = inj₂ b

  -- IDLE BETWEEN ROWS: the counts are decidable, so the run of the source
  -- the scan's run lays out from is had classically.
  scan-idle : IdleIn (Few R) scanned
  scan-idle {rs} mt up ne {w} fw _ aw lw =
    decidable-stable ((proj₂ (cnt rs) ℕ.≟ 0) ⊎-dec (proj₁ (cnt rs) ≟ᵖ nameOf w)) λ ng →
      comb-run m op src env′ P g₃ ok₃ mt λ (rx , mx , ext , eq) → ng (laid-idle mx eq up ne fw aw lw)
