{-# OPTIONS --safe --guardedness #-}

-- BEFORE ITS FIRST OVERRUN, A CUT IS THE PROGRAM.  Where no overrun lies
-- at or before an instant, the cut and the meaning have the same rows up
-- to it (`agree`): each operator reads its parts at or before a row
-- only, and a leaf's rows the cut stops short of are overruns.
--
-- The two read scopes of their own, agreeing up to the bound, so one
-- world of hot rows holds both (`Scope`): a connect's body reads the
-- cut's source rows on one side and the meaning's on the other.
module simultaneous.OverrunAgree where

open import Data.Bool using (T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; [_])
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _<_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import Tree using (Obs; FlatOp; Later; mergeᶠ; switchᶠ; exhaustᶠ; cold; empty; of; map; scan; takeWhile; flatMap; connect; connected; defer)
open import denotation.Position using (Pos; ix; tick; _⊕_)
open import denotation.Events using (Timeline; fixed; fresh)
open import denotation.EmissionSet using (EmissionSet; out; Den; hot; enter; DenEnv; ⟦_⟧; Proper; _≼_)
import denotation.EmissionSet as ES
open import simultaneous.CutEnv using (good-cons; GoodEnv)
open import denotation.Laws using (EnvAg; InvEnv; inv-cons; ag-cons; hot-causal; map-ag; scan-ag; take-ag; conn-ag; defer-ag; defer-lim; inv-⟦⟧)
open import denotation.Laws.Modulus using (AgreeTo; ⟨_⟩; upto; AgreeTo-sym; AgreeTo-trans; ag-down; trunc-to; ≺→≼; ≼-refl)
open import denotation.Laws.Worlds using (Ok; InvAt; InvD; Lawful; Hots; _∪ʰ_; world-after; ok-step; ok-in; inv-widen)
open import denotation.Laws.Ticks using (tick-≼; w-mono; ok-mono)
open import denotation.Laws.Connect using (module Apart) renaming (lawful to src-lawful)
open import denotation.Laws.ConnectNe using (proper-ag)
open import denotation.Laws.Cut using (capprox; capprox-is; Step; inv-cut; spinN; spinN-inv)
open import denotation.Laws.Join using (module Join; module BOk)
import quickcheck.Tabled as Tb
open import quickcheck.Tabled using (hotOf)
open import quickcheck.Tabled.Exact using (EnvRel; []; _∷_; truncate-exact; rejoin-exact; proper-exact)
open import quickcheck.Tabled.Exact.Base using (Exact; sound; complete)
open import simultaneous.Listing using (listC; listC-ok; listC-exact; UncutEnv)
open import simultaneous.ListTR using (laneD; self-exact; tr-in; tr-out)
open import simultaneous.TableKit using (TR)
open import simultaneous.Overrun using (Over; After; Seat; outer; lane; source; body)

------------------------------------------------------------------------
-- A cut's own rows, listed and entered

same-exact : ∀ {A Q} {l : Tb.Listed A} {t t′ : EmissionSet A} → Exact l t → Exact l t′ → AgreeTo Q t t′
same-exact e e′ = ⟨ (λ _ → (λ x → sound e′ (complete e x)) , (λ x → sound e (complete e′ x))) ⟩

module _ {Γ A} K n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρC : DenEnv Γ} (ex : EnvRel ρL ρC) (uρ : UncutEnv ρL) {Q} where
  listed-ag : ∀ p → AgreeTo Q (enter (capprox K n o ρC) p) (TR (listC K n o ρL p))
  listed-ag p = ⟨ (λ _ → tr-out K n o ex uρ p , tr-in K n o ex uρ p) ⟩

module _ {Γ A B} K n (f : A → Obs Timeline Γ B) {ρL : All Tb.Listed Γ} {ρC : DenEnv Γ} (ex : EnvRel ρL ρC) (uρ : UncutEnv ρL) {Q} where
  lane-ag : ∀ a s → AgreeTo Q (enter (capprox K n (f a) ρC) s) (enter (laneD K n f ρL a) s)
  lane-ag a s with listC-ok K n (f a) uρ s
  ... | l , eq , ul = same-exact (listC-exact K n (f a) ex s eq ul) (truncate-exact (self-exact eq) ul)

------------------------------------------------------------------------
-- Scopes agreeing

record Scope {Γ} (Q : Pos) (H : Pos → Set) (ρC ρD : DenEnv Γ) : Set₁ where
  field
    invC : InvEnv H ρC
    good : GoodEnv ρD
    hots : ∀ {h} → Hots ρD h → H h
    ag   : EnvAg Q ρC ρD
open Scope

-- Nothing lies before a subscription past the bound.
none : ∀ {A H} Q p (d : Den A) → InvD H d → Ok H p → tick Q < tick p → ∀ {y e} → enter d p y e → y ≼ Q → ⊥
none Q p d I ok lt {y} x yQ = ℕP.<-irrefl refl (ℕP.<-≤-trans lt (ℕP.≤-trans (tick-≼ {p} {y} (≺→≼ {p} {y} (world-after (InvAt.world (I p ok) x) (InvAt.real (I p ok) x)))) (tick-≼ {y} {Q} yQ)))

-- A CONNECT'S BODY'S SCOPE: each side's source rows, before its own rest.
module Body {Γ A Q H} {ρC ρD : DenEnv Γ} (S : Scope Q H ρC ρD) K n (s : Obs Timeline Γ A) (p : Pos) (ok : Ok H p)
            (aσ : AgreeTo Q (enter (capprox K n s ρC) (p ⊕ [ ix 1 ])) (enter (⟦ s ⟧ ρD) (p ⊕ [ ix 1 ]))) where
  σC σD : EmissionSet A
  σC = Proper (enter (capprox K n s ρC) (p ⊕ [ ix 1 ]))
  σD = Proper (enter (⟦ s ⟧ ρD) (p ⊕ [ ix 1 ]))

  IC : InvD H (capprox K n s ρC)
  IC = inv-cut K n s ρC (invC S)

  ID : InvD (Hots ρD) (⟦ s ⟧ ρD)
  ID = inv-⟦⟧ s ρD (good S)

  okD : Ok (Hots ρD) p
  okD = ok-mono (hots S) ok

  LC : Lawful σC
  LC = src-lawful {s = capprox K n s ρC} {F = λ h → capprox K n (connected′) (h ∷ ρC)} IC (λ L → inv-cut K n connected′ (hot _ ∷ ρC) (inv-cons L (invC S))) p ok
    where connected′ = empty {C = Timeline} {A = A}

  LD : Lawful σD
  LD = src-lawful {s = ⟦ s ⟧ ρD} {F = λ h → ⟦ empty {C = Timeline} {A = A} ⟧ (h ∷ ρD)} ID (λ L → inv-⟦⟧ (empty {C = Timeline} {A = A}) (hot _ ∷ ρD) (good-cons L (good S))) p okD

  H′ : Pos → Set
  H′ = (H ∪ʰ σC) ∪ʰ σD

  scope : Scope Q H′ (hot σC ∷ ρC) (hot σD ∷ ρD)
  scope = record
    { invC = λ i → inv-widen {t = σD} {d = lookup (hot σC ∷ ρC) i} (inv-cons {ρ = ρC} LC (invC S) i)
    ; good = good-cons LD (good S)
    ; hots = λ { (inj₁ x) → inj₁ x ; (inj₂ h) → inj₂ (inj₂ (hots S h)) }
    ; ag   = ag-cons (hot-causal (proper-ag aσ)) (ag S) }

  either : EmissionSet A
  either k e = σC k e ⊎ σD k e

  ok₀ : Ok H′ (p ⊕ [ ix 0 ])
  ok₀ = ok-mono (λ { (inj₁ (e , x)) → inj₁ (e , inj₂ x) ; (inj₂ (inj₁ (e , x))) → inj₁ (e , inj₁ x) ; (inj₂ (inj₂ h)) → inj₂ h })
          (Apart.ok₀ {H = H} either p ok
            λ { (inj₁ x) → InvAt.world (IC r (ok-step p ok)) (proj₁ x)
              ; (inj₂ x) → w-mono (hots S) (InvAt.world (ID r (ok-step p okD)) (proj₁ x)) })
    where r = p ⊕ [ ix 1 ]

------------------------------------------------------------------------
-- The agreement

agree : ∀ {Γ A} K n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρC ρD : DenEnv Γ} → EnvRel ρL ρC → UncutEnv ρL
      → ∀ {Q H} → Scope Q H ρC ρD → ∀ p → Ok H p → After (Over K n o ρL p) (tick Q)
      → AgreeTo Q (enter (capprox K n o ρC) p) (enter (⟦ o ⟧ ρD) p)

-- One former, over its parts.
agree-step : ∀ {Γ A} K n (o : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρC ρD : DenEnv Γ} → EnvRel ρL ρC → UncutEnv ρL
           → ∀ {Q H} → Scope Q H ρC ρD → ∀ p → Ok H p → After (Over K n o ρL p) (tick Q)
           → AgreeTo Q (enter (Step K n o ρC) p) (enter (⟦ o ⟧ ρD) p)

agree K n o {ρC = ρC} {ρD} ex u {Q} S p ok cl = subst (λ d → AgreeTo Q (enter d p) (enter (⟦ o ⟧ ρD) p)) (sym (capprox-is K n o ρC)) (agree-step K n o ex u S p ok cl)

-- A flatMap's lanes, each where its outer subscribes it.
module Lanes {Γ A B} K n (op : FlatOp) (f : A → Obs Timeline Γ B) (s : Obs Timeline Γ A) {ρL : All Tb.Listed Γ} {ρC ρD : DenEnv Γ} (ex : EnvRel ρL ρC) (u : UncutEnv ρL)
             {Q H} (S : Scope Q H ρC ρD) p (ok : Ok H p) (cl : After (Over K n (flatMap op f s) ρL p) (tick Q)) where
  oC oD oL : EmissionSet A
  oC = enter (capprox K n s ρC) p
  oD = enter (⟦ s ⟧ ρD) p
  oL = TR (listC K n s ρL p)

  fC fD fL : A → Den B
  fC a = capprox K n (f a) ρC
  fD a = ⟦ f a ⟧ ρD
  fL   = laneD K n f ρL

  ao : AgreeTo Q oC oD
  ao = agree K n s ex u S p ok λ v → cl (outer v)

  al : ∀ {R} → AgreeTo R oC oL
  al = listed-ag K n s ex u p

  Is : InvD H (capprox K n s ρC)
  Is = inv-cut K n s ρC (invC S)

  If : ∀ a → InvD H (fC a)
  If a = inv-cut K n (f a) ρC (invC S)

  val-ok : ∀ {q a} → oC q (out a) → Ok H (q ⊕ [ ix 1 ])
  val-ok {q} x = ok-step q (ok-in ok (InvAt.world (Is p ok) x) (InvAt.real (Is p ok) x))

  at : ∀ {q a t} → Seat op fL oL q a t → Ok H t → AgreeTo Q (enter (fC a) t) (enter (fD a) t)
  at {a = a} {t} st k = agree K n (f a) ex u S t k λ v → cl (lane st v)

  listed : ∀ {R} a t → AgreeTo R (enter (fC a) t) (enter (fL a) t)
  listed a t = lane-ag K n f ex u a t

  oL← : ∀ {q e} → oC q e → oL q e
  oL← = tr-out K n s ex u p

agree-step K n (cold (fixed m)) {ρL} ex u {Q} S p ok cl =
  trunc-to ⟨ (λ {y} yQ → proj₁ , λ x → x , ℕP.≰⇒> λ ge → ℕP.<-irrefl refl (ℕP.<-≤-trans (cl (_ , x , ge)) (tick-≼ {y} {Q} yQ))) ⟩
agree-step K n (cold (fresh f))  ex u S p ok cl = ⟨ (λ _ → (λ x → x) , (λ x → x)) ⟩
agree-step K n empty             ex u S p ok cl = ⟨ (λ _ → (λ x → x) , (λ x → x)) ⟩
agree-step K n (of xs)           ex u S p ok cl = ⟨ (λ _ → (λ x → x) , (λ x → x)) ⟩
agree-step K n (map f s)         ex u S p ok cl = trunc-to (map-ag f (agree K n s ex u S p ok cl))
agree-step K n (scan f z s)      ex u S p ok cl = trunc-to (scan-ag f z (agree K n s ex u S p ok cl))
agree-step K n (takeWhile i k s) ex u S p ok cl = trunc-to (take-ag i k (agree K n s ex u S p ok cl))
agree-step K n (flatMap {A = A} {B} (mergeᶠ nothing) f s) ex u {Q} S p ok cl = trunc-to (agreeʲ L.ao lanesʲ)
  where
    module L = Lanes K n (mergeᶠ nothing) f s ex u S p ok cl
    open Join.MergeJ {A} {B} Q using (Lanes; lanes) renaming (agree to agreeʲ)
    lanesʲ : Lanes L.oC L.fC L.fD
    lanesʲ = lanes (λ x _ _ kQ _ → ag-down kQ (L.at (L.oL← x , refl) (L.val-ok x))) (λ {q} {a} {k} x _ _ kQ _ _ → upto (L.at (L.oL← x , refl) (L.val-ok x)) {k} kQ)
agree-step K n (flatMap {A = A} {B} (mergeᶠ (just j)) f s) {ρC = ρC} ex u {Q} S p ok cl = trunc-to (BP.agree L.ao lanesʲ)
  where
    module L = Lanes K n (mergeᶠ (just j)) f s ex u S p ok cl
    open Join.BoundedJ {A} {B} Q j using (Lanes; lanes; sub-to; stem-≼; module BP)
    open BOk {A} {B} j {g = L.fC} {d = capprox K n s ρC} L.Is L.If p ok using (sub-ok)
    laneL : Lanes L.oC L.fC L.fL
    laneL = lanes λ {_} {_} {t} {a} _ _ → L.listed a t
    lanesʲ : Lanes L.oC L.fC L.fD
    lanesʲ = lanes λ {i} {q} {t} sb tQ → L.at (i , sub-to L.al laneL (stem-≼ t tQ) sb) (sub-ok sb)
agree-step K n (flatMap {A = A} {B} switchᶠ f s) ex u {Q} S p ok cl = trunc-to (agreeʲ L.ao lanesʲ)
  where
    module L = Lanes K n switchᶠ f s ex u S p ok cl
    open Join.SwitchJ {A} {B} Q using (Lanes; lanes) renaming (agree to agreeʲ)
    lanesʲ : Lanes L.oC L.fC L.fD
    lanesʲ = lanes (λ x _ _ kQ _ → ag-down kQ (L.at (L.oL← x , refl) (L.val-ok x))) (λ {q} {a} {k} x _ _ kQ _ _ → upto (L.at (L.oL← x , refl) (L.val-ok x)) {k} kQ)
agree-step K n (flatMap {A = A} {B} exhaustᶠ f s) ex u {Q} S p ok cl = trunc-to (agreeʲ L.ao lanesʲ)
  where
    module L = Lanes K n exhaustᶠ f s ex u S p ok cl
    open Join.ExhaustJ {A} {B} Q using (Lanes; lanes; runs-to) renaming (agree to agreeʲ)
    laneL : Lanes L.oC L.fC L.fL
    laneL = lanes (λ {q} {a} _ _ _ _ _ → L.listed a (q ⊕ [ ix 1 ])) (λ {q} {a} {k} _ _ _ kQ _ _ → upto (L.listed {Q} a (q ⊕ [ ix 1 ])) {k} kQ)
    run→ : ∀ q → q ≼ Q → ES.Exhaust.Run L.fC L.oC q → ES.Exhaust.Run L.fL L.oL q
    run→ = runs-to L.al laneL
    at : ∀ {q a} → L.oC q (out a) → ES.Exhaust.Run L.fC L.oC q → q ≼ Q → AgreeTo Q (enter (L.fC a) (q ⊕ [ ix 1 ])) (enter (L.fD a) (q ⊕ [ ix 1 ]))
    at {q} x r qQ = L.at (L.oL← x , run→ q qQ r , refl) (L.val-ok x)
    lanesʲ : Lanes L.oC L.fC L.fD
    lanesʲ = lanes (λ x r qQ kQ _ → ag-down kQ (at x r qQ)) (λ {q} {a} {k} x r qQ kQ _ _ → upto (at x r qQ) {k} kQ)
agree-step K n (connect s b) {ρL} {ρC} ex u {Q} S p ok cl with listC-ok K n s u (p ⊕ [ ix 1 ])
... | l , eq , ul = trunc-to (conn-ag p aσ (agree K n b env (ul , u) B.scope (p ⊕ [ ix 0 ]) B.ok₀ λ v → cl (body eq v)))
  where
    aσ = agree K n s ex u S (p ⊕ [ ix 1 ]) (ok-step p ok) λ v → cl (source v)
    module B = Body S K n s p ok aσ
    env : EnvRel (hotOf l ∷ ρL) (hot B.σC ∷ ρC)
    env = (λ p′ → truncate-exact (rejoin-exact (proper-exact (listC-exact K n s ex (p ⊕ [ ix 1 ]) eq)) p′)) ∷ ex
agree-step K n (connected i)     ex u S p ok cl = ag S i p
agree-step K zero (defer l) {ρD = ρD} ex u {Q} S p ok cl =
  ⟨ (λ {y} {e} yQ → (λ x → ⊥-elim (none Q p (spinN K) (spinN-inv K) ok (cl refl) {y} {e} x yQ))
                  , (λ x → ⊥-elim (none Q p (⟦ defer l ⟧ ρD) (inv-⟦⟧ (defer l) ρD (good S)) (ok-mono (hots S) ok) (cl refl) {y} {e} x yQ))) ⟩
agree-step K (suc n) (defer l) {ρC = ρC} {ρD} ex u {Q} S p ok cl =
  AgreeTo-trans (trunc-to (defer-ag p {capprox K n (Later.force l) ρC} {⟦ Later.force l ⟧ ρD} (agree K n (Later.force l) ex u S (p ⊕ [ ix 1 ]) (ok-step p ok) cl)))
                ⟨ (λ _ → let (to , from) = defer-lim l ρD (good S) p (ok-mono (hots S) ok) in from , to) ⟩

------------------------------------------------------------------------
-- A closed program's

-- A CUT IS THE PROGRAM UP TO ANY INSTANT IT DOES NOT OVERRUN BY.
cut-ag : ∀ {A} K n (o : Obs Timeline [] A) p → Ok (Hots []) p → ∀ {Q} → After (Over K n o [] p) (tick Q)
       → AgreeTo Q (enter (capprox K n o []) p) (enter (⟦ o ⟧ []) p)
cut-ag K n o p ok {Q} cl = agree K n o [] tt scope p ok cl
  where
    scope : Scope Q (Hots []) [] []
    scope = record { invC = λ () ; good = λ () ; hots = λ () ; ag = λ () }

-- Its listing shows the program's rows that far.
closed-cut : ∀ {A} K n (o : Obs Timeline [] A) p → Ok (Hots []) p → ∀ {T} → After (Over K n o [] p) T
           → ∀ {k e} → tick k ≤ T → (enter (⟦ o ⟧ []) p k e → TR (listC K n o [] p) k e) × (TR (listC K n o [] p) k e → enter (⟦ o ⟧ []) p k e)
closed-cut K n o p ok cl {k} le =
  upto (AgreeTo-trans (AgreeTo-sym (cut-ag K n o p ok λ v → ℕP.≤-<-trans le (cl v))) (listed-ag K n o [] tt p)) {k} (≼-refl {k})
