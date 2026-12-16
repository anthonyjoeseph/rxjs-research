{-# OPTIONS --guardedness #-}

-- THE SCAN'S DEAD INSTANT STAYS DEAD (`CombDrop`): past a point where the
-- routes the scan has sent run out, a closing row of their instant (a
-- value, a completion, the end) would need them counted again, so a begin
-- of the instant past the point; every begin between is of the instant,
-- the first is a re-begin the scan sends with its counters empty, past the
-- last drop of its counters (`simultaneous.FlatDrop`), which no row the
-- scan opens on, of the instant, follows: a lane's (`simultaneous.LaneDrop`),
-- the outer's completion, or the source's end (`end-dead`). With none, the
-- row finds the counters empty, which the branches' own counts
-- (`value-open`, `end-open`) rule out outside the exempt bursts. Inside
-- one, the subscription holds the route above.
module simultaneous.EndDrop where

open import Data.List using (List; []; _∷_; _++_; [_])
import Data.List as L
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-∃++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat as ℕ
open import Data.Nat.Properties using (0≢1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (true; false)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
import Relation.Nullary as Nl
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_; _∙_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (hot; enter; DenEnv; Ev; out; end; Few; _≺_)
open import denotation.Laws.Worlds using (Hots; GoodEnv; Ok; Lawful; InvAt; _⊑_)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.BoundedInv using (end-uniq)
open import simultaneous.SObs using (lone; module Elaborate; Flat; outerB; laneB; closeB)
open import simultaneous.InstEmit using (instEmit; mark; begin; outerDone; completed)
open import simultaneous.Relations using (Met)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (exI-root; Held; Early; Placed; Ex; ExI; Closes; cl-end; cl-done; ex-exI; exI-ext; nameOf; nm; cnt)
open import simultaneous.Readings using (rootOf; instantOf)
open import simultaneous.HeldComb using (ev; CombIn; RunHeld; outRows; init; from; past; lay; lay-in; from-++; run-row; laid-in; laid; ended;
  ShutRun; ShutEndRun; Local; Locals; locals-runs; local-end; walk; step-local; inv-past)
open import simultaneous.HeldIn using (Upto)
open import simultaneous.FlatSim using (react-sent; Sent; passed; routed; minted; tot)
open import simultaneous.FlatDrop using (Dry; last-drop′)
open import simultaneous.FlatLanes using (BProj)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldIdle using (CutLay; cut-lay)
open import simultaneous.WaitIdle using (outRows-++)
open import simultaneous.ScanPast using (run-catch)
open import simultaneous.HeldTake using (++-split′)
open import simultaneous.Counts using (Shuts; s-value; s-done)
open import simultaneous.LaneHelp using (bproj-++)
open import simultaneous.HeldBase using (EnvHeld; Fresh)
open import simultaneous.HeldFirst using (FirstBegun; IH)
open import simultaneous.HeldConnEv using (module FlatHots)
open import simultaneous.HeldSrc using (module CombSrc; Opens; o-value; o-done)
open import simultaneous.CombSent using (closing-mark)
open import simultaneous.Layers using () renaming (run-row to run-row∈)
open import simultaneous.HeldReal using (module CombReal)
open import simultaneous.HeldShut using (module CombShut; name-stays; first-rise; Rise; single-lay)
open import simultaneous.HeldLast using (module LastEnd)
open import simultaneous.HeldEnd using (module CombEnd)
open import simultaneous.LaneDrop using (module LaneDrop)
open import simultaneous.LaneDead using (module LaneDead)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (AIE; IE; Input; Out; react; opening)

-- A row the scan sends closing an instant: a value, a completion, its end.
data SRow {B : Set} : Ev (IE B) → Set where
  sr-out : ∀ {v} → Shuts v → SRow (out v)
  sr-end : SRow end

sr-shuts : ∀ {B} {v : IE B} → SRow (out v) → Shuts v
sr-shuts (sr-out s) = s

closes-sr : ∀ {B} {e : Ev (IE B)} → Closes e → SRow e
closes-sr cl-end  = sr-end
closes-sr cl-done = sr-out s-done

-- A closing row the scan sends passes a closing row it reads.
sent-opens : ∀ {B} {x : Maybe (Input B)} {v} → Sent x v → Shuts v → Σ _ λ b → Σ (IE B) λ x′ → x ≡ just (inj₁ (b , x′)) × Opens x′
sent-opens (passed {b = b} e)   s-value = b , _ , e , o-value
sent-opens (routed {b = b} _ e) s-done  = b , _ , e , o-done
sent-opens minted               ()

-- The scan sends a closing row it reads on alone.
one-lay : ∀ {B} op {b} {x : IE B} → Opens x → ∀ S → Σ (IE B) λ v → proj₂ (react op S (just (inj₁ (b , x)))) ≡ v ∷ []
one-lay op o-value S = _ , refl
one-lay op o-done  S = _ , refl

-- What lies before a row of a step laying out one row is the run before it.
alone-rows : ∀ {B} op {o : Out B} rx₀ {q b x′ L₀ y ext′ rs₀} → Opens x′ → rs₀ ≡ outRows op o rx₀ ++ L₀
           → L₀ ++ y ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op o rx₀) (just (inj₁ (b , x′))))) → rs₀ ≡ outRows op o rx₀
alone-rows op {o} rx₀ {q} {L₀ = L₀} ox e₁ e₄ =
  trans e₁ (trans (cong (outRows op o rx₀ ++_) (single-lay L₀ (trans e₄ (cong (lay q 0) (proj₂ (one-lay op ox (past op o rx₀))))))) (++-identityʳ _))

module CombDrop (m : Maybe ℕ) {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (op : FlatOp) (f : A → Obs Timeline Γ B)
               (s : Obs Timeline Γ A) (env : DenEnv Δ) (cs : List Pos) (gd : GoodEnv env) (eh : EnvHeld ρ env cs)
               (hf : ∀ a {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ (f a)) (hs : ∀ {Δ′} (ρ′ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ′) → IH m ρ′ s)
               (p : Pos) (ok : Ok (Hots env) p) (fr : Fresh eh p) (ep : Early p)
               (H₁ : Held (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
                          ((FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]) ∷ p ∷ cs)) (T₁ : FirstBegun eh (enter (ev m (FlatHots.trig m ρ op f s env p) (FlatHots.env₀ m ρ op f s env p)) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ])) (FlatHots.c m ρ op f s env p ⊕ [ ix 1 ]))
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
    using (named; cs′; I-M; I₁; module OS; met-before; end-free; m-rows; close-marks; close; late; mdone; outer-held-at)
  open CombReal m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (early; ends; value-open; over-open; start-current)
  open CombShut m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (value-lane; nc-of; out-named; between-N; zero-tot; rest-rows; rebegun)
  open LastEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (Row; odx; done-x; Last; module Last; off-ex)
  open CombEnd m ρ op f s env cs gd eh hf p ok fr ep H₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (EndTot; Idle; end-met; ⊑-inst; ⊑-name; last-span; last-done; last-on; od-one; OuterRan; outer-ran; end-idle; end-under; end-open)
  open LaneDrop m ρ op f s env cs gd eh hf hs p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃
    using (dead-drop; outer-origin; outer-row-dead)
  open LaneDead m ρ op f s env cs gd eh hf p ok fr ep H₁ T₁ tp L₁ L₂ L₃ ok₁ ok₂ ok₃ ep₃ using (l-shuts; l-end; o-close; or-end; begun; begin-proj; done-row)

  -- A row the source meets that the scan opens on: a closing row of a
  -- branch, or the source's end.
  data MRowC : Ev (Maybe (Input B)) → Set where
    mc-out : ∀ {b x} → Opens x → MRowC (out (just (inj₁ (b , x))))
    mc-end : MRowC end

  -- The scan at the drop counts none of its instant.
  dry-tot : ∀ {S n} → Dry S n → ∀ {k} → tot S ≡ suc k → ⊥
  dry-tot d e = 0≢1+n (trans (sym (proj₁ (proj₂ (proj₂ d)))) e)

  -- THE SOURCE'S END OF A DROPPED INSTANT, past the drop, outside the
  -- exempt instants, never comes: it finds the closer's `outerDone` past
  -- the drop; past it, a lane busy at the mark ends in a last `laneDone`,
  -- past the drop (`dead-drop`) or before it, leaving routes counted at
  -- the drop; with none busy, the mark past the drop finds the outer's
  -- count of the instant held, which the outer's begin before the drop
  -- (`outer-origin`) opened.
  -- The end past a busy mark: a lane's last `laneDone` places it.
  end-busy-at : ∀ rx₀ r₁′ r₁ r₂ {Q rx₂ z n′} → r₁ ++ (z , out (odx n′)) ∷ r₂ ≡ rx₀ ++ r₁′
         → Met M ((r₁ ++ (z , out (odx n′)) ∷ r₂) ++ (Q , end) ∷ rx₂)
         → ∀ {n} → Dry (proj₁ (past op init rx₀)) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
         → nameOf Q ≡ n → ¬ ExI cs′ Q → M z (out (odx n′)) → z ≺ Q → Idle r₁ ≡ false → ⊥
  end-busy-at rx₀ r₁′ r₁ r₂ {Q} {rx₂} {z} {n′} ea mt {n} d bk nq nx mz zq h =
    last-done r₁ mt (off-ex ne) h λ L → last-span r₁ mt ne L λ sp → busy L sp
    where
      ne : ¬ Ex cs′ Q
      ne e = nx (ex-exI e)

      busy : (L : Last r₂) → instantOf (Last.dl L) ≡ instantOf Q × ¬ Ex cs′ (Last.dl L) → ⊥
      busy L sp = place (++-split′ rx₀ r₁′ ra row post (trans (sym ea) rx≡))
        where
          open Last L

          row : Row
          row = (dl , out (done-x kd nl))

          ra : List Row
          ra = r₁ ++ (z , out (odx n′)) ∷ pre

          rx≡ : r₁ ++ (z , out (odx n′)) ∷ r₂ ≡ ra ++ row ∷ post
          rx≡ = trans (cong (λ w → r₁ ++ (z , out (odx n′)) ∷ w) split-l) (sym (++-assoc r₁ ((z , out (odx n′)) ∷ pre) (row ∷ post)))

          place : (Σ (List Row) λ w → ra ≡ rx₀ ++ w × r₁′ ≡ w ++ row ∷ post) ⊎ (Σ (List Row) λ w → rx₀ ≡ ra ++ row ∷ w × post ≡ w ++ r₁′) → ⊥
          place (inj₁ (w , _ , r₁′≡)) =
            dead-drop rx₀ (subst (Met M) (trans (cong (_++ (Q , end) ∷ rx₂) ea) (++-assoc rx₀ r₁′ _)) mt) d bk
              (∈-++⁺ˡ (subst (_ ∈_) (sym r₁′≡) (∈-++⁺ʳ w (here refl)))) l-end
              (trans (cong (λ I → nm (I ∙ [])) (proj₁ sp)) nq) (λ x → nx (exI-root (cong (_∙ []) (proj₁ sp)) x))
          place (inj₂ (w , rx₀≡ , post≡)) =
            dry-tot {proj₁ (past op init rx₀)} d (proj₂ (proj₂ (subst (λ r → EndTot r Q) (sym rx₀≡) (last-on r₁ mt ne L sp w post≡))))

  -- The end past an idle mark: the outer's count of the instant is held.
  end-idle-at : ∀ rx₀ r₁′ r₁ r₂ {Q rx₂ z n′} → r₁ ++ (z , out (odx n′)) ∷ r₂ ≡ rx₀ ++ r₁′
         → Met M ((r₁ ++ (z , out (odx n′)) ∷ r₂) ++ (Q , end) ∷ rx₂)
         → ∀ {n} → Dry (proj₁ (past op init rx₀)) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
         → nameOf Q ≡ n → ¬ ExI cs′ Q → M z (out (odx n′)) → z ≺ Q → Idle r₁ ≡ true → ⊥
  end-idle-at rx₀ r₁′ r₁ r₂ {Q} {rx₂} {z} {n′} ea mt {n} d bk nq nx mz zq h =
    idle (++-split′ rx₀ r₁′ r₁ (z , out (odx n′)) r₂ (sym ea))
    where
      ne : ¬ Ex cs′ Q
      ne e = nx (ex-exI e)

      und : Σ Pos λ y → σ₁ y end × y ⊑ Q
      und = end-under _ mt ne r₁ mt h

      idle : (Σ _ λ w → r₁ ≡ rx₀ ++ w × r₁′ ≡ w ++ (z , out (odx n′)) ∷ r₂) ⊎ (Σ _ λ w → rx₀ ≡ r₁ ++ (z , out (odx n′)) ∷ w × r₂ ≡ w ++ r₁′) → ⊥
      idle (inj₂ (w , rx₀≡ , r₂≡)) =
        dry-tot {proj₁ (past op init rx₀)} d (proj₂ (proj₂ (subst (λ r → EndTot r Q) (sym rx₀≡) (end-idle r₁ mt mz zq ne h und w r₂≡))))
      idle (inj₁ (w , r₁≡ , r₁′≡)) =
        outer-origin rx₀ w mxz o-close d bk ry yz ny nxy λ (b , bi) →
          let (rsa , rsb , rs≡ , pa , _) = bproj-++ rx₀ (subst (λ r → BProj outerB (opening {A} {B}) OS.J r rs₀) r₁≡ pr₀)
              (x₀ , x₀i) = begin-proj pa (b , bi)
              ranA = subst (Met σ₁) (trans (cong (_++ (y , end) ∷ []) rs≡) (++-assoc rsa rsb _)) ran
              (kk , cov) = begun ranA or-end x₀i ny nxy
              (_ , _ , o) = outer-held-at rx₀ ⊤ mxz z bz (λ _ _ → tt) (λ _ → proj₁ (proj₂ d)) nod rsa pa
                               (trans cov (cong (_, suc kk) (sym (trans (⊑-name yz) ny))))
          in dry-tot {proj₁ (past op init rx₀)} d (cong (λ x → x ℕ.+ Flat.lanes S ℕ.+ Flat.held S ℕ.+ Flat.parked S) o)
        where
          S = proj₁ (past op init rx₀)

          OR : OuterRan r₁ z
          OR = outer-ran r₁ (subst (Met M) (++-assoc r₁ ((z , out (odx n′)) ∷ r₂) ((Q , end) ∷ rx₂)) mt) mz
          open OuterRan OR using (y; ry; yz; ran) renaming (rs to rs₀; pr to pr₀)

          yQ : y ⊑ Q
          yQ = let (y′ , ry′ , u) = und in subst (_⊑ Q) (end-uniq I₁ (proj₁ ry′) (proj₁ ry)) u

          ny : nameOf y ≡ n
          ny = trans (sym (⊑-name yQ)) nq

          nxy : ¬ ExI cs′ y
          nxy x = nx (exI-root (cong (_∙ []) (sym (⊑-inst yQ))) x)

          rest≡ : rx₀ ++ w ++ (z , out (odx n′)) ∷ (r₂ ++ (Q , end) ∷ rx₂) ≡ (r₁ ++ (z , out (odx n′)) ∷ r₂) ++ (Q , end) ∷ rx₂
          rest≡ = trans (sym (++-assoc rx₀ w _)) (trans (cong (_++ (z , out (odx n′)) ∷ (r₂ ++ (Q , end) ∷ rx₂)) (sym r₁≡))
                    (sym (++-assoc r₁ ((z , out (odx n′)) ∷ r₂) ((Q , end) ∷ rx₂))))

          mxz : Met M (rx₀ ++ w ++ (z , out (odx n′)) ∷ (r₂ ++ (Q , end) ∷ rx₂))
          mxz = subst (Met M) (sym rest≡) mt

          bz : ∀ {k′ e′} → (k′ , e′) ∈ rx₀ → k′ ≺ z
          bz i = met-before (rx₀ ++ w) (subst (Met M) (sym (++-assoc rx₀ w _)) mxz) (∈-++⁺ˡ i)

          nod : ∀ {k′ n″} → M k′ (out (just (inj₁ (closeB , instEmit (mark outerDone) n″)))) → k′ ≺ z → instantOf k′ ≡ instantOf z → ⊥
          nod {k′} mk kz _ = ≺-irrefl {z} (subst (_≺ z) (od-one mk mz) kz)

  end-in : ∀ rx₀ r₁′ rx₁ {Q rx₂} → rx₁ ≡ rx₀ ++ r₁′ → Met M (rx₁ ++ (Q , end) ∷ rx₂)
         → ∀ {n} → Dry (proj₁ (past op init rx₀)) n → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
         → nameOf Q ≡ n → ¬ ExI cs′ Q → ∀ {z n′} → M z (out (odx n′)) → z ≺ Q → ⊥
  end-in rx₀ r₁′ rx₁ {Q} {rx₂} ea mt {n} d bk nq nx {z} {n′} mz zq with run-catch rx₁ mt mz tt tt zq
  ... | r₁ , r₂ , e″ , refl with InvAt.func I-M (proj₁ (run-row∈ mt (∈-++⁺ˡ (∈-++⁺ʳ r₁ (here refl))))) mz
  ...   | refl with Idle r₁ in h
  ...     | false = end-busy-at rx₀ r₁′ r₁ r₂ ea mt d bk nq nx mz zq h
  ...     | true  = end-idle-at rx₀ r₁′ r₁ r₂ ea mt d bk nq nx mz zq h

  end-dead : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (proj₁ (past op init rx₀)) n
           → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
           → ∀ {Q} → (Q , end) ∈ rest → nameOf Q ≡ n → ¬ ExI cs′ Q → ⊥
  end-dead rx₀ mx d bk qi nq nx with ∈-∃++ qi
  ... | r₁′ , rx₂ , refl =
    let mt = subst (Met M) (sym (++-assoc rx₀ r₁′ _)) mx
    in end-met (proj₁ (run-row∈ mt (∈-++⁺ʳ (rx₀ ++ r₁′) (here refl)))) (λ e → nx (ex-exI e))
         λ (_ , _ , mz , zq) → end-in rx₀ r₁′ (rx₀ ++ r₁′) refl mt d bk nq nx mz zq

  -- NO ROW THE SCAN OPENS ON, OF A DROPPED INSTANT, PAST THE DROP, outside
  -- the exempt instants: a lane's value or completion, the outer's
  -- completion, or the source's end.
  drop-dead : ∀ rx₀ {rest} → Met M (rx₀ ++ rest) → ∀ {n} → Dry (proj₁ (past op init rx₀)) n
            → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₀
            → ∀ {y e} → (y , e) ∈ rest → MRowC e → nameOf y ≡ n → ¬ ExI cs′ y → ⊥
  drop-dead rx₀ mx d bk qi mc-end nq nx = end-dead rx₀ mx d bk qi nq nx
  drop-dead rx₀ mx d bk vi (mc-out o-value) nq nx with value-lane (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ vi)))
  ... | refl = dead-drop rx₀ mx d bk vi (l-shuts s-value) nq nx
  drop-dead rx₀ mx d bk vi (mc-out {laneB} o-done) nq nx = dead-drop rx₀ mx d bk vi (l-shuts s-done) nq nx
  drop-dead rx₀ mx d bk vi (mc-out {outerB} {instEmit (mark completed) n′} o-done) nq nx with done-row mx (∈-++⁺ʳ rx₀ vi) | ∈-∃++ vi
  ... | c′ , σc , refl | r₁′ , _ , refl =
    outer-row-dead rx₀ r₁′ {v = instEmit (mark completed) n′} mx d bk s-done σc nq nx
  drop-dead rx₀ mx d bk vi (mc-out {closeB} o-done) nq nx with m-rows (proj₁ (run-row∈ mx (∈-++⁺ʳ rx₀ vi))) tt
  ... | close y′ = closing-mark (close-marks y′) (λ ()) (λ ())

  -- A RE-BEGIN OF THE SCAN'S LIVE INSTANT AT EMPTY COUNTERS IS DRY: the
  -- counters ran out at a last drop past the instant's begin.
  rejoin-dry : ∀ rx₁ {q b n rx₂} → Met M (rx₁ ++ (q , out (just (inj₁ (b , instEmit (mark begin) n)))) ∷ rx₂)
             → Flat.at (proj₁ (past op init rx₁)) ≡ n → Flat.spent (proj₁ (past op init rx₁)) ≡ false
             → tot (proj₁ (past op init rx₁)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) n)) ∈ outRows op init rx₁
             → ∀ {y e} → (y , e) ∈ rx₂ → MRowC e → nameOf y ≡ n → ¬ ExI cs′ y → ⊥
  rejoin-dry rx₁ {q} {b} {n} {rx₂} mx at sp t0 bk {y} vy mc ny nx with last-drop′ op init rx₁ n (nc-of rx₁ mx) at sp t0
  ... | inj₂ (_ , _ , _ , nb) = nb bk
  ... | inj₁ (rx₀ , rx₀′ , refl , d , nb) with ∈-++⁻ (outRows op init rx₀) (subst (_ ∈_) (outRows-++ op init rx₀ rx₀′ (λ i → end-free (rx₀ ++ rx₀′) mx (∈-++⁺ˡ i))) bk)
  ...   | inj₂ bk′ = nb bk′
  ...   | inj₁ bk₀ =
    drop-dead rx₀ (subst (Met M) (++-assoc rx₀ rx₀′ _) mx) d bk₀ (∈-++⁺ʳ rx₀′ (there vy)) mc ny nx

  -- A closing row the re-begun source lays out past it is one of its own.
  dry : ∀ rx₀ {q b N rx₂} → Met M (rx₀ ++ (q , out (just (inj₁ (b , instEmit (mark begin) N)))) ∷ rx₂)
      → Flat.at (proj₁ (past op init rx₀)) ≡ N → Flat.spent (proj₁ (past op init rx₀)) ≡ false
      → tot (proj₁ (past op init rx₀)) ≡ 0 → ∀ {k} → (k , out (instEmit (mark begin) N)) ∈ outRows op init rx₀
      → ∀ {y e} → (y , e) ∈ outRows op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂ → SRow e
      → nameOf y ≡ N → ¬ ExI cs′ y → ⊥
  dry rx₀ {q} {b} {N} {rx₂} mx at sp t0 bk {y} vy sr ny nx with laid-in op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rx₂ vy
  ... | ended rxa rxb refl = rejoin-dry rx₀ mx at sp t0 bk (∈-++⁺ʳ rxa (here refl)) mc-end ny nx
  ... | laid rxa {q′} {x′} rxb {j′} refl vi′ with sent-opens (react-sent op (past op (react op (past op init rx₀) (just (inj₁ (b , instEmit (mark begin) N)))) rxa) x′ vi′) (sr-shuts sr)
  ...   | _ , _ , refl , o = rejoin-dry rx₀ mx at sp t0 bk (∈-++⁺ʳ rxa (here refl)) (mc-out o)
                               (trans (cong nm (sym (rootOf-ext q′ (ix 1 ∷ ix j′ ∷ [])))) ny) (λ ex → nx (exI-ext (ix 1 ∷ ix j′ ∷ []) ex))

  -- A RE-BEGIN PAST THE ROUTES' END is the scan's own, sent with its
  -- counters empty and its instant not over: no closing row of it follows.
  rebegin : ∀ {rx} → Met M rx → ∀ rs₀ {p′ N} ext → rs₀ ++ (p′ , out (instEmit (mark begin) N)) ∷ ext ≡ outRows op init rx
          → cnt rs₀ ≡ (N , 0) → ∀ {k} → (k , out (instEmit (mark begin) N)) ∈ rs₀
          → ∀ {y e} → (y , e) ∈ ext → SRow e → nameOf y ≡ N → ¬ ExI cs′ y → ⊥
  rebegin mx rs₀ ext eq c0 bk {y} vy sr ny nx =
    let (rx₀ , _ , _ , _ , mx′ , rs≡ , ext≡ , atN , sp , t0) = rebegun mx rs₀ ext eq c0
    in dry rx₀ mx′ (sym atN) sp t0 (subst (_ ∈_) rs≡ bk) (subst ((y , _) ∈_) ext≡ vy) sr ny nx

  -- A CLOSING ROW PAST THE ROUTES' END finds the counters empty: a
  -- branch's, or the end, which find them counted.
  -- A closing row its step lays out alone, at empty counters, is of an
  -- exempt instant.
  open-zero : ∀ rx₀ {q b x′ rx₂} → Met M (rx₀ ++ (q , out (just (inj₁ (b , x′)))) ∷ rx₂) → Opens x′
            → ∀ rs₀ L₀ {j′ e ext′ N} → rs₀ ≡ outRows op init rx₀ ++ L₀
            → L₀ ++ (q ⊕ (ix 1 ∷ ix j′ ∷ []) , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) (just (inj₁ (b , x′)))))
            → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ (q ⊕ (ix 1 ∷ ix j′ ∷ [])) → ⊥
  open-zero rx₀ mx o rs₀ L₀ {j′} {N = N} e₁ e₄ c0 nx =
    let c0′ = subst (λ r → cnt r ≡ (N , 0)) (alone-rows op rx₀ o e₁ e₄) c0
    in 0≢1+n (trans (sym (cong proj₂ c0′)) (proj₂ (value-open rx₀ mx o (λ ex → nx (exI-ext (ix 1 ∷ ix j′ ∷ []) (ex-exI ex))))))

  -- `zero-shut` at the end: the end opens no instant, and no step lays one out.
  zero-end : ∀ {rx} → Met M rx → ∀ rs₀ {y N} ext → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ y → CutLay op init rx rs₀ y end ext → ⊥
  zero-end mx rs₀ ext c0 nx (inj₁ (rx₀ , _ , refl , refl , _)) = 0≢1+n (trans (sym (cong proj₂ c0)) (cong proj₂ (proj₂ (end-open rx₀ mx (λ e → nx (ex-exI e))))))
  zero-end mx rs₀ ext c0 nx (inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄)) =
    lay-end (lay-in q 0 _ (subst ((_ , end) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl))))
    where
      lay-end : ∀ {B y} {xs : List (IE B)} → Σ ℕ (λ j′ → Σ (IE B) λ v → y ≡ q ⊕ (ix 1 ∷ ix j′ ∷ []) × end ≡ out v × v ∈ xs) → ⊥
      lay-end (_ , _ , _ , () , _)

  zero-sent : ∀ {rx₀ q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂) → ∀ rs₀ L₀ {j′ e ext′ N} → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ (q ⊕ (ix 1 ∷ ix j′ ∷ []))
            → rs₀ ≡ outRows op init rx₀ ++ L₀ → L₀ ++ (q ⊕ (ix 1 ∷ ix j′ ∷ []) , e) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
            → (Σ _ λ b → Σ _ λ x′ → x ≡ just (inj₁ (b , x′)) × Opens x′) → ⊥
  zero-sent {rx₀} mx rs₀ L₀ c0 nx e₁ e₄ (_ , _ , refl , o) = open-zero rx₀ mx o rs₀ L₀ e₁ e₄ c0 nx

  zero-lay : ∀ {rx₀ q x rx₂} → Met M (rx₀ ++ (q , out x) ∷ rx₂) → ∀ rs₀ L₀ {y v ext′ N} → Shuts v → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ y
           → rs₀ ≡ outRows op init rx₀ ++ L₀ → L₀ ++ (y , out v) ∷ ext′ ≡ lay q 0 (proj₂ (react op (past op init rx₀) x))
           → Σ ℕ (λ j′ → Σ _ λ v′ → y ≡ q ⊕ (ix 1 ∷ ix j′ ∷ []) × out v ≡ out v′ × v′ ∈ proj₂ (react op (past op init rx₀) x)) → ⊥
  zero-lay {rx₀} {x = x} mx rs₀ L₀ sv c0 nx e₁ e₄ (j′ , _ , refl , refl , vi) =
    zero-sent mx rs₀ L₀ c0 nx e₁ e₄ (sent-opens (react-sent op (past op init rx₀) x vi) sv)

  -- `zero-shut` at a value: its step lays it out alone.
  zero-out : ∀ {rx} → Met M rx → ∀ rs₀ {y v N} ext → Shuts v → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ y → CutLay op init rx rs₀ y (out v) ext → ⊥
  zero-out mx rs₀ ext sv c0 nx (inj₁ (_ , _ , _ , _ , ()))
  zero-out mx rs₀ ext sv c0 nx (inj₂ (rx₀ , q , x , rx₂ , L₀ , ext′ , refl , e₁ , e₄)) =
    zero-lay mx rs₀ L₀ sv c0 nx e₁ e₄ (lay-in q 0 _ (subst ((_ , _) ∈_) e₄ (∈-++⁺ʳ L₀ (here refl))))

  zero-shut : ∀ {rx} → Met M rx → ∀ rs₀ {y e N} ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op init rx → SRow e
            → cnt rs₀ ≡ (N , 0) → ¬ ExI cs′ y → ⊥
  zero-shut {rx} mx rs₀ ext eq sr-end c0 nx = zero-end mx rs₀ ext c0 nx (cut-lay op init rx rs₀ ext eq)
  zero-shut {rx} mx rs₀ ext eq (sr-out sv) c0 nx = zero-out mx rs₀ ext sv c0 nx (cut-lay op init rx rs₀ ext eq)

  -- A DEAD INSTANT STAYS DEAD: past the point, a closing row of the
  -- instant finds the counters empty, or they rose again at a re-begin.
  -- A dead instant's closing row past a rise: the rise is a re-begin.
  shut-rise : ∀ {rx} → Met M rx → ∀ r₁ r₂a {y e r₂b} → outRows op init rx ≡ r₁ ++ r₂a ++ (y , e) ∷ r₂b → proj₂ (cnt r₁) ≡ 0
            → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → SRow e → rootOf y ≡ rootOf q → ¬ ExI cs′ y
            → Rise (proj₁ (cnt r₁)) r₂a → ⊥
  shut-rise mx r₁ _ {y} {_} {r₂b} eq z bq sr iq nx (u , p″ , w , refl , fu) =
    rebegin mx (r₁ ++ u) (w ++ (y , _) ∷ r₂b)
      (trans (++-assoc r₁ u _) (trans (cong (r₁ ++_) (sym (++-assoc u ((p″ , _) ∷ w) ((y , _) ∷ r₂b)))) (sym eq)))
      (trans (from-++ r₀ r₁ u) (trans (cong (λ c → from c u) (cong (proj₁ (cnt r₁) ,_) z)) fu)) (∈-++⁺ˡ bq)
      (∈-++⁺ʳ w (here refl)) sr (sym (trans (out-named mx (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq))) (cong nm (sym iq)))) nx

  -- A dead instant's closing row: the count up to it stayed none, or rose.
  shut-at : ∀ {rx} → Met M rx → ∀ r₁ r₂a {y e r₂b} → outRows op init rx ≡ r₁ ++ r₂a ++ (y , e) ∷ r₂b → proj₂ (cnt r₁) ≡ 0
          → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁ → SRow e → rootOf y ≡ rootOf q → ¬ ExI cs′ y
          → Nl.Dec (proj₂ (from (proj₁ (cnt r₁) , 0) r₂a) ≡ 0) → ⊥
  shut-at mx r₁ r₂a {r₂b = r₂b} eq z bq sr iq nx (Nl.yes zz) =
    zero-shut mx (r₁ ++ r₂a) r₂b (trans (++-assoc r₁ r₂a _) (sym eq)) sr
      (trans (from-++ r₀ r₁ r₂a) (trans (cong (λ c → from c r₂a) (cong (proj₁ (cnt r₁) ,_) z))
        (cong₂ _,_ (name-stays (proj₁ (cnt r₁)) (proj₁ (cnt r₁) , 0) r₂a refl (between-N mx r₁ r₂a eq bq iq)) zz))) nx
  shut-at mx r₁ r₂a eq z bq sr iq nx (Nl.no nz) =
    shut-rise mx r₁ r₂a eq z bq sr iq nx (first-rise (proj₁ (cnt r₁)) r₂a (between-N mx r₁ r₂a eq bq iq) nz)

  shut : ∀ {rx} → Met M rx → ∀ r₁ r₂ → outRows op init rx ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
       → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
       → ∀ {y e} → (y , e) ∈ r₂ → SRow e → rootOf y ≡ rootOf q → ¬ ExI cs′ y → ⊥
  shut mx r₁ r₂ eq z bq vy sr iq nx with ∈-∃++ vy
  ... | r₂a , r₂b , refl = shut-at mx r₁ r₂a eq z bq sr iq nx (proj₂ (from (proj₁ (cnt r₁) , 0) r₂a) ℕ.≟ 0)

  comb-shut : ∀ {rx} → Met M rx → ShutRun cs′ (outRows op init rx)
  comb-shut mx r₁ r₂ eq z bq vy iq nx = shut mx r₁ r₂ eq z bq vy (sr-out s-value) iq nx

  comb-shut-end : ∀ {rx} → Met M rx → ShutEndRun cs′ (outRows op init rx)
  comb-shut-end mx r₁ r₂ eq z bq vy ce iq nx = shut mx r₁ r₂ eq z bq vy (closes-sr ce) iq nx

  comb-runs : ∀ {rx} → Met M rx → Upto (Few R) rx → RunHeld cs′ (outRows op init rx)
  comb-runs {rx} mt up = locals-runs (walk op cs′ init r₀ rx step fin) (comb-shut mt) (comb-shut-end mt)
    where
      step : ∀ rx₁ {q x} rx₂ → rx ≡ rx₁ ++ (q , out x) ∷ rx₂
           → Locals cs′ (from r₀ (outRows op init rx₁)) (lay q 0 (proj₂ (react op (past op init rx₁) x)))
      step rx₁ {q} {x} rx₂ refl =
        step-local op cs′ (past op init rx₁) (from r₀ (outRows op init rx₁)) q x (inv-past op rx₁) (start-current rx₁ mt (up (∈-++⁺ʳ rx₁ (here refl))))
          (λ { refl → named (proj₁ (run-row rx₁ mt)) })
          (λ { refl ne → value-open rx₁ mt o-value ne })
          (λ { refl sp ne → over-open rx₁ mt sp ne })
          (λ { refl ne → value-open rx₁ mt o-done ne })
          (λ j → rootOf-ext q (ix 1 ∷ ix j ∷ []))

      fin : ∀ rx₁ {q} rx₂ → rx ≡ rx₁ ++ (q , end) ∷ rx₂ → Local cs′ (from r₀ (outRows op init rx₁)) q end
      fin rx₁ rx₂ refl = local-end (end-open rx₁ mt)

  comb : CombIn (Few R) op M cs′
  comb = record { named = named ; early = early ; ends = ends ; late = late ; done = mdone ; runs = comb-runs }
