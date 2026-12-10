{-# OPTIONS --guardedness #-}

module simultaneous.HeldFormers where

open import Data.List using (_∷_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (cold; map; scan; takeWhile)
open import denotation.Position using (root; _≟ᵖ_)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (Den; enter; ⟦_⟧; approx; DenEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.LaneLocal using (inv-ev)
open import denotation.Laws.Worlds using (InvAt; here; plain-ix)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (Ev; skip; pin; module Op)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.HeldMap using (held-map-den; module MapRun; mapEv; map-back; same-mapIE; visible-map)
open import simultaneous.HeldScan using (module ScanBack; same-scanIE)
open import simultaneous.Relabel using (EvSame; ev-out; ev-end; same-mark; same-value; Rows≈; []; _∷_; cnt-same)
open import simultaneous.Counts using (s-value; s-done)
open import simultaneous.Routed using (cnt)
open import denotation.EmissionSet using (EmissionSet)
open import Data.List using (List; []; _++_; [_])
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import Data.Empty using (⊥)
open import simultaneous.HeldScan using (held-scan-den; module ScanRun)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Modulus using (entered-few)
open import simultaneous.HeldTake using (held-take-den; module TakeBack)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws using (inv-⟦⟧; inv-approx)
open import denotation.Laws.Worlds using (InvD)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (begin)
open import Data.Product using (_×_; _,_; proj₁)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import Data.Unit using (tt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; watch; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)
open import simultaneous.HeldComb using (ev; run-row; held-runs)
import Relation.Nullary as Nl
open import Data.Product using (proj₂)
open import simultaneous.InstEmit using (instEmit; value; mark)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import simultaneous.Relations using (Met)
open import denotation.EmissionSet using (out; end)
open import denotation.EmissionSet using (out; end)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import denotation.EmissionSet using (module TakeWhile; module Scan)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (Bool)
import Data.List.Relation.Unary.Any as Any
open import simultaneous.ColdShape using (step-begin; cold-rows; ColdRow; now-value; now-end; step-value; step-over; step-end)
open import simultaneous.ColdFew using (fresh-self)
open import denotation.Laws.Worlds using (Plain; ∙-inj)
open import denotation.Position using (Label; Path; _⊕_; Pos)
open import simultaneous.Readings using (rootOf)
open import denotation.Read using (Visible)
open import Data.Product using (Σ)
open import simultaneous.ColdRuns using (cold-covered; cold-shut; cold-shut-end)
open import simultaneous.ColdIdle using (cold-idle)
open import Data.Sum using ([_,_]′)
open import simultaneous.HeldBase using (module ColdHeld; module ColdPlaced; EnvHeld; FirstD; IH; fresh-adm; ih; own-below; Own; OwnD; Leaves; lv-out; lv-end; own-take-den; placed-cold; placed-map-den; placed-scan-den; placed-take-den; sends-cold; sends-map; sends-scan; sends-take)

-- EACH FORMER KEEPS ITS BEGINS AHEAD OF A BINDER TIMER'S END when its
-- child does: a step relabels the child's rows and copies its begins.
-- A cold's rows lie in its burst or in its own timer's world, in no
-- binder timer's instant.
first-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A)
           → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (cold c)) env)
first-cold m ρ c env cs g eh p ok fr ep x nx J w aE iy iE k with cold-rows m c env p x tt
... | step-begin _ = ColdPlaced.step-alone eh ok fr (plain-ix ∷ plain-ix ∷ plain-ix ∷ plain-ix ∷ []ᵉ)
                       (InvAt.world (inv-ev m (elab ρ (cold c)) env g p ok) x) nx J aE (sym iy)

-- A map's begin is its source's.
map-begin : ∀ {A B : Set} {f : A → B} {n} (e : Ev (IE A)) → out (instEmit (mark begin) n) ≡ mapEv (mapIE f) e → e ≡ out (instEmit (mark begin) n)
map-begin (out (instEmit (mark _) _)) refl = refl
map-begin (out (instEmit (value _) _)) ()
map-begin skip ()
map-begin (pin _) ()
map-begin end ()

first-map-den : ∀ {Γ Δ A B} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (f : A → B) (d : Den (IE A)) (eh : EnvHeld ρ env cs)
              → FirstD eh d → FirstD eh (Op.map (mapIE f) d)
first-map-den f d eh bg p ok fr ep x nx J w aE rE iE with MapRun.unmap (mapIE f) d p x
... | e , y , eq with map-begin {f = f} e eq
...   | refl = λ k → bg p ok fr ep y nx J w aE rE iE λ (w′ , wb , lt) → k (w′ , MapRun.lift (mapIE f) d p wb , lt)

first-map : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : A → B) s env cs (eh : EnvHeld ρ env cs)
          → FirstD eh (ev m (elab ρ s) env) → FirstD eh (ev m (elab ρ (map f s)) env)
first-map nothing  ρ f s env cs eh bg = first-map-den f (⟦ elab ρ s ⟧ env) eh bg
first-map (just n) ρ f s env cs eh bg = first-map-den f (approx n (elab ρ s) env) eh bg

-- A scan's begin is its source's, relabelled, and the source's begin
-- before it is folded into a begin of its own.
scan-begin-back : ∀ {A B : Set} (f : B → A → B) (st : B × IE B) (a : IE A) {n}
                → out (instEmit (mark begin) n) ≡ mapEv proj₂ (out (scanIE f st a)) → a ≡ instEmit (mark begin) n
scan-begin-back f st (instEmit (mark _) _) refl = refl
scan-begin-back f st (instEmit (value _) _) ()

scan-begin : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) p {w n}
           → enter d p w (out (instEmit (mark begin) n))
           → Nl.¬ Nl.¬ enter (Op.map proj₂ (Op.scan (scanIE f) z d)) p w (out (instEmit (mark begin) n))
scan-begin f z d p sw k =
  fold (scanIE f) z (enter d p) (entered-few d p tt sw) sw λ (_ , ac) →
    k (MapRun.lift proj₂ (Op.scan (scanIE f) z d) p (ScanRun.toSc (scanIE f) z d p (Scan.sval ac)))

first-scan-den : ∀ {Γ Δ A B} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) (eh : EnvHeld ρ env cs)
               → FirstD eh d → FirstD eh (Op.map proj₂ (Op.scan (scanIE f) z d))
first-scan-den f z d eh bg p ok fr ep x nx J w aE rE iE k with MapRun.unmap proj₂ (Op.scan (scanIE f) z d) p x
... | _ , (Scan.sval ac , _) , eq with ScanRun.accv (scanIE f) z d p ac
...   | s , a , sy , refl with scan-begin-back f s a eq
...     | refl = bg p ok fr ep sy nx J w aE rE iE λ (w′ , sw , lt) → scan-begin f z d p sw λ m → k (w′ , m , lt)
first-scan-den f z d eh bg p ok fr ep x nx J w aE rE iE k | _ , (Scan.send _ , _) , ()
first-scan-den f z d eh bg p ok fr ep x nx J w aE rE iE k | _ , (Scan.sstep _ , _) , ()
first-scan-den f z d eh bg p ok fr ep x nx J w aE rE iE k | _ , (Scan.spin _ , _) , ()

-- A takeWhile's begin is its source's, before any failure, and so is
-- the source's begin at or before it.
first-take-den : ∀ {Γ Δ A} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} incl (kp : A → Bool) (d : Den (IE A)) (eh : EnvHeld ρ env cs)
               → InvD (Hots env) d → FirstD eh d → FirstD eh (Op.takeWhile incl (passes kp) d)
first-take-den incl kp d eh inv bg p ok fr ep {b} (TakeWhile.pass t _ nf , _) nx J w aE iy iE k =
  bg p ok fr ep t nx J w aE iy iE λ (w′ , sw , wb , wE , iw) →
    k (w′ , TakeBack.up incl (passes kp) d p (inv p ok) (TakeWhile.pass sw tt λ (q′ , a′ , x′ , nk , lt) → nf (q′ , a′ , x′ , nk , ≺-≼-≺ {q′} {w′} {b} lt wb)) , wb , wE , iw)
first-take-den incl kp d eh inv bg p ok fr ep (TakeWhile.fail t () nf _ , _)

first-take : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) i (p : A → _) s env cs → GoodEnv env → (eh : EnvHeld ρ env cs)
           → FirstD eh (ev m (elab ρ s) env) → FirstD eh (ev m (elab ρ (takeWhile i p s)) env)
first-take nothing  ρ i kp s env cs g eh bg = first-take-den i kp (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) bg
first-take (just n) ρ i kp s env cs g eh bg = first-take-den i kp (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) bg

first-scan : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : B → A → B) z s env cs (eh : EnvHeld ρ env cs)
           → FirstD eh (ev m (elab ρ s) env) → FirstD eh (ev m (elab ρ (scan f z s)) env)
first-scan nothing  ρ f z s env cs eh bg = first-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) eh bg
first-scan (just n) ρ f z s env cs eh bg = first-scan-den f (z , marked begin) (approx n (elab ρ s) env) eh bg

-- A COLD OWNS NOTHING OF A BINDER'S INSTANT: its rows there lie a plain
-- step below it, the rest in its own fresh timers' instants.
cold-step : ∀ {A p y} {e : Ev (IE A)} → ColdRow p y e → rootOf y ≡ rootOf p → Σ Label λ l → Plain l × Σ Path λ zs → y ≡ p ⊕ (l ∷ zs)
cold-step (now-value pl zs) ry = _ , pl , zs , refl
cold-step (now-end pl zs)   ry = _ , pl , zs , refl
cold-step {p = p} (step-begin f) ry = ⊥-elim (fresh-self (subst (CFresh p) (proj₁ (∙-inj ry)) f))
cold-step {p = p} (step-value f) ry = ⊥-elim (fresh-self (subst (CFresh p) (proj₁ (∙-inj ry)) f))
cold-step {p = p} (step-over f)  ry = ⊥-elim (fresh-self (subst (CFresh p) (proj₁ (∙-inj ry)) f))
cold-step {p = p} (step-end f)   ry = ⊥-elim (fresh-self (subst (CFresh p) (proj₁ (∙-inj ry)) f))

own-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (cold c)) env)
own-cold m ρ c env cs eh p ok fr ep = own-below eh _ p ok λ x lv ry → cold-step (cold-rows m c env p x (vis lv)) ry
  where
    vis : ∀ {A} {e : Ev (IE A)} → Leaves e → Visible e
    vis (lv-out _) = tt
    vis lv-end     = tt

held-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) → IH m ρ (cold c)
held-cold m ρ c = ih (λ env cs g eh p ok fr ep →
  let open ColdHeld p (enter (ev m (elab ρ (cold c)) env) p) (cold-rows m c env p) in
  held-runs named routing (early ep) (ends ep) done late (cold-idle m c env p) λ mt → record
    { covered = λ r₁ r₂ eq cr ne → cold-covered m c env p mt r₁ r₂ eq cr λ { (here s) → ne (here s) ; (there ()) }
    ; exact   = λ r₁ r₂ eq → ⊥-elim (no-stop (proj₁ (run-row r₁ (subst (Met _) eq mt))))
    ; shut    = cold-shut m c env p mt
    ; shut-end = cold-shut-end m c env p mt })
  (placed-cold m ρ c)
  (first-cold m ρ c)
  (sends-cold m ρ c)
  (λ env cs g eh → own-cold m ρ c env cs eh)

-- A RELABELLED STREAM OWNS WHAT ITS SOURCE OWNS: its rows are its
-- source's, row for row, and a begin keeps its name.
module OwnSame {A B : Set} {t : EmissionSet (IE A)} {t′ : EmissionSet (IE B)}
  (fu : ∀ {y e e″} → t y e → t y e″ → e ≡ e″)
  (row : ∀ {y e′} → t′ y e′ → Visible e′ → Σ (Ev (IE A)) λ e → t y e × EvSame {A} {B} e′ e)
  (fwd : ∀ {k e} → t k e → Nl.¬ Nl.¬ Σ (Ev (IE B)) λ e′ → t′ k e′ × (Visible e → Visible e′))
  (back : ∀ {rs′} → Met t′ rs′ → Σ _ λ rs → Met t rs × Rows≈ {A} {B} rs′ rs) where

  ev-begin : ∀ {e′ n} → EvSame {A} {B} e′ (out (instEmit (mark begin) n)) → e′ ≡ out (instEmit (mark begin) n)
  ev-begin (ev-out (same-mark f)) = cong (λ k → out (instEmit (mark begin) k)) (f refl)

  lift : ∀ {y n} → t y (out (instEmit (mark begin) n)) → Nl.¬ Nl.¬ t′ y (out (instEmit (mark begin) n))
  lift b no = fwd b λ (e′ , x′ , vv) → let (e , x , se) = row x′ (vv tt) in
    no (subst (t′ _) (ev-begin (subst (EvSame {A} {B} e′) (fu x b) se)) x′)

  leaves : ∀ {e′ e} → EvSame {A} {B} e′ e → Leaves e′ → Leaves e
  leaves (ev-out same-value)    (lv-out s-value) = lv-out s-value
  leaves (ev-out (same-mark _)) (lv-out s-done)  = lv-out s-done
  leaves ev-end                 lv-end           = lv-end

  vis : ∀ {e′ : Ev (IE B)} → Leaves e′ → Visible e′
  vis (lv-out _) = tt
  vis lv-end     = tt

  ≈-++ : ∀ (a : List (Pos × Ev (IE B))) {b} {rs : List (Pos × Ev (IE A))} → Rows≈ {A} {B} (a ++ b) rs
       → Σ _ λ r₁ → Σ _ λ r₂ → rs ≡ r₁ ++ r₂ × Rows≈ {A} {B} a r₁ × Rows≈ {A} {B} b r₂
  ≈-++ []      eq       = [] , _ , refl , [] , eq
  ≈-++ (_ ∷ a) (s ∷ eq) with ≈-++ a eq
  ... | r₁ , r₂ , refl , e₁ , e₂ = _ ∷ r₁ , r₂ , refl , s ∷ e₁ , e₂

  begin-≈ : ∀ {a r q n} → Rows≈ {A} {B} a r → (q , out (instEmit (mark begin) n)) ∈ a → (q , out (instEmit (mark begin) n)) ∈ r
  begin-≈ (ev-out (same-mark f) ∷ _) (here refl) = here (cong (λ k → (_ , out (instEmit (mark begin) k))) (f refl))
  begin-≈ (_ ∷ eq)                   (there m)   = there (begin-≈ eq m)

  keep : ∀ {y e yb} → t y e
       → (∀ rs₁ rs₂ → Met t ((rs₁ ++ rs₂) ++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0 → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥)
       → ∀ {e′} rs₁ rs₂ → Met t′ ((rs₁ ++ rs₂) ++ [ (y , e′) ]) → proj₂ (cnt rs₁) ≡ 0 → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
  keep x k rs₁ rs₂ mt zc bi with back mt
  ... | rs , mt₀ , eq with ≈-++ (rs₁ ++ rs₂) eq
  ...   | r₁₂ , _ , refl , e₁₂ , (_ ∷ []) with ≈-++ rs₁ e₁₂
  ...     | r₁ , r₂ , refl , e₁ , _ =
    k r₁ r₂ (subst (λ z → Met t ((r₁ ++ r₂) ++ [ (_ , z) ])) (fu (proj₁ (run-row∈ mt₀ (∈-++⁺ʳ (r₁ ++ r₂) (here refl)))) x) mt₀)
      (trans (cong proj₂ (sym (cnt-same e₁))) zc)
      (begin-≈ e₁ (subst (λ n → (_ , out (instEmit (mark begin) n)) ∈ rs₁) (cong proj₁ (cnt-same e₁)) bi))

  own : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {p} → Own eh t p → Own eh t′ p
  own eh ow Js aH w lt hy ry lv′ x′ nx κ =
    let (e , x , se) = row x′ (vis lv′) in
    ow Js aH w lt hy ry (leaves se lv′) x nx λ (yb , b , yby , ybh , k) →
      lift b λ b′ → κ (yb , b′ , yby , ybh , keep x k)

own-map-den : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
              (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnD eh d → OwnD eh (Op.map (mapIE f) d)
own-map-den f d eh inv ow p ok fr ep =
  OwnSame.own (InvAt.func (inv p ok)) row′ (λ {k} {e} x no → no (_ , lift x , visible-map {g = mapIE f} e)) (map-back f d p) eh (ow p ok fr ep)
  where
    open MapRun (mapIE f) d p
    row′ : ∀ {y e′} → M y e′ → Visible e′ → Σ _ λ e → S y e × EvSame e′ e
    row′ m v with unmap m
    ... | out x , y , refl = _ , y , ev-out (same-mapIE x)
    ... | end   , y , refl = _ , y , ev-end

own-scan-den : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
               (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnD eh d → OwnD eh (Op.map proj₂ (Op.scan (scanIE f) z d))
own-scan-den f z d eh inv ow p ok fr ep = OwnSame.own (InvAt.func (inv p ok)) row′ fwd₀ back′ eh (ow p ok fr ep)
  where
    open ScanBack (scanIE f) (same-scanIE f) z d p
    row′ : ∀ {y e′} → Mr.M y e′ → Visible e′ → Σ _ λ e → Sr.S y e × EvSame e′ e
    row′ {e′ = out _} m _ = let (x , y , s) = row m in out x , y , ev-out s
    row′ {e′ = end}   m _ = end , end-row m , ev-end

held-map : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : A → B) s → IH m ρ s → IH m ρ (map f s)
held-map nothing  ρ f s hs@(ih h pl bg _ ow) = ih (λ env cs g eh → held-map-den f (⟦ elab ρ s ⟧ env) cs (h env cs g eh))
                                      (λ env cs g eh → placed-map-den f (⟦ elab ρ s ⟧ env) (pl env cs g eh))
                                      (λ env cs g eh → first-map nothing ρ f s env cs eh (bg env cs g eh))
                                      (sends-map nothing ρ f s hs)
                                      (λ env cs g eh → own-map-den f (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
held-map (just n) ρ f s hs@(ih h pl bg _ ow) = ih (λ env cs g eh → held-map-den f (approx n (elab ρ s) env) cs (h env cs g eh))
                                      (λ env cs g eh → placed-map-den f (approx n (elab ρ s) env) (pl env cs g eh))
                                      (λ env cs g eh → first-map (just n) ρ f s env cs eh (bg env cs g eh))
                                      (sends-map (just n) ρ f s hs)
                                      (λ env cs g eh → own-map-den f (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))

held-takeWhile : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) i (p : A → _) s → IH m ρ s → IH m ρ (takeWhile i p s)
held-takeWhile nothing  ρ i p s hs@(ih h pl bg _ ow) = ih
  (λ env cs g eh → held-take-den i p (⟦ elab ρ s ⟧ env) cs (h env cs g eh) (inv-⟦⟧ (elab ρ s) env g))
  (λ env cs g eh → placed-take-den i p (⟦ elab ρ s ⟧ env) (fresh-adm eh) (pl env cs g eh))
  (λ env cs g eh → first-take nothing ρ i p s env cs g eh (bg env cs g eh))
  (sends-take nothing ρ i p s hs)
  (λ env cs g eh → own-take-den i p (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
held-takeWhile (just n) ρ i p s hs@(ih h pl bg _ ow) = ih
  (λ env cs g eh → held-take-den i p (approx n (elab ρ s) env) cs (h env cs g eh) (inv-approx n (elab ρ s) env g))
  (λ env cs g eh → placed-take-den i p (approx n (elab ρ s) env) (fresh-adm eh) (pl env cs g eh))
  (λ env cs g eh → first-take (just n) ρ i p s env cs g eh (bg env cs g eh))
  (sends-take (just n) ρ i p s hs)
  (λ env cs g eh → own-take-den i p (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))

held-scan : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : B → A → B) z s → IH m ρ s → IH m ρ (scan f z s)
held-scan nothing  ρ f z s hs@(ih h pl bg _ ow) = ih (λ env cs g eh → held-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) cs (h env cs g eh))
                                         (λ env cs g eh → placed-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) (pl env cs g eh))
                                         (λ env cs g eh → first-scan nothing ρ f z s env cs eh (bg env cs g eh))
                                         (sends-scan nothing ρ f z s hs)
                                         (λ env cs g eh → own-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
held-scan (just n) ρ f z s hs@(ih h pl bg _ ow) = ih (λ env cs g eh → held-scan-den f (z , marked begin) (approx n (elab ρ s) env) cs (h env cs g eh))
                                         (λ env cs g eh → placed-scan-den f (z , marked begin) (approx n (elab ρ s) env) (pl env cs g eh))
                                         (λ env cs g eh → first-scan (just n) ρ f z s env cs eh (bg env cs g eh))
                                         (sends-scan (just n) ρ f z s hs)
                                         (λ env cs g eh → own-scan-den f (z , marked begin) (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))
