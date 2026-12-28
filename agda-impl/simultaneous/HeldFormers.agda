{-# OPTIONS --safe --guardedness #-}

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
open import Data.List.Properties using (foldl-++; ∷-injective; ++-conicalˡ; ∷ʳ-injective; ++-assoc; ++-identityʳ)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Relation.Binary.PropositionalEquality using (cong₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import simultaneous.Relations using (values-++; values)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (exI-ext)
open import denotation.Laws.Worlds using (plain-last; plain-sub)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import simultaneous.ReaderMoves using (sub-up)
open import simultaneous.HeldConnect using (rootOf-ext)
open import simultaneous.HeldScan using (held-scan-den; module ScanRun)
open import denotation.Laws.Fold using (fold)
open import denotation.Laws.Modulus using (entered-few)
open import simultaneous.HeldTake using (held-take-den; module TakeBack; name-ext)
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
open import denotation.Position using (Label; Path; _⊕_; Pos; ix; last)
open import simultaneous.Readings using (rootOf)
open import denotation.Read using (Visible)
open import Data.Product using (Σ)
open import simultaneous.ColdRuns using (cold-covered; cold-shut; cold-shut-end; beg-name)
open import denotation.Laws.Instants using (instant-⊑)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Worlds using (⊑-refl)
open import simultaneous.ColdIdle using (cold-idle)
open import Data.Sum using ([_,_]′)
open import simultaneous.HeldBase using (UnlistedD; listed-≼; EnvHeld; Opened; KeptTo; BEx; leaves-vis; Leaves; lv-out; lv-end)
open import simultaneous.HeldFirst using (ann-hot-vis; Begins; FirstD; IH; fresh-adm; ih; Own; OwnH; OwnHD; HeldRow; OwnD)
open import simultaneous.HeldCold using (module ColdHeld; module ColdPlaced; own-below; own-below-h; placed-cold; placed-map-den; placed-scan-den; placed-take-den; sends-cold; sends-map; sends-scan; sends-take)
open import denotation.Laws.Worlds using (Ok; _⊑_)
open import denotation.Position using (sub)
open import simultaneous.Routed using (ExI)
open import denotation.EmissionSet using (enter)

-- EACH FORMER KEEPS ITS BEGINS AHEAD OF A BINDER TIMER'S END when its
-- child does: a step relabels the child's rows and copies its begins.
-- A cold's rows lie in its burst or in its own timer's world, in no
-- binder timer's instant.
first-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A)
           → ∀ env cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ (cold c)) env)
first-cold m ρ c env cs g eh p ok fr ep x nx J w aE iy iE k with cold-rows m c env p x tt
... | step-begin _ = ColdPlaced.step-alone eh ok fr (plain-ix ∷ plain-ix ∷ plain-ix ∷ plain-ix ∷ []ᵉ)
                       (InvAt.world (inv-ev m (elab ρ (cold c)) env g p ok) x) nx (ann-hot-vis eh J (Opened.ann aE) (Opened.vis aE)) (sym iy)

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
own-cold m ρ c env cs eh p ok fr ep = own-below eh _ p ok λ x lv ry → cold-step (cold-rows m c env p x (leaves-vis lv)) ry

-- A COLD BEGINS ONLY AT A TIMER IT CREATES, past its subscription.
unlisted-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ (cold c)) env)
unlisted-cold m ρ c env cs eh p ok fr ep x {c′} L cy with beg-name (cold-rows m c env p x tt)
... | K , refl , _ , f = ≺-irrefl {p} (≺-≼-≺ {p} {c′} {p} (fresh-past (⊑-refl p) (subst (CFresh p) (instant-⊑ cy) f)) (listed-≼ eh fr L))

own-held-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (cold c)) env)
own-held-cold m ρ c env cs eh p ok fr ep = own-below-h eh _ p ok λ x lv ry → cold-step (cold-rows m c env p x (leaves-vis lv)) ry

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
  (λ env cs g eh → own-held-cold m ρ c env cs eh)
  (λ env cs g eh → unlisted-cold m ρ c env cs eh)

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

  ≈-++ : ∀ (a : List (Pos × Ev (IE B))) {b} {rs : List (Pos × Ev (IE A))} → Rows≈ {A} {B} (a ++ b) rs
       → Σ _ λ r₁ → Σ _ λ r₂ → rs ≡ r₁ ++ r₂ × Rows≈ {A} {B} a r₁ × Rows≈ {A} {B} b r₂
  ≈-++ []      eq       = [] , _ , refl , [] , eq
  ≈-++ (_ ∷ a) (s ∷ eq) with ≈-++ a eq
  ... | r₁ , r₂ , refl , e₁ , e₂ = _ ∷ r₁ , r₂ , refl , s ∷ e₁ , e₂

  begin-≈ : ∀ {a r q n} → Rows≈ {A} {B} a r → (q , out (instEmit (mark begin) n)) ∈ a → (q , out (instEmit (mark begin) n)) ∈ r
  begin-≈ (ev-out (same-mark f) ∷ _) (here refl) = here (cong (λ k → (_ , out (instEmit (mark begin) k))) (f refl))
  begin-≈ (_ ∷ eq)                   (there m)   = there (begin-≈ eq m)

  keep : ∀ {y e yb} → t y e → KeptTo t yb y e → ∀ {e′} → KeptTo t′ yb y e′
  keep x k rs₁ rs₂ mt zc bi with back mt
  ... | rs , mt₀ , eq with ≈-++ (rs₁ ++ rs₂) eq
  ...   | r₁₂ , _ , refl , e₁₂ , (_ ∷ []) with ≈-++ rs₁ e₁₂
  ...     | r₁ , r₂ , refl , e₁ , _ =
    k r₁ r₂ (subst (λ z → Met t ((r₁ ++ r₂) ++ [ (_ , z) ])) (fu (proj₁ (run-row∈ mt₀ (∈-++⁺ʳ (r₁ ++ r₂) (here refl)))) x) mt₀)
      (trans (cong proj₂ (sym (cnt-same e₁))) zc)
      (begin-≈ e₁ (subst (λ n → (_ , out (instEmit (mark begin) n)) ∈ rs₁) (cong proj₁ (cnt-same e₁)) bi))

  own : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {p} → Own eh t p → Own eh t′ p
  own eh ow Js E w lt hy ry lv′ x′ nx κ =
    let (e , x , se) = row x′ (leaves-vis lv′) in
    ow Js E w lt hy ry (leaves se lv′) x nx λ (yb , b , yby , ybh , k) → lift b λ b′ → κ (yb , b′ , yby , ybh , keep x k)

  own-h : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {p} → OwnH eh t p → OwnH eh t′ p
  own-h eh ow Js E hr w lt hy ry lv′ x′ nx κ =
    let (e , x , se) = row x′ (leaves-vis lv′) in
    ow Js E hr w lt hy ry (leaves se lv′) x nx λ (yb , b , yby , ybh , k) → lift b λ b′ → κ (yb , b′ , yby , ybh , keep x k)

-- A relabelled row is its source's.
map-same : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) p {y e′} → enter (Op.map (mapIE f) d) p y e′ → Visible e′ → Σ _ λ e → enter d p y e × EvSame e′ e
map-same f d p m v with MapRun.unmap (mapIE f) d p m
... | out x , y , refl = _ , y , ev-out (same-mapIE x)
... | end   , y , refl = _ , y , ev-end

scan-same : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) p {y e′} → enter (Op.map proj₂ (Op.scan (scanIE f) z d)) p y e′ → Visible e′
          → Σ _ λ e → enter d p y e × EvSame e′ e
scan-same f z d p {e′ = out _} m _ = let (x , y , s) = ScanBack.row (scanIE f) (same-scanIE f) z d p m in out x , y , ev-out s
scan-same f z d p {e′ = end}   m _ = end , ScanBack.end-row (scanIE f) (same-scanIE f) z d p m , ev-end

-- A RELABELLED STREAM BEGINS ONLY WHERE ITS SOURCE DOES.
unlisted-same : ∀ {A B : Set} {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {d : Den (IE A)} {d′ : Den (IE B)}
              → (∀ p {y e′} → enter d′ p y e′ → Visible e′ → Σ (Ev (IE A)) λ e → enter d p y e × EvSame {A} {B} e′ e)
              → UnlistedD eh d → UnlistedD eh d′
unlisted-same eh row ul p ok fr ep x L cy with row p x tt
... | out _ , y , ev-out (same-mark _) = ul p ok fr ep y L cy

-- A TAKE BEGINS ONLY WHERE ITS SOURCE DOES: it passes every mark.
unlisted-take-den : ∀ {A : Set} incl (kp : A → Bool) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                    (eh : EnvHeld ρ env cs) → UnlistedD eh d → UnlistedD eh (Op.takeWhile incl (passes kp) d)
unlisted-take-den incl kp d eh ul p ok fr ep (TakeWhile.pass x _ _ , _)   L cy = ul p ok fr ep x L cy
unlisted-take-den incl kp d eh ul p ok fr ep (TakeWhile.fail x () _ _ , _) L cy

own-map-den : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
              (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnD eh d → OwnD eh (Op.map (mapIE f) d)
own-map-den f d eh inv ow p ok fr ep =
  OwnSame.own (InvAt.func (inv p ok)) (map-same f d p) (λ {k} {e} x no → no (_ , lift x , visible-map {g = mapIE f} e)) (map-back f d p) eh (ow p ok fr ep)
  where
    open MapRun (mapIE f) d p

own-held-map-den : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                   (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnHD eh d → OwnHD eh (Op.map (mapIE f) d)
own-held-map-den f d eh inv ow p ok fr ep =
  OwnSame.own-h (InvAt.func (inv p ok)) (map-same f d p) (λ {k} {e} x no → no (_ , lift x , visible-map {g = mapIE f} e)) (map-back f d p) eh (ow p ok fr ep)
  where
    open MapRun (mapIE f) d p

own-scan-den : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
               (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnD eh d → OwnD eh (Op.map proj₂ (Op.scan (scanIE f) z d))
own-scan-den f z d eh inv ow p ok fr ep = OwnSame.own (InvAt.func (inv p ok)) (scan-same f z d p) fwd₀ back′ eh (ow p ok fr ep)
  where
    open ScanBack (scanIE f) (same-scanIE f) z d p

own-held-scan-den : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                    (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnHD eh d → OwnHD eh (Op.map proj₂ (Op.scan (scanIE f) z d))
own-held-scan-den f z d eh inv ow p ok fr ep = OwnSame.own-h (InvAt.func (inv p ok)) (scan-same f z d p) fwd₀ back′ eh (ow p ok fr ep)
  where
    open ScanBack (scanIE f) (same-scanIE f) z d p

-- A TAKE OWNS WHAT ITS SOURCE OWNS: a kept row is its source's, and a row
-- under the first failing value follows what that value follows; the
-- source's runs are the take's, cut under the failing value, which the
-- count does not read.
cnt-val : ∀ {A : Set} rs {q} {b : A} {n} → cnt (rs ++ [ (q , out (instEmit (value b) n)) ]) ≡ cnt rs
cnt-val rs {q} {b} {n} = trans (cong (L.foldl count r₀) (values-++ rs [ (q , out (instEmit (value b) n)) ])) (foldl-++ count r₀ (values rs) _)

snoc-split : ∀ {X : Set} (xs ys : List X) {zs v} → xs ++ ys ≡ zs ++ [ v ] → (Σ (List X) λ ys′ → xs ++ ys′ ≡ zs) ⊎ xs ≡ zs ++ [ v ]
snoc-split []       ys {zs}     eq = inj₁ (zs , refl)
snoc-split (x ∷ xs) ys {[]}     eq with ∷-injective eq
... | xv , e = inj₂ (cong₂ _∷_ xv (++-conicalˡ xs ys e))
snoc-split (x ∷ xs) ys {z ∷ zs} eq with ∷-injective eq
... | xz , e with snoc-split xs ys e
...   | inj₁ (ys′ , e′) = inj₁ (ys′ , cong₂ _∷_ xz e′)
...   | inj₂ e′         = inj₂ (cong₂ _∷_ xz e′)

-- A keep of the failing value's row is a keep of the take's rows past it.
pre-keep : ∀ {A : Set} {t : EmissionSet (IE A)} {f a yb} rs₀ {q b n}
         → KeptTo t yb f a
         → Met t (rs₀ ++ [ (f , a) ])
         → ∀ rs₁ rs₂ tl′ → rs₁ ++ rs₂ ≡ rs₀ ++ tl′ → (tl′ ≡ [] ⊎ tl′ ≡ [ (q , out (instEmit (value b) n)) ])
         → proj₂ (cnt rs₁) ≡ 0 → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥
pre-keep {t = t} {f} {a} rs₀ k mt rs₁ rs₂ _ eq (inj₁ refl) zc bi =
  k rs₁ rs₂ (subst (λ z → Met t (z ++ [ (f , a) ])) (sym (trans eq (++-identityʳ rs₀))) mt) zc bi
pre-keep {t = t} {f} {a} {yb} rs₀ {q} {b} {n} k mt rs₁ rs₂ _ eq (inj₂ refl) zc bi with snoc-split rs₁ rs₂ eq
... | inj₁ (ys′ , e) = k rs₁ ys′ (subst (λ z → Met t (z ++ [ (f , a) ])) (sym e) mt) zc bi
... | inj₂ refl =
  k rs₀ [] (subst (λ z → Met t (z ++ [ (f , a) ])) (sym (++-identityʳ rs₀)) mt) (trans (cong proj₂ (sym (cnt-val rs₀))) zc) mem
  where
    mem : (yb , out (instEmit (mark begin) (proj₁ (cnt rs₀)))) ∈ rs₀
    mem with ∈-++⁻ rs₀ (subst (λ m → (yb , out (instEmit (mark begin) m)) ∈ (rs₀ ++ [ (q , out (instEmit (value b) n)) ])) (cong proj₁ (cnt-val rs₀)) bi)
    ... | inj₁ m       = m
    ... | inj₂ (here ())
    ... | inj₂ (there ())

take-row : ∀ {A : Set} incl (kp : A → Bool) (d : Den (IE A)) {H : Pos → Set} → InvD H d → ∀ p → Ok H p → ∀ top {e₁} h xs
         → ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} {eh : EnvHeld ρ env cs} {s}
         → (∀ {y e} → (top ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → enter d p y e → Nl.¬ ExI xs y
             → Nl.¬ Nl.¬ Begins eh s (enter d p) y e h)
         → ∀ {y e} → (top ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf p → Leaves e → enter (Op.takeWhile incl (passes kp) d) p y e → Nl.¬ ExI xs y
         → Nl.¬ Nl.¬ Begins eh s (enter (Op.takeWhile incl (passes kp) d) p) y e h
take-row {A} incl kp d inv p ok top {e₁} h xs own {y} {e} hy ry lv x nx κ =
  go (kind (proj₁ x) (vis-un (leaves-vis lv)))
  where
    open TakeBack incl (passes kp) d p (inv p ok)

    fl : ∀ {f e₀ l e′} → S f e₀ → S (f ⊕ [ l ]) e′ → ⊥
    fl = InvAt.flat (inv p ok)

    plain : ∀ {a l e′} → Made a l e′ → Plain l
    plain (at0 _) = plain-ix
    plain atl     = plain-last

    tl-snoc : ∀ {f a tl} → Tl f a tl → Σ _ λ tl′ → Σ _ λ l → Σ _ λ e′ → tl ≡ tl′ ++ [ (f ⊕ [ l ] , e′) ] × (tl′ ≡ [] ⊎ tl′ ≡ [ (f ⊕ [ ix 0 ] , out a) ])
    tl-snoc (tl-v _)  = [] , ix 0 , _ , refl , inj₁ refl
    tl-snoc (tl-ve _) = _ , last , end , refl , inj₂ refl
    tl-snoc tl-e      = [] , last , end , refl , inj₁ refl

    -- The take's rows met up to a row of its, cut under the first failure.
    split : ∀ {rs₀ tl f′ a′} rs → rs ++ [ (y , e) ] ≡ rs₀ ++ tl → Tl f′ a′ tl
          → Σ _ λ tl′ → Σ _ λ l → rs ≡ rs₀ ++ tl′ × y ≡ f′ ⊕ [ l ] × (tl′ ≡ [] ⊎ tl′ ≡ [ (f′ ⊕ [ ix 0 ] , out a′) ])
    split {rs₀} rs sp sh with tl-snoc sh
    ... | tl′ , l , e′ , refl , tc with ∷ʳ-injective rs (rs₀ ++ tl′) (trans sp (sym (++-assoc rs₀ tl′ [ (_ , e′) ])))
    ...   | r , ye = tl′ , l , r , cong proj₁ ye , tc

    keep-kept : S y e → ∀ {yb} → KeptTo S yb y e → KeptTo Tk yb y e
    keep-kept xs k rs₁ rs₂ mt zc bi with back c-none mt
    ... | inj₁ (run , _) = k rs₁ rs₂ run zc bi
    ... | inj₂ (cut sp _ fx _ _ sh _) with split (rs₁ ++ rs₂) sp sh
    ...   | _ , _ , _ , refl , _ = fl fx xs

    go : Kind y e → ⊥
    go (kept xs nF _) = own hy ry lv xs nx λ (yb , b , yby , ybh , k) → κ (yb , below nF b yby , yby , ybh , keep-kept xs k)
    go (made {a = instEmit (mark _) _} _ () _ _)
    go (made {f} {instEmit (value v) n} xf nk nF (l , refl , m)) =
      own (sub-up top f hy (λ eq → plain-sub (plain m) (sym eq))) (trans (sym (rootOf-ext f [ l ])) ry) (lv-out s-value) xf
        (λ ex → nx (exI-ext [ l ] ex)) λ (yb , b , ybf , ybh , k) →
            κ (yb , subst (λ nn → Tk yb (out (instEmit (mark begin) nn))) (sym (name-ext f [ l ])) (below nF b ybf)
              , ≺-trans {yb} {f} {f ⊕ [ l ]} ybf (≺-ext f []) , ybh , keep-made k)
      where
        keep-made : ∀ {yb} → KeptTo S yb f (out (instEmit (value v) n)) → KeptTo Tk yb (f ⊕ [ l ]) e
        keep-made k rs₁ rs₂ mt zc bi with back c-none mt
        ... | inj₁ (run , _) = fl xf (proj₁ (run-row∈ run (∈-++⁺ʳ (rs₁ ++ rs₂) (here refl))))
        ... | inj₂ (cut {rs₀} sp r fx nk′ nF′ sh _) with first-uniq xf nk nF fx nk′ nF′
        ...   | refl with InvAt.func (inv p ok) xf fx
        ...     | refl with split (rs₁ ++ rs₂) sp sh
        ...       | tl′ , _ , eq , _ , tc = pre-keep rs₀ k r rs₁ rs₂ tl′ eq tc zc bi

own-take-den : ∀ {A : Set} incl (kp : A → Bool) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
               (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnD eh d → OwnD eh (Op.takeWhile incl (passes kp) d)
own-take-den incl kp d eh inv ow p ok fr ep Js {h} E w lt =
  take-row incl kp d inv p ok h h (BEx (EnvHeld.bound eh Js)) {eh = eh} {s = p} (ow p ok fr ep Js E w lt)

own-held-take-den : ∀ {A : Set} incl (kp : A → Bool) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                    (eh : EnvHeld ρ env cs) → InvD (Hots env) d → OwnHD eh d → OwnHD eh (Op.takeWhile incl (passes kp) d)
own-held-take-den incl kp d eh inv ow p ok fr ep Js {h} E hr w lt =
  take-row incl kp d inv p ok (HeldRow.g hr) h (BEx (EnvHeld.bound eh Js)) {eh = eh} {s = p} (ow p ok fr ep Js E hr w lt)

held-map : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : A → B) s → IH m ρ s → IH m ρ (map f s)
held-map nothing  ρ f s hs@(ih h pl bg _ ow oh ul) = ih (λ env cs g eh → held-map-den f (⟦ elab ρ s ⟧ env) cs (h env cs g eh))
                                      (λ env cs g eh → placed-map-den f (⟦ elab ρ s ⟧ env) (pl env cs g eh))
                                      (λ env cs g eh → first-map nothing ρ f s env cs eh (bg env cs g eh))
                                      (sends-map nothing ρ f s hs)
                                      (λ env cs g eh → own-map-den f (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
                                      (λ env cs g eh → own-held-map-den f (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (oh env cs g eh))
                                      (λ env cs g eh → unlisted-same eh {d = ⟦ elab ρ s ⟧ env} {d′ = Op.map (mapIE f) (⟦ elab ρ s ⟧ env)} (map-same f (⟦ elab ρ s ⟧ env)) (ul env cs g eh))
held-map (just n) ρ f s hs@(ih h pl bg _ ow oh ul) = ih (λ env cs g eh → held-map-den f (approx n (elab ρ s) env) cs (h env cs g eh))
                                      (λ env cs g eh → placed-map-den f (approx n (elab ρ s) env) (pl env cs g eh))
                                      (λ env cs g eh → first-map (just n) ρ f s env cs eh (bg env cs g eh))
                                      (sends-map (just n) ρ f s hs)
                                      (λ env cs g eh → own-map-den f (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))
                                      (λ env cs g eh → own-held-map-den f (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (oh env cs g eh))
                                      (λ env cs g eh → unlisted-same eh {d = approx n (elab ρ s) env} {d′ = Op.map (mapIE f) (approx n (elab ρ s) env)} (map-same f (approx n (elab ρ s) env)) (ul env cs g eh))

held-takeWhile : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) i (p : A → _) s → IH m ρ s → IH m ρ (takeWhile i p s)
held-takeWhile nothing  ρ i p s hs@(ih h pl bg _ ow oh ul) = ih
  (λ env cs g eh → held-take-den i p (⟦ elab ρ s ⟧ env) cs (h env cs g eh) (inv-⟦⟧ (elab ρ s) env g))
  (λ env cs g eh → placed-take-den i p (⟦ elab ρ s ⟧ env) (fresh-adm eh) (pl env cs g eh))
  (λ env cs g eh → first-take nothing ρ i p s env cs g eh (bg env cs g eh))
  (sends-take nothing ρ i p s hs)
  (λ env cs g eh → own-take-den i p (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
  (λ env cs g eh → own-held-take-den i p (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (oh env cs g eh))
  (λ env cs g eh → unlisted-take-den i p (⟦ elab ρ s ⟧ env) eh (ul env cs g eh))
held-takeWhile (just n) ρ i p s hs@(ih h pl bg _ ow oh ul) = ih
  (λ env cs g eh → held-take-den i p (approx n (elab ρ s) env) cs (h env cs g eh) (inv-approx n (elab ρ s) env g))
  (λ env cs g eh → placed-take-den i p (approx n (elab ρ s) env) (fresh-adm eh) (pl env cs g eh))
  (λ env cs g eh → first-take (just n) ρ i p s env cs g eh (bg env cs g eh))
  (sends-take (just n) ρ i p s hs)
  (λ env cs g eh → own-take-den i p (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))
  (λ env cs g eh → own-held-take-den i p (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (oh env cs g eh))
  (λ env cs g eh → unlisted-take-den i p (approx n (elab ρ s) env) eh (ul env cs g eh))

held-scan : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : B → A → B) z s → IH m ρ s → IH m ρ (scan f z s)
held-scan nothing  ρ f z s hs@(ih h pl bg _ ow oh ul) = ih (λ env cs g eh → held-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) cs (h env cs g eh))
                                         (λ env cs g eh → placed-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) (pl env cs g eh))
                                         (λ env cs g eh → first-scan nothing ρ f z s env cs eh (bg env cs g eh))
                                         (sends-scan nothing ρ f z s hs)
                                         (λ env cs g eh → own-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (ow env cs g eh))
                                         (λ env cs g eh → own-held-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (oh env cs g eh))
                                         (λ env cs g eh → unlisted-same eh {d = ⟦ elab ρ s ⟧ env} {d′ = Op.map proj₂ (Op.scan (scanIE f) (z , marked begin) (⟦ elab ρ s ⟧ env))} (scan-same f (z , marked begin) (⟦ elab ρ s ⟧ env)) (ul env cs g eh))
held-scan (just n) ρ f z s hs@(ih h pl bg _ ow oh ul) = ih (λ env cs g eh → held-scan-den f (z , marked begin) (approx n (elab ρ s) env) cs (h env cs g eh))
                                         (λ env cs g eh → placed-scan-den f (z , marked begin) (approx n (elab ρ s) env) (pl env cs g eh))
                                         (λ env cs g eh → first-scan (just n) ρ f z s env cs eh (bg env cs g eh))
                                         (sends-scan (just n) ρ f z s hs)
                                         (λ env cs g eh → own-scan-den f (z , marked begin) (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (ow env cs g eh))
                                         (λ env cs g eh → own-held-scan-den f (z , marked begin) (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (oh env cs g eh))
                                         (λ env cs g eh → unlisted-same eh {d = approx n (elab ρ s) env} {d′ = Op.map proj₂ (Op.scan (scanIE f) (z , marked begin) (approx n (elab ρ s) env))} (scan-same f (z , marked begin) (approx n (elab ρ s) env)) (ul env cs g eh))
