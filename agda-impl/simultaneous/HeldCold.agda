{-# OPTIONS --guardedness #-}

module simultaneous.HeldCold where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Tree using (cold; empty; of; map; scan; takeWhile)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; enter; ⟦_⟧; DenEnv; approx)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early; PlacedD; Adm; Shown; s-value; s-done; s-end)
open import simultaneous.LaneLocal using (inv-ev; emptyE; of-outer; shown-vis; Fit)
open import denotation.Laws.Worlds using (InvAt; W; step; here; inW; plain-ix; plain-last; Plain; ⊑-snoc; ⊑-snoc⁺; ⊑-trans;
  ⊕-identityʳ; W⁼; w-up; ⊕-assoc; ∙-inj; ⊑-refl; ⊑-cmp)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (skip; pin; module Op)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (early-inst)
open import denotation.Laws using (inv-⟦⟧; inv-approx)
open import denotation.Laws.Worlds using (Ok; InvD; Real)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (begin)
open import Data.Product using (_×_; _,_; proj₁)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import denotation.EmissionSet using (_≺_)
open import Data.Unit using (tt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past; holds to holdsʳ)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; watch; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)
open import simultaneous.HeldComb using (ev; RunHeld; run-row; held-runs)
open import simultaneous.Routed using (valued; Routing; r-begin; r-over)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import denotation.Laws.Worlds using (⊑-inside)
open import simultaneous.InstEmit using (stop; completed)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Ex)
open import denotation.Laws.Worlds using (inside-⊑)
import Relation.Nullary as Nl
open import Data.Product using (Σ; proj₂)
open import simultaneous.InstEmit using (instEmit; value; mark; over)
open import simultaneous.Routed using (nameOf; Valued; opos; ExI; atI)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import simultaneous.Readings using (rootOf)
open import simultaneous.ColdFew using (of-below)
open import denotation.Laws.Worlds.Leaves using (of-idx)
open import simultaneous.Relations using (Met)
open import denotation.EmissionSet using (out; end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (out; end)
open import denotation.Laws.Worlds using (_⊑_)
open import denotation.Laws.Worlds using (⊑-≼)
open import denotation.Laws.Modulus using (≺-irrefl)
open import denotation.Laws.Worlds using (join; timer)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import denotation.Read using (Visible)
open import Data.Sum using (inj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; cong; subst)
open import denotation.EmissionSet using (module TakeWhile; module Scan; map-out; map-end; map-skip; map-pin)
open import simultaneous.DenRows using (scan-out)
open import Data.Bool using (T; not)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (Bool)
open import denotation.Position using (Path; Label)
open import simultaneous.ReaderMoves using (off-plain)
open import denotation.EmissionSet using (InE; at-end; at-out; on-out)
import Data.List.Relation.Unary.Any as Any
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Events using (ofᴱ)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import simultaneous.HeldComb using (RunHeld)
open import simultaneous.ColdShape using (ColdRow; now-value; now-end; step-begin; step-value; step-over; step-end; cold-rows)
open import simultaneous.ColdBegin using (same-≺)
open import simultaneous.ColdRuns using (quiet-fold)
open import simultaneous.InvReads using (inv-evʳ; elab-reads)
open import simultaneous.Sends using (shape; NoWrap; d-value; Sort; OwnRow)
open import simultaneous.Sends using (root-⊑)
open import denotation.Laws.Worlds using (world-after; real-init)
open import Data.Sum using ([_,_]′)
open import simultaneous.HeldBase using (Ann; Binders; module Binds; Clear; EnvHeld; Fresh; Gap; Leaves; module OffAt; Rows; SrcAbove; apart-all; apart-at; each-all; each-at; reads-up)
open import simultaneous.HeldFirst using (FirstBegun; HeldRow; IH; Own; OwnD; OwnH; OwnHD; SendsD; ann-hot; ann-hot-end; clear-world; end-hot; fresh-adm; ih; under-root)

-- A COLD'S ROWS LIE IN ITS OWN WORLD: it reads no hot, so its world is
-- its world under none.
cold-world : ∀ m {Δ A} (c : Timeline A) (env : DenEnv Δ) p → Real p → ∀ {y e} → enter (ev m (coldˢ c) env) p y e → W (λ _ → ⊥) p y
cold-world m c env p rp x =
  InvAt.world (inv-evʳ m {H = λ _ → ⊥} (coldˢ c) env (λ _ → ⊥) (λ n → elab-reads n {Γ = []} (λ ()) (cold c) (λ _ → ⊥) (λ ())) (λ _ ())
                 p (rp , λ ())) x

-- A ROW UNDER A PLAIN STEP OF A SUBSCRIPTION IS ITS OWN: no binder row
-- lies below a world row.
own-burst : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) (S : Sort) p → Ok (Hots env) p
          → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
          → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
          → ∀ {l} zs {s} → Plain l → NoWrap s → Sort.Fit S (p ⊕ (l ∷ zs)) s
own-burst eh S p ok own cl {l} zs pl nw =
  Sort.down S (cl λ {h} hb wh _ → ⊥-elim (proj₂ ok (Binds.bh-env eh hb) (step here pl) (⊑-inside {p ⊕ [ l ]} {h} wh)))
    (own _ nw (inj₁ (step here pl))) (zs , sym (⊕-assoc p [ l ] zs))

-- A COLD'S ROW IS ITS OWN: in its subscribe burst, or in its own world.
cold-fit : ∀ m {Γ Δ A} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} (c : Timeline A) (env : DenEnv Δ) {cs} (eh : EnvHeld ρ env cs) (S : Sort) p
         → Ok (Hots env) p
         → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
         → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
         → ∀ {y e} → enter (ev m (coldˢ c) env) p y e → ColdRow p y e → Sort.Fit S y (shape e)
cold-fit m c env eh S p ok own cl x (now-value pl zs) = own-burst eh S p ok own cl zs pl tt
cold-fit m c env eh S p ok own cl x (now-end pl zs)   = own-burst eh S p ok own cl zs pl tt
cold-fit m c env eh S p ok own cl x (step-begin _)    = own _ (λ ()) (inj₁ (cold-world m c env p (proj₁ ok) x))
cold-fit m c env eh S p ok own cl x (step-value _)    = own _ tt (inj₁ (cold-world m c env p (proj₁ ok) x))
cold-fit m c env eh S p ok own cl x (step-over _)     = own _ (λ ()) (inj₁ (cold-world m c env p (proj₁ ok) x))
cold-fit m c env eh S p ok own cl x (step-end _)      = own _ tt (inj₁ (cold-world m c env p (proj₁ ok) x))

-- EACH FORMER SENDS ROWS OF EVERY SORT its children send: a row it
-- shows is its own, a read binder's, or derived from a child's.
sends-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs)
           → SendsD eh (ev m (elab ρ (cold c)) env)
sends-cold m ρ c env cs g eh S p ok fr ep bo own cl {e = skip}  x = Sort.fit-skip S
sends-cold m ρ c env cs g eh S p ok fr ep bo own cl {e = pin _} x = Sort.fit-pin S
sends-cold m ρ c env cs g eh S p ok fr ep bo own cl {e = out _} x = cold-fit m c env eh S p ok own cl x (cold-rows m c env p x tt)
sends-cold m ρ c env cs g eh S p ok fr ep bo own cl {e = end}   x = cold-fit m c env eh S p ok own cl x (cold-rows m c env p x tt)

------------------------------------------------------------------------
-- The formers

-- EACH ELABORATED FORMER HOLDS when its children do, under the meaning
-- and under every approximant alike.

-- A STREAM OF ITS SUBSCRIBE BURST ALONE HOLDS: every row it shows lies
-- below its subscription, in its instant, and none is a mark.
module Quiet {A : Set} (t : EmissionSet (IE A)) (p : Pos) (cs : List Pos) (ep : Early p)
             (below : ∀ {y e} → t y e → Visible e → Σ Path λ zs → y ≡ p ⊕ zs)
             (no-mark : ∀ {y m n} → t y (out (instEmit (mark m) n)) → ⊥) where

  in-burst : ∀ {y e} → t y e → Visible e → Ex (p ∷ cs) y
  in-burst x v with below x v
  ... | zs , refl = here (⊑-inside {p} {p ⊕ zs} (zs , refl) , rootOf-ext p zs)

  runs : ∀ {rs} → Met t rs → RunHeld (p ∷ cs) rs
  runs {rs} mt = record
    { covered = λ r₁ r₂ eq _ ne → let (x , v) = run-row r₁ (subst (Met t) eq mt) in ⊥-elim (ne (in-burst x v))
    ; exact   = λ r₁ r₂ eq → ⊥-elim (no-mark (proj₁ (run-row r₁ (subst (Met t) eq mt))))
    ; shut    = λ r₁ r₂ eq _ bq _ _ _ → ⊥-elim (no-mark (proj₁ (run-row∈ mt (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq)))))
    ; shut-end = λ r₁ r₂ eq _ bq _ _ _ _ → ⊥-elim (no-mark (proj₁ (run-row∈ mt (subst (_ ∈_) (sym eq) (∈-++⁺ˡ bq))))) }

  -- Nothing it shows lies past its own instant.
  first : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env} (eh : EnvHeld ρ env cs) → FirstBegun eh t p
  first eh x = ⊥-elim (no-mark x)


  held : Held t (p ∷ cs)
  held = held-runs (λ x → ⊥-elim (no-mark x)) (λ x → ⊥-elim (no-mark x)) early ends (λ x → ⊥-elim (no-mark x)) (λ x → ⊥-elim (no-mark x))
    (λ mt _ _ _ _ → inj₁ (cong proj₂ (quiet-fold {A} r₀ _ (λ i → no-mark (proj₁ (run-row∈ mt i))))))
    runs
    where
      early : ∀ {y a n} → t y (out (instEmit (value a) n)) → Early y
      early x with below x tt
      ... | zs , refl = early-inst zs ep
      ends : ∀ {y} → t y end → Early y
      ends x with below x tt
      ... | zs , refl = early-inst zs ep

-- The rows of `of` and of `empty`.
of-vals : ∀ {X} p i (ys : List X) {y v} → InE (ofᴱ p i ys) y (out v) → v ∈ ys
of-vals p i (_ ∷ ys) at-out     = here refl
of-vals p i (_ ∷ ys) (on-out r) = there (of-vals p (suc i) ys r)

of-mark : ∀ {X} p (xs : List X) {y m n} → InE (ofᴱ p 0 (L.map (λ x → instEmit (value x) root) xs)) y (out (instEmit (mark m) n)) → ⊥
of-mark p xs r with ∈-map⁻ (λ x → instEmit (value x) root) (of-vals p 0 _ r)
... | _ , _ , ()

-- `of` SENDS ITS OWN ROWS: values and an end, one step below it.
of-nw : ∀ {A} p (xs : List A) {y} e → InE (ofᴱ p 0 (L.map (λ x → instEmit (value x) root) xs)) y e → NoWrap (shape e)
of-nw p xs (out (instEmit (mark _) _))  x = ⊥-elim (of-mark p xs x)
of-nw p xs (out (instEmit (value _) _)) x = tt
of-nw p xs skip                         x = tt
of-nw p xs end                          x = tt
of-nw p xs (pin _)                      x = tt

of-sends : ∀ {A B} (S : Sort) p (xs : List A) → (∀ {y} s → NoWrap s → OwnRow B p y → Sort.Fit S y s)
         → ∀ {y e} → InE (ofᴱ p 0 (L.map (λ x → instEmit (value x) root) xs)) y e → Sort.Fit S y (shape e)
of-sends S p xs own {e = e} x with of-idx p 0 _ x | of-nw p xs e x
... | inj₁ (_ , _ , refl) | nw = own (shape e) nw (inj₁ (step here plain-ix))
... | inj₂ refl           | nw = own (shape e) nw (inj₁ (step here plain-last))

-- WHAT EACH FORMER OWNS of a held binder's instant, from its source's.
-- A STREAM WHOSE ROWS OF ITS INSTANT LIE A PLAIN STEP BELOW IT OWNS
-- NOTHING THERE: no join of a binder's end lies above them.
own-below : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {A} (t : EmissionSet (IE A)) p
          → Ok (Hots env) p → (∀ {y e} → t y e → Leaves e → rootOf y ≡ rootOf p → Σ Label λ l → Plain l × Σ Path λ zs → y ≡ p ⊕ (l ∷ zs))
          → Own eh t p
own-below eh t p ok bl Js E w lt hy ry lv x nx κ with bl x lv ry
... | l , pl , zs , refl = off-plain ok (end-hot eh E) w lt pl zs hy

own-below-h : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {A} (t : EmissionSet (IE A)) p
            → Ok (Hots env) p → (∀ {y e} → t y e → Leaves e → rootOf y ≡ rootOf p → Σ Label λ l → Plain l × Σ Path λ zs → y ≡ p ⊕ (l ∷ zs))
            → OwnH eh t p
own-below-h eh t p ok bl Js E hr w lt hy ry lv x nx κ with bl x lv ry
... | l , pl , zs , refl = off-plain ok (HeldRow.g-hot hr) w lt pl zs hy

of-step : ∀ {X} p (ys : List X) {y e} → InE (ofᴱ p 0 ys) y e → Σ Label λ l → Plain l × Σ Path λ zs → y ≡ p ⊕ (l ∷ zs)
of-step p ys x with of-idx p 0 ys x
... | inj₁ (j , _ , refl) = ix j , plain-ix , [] , refl
... | inj₂ refl           = last , plain-last , [] , refl

own-empty : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (empty {A = A})) env)
own-empty nothing  ρ env cs eh p ok fr ep = own-below eh _ p ok λ { (at-end , _) _ _ → last , plain-last , [] , refl }
own-empty (just n) ρ env cs eh p ok fr ep = own-below eh _ p ok λ { (at-end , _) _ _ → last , plain-last , [] , refl }

own-of : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (xs : L.List A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ (of xs)) env)
own-of nothing  ρ xs env cs eh p ok fr ep = own-below eh _ p ok λ (x , _) _ _ → of-step p _ x
own-of (just n) ρ xs env cs eh p ok fr ep = own-below eh _ p ok λ (x , _) _ _ → of-step p _ x

own-held-empty : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (empty {A = A})) env)
own-held-empty nothing  ρ env cs eh p ok fr ep = own-below-h eh _ p ok λ { (at-end , _) _ _ → last , plain-last , [] , refl }
own-held-empty (just n) ρ env cs eh p ok fr ep = own-below-h eh _ p ok λ { (at-end , _) _ _ → last , plain-last , [] , refl }

own-held-of : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (xs : L.List A) (env : DenEnv Δ) cs (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ (of xs)) env)
own-held-of nothing  ρ xs env cs eh p ok fr ep = own-below-h eh _ p ok λ (x , _) _ _ → of-step p _ x
own-held-of (just n) ρ xs env cs eh p ok fr ep = own-below-h eh _ p ok λ (x , _) _ _ → of-step p _ x

held-empty : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) → IH m ρ (empty {A = A})
held-empty nothing  ρ = ih (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ { (at-end , _) _ → [ last ] , refl }) λ { (() , _) })
                          (λ env cs g eh p ok fr ep → Fit.placed (emptyE nothing env (fresh-adm eh) p ok fr ep))
                          (λ env cs g eh p ok fr ep → Quiet.first (enter (ev nothing (elab ρ empty) env) p) p cs ep (λ { (at-end , _) _ → [ last ] , refl }) (λ { (() , _) }) eh)
                          (λ env cs g eh S p ok fr ep bd own cl → λ { (at-end , _) → own _ tt (inj₁ (step here plain-last)) })
                          (λ env cs g eh → own-empty nothing ρ env cs eh)
                          (λ env cs g eh → own-held-empty nothing ρ env cs eh)
                          (λ env cs g eh p ok fr ep → λ { (() , _) })
held-empty (just n) ρ = ih (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ { (at-end , _) _ → [ last ] , refl }) λ { (() , _) })
                          (λ env cs g eh p ok fr ep → Fit.placed (emptyE (just n) env (fresh-adm eh) p ok fr ep))
                          (λ env cs g eh p ok fr ep → Quiet.first (enter (ev (just n) (elab ρ empty) env) p) p cs ep (λ { (at-end , _) _ → [ last ] , refl }) (λ { (() , _) }) eh)
                          (λ env cs g eh S p ok fr ep bd own cl → λ { (at-end , _) → own _ tt (inj₁ (step here plain-last)) })
                          (λ env cs g eh → own-empty (just n) ρ env cs eh)
                          (λ env cs g eh → own-held-empty (just n) ρ env cs eh)
                          (λ env cs g eh p ok fr ep → λ { (() , _) })

held-of : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (xs : L.List A) → IH m ρ (of xs)
held-of nothing  ρ xs = ih
  (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ (x , _) _ → of-below p 0 _ x) λ (x , _) → of-mark p xs x)
  (λ env cs g eh p ok fr ep r sh → proj₂ (proj₂ (of-outer nothing _ env (fresh-adm eh) p ok fr ep)) r (shown-vis sh))
  (λ env cs g eh p ok fr ep → Quiet.first (enter (ev nothing (elab ρ (of xs)) env) p) p cs ep (λ (x , _) _ → of-below p 0 _ x) (λ (x , _) → of-mark p xs x) eh)
  (λ env cs g eh S p ok fr ep bd own cl (x , _) → of-sends S p xs own x)
  (λ env cs g eh → own-of nothing ρ xs env cs eh)
  (λ env cs g eh → own-held-of nothing ρ xs env cs eh)
  (λ env cs g eh p ok fr ep (x , _) → ⊥-elim (of-mark p xs x))
held-of (just n) ρ xs = ih
  (λ env cs g eh p ok fr ep → Quiet.held _ p cs ep (λ (x , _) _ → of-below p 0 _ x) λ (x , _) → of-mark p xs x)
  (λ env cs g eh p ok fr ep r sh → proj₂ (proj₂ (of-outer (just n) _ env (fresh-adm eh) p ok fr ep)) r (shown-vis sh))
  (λ env cs g eh p ok fr ep → Quiet.first (enter (ev (just n) (elab ρ (of xs)) env) p) p cs ep (λ (x , _) _ → of-below p 0 _ x) (λ (x , _) → of-mark p xs x) eh)
  (λ env cs g eh S p ok fr ep bd own cl (x , _) → of-sends S p xs own x)
  (λ env cs g eh → own-of (just n) ρ xs env cs eh)
  (λ env cs g eh → own-held-of (just n) ρ xs env cs eh)
  (λ env cs g eh p ok fr ep (x , _) → ⊥-elim (of-mark p xs x))

-- WHAT EACH ROW OF THE COLD HOLDS, read off its shape.
module ColdHeld {A : Set} (p : Pos) (t : EmissionSet (IE A)) (row : ∀ {y e} → t y e → Visible e → ColdRow p y e) where

  named : ∀ {y n} → t y (out (instEmit (mark begin) n)) → n ≡ nameOf y
  named x with row x tt
  ... | step-begin _ = refl

  routing : ∀ {y m n} → t y (out (instEmit (mark m) n)) → Routing m
  routing x with row x tt
  ... | step-begin _ = r-begin
  ... | step-over _  = r-over

  early : Early p → ∀ {y a n} → t y (out (instEmit (value a) n)) → Early y
  early ep x with row x tt
  ... | now-value {l} _ zs = early-inst (l ∷ zs) ep
  ... | step-value {t} {e} {i} _ = λ _ → same-≺ (cascade t e (ix i)) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 1 ∷ []) (ix 1 ∷ ix 0 ∷ ix 1 ∷ ix 2 ∷ []) tt , λ { (_ , ()) }

  ends : Early p → ∀ {y} → t y end → Early y
  ends ep x with row x tt
  ... | now-end {l} _ zs = early-inst (l ∷ zs) ep
  ... | step-end _   = λ ()

  late : ∀ {y n} → t y (out (instEmit (mark over) n)) → Valued (rootOf y) × opos (rootOf y) ⊑ y
  late x with row x tt
  ... | step-over _ = valued , [] , refl

  no-stop : ∀ {y n} → t y (out (instEmit (mark stop) n)) → ⊥
  no-stop x with row x tt
  ... | ()

  done : ∀ {y n} → t y (out (instEmit (mark completed) n)) → Early y
  done x with row x tt
  ... | ()

-- Down plain steps from a position, the world holds every position or
-- the subscription lies on the way.
w-pre : ∀ {H a} x zs → All Plain zs → W⁼ H a (x ⊕ zs) → W⁼ H a x ⊎ (x ⊑ a × a ⊑ (x ⊕ zs))
w-pre x []       _          w = inj₁ (subst (W⁼ _ _) (⊕-identityʳ x) w)
w-pre x (l ∷ zs) (pl ∷ ps) w with w-pre (x ⊕ [ l ]) zs ps (subst (W⁼ _ _) (sym (⊕-assoc x [ l ] zs)) w)
... | inj₂ (xa , ay) = inj₂ (⊑-trans (⊑-snoc⁺ x) xa , subst (_ ⊑_) (⊕-assoc x [ l ] zs) ay)
... | inj₁ w′ with w-up pl w′
...   | inj₁ eq = inj₂ (subst (x ⊑_) (sym eq) (⊑-snoc⁺ x) , subst (_⊑ (x ⊕ (l ∷ zs))) (sym eq) (zs , sym (⊕-assoc x [ l ] zs)))
...   | inj₂ w″ = inj₁ w″

-- A WORLD ROW UNDER A POSITION OVER THE SUBSCRIPTION LIES UNDER THE
-- SUBSCRIPTION, when every hot row under that position does: a world
-- steps down from the subscription, a timer row is a root, and nothing
-- in a world leads its subscription.
world-under : ∀ {H q c y} → Real q → c ⊑ q → (∀ {h} → H h → c ⊑ h → q ⊑ h) → W H q y → c ⊑ y → q ⊑ y
world-under⁼ : ∀ {H q c y} → Real q → c ⊑ q → (∀ {h} → H h → c ⊑ h → q ⊑ h) → W⁼ H q y → c ⊑ y → q ⊑ y
world-under {q = q} rq cq hq w cy = go w cy
  where
    back : ∀ {y} → W _ q y → y ⊑ q → ⊥
    back {y} w (zs , eq) = ≺-irrefl {q} (≺-≼-≺ {q} {y} {q} (world-after w (real-init y zs (subst Real eq rq))) (⊑-≼ {y} {q} (zs , eq)))

    go : ∀ {y} → W _ q y → _ ⊑ y → q ⊑ y
    go (step {x} v pl) cy with ⊑-snoc x cy
    ... | inj₁ cx   = ⊑-trans (world-under⁼ rq cq hq v cx) (⊑-snoc⁺ x)
    ... | inj₂ refl = ⊥-elim (back (step v pl) cq)
    go w@(timer _ _ _ _) cy = ⊥-elim (back w (⊑-trans (root-⊑ cy) cq))
    go (join {h} u v lt) cy with ⊑-snoc h cy
    ... | inj₂ refl = ⊥-elim (back (join u v lt) cq)
    go (join {h} (inj₁ hh) v lt) cy | inj₁ ch = ⊑-trans (hq hh ch) (⊑-snoc⁺ h)
    go (join {h} (inj₂ u) v lt) cy  | inj₁ ch = ⊑-trans (go u ch) (⊑-snoc⁺ h)
world-under⁼ {q = q} rq cq hq here    cy = ⊑-refl q
world-under⁼         rq cq hq (inW w) cy = world-under rq cq hq w cy

-- What follows a position on an all-plain path is all plain.
plain-tail : ∀ {i ws} q zs → All Plain ws → (i ∙ ws) ≡ q ⊕ zs → All Plain zs
plain-tail (k ∙ b) zs ps eq = AllP.++⁻ʳ b (subst (All Plain) (proj₂ (∙-inj eq)) ps)

-- WHAT A LANE CAN HANG ON, as each one-input former and a cold show it:
-- a cold's rows and its steps' lie below its subscription or in a timer
-- it creates, in its world; a map, a scan and a takeWhile keep their
-- source's positions, a takeWhile's own end one step below a value.
--
-- A cold's synchronous row lies one plain step into the world, and a
-- step's row plain steps below a timer the world holds, so a gap there
-- would hang its `nothing`, a hot row, in the world.
module ColdPlaced {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs)
                  {p} (ok : Ok (Hots env) p) (fr : Fresh eh p) where

  gap-off : ∀ {X} (j : X ∈ Γ) {c r} → Ann (EnvHeld.bound eh j) ((c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out (r , nothing))
          → W⁼ (Hots env) p (c ⊕ [ ix 1 ]) → ⊥
  gap-off j {c} a w = proj₂ ok (ann-hot eh j a) (step w (plain-ix {0})) (⊑-inside {(c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} (⊑-refl _))

  now-apart : ∀ {l} → Plain l → ∀ zs {X} (j : X ∈ Γ) → Nl.¬ Gap (EnvHeld.bound eh j) (p ⊕ (l ∷ zs))
  now-apart {l} pl zs j (c , r , a , h , nl) with ⊑-cmp (c ⊕ [ ix 1 ]) (p ⊕ [ l ]) h (zs , sym (⊕-assoc p [ l ] zs))
  ... | inj₂ pc = proj₂ ok (ann-hot eh j a) (step here pl) (⊑-inside (⊑-trans pc (⊑-snoc⁺ _)))
  ... | inj₁ cp with ⊑-snoc p cp
  ...   | inj₁ cp′ = apart-at (proj₁ fr) j (c , r , a , cp′ , λ lp → nl (⊑-trans lp ((l ∷ zs) , refl)))
  ...   | inj₂ eq  = gap-off j a (subst (W⁼ _ _) (sym eq) (inW (step here pl)))

  step-apart : ∀ {i ws} → All Plain ws → W⁼ (Hots env) p (i ∙ ws) → ∀ {X} (j : X ∈ Γ) → Nl.¬ Gap (EnvHeld.bound eh j) (i ∙ ws)
  step-apart ps w j (c , r , a , (zs , eq) , nl) with w-pre (c ⊕ [ ix 1 ]) zs (plain-tail (c ⊕ [ ix 1 ]) zs ps eq) (subst (W⁼ _ _) eq w)
  ... | inj₁ wc        = gap-off j a wc
  ... | inj₂ (cp , py) = apart-at (proj₁ fr) j (c , r , a , cp , λ lp → nl (⊑-trans lp (subst (p ⊑_) (sym eq) py)))

  -- A STEP'S ROW IS IN NO HOT ROW'S INSTANT outside its burst's: that
  -- instant's root would lie in the world, and the hot row under it.
  step-alone : ∀ {K ws} → All Plain ws → W (Hots env) p (K ∙ ws) → Nl.¬ ExI (p ∷ cs) (K ∙ ws)
             → ∀ {yE} → Hots env yE → instant yE ≡ K → ⊥
  step-alone {K} {ws} ps w nx {yE} hE iE with w-pre (K ∙ []) ws ps (inW w)
  ... | inj₁ here             = nx (atI refl)
  ... | inj₁ (inW w′)         = proj₂ ok hE w′ (⊑-inside (under-root yE iE))
  ... | inj₂ ((zs , refl) , _) = nx (atI refl)

  now-fresh : ∀ {l} → Plain l → ∀ zs → Fresh eh (p ⊕ (l ∷ zs))
  now-fresh {l} pl zs = apart-all (λ j → now-apart pl zs j) , (λ {c} ci → ≺-trans {c} {p} {p ⊕ (_ ∷ zs)} (proj₁ (proj₂ fr) ci) (≺-ext p zs))
                      , each-all (λ i {y} a (iy , _) → ⊥-elim (proj₂ ok (ann-hot-end eh i a) (step here pl) (⊑-inside {p ⊕ [ l ]} {y} (⊑-trans (zs , sym (⊕-assoc p [ l ] zs)) (inside-⊑ (p ⊕ (l ∷ zs)) y iy)))))
                      , OffAt.fresh-ext eh fr (l ∷ zs)

  step-fresh : ∀ {i ws} → All Plain ws → W⁼ (Hots env) p (i ∙ ws) → p ≺ (i ∙ ws) → Fresh eh (i ∙ ws)
  step-fresh {i} {ws} ps w lt = apart-all (λ j → step-apart ps w j) , (λ {c} ci → ≺-trans {c} {p} {i ∙ ws} (proj₁ (proj₂ fr) ci) lt)
                              , clear-world eh ok (proj₁ (proj₂ (proj₂ fr))) w
                              , (OffAt.src-world⁼ eh (proj₁ off) (OffAt.fresh-at eh fr) w , each-all step-above)
    where
      off = proj₂ (proj₂ (proj₂ fr))
      step-above : ∀ {X} (k : X ∈ Γ) → SrcAbove (EnvHeld.bound eh k) (i ∙ ws)
      step-above k {yb} s (zs , eq) with w-pre yb zs (plain-tail yb zs ps eq) (subst (W⁼ _ _) eq w)
      ... | inj₁ wy        = ⊥-elim (OffAt.src-off eh k (OffAt.src-world⁼ eh (proj₁ off) (OffAt.fresh-at eh fr) wy) s)
      ... | inj₂ (yp , py) = reads-up (EnvHeld.bound eh k) (each-at (proj₂ off) k s yp) (subst (p ⊑_) (sym eq) py)

no-begin : ∀ {A n} → Shown {A} (out (instEmit (mark begin) n)) → ⊥
no-begin ()

no-over : ∀ {A n} → Shown {A} (out (instEmit (mark over) n)) → ⊥
no-over ()

placed-cold : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (c : Timeline A) (env : DenEnv Δ) cs → GoodEnv env
            → (eh : EnvHeld ρ env cs) → PlacedD (Hots env) (Fresh eh) (ev m (elab ρ (cold c)) env)
placed-cold m ρ c env cs g eh p ok fr ep x sh with cold-rows m c env p x (shown-vis sh)
... | now-value pl zs = ColdPlaced.now-fresh eh ok fr pl zs
... | now-end pl zs   = ColdPlaced.now-fresh eh ok fr pl zs
... | step-begin _    = ⊥-elim (no-begin sh)
... | step-over _     = ⊥-elim (no-over sh)
... | step-value f    = ColdPlaced.step-fresh eh ok fr (plain-ix ∷ plain-ix ∷ plain-ix ∷ plain-ix ∷ []ᵉ)
                          (inW (InvAt.world (inv-ev m (elab ρ (cold c)) env g p ok) x)) (fresh-past (⊑-refl p) f)
... | step-end f      = ColdPlaced.step-fresh eh ok fr (plain-ix ∷ plain-last ∷ []ᵉ)
                          (inW (InvAt.world (inv-ev m (elab ρ (cold c)) env g p ok) x)) (fresh-past (⊑-refl p) f)

shown-map : ∀ {A B} (f : A → B) (x : IE A) → Shown (out (mapIE f x)) → Shown {A} (out x)
shown-map f (instEmit (value _) _) _      = s-value
shown-map f (instEmit (mark _) _)  s-done = s-done

shown-scan : ∀ {A B} (f : B → A → B) st (x : IE A) → Shown (out (proj₂ (scanIE f st x))) → Shown {A} (out x)
shown-scan f st (instEmit (value _) _) _      = s-value
shown-scan f st (instEmit (mark _) _)  s-done = s-done

-- A value a takeWhile stops on is a value: marks pass.
fails-shown : ∀ {X} (kp : X → Bool) {x : IE X} → T (not (passes kp x)) → Shown (out x)
fails-shown kp {instEmit (value _) _} _ = s-value
fails-shown kp {instEmit (mark _) _} ()

placed-map-den : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) {W F} → PlacedD W F d → PlacedD W F (Op.map (mapIE f) d)
placed-map-den f d pl p ok fp ep (map-out {a = x} t , _) sh = pl p ok fp ep t (shown-map f x sh)
placed-map-den f d pl p ok fp ep (map-end t , _)      s-end = pl p ok fp ep t s-end

placed-scan-den : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) {W F} → PlacedD W F d
                → PlacedD W F (Op.map proj₂ (Op.scan (scanIE f) z d))
placed-scan-den f z d pl p ok fp ep (map-out t , _) sh with scan-out (scanIE f) z d p t
... | st , x , r , refl = pl p ok fp ep r (shown-scan f st x sh)
placed-scan-den f z d pl p ok fp ep (map-end (Scan.send r , _) , _) s-end = pl p ok fp ep r s-end

-- A MAP AND A SCAN SEND WHAT THEIR SOURCE SENDS: each row keeps its
-- source row's position and shape.
sends-map-den : ∀ {A B : Set} (f : A → B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                (eh : EnvHeld ρ env cs) → SendsD eh d → SendsD eh (Op.map (mapIE f) d)
sends-map-den f d eh sd S p ok fr ep bd own cl (map-out {a = instEmit (value _) _} t , _) = sd S p ok fr ep bd own cl t
sends-map-den f d eh sd S p ok fr ep bd own cl (map-out {a = instEmit (mark _) _} t , _)  = sd S p ok fr ep bd own cl t
sends-map-den f d eh sd S p ok fr ep bd own cl (map-skip t , _)                          = sd S p ok fr ep bd own cl t
sends-map-den f d eh sd S p ok fr ep bd own cl (map-pin t , _)                           = sd S p ok fr ep bd own cl t
sends-map-den f d eh sd S p ok fr ep bd own cl (map-end t , _)                           = sd S p ok fr ep bd own cl t

sends-scan-den : ∀ {A B : Set} (f : B → A → B) (z : B × IE B) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                 (eh : EnvHeld ρ env cs) → SendsD eh d → SendsD eh (Op.map proj₂ (Op.scan (scanIE f) z d))
sends-scan-den f z d eh sd S p ok fr ep bd own cl (map-out t , _) with scan-out (scanIE f) z d p t
... | _ , instEmit (value _) _ , r , refl = sd S p ok fr ep bd own cl r
... | _ , instEmit (mark _) _  , r , refl = sd S p ok fr ep bd own cl r
sends-scan-den f z d eh sd S p ok fr ep bd own cl (map-skip (Scan.sstep r , _) , _) = sd S p ok fr ep bd own cl r
sends-scan-den f z d eh sd S p ok fr ep bd own cl (map-pin (Scan.spin r , _) , _)   = sd S p ok fr ep bd own cl r
sends-scan-den f z d eh sd S p ok fr ep bd own cl (map-end (Scan.send r , _) , _)   = sd S p ok fr ep bd own cl r

-- A TAKE SENDS WHAT ITS SOURCE SENDS: its rows keep their source rows'
-- shapes, and the failing value's copy and the end it leaves lie below
-- it, a row of the source's world, below which no hot row lies.
sends-take-den : ∀ {A : Set} incl (kp : A → Bool) (d : Den (IE A)) {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs}
                 (eh : EnvHeld ρ env cs) → InvD (Hots env) d → SendsD eh d → SendsD eh (Op.takeWhile incl (passes kp) d)
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.pass t _ _ , _) = sd S p ok fr ep bd own cl t
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.fail {q = q} {a = instEmit (value _) _} t _ _ _ , _) =
  Sort.down S (cl λ {h} hb qh _ → ⊥-elim (proj₂ ok (Binds.bh-env eh hb) (InvAt.world (iv p ok) t) (⊑-inside {q} {h} qh)))
    (sd S p ok fr ep bd own cl t) (⊑-snoc⁺ q)
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.fail {a = instEmit (mark _) _} t () _ _ , _)
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.stop {q = q} {a = instEmit (value _) _} t _ _ , _) =
  Sort.down S (cl λ {h} hb qh _ → ⊥-elim (proj₂ ok (Binds.bh-env eh hb) (InvAt.world (iv p ok) t) (⊑-inside {q} {h} qh)))
    (Sort.derive S (sd S p ok fr ep bd own cl t) (d-value tt)) (⊑-snoc⁺ q)
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.stop {a = instEmit (mark _) _} t () _ , _)
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.step t _ , _)   = sd S p ok fr ep bd own cl t
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.tend t _ , _)   = sd S p ok fr ep bd own cl t
sends-take-den incl kp d eh iv sd S p ok fr ep bd own cl (TakeWhile.left t _ _ , _) = sd S p ok fr ep bd own cl t

sends-take : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) i (p : A → _) s → IH m ρ s
           → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (takeWhile i p s)) env)
sends-take nothing  ρ i p s hs env cs g eh = sends-take-den i p (⟦ elab ρ s ⟧ env) eh (inv-⟦⟧ (elab ρ s) env g) (IH.sends hs env cs g eh)
sends-take (just n) ρ i p s hs env cs g eh = sends-take-den i p (approx n (elab ρ s) env) eh (inv-approx n (elab ρ s) env g) (IH.sends hs env cs g eh)

sends-map : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : A → B) s → IH m ρ s
          → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (map f s)) env)
sends-map nothing  ρ f s hs env cs g eh = sends-map-den f (⟦ elab ρ s ⟧ env) eh (IH.sends hs env cs g eh)
sends-map (just n) ρ f s hs env cs g eh = sends-map-den f (approx n (elab ρ s) env) eh (IH.sends hs env cs g eh)

sends-scan : ∀ m {Γ Δ A B} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (f : B → A → B) z s → IH m ρ s
           → ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ (scan f z s)) env)
sends-scan nothing  ρ f z s hs env cs g eh = sends-scan-den f (z , marked begin) (⟦ elab ρ s ⟧ env) eh (IH.sends hs env cs g eh)
sends-scan (just n) ρ f z s hs env cs g eh = sends-scan-den f (z , marked begin) (approx n (elab ρ s) env) eh (IH.sends hs env cs g eh)

placed-take-den : ∀ {X : Set} incl (kp : X → Bool) (d : Den (IE X)) {H F} → Adm H F → PlacedD H F d
                → PlacedD H F (Op.takeWhile incl (passes kp) d)
placed-take-den incl kp d ad pl p ok fp ep (TakeWhile.pass t _ _ , _)    sh    = pl p ok fp ep t sh
placed-take-den incl kp d ad pl p ok fp ep (TakeWhile.fail t nk _ _ , _) _     = Adm.bare ad (pl p ok fp ep t (fails-shown kp nk)) λ ()
placed-take-den incl kp d ad pl p ok fp ep (TakeWhile.stop t nk _ , _)   s-end = Adm.bare ad (pl p ok fp ep t (fails-shown kp nk)) λ ()
placed-take-den incl kp d ad pl p ok fp ep (TakeWhile.tend t _ , _)      s-end = pl p ok fp ep t s-end
