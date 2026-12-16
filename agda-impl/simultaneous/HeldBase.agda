{-# OPTIONS --guardedness #-}

-- THE HELD INDUCTION'S PARTS: its hypothesis, the leaves, the one-input
-- operators, the connects, and the hots a flatMap's scan reads past.
module simultaneous.HeldBase where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import simultaneous.ElabUndone using (Undone; AUndone; EnvU; hot-u; ann-u⟦⟧; ann-uᵃ; elab-undone⟦⟧; elab-undoneᵃ)
open import simultaneous.ElabUnsub using (Unsub; AUnsub; EnvS; ann-unsub)

open import Tree using (Obs; cold; empty; of; map; scan; takeWhile)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; ⟦_⟧; DenEnv; approx)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; HeldD; Early; PlacedD; Adm; Shown; s-value; s-done; s-end)
open import simultaneous.LaneLocal using (inv-ev; emptyE; of-outer; shown-vis; Fit)
open import simultaneous.CombSent using (hots-at)
open import simultaneous.Layers using (pinby-vis)
open import denotation.Laws.Worlds using (InvAt; W; step; here; inW; plain-ix; plain-last; Plain; ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊕-injˡ;
  ⊕-injʳ; ⊕-identityʳ; W⁼; w-up; ⊕-assoc; ∙-inj; ⊑-refl; ⊑-cmp)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (Ev; skip; pin; module Op; Silent)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import simultaneous.HeldConnect using (early-inst)
open import denotation.Laws using (inv-⟦⟧; inv-approx)
open import denotation.Laws.Worlds using (Ok; InvD; Lawful; _∪ʰ_; Real)
open import denotation.Laws.Connect using () renaming (lawful to src-lawful; ok₀ to body-ok)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.InstEmit using (begin)
open import Data.Product using (_×_; _,_; proj₁)
open import denotation.Laws.Modulus using (≺-trans; ≺-ext)
open import denotation.EmissionSet using (_≺_; _≼_)
open import Data.Unit using (⊤; tt)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using () renaming (past to routes-past; holds to holdsʳ)
open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; AIE; Routes; count; elab; srcLane; laneSrc; annotate; marked; trackers; watch; closer; combined; laneˢ; each; coldˢ;
  Input; react; going; fed; opening; anyHolds; branch; restamp; wrapped; mapIE; scanIE; passes)
open import simultaneous.HeldComb using (ev; RunHeld; run-row; held-runs)
open import simultaneous.Routed using (valued; Routing; r-begin; r-over)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import denotation.Laws.Worlds using (⊑-inside)
open import simultaneous.InstEmit using (stop; completed)
open import simultaneous.Shut using (r₀)
open import simultaneous.Routed using (Ex; Sync)
open import denotation.Laws.Worlds using (inside-⊑)
import Relation.Nullary as Nl
open import Data.Product using (Σ; proj₂)
open import simultaneous.InstEmit using (instEmit; value; mark; over)
open import simultaneous.Routed using (nameOf; Valued; opos; Carried; ExI; c-value; c-stop; c-over; c-done; c-end; atI; pastI)
open import simultaneous.Instants using (_≺ⁱ_; instant-≺; irrⁱ; triⁱ; transⁱ)
open import denotation.Laws.Modulus using (≺-absurd)
open import denotation.Position using (fired; _▸_)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import simultaneous.Readings using (rootOf)
open import simultaneous.ColdFew using (of-below)
open import denotation.Laws.Worlds.Leaves using (of-idx)
open import simultaneous.Relations using (Met)
open import simultaneous.Counts using (Shuts)
open import simultaneous.Routed using (cnt)
open import denotation.Position using (sub)
open import denotation.EmissionSet using (out; end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (out; end)
open import denotation.Laws.Worlds using (ok-step; _⊑_)
open import denotation.Laws.Worlds using (Disj; ⊑-≼)
open import denotation.Laws.Modulus using (≼-split; ≼-trans; ≺-irrefl; ≺→≼)
open import denotation.Laws.Worlds using (join; timer; step≢root; plain-sub; anc-≼; world-anc⁼)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import denotation.Events using (<ᵖ-between; <ᵖ-part)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import denotation.Read using (Visible)
open import Data.Sum using (inj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; cong; subst; trans)
open import denotation.EmissionSet using (module TakeWhile; module Scan; map-out; map-end; map-skip; map-pin)
open import simultaneous.DenRows using (scan-out)
open import Data.Bool using (T; not)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (Bool; true)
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
open import denotation.Laws.HotInv using (lawful-hot)
open import simultaneous.InvReads using (inv-iff; inv-evʳ; elab-reads)
open import simultaneous.Sends using (Shape; sh-mark; sh-skip; sh-pin; shape; ashape; NoWrap; Derives; d-same; d-value; d-end;
  d-none; d-mark; Sort; plain-sort; own-clear; begin?; Wrap; Ender; OwnRow)
open import simultaneous.Sends using (w-in; root-⊑)
open import denotation.Laws.Worlds using (world-after; real-init)
open import denotation.Laws.Worlds using (⊑-unit)
open import Relation.Nullary using (yes; no)
open import Data.Sum using ([_,_]′)

------------------------------------------------------------------------
-- Programs and their binders

-- A connect's binder: its source annotated, read hot past the connect
-- at `at`, the source holding, every burst it is exempt for one the
-- reader is exempt for too, and the source ending no lane: a binder
-- whose source showed a `laneDone` would put one in a lane's rows that
-- no frame piece sent, so a lane's rows would not be its program's.
record Bound {X : Set} (d : Den (AIE X)) (cs : List Pos) : Set₁ where
  field
    {Θ}   : List Set
    m     : Maybe ℕ
    src   : Obs Timeline Θ (IE X)
    env   : DenEnv Θ
    at    : Pos
    outer : List Pos
    held  : Held (enter (ev m src env) ((at ⊕ [ ix 1 ]) ⊕ [ ix 1 ])) (((at ⊕ [ ix 1 ]) ⊕ [ ix 1 ]) ∷ outer)
    good  : GoodEnv env
    undone : Undone (ev m src env)
    unsub : Unsub (ev m src env)
    ok    : Ok (Hots env) at
    ep    : Early at
    under : ∀ {c} → c ∈ at ∷ outer → c ∈ cs
    is    : d ≡ hot (Proper (enter (ev m (annotate src) env) (at ⊕ [ ix 1 ])))

-- The binder's annotated source, as the connect's source shows it.
Ann : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → EmissionSet (AIE X)
Ann b = enter (ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b)) (Bound.at b ⊕ [ ix 1 ])

-- Where the binder's source is subscribed: under the connect's source,
-- under the annotation's own connect.
s₀ : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos
s₀ b = (Bound.at b ⊕ [ ix 1 ]) ⊕ [ ix 1 ]

-- The binder's source, subscribed there.
Src : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → EmissionSet (IE X)
Src b = enter (ev (Bound.m b) (Bound.src b) (Bound.env b)) (s₀ b)

-- The annotation's read of its source: a source row shows under it.
sbOf : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos
sbOf b = (((Bound.at b ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) ⊕ [ ix 0 ]) ⊕ [ ix 1 ]

-- A source row's reading lies at or above q, or its connect's silent
-- slot does: the slot the connect echoes or pins it at.
Reads : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos → Pos → Set
Reads {X} b yb q = (yb ⊕ [ sub (sbOf b) ]) ⊑ q ⊎ Σ (Ev (AIE X)) λ e → Proper (Ann b) (yb ⊕ [ ix 0 ]) e × Silent e × (yb ⊕ [ ix 0 ]) ⊑ q

reads-up : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {yb q q′} → Reads b yb q → q ⊑ q′ → Reads b yb q′
reads-up b (inj₁ r) qq             = inj₁ (⊑-trans r qq)
reads-up b (inj₂ (e , a , sl , r)) qq = inj₂ (e , a , sl , ⊑-trans r qq)

-- A source row at or before q is read at or before q too: the source's
-- rows are never cut from their reading, but by their connect's slot.
SrcAbove : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos → Set
SrcAbove {X} b q = ∀ {yb} {x : IE X} → Src b yb (out x) → yb ⊑ q → Reads b yb q

-- The instants a binder's own source is exempt for: its subscription's,
-- and its source's.
BEx : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → List Pos
BEx b = Bound.at b ∷ Bound.outer b

-- AN ANNOTATED HOT'S LAST GAP: under the queued lane that tells its
-- `nothing`, short of that lane's end.  A reader joined there meets a
-- lone end.
GapIn : ∀ {X} → EmissionSet (AIE X) → Pos → Set
GapIn t y = Σ Pos λ c → Σ Routes λ r → t ((c ⊕ [ ix 1 ]) ⊕ [ ix 0 ]) (out (r , nothing))
          × (c ⊕ [ ix 1 ]) ⊑ y × Nl.¬ (((c ⊕ [ ix 1 ]) ⊕ [ last ]) ⊑ y)

Gap : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos → Set
Gap b = GapIn (Ann b)

-- An annotated row a reader's lane can hang on: a value, or the end.
data AShown {X : Set} : Ev (AIE X) → Set where
  a-value : ∀ {r a n} → AShown (out (r , just (instEmit (value a) n)))
  a-end   : AShown end

-- A binder's rows, as its hot shows them.
Rows : ∀ {X} {d : Den (AIE X)} {cs} → Bound d cs → Pos → Set
Rows {X} b h = Σ (Ev (AIE X)) λ e → Proper (Ann b) h e

-- A row of one of a scope's binders, one binder at a time.
Binders : ∀ (Γ′ : List Set) → (∀ {X} → X ∈ Γ′ → Pos → Set) → Pos → Set
Binders []       R h = ⊥
Binders (_ ∷ Γ′) R h = R (here refl) h ⊎ Binders Γ′ (λ i → R (there i)) h

binders : ∀ {P : Pos → Set} (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) → (∀ {X} (j : X ∈ Γ′) {h} → R j h → P h)
        → ∀ {h} → Binders Γ′ R h → P h
binders (_ ∷ Γ′) R k (inj₁ r) = k (here refl) r
binders (_ ∷ Γ′) R k (inj₂ b) = binders Γ′ (λ i → R (there i)) (λ i → k (there i)) b

binder : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (j : X ∈ Γ′) {h} → R j h → Binders Γ′ R h
binder (_ ∷ Γ′) R (here refl) r = inj₁ r
binder (_ ∷ Γ′) R (there j)   r = inj₂ (binder Γ′ (λ i → R (there i)) j r)

-- A row of a binder bound outside the `i`th.
Outside : ∀ (Γ′ : List Set) → (∀ {X} → X ∈ Γ′ → Pos → Set) → ∀ {X} → X ∈ Γ′ → Pos → Set
Outside (_ ∷ Γ′) R (here _)  = Binders Γ′ (λ j → R (there j))
Outside (_ ∷ Γ′) R (there i) = Outside Γ′ (λ j → R (there j)) i

outside-bs : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X} (i : X ∈ Γ′) {h} → Outside Γ′ R i h → Binders Γ′ R h
outside-bs (_ ∷ Γ′) R (here _)  o = inj₂ o
outside-bs (_ ∷ Γ′) R (there i) o = inj₂ (outside-bs Γ′ (λ j → R (there j)) i o)

-- The `j`th binder is bound outside the `i`th.
Outer : ∀ {Γ′ : List Set} {X Y} → X ∈ Γ′ → Y ∈ Γ′ → Set
Outer (here _)  (here _)  = ⊥
Outer (here _)  (there _) = ⊤
Outer (there _) (here _)  = ⊥
Outer (there i) (there j) = Outer i j

outer-in : ∀ (Γ′ : List Set) (R : ∀ {X} → X ∈ Γ′ → Pos → Set) {X Y} (i : X ∈ Γ′) (j : Y ∈ Γ′) → Outer i j → ∀ {h} → R j h → Outside Γ′ R i h
outer-in (_ ∷ Γ′) R (here _)  (here _)  () r
outer-in (_ ∷ Γ′) R (here _)  (there j) _  r = binder Γ′ (λ k → R (there k)) j r
outer-in (_ ∷ Γ′) R (there _) (here _)  () r
outer-in (_ ∷ Γ′) R (there i) (there j) o  r = outer-in Γ′ (λ k → R (there k)) i j o r

-- WHAT HOLDS OF A BINDER WHEN IT HOLDS OF THE ONES OUTSIDE IT HOLDS OF
-- EVERY BINDER.
outer-ind : ∀ {Γ′ : List Set} (P : ∀ {X} → X ∈ Γ′ → Set)
          → (∀ {X} (i : X ∈ Γ′) → (∀ {Y} (j : Y ∈ Γ′) → Outer i j → P j) → P i)
          → ∀ {X} (i : X ∈ Γ′) → P i
outer-ind {_ ∷ Γ′} P st = go
  where
    tl : ∀ {X} (k : X ∈ Γ′) → P (there k)
    tl = outer-ind (λ k → P (there k)) (λ k ih → st (there k) λ { (here _) () ; (there j) o → ih j o })

    go : ∀ {X} (i : X ∈ _ ∷ Γ′) → P i
    go (here eq) = st (here eq) λ { (here _) () ; (there j) _ → tl j }
    go (there k) = tl k

-- WHAT A ROW UNDER A HOT ROW CARRIES: nothing shown (`quiet`, under a
-- silent row), a begin of the hot row's instant (`begins`, under a
-- begin), or a mark neither top-level nor an ender (`marks`, under a
-- mark).  A row under one sends no value and no end, so nothing
-- subscribes and nothing completes there.
data Kind : Set where
  quiet  : Kind
  begins : Pos → Kind
  marks  : Kind

data Fits {X : Set} : Kind → Ev (AIE X) → Set where
  f-skip  : ∀ {k} → Fits k skip
  f-pin   : ∀ {k r} → Fits k (pin r)
  f-begin : ∀ {r n} → Fits (begins n) (out (r , just (instEmit (mark begin) n)))
  f-mark  : ∀ {r m n} → Nl.¬ Wrap m → Nl.¬ Ender m → Fits marks (out (r , just (instEmit (mark m) n)))

-- A program's row a kind admits, before its annotation.
data FitsI {X : Set} : Kind → Ev (IE X) → Set where
  i-skip  : ∀ {k} → FitsI k skip
  i-pin   : ∀ {k r} → FitsI k (pin r)
  i-begin : ∀ {n} → FitsI (begins n) (out (instEmit (mark begin) n))
  i-mark  : ∀ {m n} → Nl.¬ Wrap m → Nl.¬ Ender m → FitsI marks (out (instEmit (mark m) n))

-- A shape a kind admits.
data FitsS : Kind → Shape → Set where
  s-skip  : ∀ {k} → FitsS k sh-skip
  s-pin   : ∀ {k r} → FitsS k (sh-pin r)
  s-begin : ∀ {n} → FitsS (begins n) (sh-mark begin n)
  s-mark  : ∀ {m n} → Nl.¬ Wrap m → Nl.¬ Ender m → FitsS marks (sh-mark m n)

-- An annotated row not off its kind fits it.
fits-or : ∀ {X} k (e : Ev (AIE X)) → (Nl.¬ Fits k e → ⊥) → FitsS k (ashape e)
fits-or k           skip                                      nf = s-skip
fits-or k           (pin _)                                   nf = s-pin
fits-or k           end                                       nf = ⊥-elim (nf λ ())
fits-or k           (out (_ , nothing))                       nf = ⊥-elim (nf λ ())
fits-or k           (out (_ , just (instEmit (value _) _)))   nf = ⊥-elim (nf λ ())
fits-or marks       (out (_ , just (instEmit (mark _) _)))    nf =
  s-mark (λ w → nf λ { (f-mark nw _) → nw w }) (λ en → nf λ { (f-mark _ ne) → ne en })
fits-or quiet       (out (_ , just (instEmit (mark _) _)))    nf = ⊥-elim (nf λ ())
fits-or (begins n′) (out (_ , just (instEmit (mark m) n)))    nf with begin? m | n ≟ᵖ n′
... | inj₁ refl | yes refl = s-begin
... | inj₁ refl | no ne    = ⊥-elim (nf λ { f-begin → ne refl })
... | inj₂ nb   | _        = ⊥-elim (nf λ { f-begin → nb refl })

-- A kind's shape derives only that kind's.
fits-der : ∀ {k s′ s} → FitsS k s′ → Derives s′ s → FitsS k s
fits-der f       d-same         = f
fits-der ()      (d-value _)
fits-der ()      (d-end _)
fits-der ()      (d-none _)
fits-der s-begin       (d-mark nb _ _)  = ⊥-elim (nb refl)
fits-der (s-mark _ _) (d-mark _ nw ne)   = s-mark nw ne

-- ROWS OF ONE KIND UNDER A ROW `h` are a sort: a row a position leads
-- lies under `h` when the position does, and a row below a position at
-- or above which every row above `h` lies is under `h` with it.
echo-sort : Kind → Pos → Sort
echo-sort k h = record
  { Fit      = λ y s → h ⊑ y → FitsS k s
  ; Clear    = λ w y → w ⊑ h → h ⊑ y → h ⊑ w
  ; fit-skip = λ _ → s-skip
  ; fit-pin  = λ _ → s-pin
  ; derive   = λ f d hy → fits-der (f hy) d
  ; up       = λ f yy hy → f (⊑-trans hy yy)
  ; down     = λ {w} c f wy hy → [ f , (λ wh → f (c wh hy)) ]′ (⊑-cmp h w hy wy) }

-- A stream showing nothing sends every sort.
quiet-sends : ∀ {A} {t : EmissionSet (IE A)} → (∀ {y e} → t y e → Visible e → ⊥) → ∀ (S : Sort) {y e} → t y e → Sort.Fit S y (shape e)
quiet-sends nv S {e = skip}  x = Sort.fit-skip S
quiet-sends nv S {e = pin _} x = Sort.fit-pin S
quiet-sends nv S {e = out _} x = ⊥-elim (nv x tt)
quiet-sends nv S {e = end}   x = ⊥-elim (nv x tt)

-- A carried row is told of.
carried-vis : ∀ {A} {e : Ev (IE A)} → Carried e → Visible e
carried-vis c-value = tt
carried-vis c-stop  = tt
carried-vis c-over  = tt
carried-vis c-done  = tt
carried-vis c-end   = tt

-- A binder's row under `h` its kind does not fit.
Off : ∀ {Γ} → (∀ {X} → X ∈ Γ → Pos → Ev (AIE X) → Set) → Kind → Pos → ∀ {X} → X ∈ Γ → Pos → Set
Off A k h {X} j y = Σ (Ev (AIE X)) λ e → A j y e × h ⊑ y × Nl.¬ Fits k e

-- A ROW A LANE LEAVES ON: a value or completion, or its end.
data Leaves {A : Set} : Ev (IE A) → Set where
  lv-out : ∀ {v} → Shuts v → Leaves (out v)
  lv-end : Leaves end

-- What an annotated row past a lane can show: a value, or the end.
data Vis {X : Set} : AIE X → Set where
  v-value : ∀ {r a k} → Vis (r , just (instEmit (value a) k))
  v-end   : ∀ {r} → Vis (r , nothing)

leaves-vis : ∀ {A} {e : Ev (IE A)} → Leaves e → Visible e
leaves-vis (lv-out _) = tt
leaves-vis lv-end     = tt

-- A STREAM'S COUNT NEVER FALLS TO NOTHING past its begin `yb` up to its
-- row `y`.
KeptTo : ∀ {A} → EmissionSet (IE A) → Pos → Pos → Ev (IE A) → Set
KeptTo t yb y e = ∀ rs₁ rs₂ → Met t ((rs₁ L.++ rs₂) L.++ [ (y , e) ]) → proj₂ (cnt rs₁) ≡ 0
                → (yb , out (instEmit (mark begin) (proj₁ (cnt rs₁)))) ∈ rs₁ → ⊥

-- A BINDER HOLDS THE INSTANT OF A ROW `x` FROM A ROW `yb` THROUGH IT:
-- each annotated row between holds `x`'s name.
ThroughB : ∀ {Γ cs} {D : ∀ {X} → X ∈ Γ → Den (AIE X)} → (∀ {X} (i : X ∈ Γ) → Bound (D i) cs) → ∀ {X} → X ∈ Γ → Pos → Pos → Set
ThroughB bd j yb x = ∀ {ya a} → Ann (bd j) ya (out a) → yb ≼ ya → ya ≼ x → holdsʳ (nameOf x) (routes-past a) ≡ true

-- A BINDER'S SHOWN ROW, OF A BINDER JOINED LATE: a row past a begin of
-- the row's name the binder sent at or before the subscription `s`, the
-- instant held through.
LateRowB : ∀ {Γ cs} {D : ∀ {X} → X ∈ Γ → Den (AIE X)} → (∀ {X} (i : X ∈ Γ) → Bound (D i) cs) → Pos → ∀ {X} → X ∈ Γ → Pos → Set
LateRowB bd s {X} j x = Σ (AIE X) λ a → Ann (bd j) x (out a)
  × Σ Pos λ yb → Σ Routes λ r → Ann (bd j) yb (out (r , just (instEmit (mark begin) (nameOf x)))) × yb ≼ s × yb ≺ x × ThroughB bd j yb x

-- BELOW SUCH A ROW.
ShownByB : ∀ {Γ cs} {D : ∀ {X} → X ∈ Γ → Den (AIE X)} → (∀ {X} (i : X ∈ Γ) → Bound (D i) cs) → Pos → Pos → Set
ShownByB {Γ} bd s w = Σ Pos λ x → Binders Γ (LateRowB bd s) x × x ⊑ w

-- A BEGIN BEFORE AN END, or below a shown row of a binder joined late: a
-- stream joining a binder past its begin begins at the binder's next
-- row, which may come past the end.
BeforeB : ∀ {Γ cs} {D : ∀ {X} → X ∈ Γ → Den (AIE X)} → (∀ {X} (i : X ∈ Γ) → Bound (D i) cs) → Pos → Pos → Pos → Set
BeforeB bd s h w = w ≺ h ⊎ ShownByB bd s w

-- A BINDER'S VISIBLE ROW PAST ITS FIRST BEGIN OF THE ROW'S INSTANT.
record Opened {X} {d : Den (AIE X)} {cs} (b : Bound d cs) (yE : Pos) : Set where
  field
    {eE}   : Ev (AIE X)
    ann    : Ann b yE eE
    vis    : Visible eE
    yf     : Pos
    {rf}   : Routes
    {nf}   : Pos
    first  : Ann b yf (out (rf , just (instEmit (mark begin) nf)))
    before : yf ≺ yE
    same   : instant yf ≡ instant yE

-- EVERY BINDER IN SCOPE HELD, no row a reader of one can hang a lane on
-- in any binder's last gap; each binder's rows in its own world, joined
-- only to the rows of the binders bound outside it, which its source's
-- hots take in.
record EnvHeld {Γ Δ} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (env : DenEnv Δ) (cs : List Pos) : Set₁ where
  field
    bound : ∀ {X} (i : X ∈ Γ) → Bound (lookup env (ρ (∈-map⁺ AIE i))) cs
    apart : ∀ {X Y} (i : X ∈ Γ) (j : Y ∈ Γ) {y e} → Ann (bound i) y e → AShown e → Nl.¬ Gap (bound j) y
    worlds : ∀ {X} (i : X ∈ Γ) {y e} → Ann (bound i) y e → W (Outside Γ (λ j → Rows (bound j)) i) (Bound.at (bound i) ⊕ [ ix 1 ]) y
    outside : ∀ {X} (i : X ∈ Γ) {h} → Outside Γ (λ j → Rows (bound j)) i h → Hots (Bound.env (bound i)) h
    -- Each binder's source's rows in its source's world.
    src-worlds : ∀ {X} (i : X ∈ Γ) {y e} → Src (bound i) y e → W (Outside Γ (λ j → Rows (bound j)) i) (s₀ (bound i)) y
    -- A binder's hot row lies past the reading of every source row at or
    -- before it.
    above : ∀ {X Y} (i : X ∈ Γ) (j : Y ∈ Γ) {h} → Rows (bound j) h → SrcAbove (bound i) h
    -- A BINDER'S ROWS ARE OF EVERY SORT its outer binders' rows are and
    -- its own world's rows are, clear wherever no outer binder's row
    -- lies strictly below.
    sends : ∀ {X} (i : X ∈ Γ) (S : Sort)
          → (∀ {Y} (j : Y ∈ Γ) → Outer i j → ∀ {y e} → Ann (bound j) y e → Sort.Fit S y (ashape e))
          → (∀ {y} s → NoWrap s → OwnRow (Outside Γ (λ j → Rows (bound j)) i) (Bound.at (bound i)) y → Sort.Fit S y s)
          → (∀ {w y} → (∀ {h} → Outside Γ (λ j → Rows (bound j)) i h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
          → ∀ {y e} → Ann (bound i) y e → Sort.Fit S y (ashape e)
    -- A BINDER'S BEGIN OF A BINDER TIMER'S INSTANT, outside the exempt
    -- instants, HAS A BEGIN OF ITS NAME AT OR BEFORE IT, BEFORE THE END.
    first : ∀ {X Y} (i : X ∈ Γ) (J : Y ∈ Γ) {b r n} → Ann (bound i) b (out (r , just (instEmit (mark begin) n))) → Nl.¬ ExI cs b
          → ∀ {t ev l′} → W (Outside Γ (λ j → Rows (bound j)) J) (Bound.at (bound J) ⊕ [ ix 1 ]) (fired t ev ▸ l′)
          → ∀ {yE} → Opened (bound J) yE → instant b ≡ instant yE → instant yE ≡ cascade t ev l′
          → Nl.¬ Nl.¬ Σ Pos λ w → Σ Routes λ r′ → Ann (bound i) w (out (r′ , just (instEmit (mark begin) n))) × w ≼ b × w ≺ yE × instant w ≡ instant b
    -- NO LISTED SUBSCRIPTION LIES OVER A BINDER'S END in an instant the
    -- binder is not exempt for.
    clear : ∀ {c} → c ∈ cs → ∀ {X} (i : X ∈ Γ) {y} → Ann (bound i) y end → Sync c y → ExI (BEx (bound i)) y
    -- NO BINDER BEGINS AN INSTANT UNDER A LISTED SUBSCRIPTION: begins
    -- start at timers, and a listed subscription's burst holds none.
    unlisted : ∀ {c} → c ∈ cs → ∀ {X} (i : X ∈ Γ) {y r n} → Ann (bound i) y (out (r , just (instEmit (mark begin) n))) → c ⊑ y → ⊥
    -- A binder's row under a listed subscription is under the binder's
    -- own subscription too: a later one lies in no binder's burst.
    within : ∀ {c} → c ∈ cs → ∀ {X} (i : X ∈ Γ) {y e} → Ann (bound i) y e → c ⊑ y → c ⊑ Bound.at (bound i)
    -- A BINDER'S SOURCE OWNS ITS LEAVING ROWS UNDER A ROW OF IT JOINED TO
    -- AN END of a binder bound outside it, as a stream owns the end's
    -- instant (`Own`): each follows a begin of its name before the end,
    -- or below a shown row of a binder joined late, and its count never
    -- falls to nothing between the two.
    owned : ∀ {X Y Z} (i : X ∈ Γ) (Js : Y ∈ Γ) (K : Z ∈ Γ) → Outer i K → ∀ {h} → Ann (bound K) h end
          → (∀ {c} → c ∈ cs → c ⊑ h → ExI (BEx (bound Js)) h)
          → ((∀ {y} → ExI (BEx (bound K)) y → ExI (BEx (bound Js)) y)
             ⊎ (∀ {w} → w ⊑ h → Src (bound K) w end
                → Nl.¬ Nl.¬ Σ Pos λ yb → Src (bound K) yb (out (instEmit (mark begin) (nameOf w))) × yb ≺ w × KeptTo (Src (bound K)) yb w end))
          → ∀ {y ey l} → Ann (bound i) y ey → (h ⊕ [ l ]) ⊑ y → Nl.¬ ExI (BEx (bound Js)) y → (∀ {c} → c ∈ cs → c ⊑ y → c ⊑ h)
          → ∀ {g e} → g ⊑ y → Src (bound i) g e → Leaves e
          → Nl.¬ Nl.¬ Σ Pos λ yb → Src (bound i) yb (out (instEmit (mark begin) (nameOf g))) × yb ≺ g
              × BeforeB bound (Bound.at (bound i)) h yb × KeptTo (Src (bound i)) yb g e

-- The rows of the binders in scope.
module Binds {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) where
  BR : ∀ {X} → X ∈ Γ → Pos → Set
  BR j = Rows (EnvHeld.bound eh j)

  BH : Pos → Set
  BH = Binders Γ BR

  bh-env : ∀ {h} → BH h → Hots env h
  bh-env = binders {P = Hots env} Γ BR λ j r → hots-at env (ρ (∈-map⁺ AIE j)) (Bound.is (EnvHeld.bound eh j)) (proj₂ r)

  -- A BINDER'S HOT KEEPS THE INVARIANT UNDER THE BINDERS' ROWS: it is
  -- lawful, its source read past a subscription the invariant holds at.
  bind-inv : ∀ {X} (j : X ∈ Γ) → InvD BH (lookup env (ρ (∈-map⁺ AIE j)))
  bind-inv j = subst (InvD BH) (sym (Bound.is b))
    (inv-iff {H = BH ∪ʰ Proper (Ann b)} {BH} {hot (Proper (Ann b))} (λ { (inj₁ (_ , x)) → binder Γ BR j (_ , x) ; (inj₂ hh) → hh }) inj₂ (lawful-hot {H = BH} Lb))
    where
      b : Bound (lookup env (ρ (∈-map⁺ AIE j))) cs
      b = EnvHeld.bound eh j
      Lb : Lawful (Proper (Ann b))
      Lb = src-lawful {s = ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b)} {F = λ d → d}
             (inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b)) (λ L → lawful-hot L) (Bound.at b) (Bound.ok b)

-- An elaborated program ends no lane where its binders end none.
ev-undone : ∀ m {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) (env : DenEnv Δ) → EnvU ρ env → Undone (ev m (elab ρ o) env)
ev-undone nothing  ρ o env eu = elab-undone⟦⟧ ρ o env eu
ev-undone (just n) ρ o env eu = elab-undoneᵃ n ρ o env eu

-- An annotated source ends no lane where the source ends none.
ann-ev : ∀ m {Θ X} (src : Obs Timeline Θ (IE X)) (env : DenEnv Θ) → Undone (ev m src env) → AUndone (ev m (annotate src) env)
ann-ev nothing  src env u = ann-u⟦⟧ src env u
ann-ev (just n) src env u = ann-uᵃ n src env u

-- No binder in scope ends a lane: each annotates a source that ends none.
eh-u : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → EnvU ρ env
eh-u eh i = subst AUndone (sym (Bound.is b)) (hot-u (ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b)) (ann-ev (Bound.m b) (Bound.src b) (Bound.env b) (Bound.undone b)))
  where b = EnvHeld.bound eh i

-- No binder in scope tells a subscribe.
eh-s : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → EnvS ρ env
eh-s eh i = subst AUnsub (sym (Bound.is b)) (ann-unsub (Bound.m b) (Bound.src b) (Bound.env b) (Bound.unsub b) (Bound.at b ⊕ [ ix 1 ]))
  where b = EnvHeld.bound eh i

-- Outside every gap of a scope, one binder at a time.
Apart : ∀ (Γ : List Set) → (∀ {X} → X ∈ Γ → Pos → Set) → Pos → Set
Apart []      G y = ⊤
Apart (_ ∷ Γ) G y = Nl.¬ G (here refl) y × Apart Γ (λ {X} i → G {X} (there i)) y

apart-at : ∀ {Γ} {G : ∀ {X} → X ∈ Γ → Pos → Set} {y} → Apart Γ G y → ∀ {X} (i : X ∈ Γ) → Nl.¬ G i y
apart-at (n , _) (here refl) = n
apart-at (_ , a) (there i)   = apart-at a i

apart-all : ∀ {Γ} {G : ∀ {X} → X ∈ Γ → Pos → Set} {y} → (∀ {X} (i : X ∈ Γ) → Nl.¬ G i y) → Apart Γ G y
apart-all {[]}    f = tt
apart-all {_ ∷ Γ} f = f (here refl) , apart-all {Γ} (λ {X} i → f {X} (there i))

Each : ∀ (Γ : List Set) → (∀ {X} → X ∈ Γ → Set) → Set
Each []      G = ⊤
Each (_ ∷ Γ) G = G (here refl) × Each Γ (λ {X} i → G {X} (there i))

each-at : ∀ {Γ} {G : ∀ {X} → X ∈ Γ → Set} → Each Γ G → ∀ {X} (i : X ∈ Γ) → G i
each-at (g , _) (here refl) = g
each-at (_ , e) (there i)   = each-at e i

each-all : ∀ {Γ} {G : ∀ {X} → X ∈ Γ → Set} → (∀ {X} (i : X ∈ Γ) → G i) → Each Γ G
each-all {[]}    f = tt
each-all {_ ∷ Γ} f = f (here refl) , each-all {Γ} (λ {X} i → f {X} (there i))

-- Over no binder's end.
Clear : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Set
Clear {Γ} eh q = Each Γ (λ {X} i → ∀ {y} → Ann (EnvHeld.bound eh {X} i) y end → Sync q y → ⊥)

-- What lies under a clear position is clear.
clear-pre : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (eh : EnvHeld ρ env cs) q zs → Clear eh q → Clear eh (q ⊕ zs)
clear-pre eh q zs cq = each-all λ i {y} a (iy , r) → each-at cq i a (⊑-inside {q} {y} (⊑-trans (zs , refl) (inside-⊑ (q ⊕ zs) y iy)) , trans r (rootOf-ext q zs))

-- In no binder's source's world.
OffIn : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → ∀ {X} → X ∈ Γ → Pos → Set
OffIn {Γ} eh i q = Nl.¬ W⁼ (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i) (Bound.at (EnvHeld.bound eh i) ⊕ [ ix 1 ]) q

Off₁ : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Set
Off₁ {Γ} eh q = Each Γ (λ {X} i → OffIn eh {X} i q)

-- Past the reading of every source row at or before it.
SrcOver : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Set
SrcOver {Γ} eh q = Each Γ (λ {X} i → SrcAbove (EnvHeld.bound eh {X} i) q)

OffSrc : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Set
OffSrc eh q = Off₁ eh q × SrcOver eh q

-- ADMISSIBLE UNDER THE BINDERS: in no binder's last gap, past every
-- subscription the binders list, clear, and off their sources' worlds.
Fresh : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Set
Fresh {Γ} {cs = cs} eh p = Apart Γ (λ {X} i → Gap (EnvHeld.bound eh {X} i)) p × (∀ {c} → c ∈ cs → c ≺ p) × Clear eh p × OffSrc eh p

-- What lies between a position and one under it is under it too.
⊑-between : ∀ {b c k} → b ≺ c → c ≺ k → b ⊑ k → b ⊑ c
⊑-between {b} {c} bc ck (zs , refl) = <ᵖ-between b c zs (Equivalence.to T-≡ bc) (Equivalence.to T-≡ ck)

-- A binder's row lies past its subscription.
ann-after : ∀ {X} {d : Den (AIE X)} {cs} (b : Bound d cs) {y e} → Ann b y e → Bound.at b ≺ y
ann-after b {y} a = ≺-trans {Bound.at b} {Bound.at b ⊕ [ ix 1 ]} {y} (≺-ext (Bound.at b) []) (world-after (InvAt.world I a) (InvAt.real I a))
  where
    I = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

-- LISTED FOR A SUBSCRIPTION: a listed subscription, or a position over
-- the subscription no binder's row lies under.
Listed : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → Pos → Pos → Set₁
Listed {Γ} {cs = cs} eh p c = c ∈ cs ⊎ (c ⊑ p × (∀ {X} (i : X ∈ Γ) {h e} → Ann (EnvHeld.bound eh i) h e → Nl.¬ c ⊑ h))

-- A STREAM BEGINS NO INSTANT UNDER A POSITION LISTED FOR `p`.
UnlistedAt : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
UnlistedAt eh t p = ∀ {y n} → t y (out (instEmit (mark begin) n)) → ∀ {c} → Listed eh p c → c ⊑ y → ⊥

UnlistedD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
UnlistedD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → UnlistedAt eh (enter d p) p

-- What is listed for a subscription is listed below it.
listed-ext : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (eh : EnvHeld ρ env cs) {p c} zs → Listed eh p c → Listed eh (p ⊕ zs) c
listed-ext eh zs (inj₁ ci)        = inj₁ ci
listed-ext eh zs (inj₂ (cp , nh)) = inj₂ (⊑-trans cp (zs , refl) , nh)

-- A listed position leads the subscription.
listed-≼ : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} (eh : EnvHeld ρ env cs) {p c} → Fresh eh p → Listed eh p c → c ≼ p
listed-≼ eh {p} {c} fr (inj₁ ci)       = ≺→≼ {c} {p} (proj₁ (proj₂ fr) ci)
listed-≼ eh         fr (inj₂ (cp , _)) = ⊑-≼ cp

-- A join in a world: its row a hot or in the world, its subscriber in it.
w-join : ∀ {H a x e} → W H a (x ⊕ [ sub e ]) → (H x ⊎ W H a x) × W⁼ H a e
w-join {H} {a} {x} {e} w = go w refl
  where
    go : ∀ {y} → W H a y → y ≡ x ⊕ [ sub e ] → (H x ⊎ W H a x) × W⁼ H a e
    go (step {x′} _ pl) eq = ⊥-elim (plain-sub pl (⊕-injʳ x′ x eq))
    go (timer _ _ _ _) eq = ⊥-elim (step≢root x _ (sym eq))
    go (join {h} u v _) eq with ⊕-injˡ h x eq | ⊕-injʳ h x eq
    ... | refl | refl = u , v

-- OFF THE SOURCES' WORLDS ALL THE WAY DOWN, past every binder's
-- subscription: a source's world reaches a position below one only
-- through that one, or through a subscriber in the world.
module OffAt {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) where
  private
    at : ∀ {X} → X ∈ Γ → Pos
    at i = Bound.at (EnvHeld.bound eh i)
    ix≢sub : ∀ {n e} → ix n ≡ sub e → ⊥
    ix≢sub ()
    SW : ∀ {X} → X ∈ Γ → Pos → Set
    SW i = W⁼ (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i) (at i ⊕ [ ix 1 ])

  -- A binder's row lies in its own source's world.
  src-row : ∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → Off₁ eh h → ⊥
  src-row = binders {P = λ h → Off₁ eh h → ⊥} Γ (λ j → Rows (EnvHeld.bound eh j)) λ j r o → each-at o j (inW (EnvHeld.worlds eh j (proj₁ (proj₂ r))))

  src-plain : ∀ {q l} → Off₁ eh q → (∀ {X} (i : X ∈ Γ) → at i ≡ q → ⊥) → Plain l → Off₁ eh (q ⊕ [ l ])
  src-plain {q} {l} o na pl = each-all go
    where
      go : ∀ {X} (i : X ∈ Γ) → OffIn eh i (q ⊕ [ l ])
      go i w with w-up pl w
      ... | inj₁ eq = na i (⊕-injˡ (at i) q eq)
      ... | inj₂ w′ = each-at o i w′

  -- Joined below an off row.
  src-sub : ∀ {q e} → Off₁ eh q → Off₁ eh (q ⊕ [ sub e ])
  src-sub {q} {e} o = each-all go′
    where
      go : ∀ {X} (i : X ∈ Γ) {y} → SW i y → y ≡ q ⊕ [ sub e ] → ⊥
      go i here eq = ix≢sub (⊕-injʳ (at i) q eq)
      go i (inW v) refl with proj₁ (w-join v)
      ... | inj₁ oh = src-row (outside-bs Γ _ i oh) o
      ... | inj₂ v′ = each-at o i (inW v′)
      go′ : ∀ {X} (i : X ∈ Γ) → OffIn eh i (q ⊕ [ sub e ])
      go′ i w = go i w refl

  -- Joined by an off subscriber.
  src-by : ∀ {x e} → Off₁ eh e → Off₁ eh (x ⊕ [ sub e ])
  src-by {x} {e} o = each-all go′
    where
      go : ∀ {X} (i : X ∈ Γ) {y} → SW i y → y ≡ x ⊕ [ sub e ] → ⊥
      go i here eq = ix≢sub (⊕-injʳ (at i) x eq)
      go i (inW v) refl = each-at o i (proj₂ (w-join v))
      go′ : ∀ {X} (i : X ∈ Γ) → OffIn eh i (x ⊕ [ sub e ])
      go′ i w = go i w refl

  src-ext : ∀ {q} → Off₁ eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → ∀ zs → Off₁ eh (q ⊕ zs)
  src-ext {q} o lt []       = subst (Off₁ eh) (sym (⊕-identityʳ q)) o
  src-ext {q} o lt (l ∷ zs) = subst (Off₁ eh) (⊕-assoc q [ l ] zs) (src-ext (one l) (λ i → ≺-trans {at i} {q} {q ⊕ [ l ]} (lt i) (≺-ext q [])) zs)
    where
      na : ∀ {X} (i : X ∈ Γ) → at i ≡ q → ⊥
      na i eq = ≺-irrefl {q} (subst (_≺ q) eq (lt i))
      one : ∀ l → Off₁ eh (q ⊕ [ l ])
      one (ix _)  = src-plain o na plain-ix
      one last    = src-plain o na plain-last
      one (sub _) = src-sub o

  -- A fresh position's binders' subscriptions come before it.
  fresh-at : ∀ {q} → Fresh eh q → ∀ {X} (i : X ∈ Γ) → at i ≺ q
  fresh-at fr i = proj₁ (proj₂ fr) (Bound.under (EnvHeld.bound eh i) (here refl))

  -- A binder's source row lies in its source's world.
  src-off : ∀ {X} (k : X ∈ Γ) {y e} → Off₁ eh y → Src (EnvHeld.bound eh k) y e → ⊥
  src-off k o s = each-at o k (inW (w-in (inW (step here plain-ix)) (EnvHeld.src-worlds eh k s)))

  above-snoc : ∀ {q l} → SrcOver eh q → Off₁ eh (q ⊕ [ l ]) → SrcOver eh (q ⊕ [ l ])
  above-snoc {q} {l} a o = each-all go
    where
      go : ∀ {X} (k : X ∈ Γ) → SrcAbove (EnvHeld.bound eh k) (q ⊕ [ l ])
      go k s yl with ⊑-snoc q yl
      ... | inj₁ yq = reads-up (EnvHeld.bound eh k) (each-at a k s yq) (⊑-snoc⁺ q)
      ... | inj₂ eq = ⊥-elim (src-off k o (subst (λ z → Src (EnvHeld.bound eh k) z _) eq s))

  above-ext : ∀ {q} → OffSrc eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → ∀ zs → SrcOver eh (q ⊕ zs)
  above-ext {q} (o , a) lt zs = each-all go
    where
      go : ∀ {X} (k : X ∈ Γ) → SrcAbove (EnvHeld.bound eh k) (q ⊕ zs)
      go k {yb} s yz with ⊑-cmp q yb (zs , refl) yz
      ... | inj₁ (ws , refl) = ⊥-elim (src-off k (src-ext o lt ws) s)
      ... | inj₂ yq          = reads-up (EnvHeld.bound eh k) (each-at a k s yq) (zs , refl)

  off-ext : ∀ {q} → OffSrc eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → ∀ zs → OffSrc eh (q ⊕ zs)
  off-ext o lt zs = src-ext (proj₁ o) lt zs , above-ext o lt zs

  fresh-ext : ∀ {q} → Fresh eh q → ∀ zs → OffSrc eh (q ⊕ zs)
  fresh-ext fr = off-ext (proj₂ (proj₂ (proj₂ fr))) (fresh-at fr)

  -- NO BINDER'S ROW LIES UNDER A FRESH POSITION: it lies in its source's
  -- world, which nothing under the position does.
  fresh-row : ∀ {q} → Fresh eh q → ∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Nl.¬ q ⊑ y
  fresh-row fr j a (zs , refl) = each-at (proj₁ (fresh-ext fr zs)) j (inW (EnvHeld.worlds eh j a))

  -- The world of an off position, past every binder's subscription, is off.
  mutual
    src-world⁼ : ∀ {H q x} → Off₁ eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → W⁼ H q x → Off₁ eh x
    src-world⁼ o lt here    = o
    src-world⁼ o lt (inW w) = src-world o lt w

    src-world : ∀ {H q x} → Off₁ eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → W H q x → Off₁ eh x
    src-world {q = q} o lt (step {x} v pl) = src-plain (src-world⁼ o lt v) na pl
      where
        na : ∀ {X} (i : X ∈ Γ) → at i ≡ x → ⊥
        na i refl = ≺-irrefl {at i} (≺-≼-≺ {at i} {q} {at i} (lt i) (anc-≼ (world-anc⁼ v) (proj₁ (Bound.ok (EnvHeld.bound eh i)))))
    src-world o lt (join _ v _) = src-by (src-world⁼ o lt v)
    src-world o lt (timer {e} {l} t v _ _) = each-all go′
      where
        go : ∀ {X} (i : X ∈ Γ) {y} → SW i y → y ≡ fired t e ▸ l → ⊥
        go i here eq = step≢root (at i) _ eq
        go i (inW (step {x′} _ _)) eq = step≢root x′ _ eq
        go i (inW (join {h} _ _ _)) eq = step≢root h _ eq
        go i (inW (timer _ v′ _ _)) refl = each-at (src-world⁼ o lt v) i v′
        go′ : ∀ {X} (i : X ∈ Γ) → OffIn eh i (fired t e ▸ l)
        go′ i w = go i w refl

  -- The world of an off position is past the readings, given its hots are.
  mutual
    above-world⁼ : ∀ {H q x} → OffSrc eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → (∀ {h} → H h → SrcOver eh h) → W⁼ H q x → SrcOver eh x
    above-world⁼ o lt ha here    = proj₂ o
    above-world⁼ o lt ha (inW w) = above-world o lt ha w

    above-world : ∀ {H q x} → OffSrc eh q → (∀ {X} (i : X ∈ Γ) → at i ≺ q) → (∀ {h} → H h → SrcOver eh h) → W H q x → SrcOver eh x
    above-world o lt ha w@(step v _) = above-snoc (above-world⁼ o lt ha v) (src-world (proj₁ o) lt w)
    above-world o lt ha w@(join (inj₁ hh) _ _) = above-snoc (ha hh) (src-world (proj₁ o) lt w)
    above-world o lt ha w@(join (inj₂ u) _ _)  = above-snoc (above-world o lt ha u) (src-world (proj₁ o) lt w)
    above-world o lt ha w@(timer {e} {l} t _ _ _) = each-all go
      where
        go : ∀ {X} (k : X ∈ Γ) → SrcAbove (EnvHeld.bound eh k) (fired t e ▸ l)
        go k s yx = ⊥-elim (src-off k (src-world (proj₁ o) lt w) (subst (λ z → Src (EnvHeld.bound eh k) z _) (⊑-unit _ yx) s))

-- A STREAM'S BEGIN OF A BINDER TIMER'S INSTANT, outside its own burst's
-- instant and the exempt ones, HAS A BEGIN OF ITS NAME AT OR BEFORE IT,
-- BEFORE THE BINDER'S END: the instant's first begin reached it from the
-- timer, ahead of the end.
FirstBegun : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
FirstBegun {Γ} {cs = cs} eh t p = ∀ {b n} → t b (out (instEmit (mark begin) n)) → Nl.¬ ExI (p ∷ cs) b
  → ∀ {Y} (J : Y ∈ Γ) {tm ev l′} → W (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) J) (Bound.at (EnvHeld.bound eh J) ⊕ [ ix 1 ]) (fired tm ev ▸ l′)
  → ∀ {yE} → Opened (EnvHeld.bound eh J) yE → instant b ≡ instant yE → instant yE ≡ cascade tm ev l′
  → Nl.¬ Nl.¬ Σ Pos λ w → t w (out (instEmit (mark begin) n)) × w ≼ b × w ≺ yE × instant w ≡ instant b

FirstD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
FirstD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → FirstBegun eh (enter d p) p

-- A STREAM SENDS ROWS OF A SORT where its binders' rows are of it, its
-- own world's rows are of it whatever they show short of a top-level
-- mark, and each of its world's positions no binder row lies strictly
-- below is clear.
SendsD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
SendsD {Γ} {env = env} eh d = ∀ (S : Sort) p → Ok (Hots env) p → Fresh eh p → Early p
  → (∀ {X} (j : X ∈ Γ) {y e} → Ann (EnvHeld.bound eh j) y e → Sort.Fit S y (ashape e))
  → (∀ {y} s → NoWrap s → OwnRow (Binders Γ (λ j → Rows (EnvHeld.bound eh j))) p y → Sort.Fit S y s)
  → (∀ {w y} → (∀ {h} → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h → w ⊑ h → h ⊑ y → h ⊑ w) → Sort.Clear S w y)
  → ∀ {y e} → enter d p y e → Sort.Fit S y (shape e)

-- A binder's row of the shape a kind admits fits the kind.
fits-a : ∀ {X k} (e : Ev (AIE X)) → FitsS k (ashape e) → Fits k e
fits-a skip                                    s-skip  = f-skip
fits-a (pin _)                                 s-pin   = f-pin
fits-a (out (_ , just (instEmit (mark _) _)))  s-begin = f-begin
fits-a (out (_ , just (instEmit (mark _) _)))  (s-mark nw ne) = f-mark nw ne
fits-a (out (_ , just (instEmit (value _) _))) ()
fits-a (out (_ , nothing))                     ()
fits-a end                                     ()

-- UNDER A ROW ITS SOURCE DID NOT SUBSCRIBE UNDER, A BINDER'S ROWS FIT
-- what the binders bound outside it send there.  The row premise is
-- needed: under the value of `of` read as the outermost binder no
-- binder sends anything, and the value fits no mark.
echo-of : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) k {h}
        → Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i h → Nl.¬ (h ⊑ Bound.at (EnvHeld.bound eh i))
        → (∀ {y} → Outside Γ (Off (λ j → Ann (EnvHeld.bound eh j)) k h) i y → ⊥)
        → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → h ⊑ y → Fits k e
echo-of {Γ} eh i k {h} hb nh off {e = e} a hy =
  fits-a e (EnvHeld.sends eh i (echo-sort k h) bo own (λ f → f hb) a hy)
  where
    bo : ∀ {Y} (j : Y ∈ Γ) → Outer i j → ∀ {y e} → Ann (EnvHeld.bound eh j) y e → h ⊑ y → FitsS k (ashape e)
    bo j o {e = e′} a′ hy′ = fits-or k e′ λ nf → off (outer-in Γ (Off (λ j′ → Ann (EnvHeld.bound eh j′)) k h) i j o (e′ , a′ , hy′ , nf))

    own : ∀ {y} s → NoWrap s → OwnRow (Outside Γ (λ j → Rows (EnvHeld.bound eh j)) i) (Bound.at (EnvHeld.bound eh i)) y → h ⊑ y → FitsS k s
    own _ _ (inj₁ w) hw = ⊥-elim (own-clear (proj₂ (Bound.ok (EnvHeld.bound eh i))) (EnvHeld.outside eh i hb) nh w hw)
    own _ _ (inj₂ o) hw = ⊥-elim (o hb hw)

-- A BINDER SENDS NO TOP-LEVEL MARK: nor do the ones outside it.
plain-of : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ)
         → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → NoWrap (ashape e)
plain-of eh = outer-ind (λ i → ∀ {y e} → Ann (EnvHeld.bound eh i) y e → NoWrap (ashape e))
                        (λ i ih → EnvHeld.sends eh i plain-sort (λ j o {y} {e} → ih j o {y} {e}) (λ _ nw _ → nw) (λ _ → tt))

-- A binder's annotated row is a hot row: its hot is read past it.
ann-hot-vis : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n e}
            → Ann (EnvHeld.bound eh i) n e → Visible e → Hots env n
ann-hot-vis {ρ = ρ} {env} eh i a v =
  hots-at env (ρ (∈-map⁺ AIE i)) (Bound.is b) (a , λ ce cq → pinby-vis v (InvAt.quiet IA ce a cq))
  where
    b  = EnvHeld.bound eh i
    IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

ann-hot : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n x}
        → Ann (EnvHeld.bound eh i) n (out x) → Hots env n
ann-hot eh i a = ann-hot-vis eh i a tt

-- A position lies under its instant's root.
under-root : ∀ x {i} → instant x ≡ i → (i ∙ []) ⊑ x
under-root (i ∙ zs) refl = zs , refl

-- Between two positions of one instant lies that instant.
sandwich : ∀ {x f e} → x ≺ f → f ≺ e → instant e ≡ instant x → instant f ≡ instant x
sandwich {x} {f} {e} xf fe ex with triⁱ (instant x) (instant f)
... | inj₂ (inj₁ eq) = sym eq
... | inj₂ (inj₂ fx) = ⊥-elim (≺-absurd {x} {f} xf (instant-≺ f x fx))
... | inj₁ xf′ with triⁱ (instant f) (instant e)
...   | inj₁ fe′       = ⊥-elim (irrⁱ (subst (instant x ≺ⁱ_) ex (transⁱ xf′ fe′)))
...   | inj₂ (inj₁ eq) = ⊥-elim (irrⁱ (subst (instant x ≺ⁱ_) (trans eq ex) xf′))
...   | inj₂ (inj₂ ef) = ⊥-elim (≺-absurd {f} {e} fe (instant-≺ e f ef))

-- One instant, one root; and the instants an exemption covers.
root-inst : ∀ {y y′} → instant y ≡ instant y′ → rootOf y ≡ rootOf y′
root-inst {_ ∙ _} {_ ∙ _} refl = refl

exI-at : ∀ {cs y y′} → instant y ≡ instant y′ → ExI cs y′ → ExI cs y
exI-at {y = y} {y′} eq (atI r)   = atI (trans (root-inst {y} {y′} eq) r)
exI-at {y = y} {y′} eq (pastI x) = pastI (exI-at {y = y} {y′} eq x)

-- A binder's end is a hot row too.
ann-hot-end : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {X} (i : X ∈ Γ) {n}
            → Ann (EnvHeld.bound eh i) n end → Hots env n
ann-hot-end eh i a = ann-hot-vis eh i a tt

-- A CLEAR POSITION'S WORLD IS CLEAR: no hot row, a binder's end among
-- them, lies under a position of the world.
clear-world : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {q x}
            → Ok (Hots env) q → Clear eh q → W⁼ (Hots env) q x → Clear eh x
clear-world eh ok cq here = cq
clear-world eh ok cq (inW w) = each-all λ i {_} a (iy , _) → ⊥-elim (proj₂ ok (ann-hot-end eh i a) w iy)

-- A gap is entered at its own second child alone.
gap-bare : ∀ {X} (t : EmissionSet (AIE X)) {q l} → GapIn t (q ⊕ [ l ]) → (l ≡ ix 1 → ⊥) → GapIn t q
gap-bare t {q} (c , r , a , h , ne) nl with ⊑-snoc q h
... | inj₁ h′ = c , r , a , h′ , λ e → ne (⊑-trans e (⊑-snoc⁺ q))
... | inj₂ eq = ⊥-elim (nl (sym (⊕-injʳ c q eq)))

-- A GAP'S OWN SECOND CHILD IS NO ADMISSIBLE POSITION: the `nothing` row
-- below it is a hot row in its world.
fresh-step : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {q}
           → Ok (Hots env) q → Fresh eh q → Fresh eh (q ⊕ [ ix 1 ])
fresh-step eh {q} (_ , dj) fr@(fq , bq , cq , _) = apart-all (λ i → go i) , (λ {c} ci → ≺-trans {c} {q} {q ⊕ [ ix 1 ]} (bq ci) (≺-ext q [])) , clear-pre eh q [ ix 1 ] cq
                                                 , OffAt.fresh-ext eh fr [ ix 1 ]
  where
    go : ∀ {X} (i : X ∈ _) → Nl.¬ Gap (EnvHeld.bound eh i) (q ⊕ [ ix 1 ])
    go i (c , r , a , h , ne) with ⊑-snoc q h
    ... | inj₁ h′ = apart-at fq i (c , r , a , h′ , λ e → ne (⊑-trans e (⊑-snoc⁺ q)))
    ... | inj₂ eq with ⊕-injˡ c q eq
    ...   | refl = dj (ann-hot eh i a) (step (inW (step here plain-ix)) plain-ix) (⊑-inside {(q ⊕ [ ix 1 ]) ⊕ [ ix 0 ]} ([] , sym (⊕-identityʳ _)))

-- Formers keep admissibility under the binders.
fresh-adm : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) → Adm (Hots env) (Fresh eh)
fresh-adm eh = record { step = st ; bare = bare ; copy = λ fq → bare fq λ () }
  where
    bare : ∀ {q l} → Fresh eh q → (l ≡ ix 1 → ⊥) → Fresh eh (q ⊕ [ l ])
    bare {q} {l} fr@(fq , bq , cq , _) nl = apart-all (λ i g → apart-at fq i (gap-bare (Ann (EnvHeld.bound eh i)) g nl))
                                   , (λ {c} ci → ≺-trans {c} {q} {q ⊕ [ l ]} (bq ci) (≺-ext q [])) , clear-pre eh q [ l ] cq
                                   , OffAt.fresh-ext eh fr [ l ]
    st : ∀ {q l} → Ok _ q → Fresh eh q → Plain l → Fresh eh (q ⊕ [ l ])
    st ok fq (plain-ix {1})             = fresh-step eh ok fq
    st ok fq (plain-ix {0})             = bare fq λ ()
    st ok fq (plain-ix {suc (suc _)})   = bare fq λ ()
    st ok fq plain-last                 = bare fq λ ()

-- Past `s` and everything below it.
Prior : Pos → Pos → Set
Prior s y = ∀ zs → (s ⊕ zs) ≺ y

-- A HOT ROW AT OR BEFORE A SUBSCRIPTION'S CHILD IS AT OR BEFORE THE
-- SUBSCRIPTION: none lies in its world, and every row under it short of
-- the child lies under an earlier child.
late-up : ∀ {H : Pos → Set} {s s₁ yb} i → (s ⊕ [ ix i ]) ⊑ s₁ → Disj H s → H yb → yb ≼ s₁ → yb ≼ s
late-up {H} {s} {s₁} {yb} i (zs , refl) dj hy yt sy = go (subst (yb ≼_) (⊕-assoc s [ ix i ] zs) yt)
  where
    go : yb ≼ (s ⊕ (ix i ∷ zs)) → ⊥
    go yt′ with ≼-split {yb} {s ⊕ (ix i ∷ zs)} yt′
    ... | inj₂ refl = dj hy (step here plain-ix) (⊑-inside {s ⊕ [ ix i ]} {s ⊕ (ix i ∷ zs)} (zs , sym (⊕-assoc s [ ix i ] zs)))
    ... | inj₁ lt with <ᵖ-between s yb (ix i ∷ zs) (Equivalence.to T-≡ sy) (Equivalence.to T-≡ lt)
    ...   | [] , eq          = ≺-irrefl {s} (subst (s ≺_) (trans eq (⊕-identityʳ s)) sy)
    ...   | ix k ∷ ws , refl  = dj hy (step here plain-ix) (⊑-inside {s ⊕ [ ix k ]} {s ⊕ (ix k ∷ ws)} (ws , sym (⊕-assoc s [ ix k ] ws)))
    ...   | sub e ∷ ws , refl = ≺-absurd {s ⊕ (sub e ∷ ws)} {s ⊕ (ix i ∷ zs)} lt (Equivalence.from T-≡ (<ᵖ-part s {ix i} {sub e} zs ws refl))
    ...   | last ∷ ws , refl  = ≺-absurd {s ⊕ (last ∷ ws)} {s ⊕ (ix i ∷ zs)} lt (Equivalence.from T-≡ (<ᵖ-part s {ix i} {last} zs ws refl))

-- The same, over the binders `EnvHeld.bound` holds.
Through : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {X} → X ∈ Γ → Pos → Pos → Set
Through eh = ThroughB (EnvHeld.bound eh)

LateRow : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → ∀ {X} → X ∈ Γ → Pos → Set
LateRow eh = LateRowB (EnvHeld.bound eh)

ShownBy : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → Pos → Set
ShownBy eh = ShownByB (EnvHeld.bound eh)

Before : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → Pos → Pos → Set
Before eh = BeforeB (EnvHeld.bound eh)

-- Below a row, below every row above it.
shown-ext : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s w} zs → ShownBy eh s w → ShownBy eh s (w ⊕ zs)
shown-ext eh {w = w} zs (x , bx , xw) = x , bx , ⊑-trans {x} {w} {w ⊕ zs} xw (zs , refl)

-- Joined late by one subscription, joined late by another.
shown-late : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ w}
          → (∀ {X} (j : X ∈ Γ) {yb r n} → Ann (EnvHeld.bound eh j) yb (out (r , just (instEmit (mark begin) n))) → yb ≼ s′ → yb ≼ s)
          → ShownBy eh s′ w → ShownBy eh s w
shown-late {Γ} eh {s} {s′} f (x , bx , xw) =
  x , binders Γ (LateRow eh s′) (λ j (a , ax , yb , r , ab , np , va , th) → binder Γ (LateRow eh s) j (a , ax , yb , r , ab , f j ab np , va , th)) bx , xw

before-map : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ h w}
           → (∀ {X} (j : X ∈ Γ) {yb r n} → Ann (EnvHeld.bound eh j) yb (out (r , just (instEmit (mark begin) n))) → yb ≼ s′ → yb ≼ s)
           → Before eh s′ h w → Before eh s h w
before-map eh f (inj₁ lt) = inj₁ lt
before-map eh {s} {s′} f (inj₂ sb) = inj₂ (shown-late eh {s} {s′} f sb)

-- Joined late, joined late by every subscription after.
before-grow : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s s′ h w}
            → s′ ≼ s → Before eh s′ h w → Before eh s h w
before-grow eh {s} {s′} le = before-map eh {s} {s′} λ j {yb} _ l → ≼-trans {yb} {s′} {s} l le

-- Below a begin before an end, before the end or below the same shown row.
before-past : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {s h w} zs
            → (w ≺ h → (w ⊕ zs) ≺ h) → Before eh s h w → Before eh s h (w ⊕ zs)
before-past eh {s} zs f (inj₁ lt) = inj₁ (f lt)
before-past eh {s} {w = w} zs f (inj₂ sb) = inj₂ (shown-ext eh {s} {w} zs sb)

-- Joined late below a subscription's child, joined late by the
-- subscription: no binder row lies in its world.
before-up : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {H : Pos → Set} {s s′ h w} i
          → (∀ {q} → Hots env q → H q) → Disj H s → (s ⊕ [ ix i ]) ⊑ s′ → Before eh s′ h w → Before eh s h w
before-up eh {H} {s} {s′} i inj dj le = before-map eh {s} {s′} λ j a l → late-up {H} {s} {s′} i le dj (inj (ann-hot eh j a)) l

Begins : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → Pos → ∀ {A} → EmissionSet (IE A) → Pos → Ev (IE A) → Pos → Set
Begins eh s t y e h = Σ Pos λ yb → t yb (out (instEmit (mark begin) (nameOf y))) × yb ≺ y × Before eh s h yb × KeptTo t yb y e

-- AN END A STREAM OWNS ROWS UNDER, outside the instants binder `Js` is
-- exempt for: an end of a binder `K` no listed subscription lies over
-- outside them, and either `Js`'s exemptions cover `K`'s, or `K`'s
-- source keeps a begin up to its own end.  `Js`'s own end is one
-- (`end-at`); so is a held binder's end below it, its source owning its
-- end (`HeldRow.owns`), though the end comes past the held binder's
-- subscription in an instant only `K` is exempt for.
record End {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} (Js : Y ∈ Γ) (h : Pos) : Set₁ where
  field
    {Z}   : Set
    K     : Z ∈ Γ
    ends  : Ann (EnvHeld.bound eh K) h end
    clear : ∀ {c} → c ∈ cs → c ⊑ h → ExI (BEx (EnvHeld.bound eh Js)) h
  Bk = EnvHeld.bound eh K
  Sk = Src Bk
  field
    via   : (∀ {y} → ExI (BEx Bk) y → ExI (BEx (EnvHeld.bound eh Js)) y)
          ⊎ (∀ {w} → w ⊑ h → Sk w end → Nl.¬ Nl.¬ Σ Pos λ yb → Sk yb (out (instEmit (mark begin) (nameOf w))) × yb ≺ w × KeptTo Sk yb w end)

-- Rows above one another share their instant's root.
rt : ∀ {a c} → a ⊑ c → rootOf c ≡ rootOf a
rt {a} (zs , refl) = rootOf-ext a zs

-- A binder's own end.
end-at : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} (Js : Y ∈ Γ) {h}
       → Ann (EnvHeld.bound eh Js) h end → End eh Js h
end-at eh Js {h} aH = record
  { K = Js ; ends = aH
  ; clear = λ ci ch → EnvHeld.clear eh ci Js aH (⊑-inside ch , rt ch)
  ; via = inj₁ (λ x → x) }

-- An end is a hot row.
end-hot : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} {Js : Y ∈ Γ} {h}
        → End eh Js h → Hots env h
end-hot eh E = ann-hot-end eh (End.K E) (End.ends E)

-- An end is a binder row.
end-bh : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) {Y} {Js : Y ∈ Γ} {h}
       → End eh Js h → Binders Γ (λ j → Rows (EnvHeld.bound eh j)) h
end-bh eh E = binder _ (λ j → Rows (EnvHeld.bound eh j)) (End.K E) (end , End.ends E , λ ce cq → pinby-vis tt (InvAt.quiet IA ce (End.ends E) cq))
  where
    b  = EnvHeld.bound eh (End.K E)
    IA = inv-ev (Bound.m b) (annotate (Bound.src b)) (Bound.env b) (Bound.good b) (Bound.at b ⊕ [ ix 1 ]) (ok-step (Bound.at b) (Bound.ok b))

-- A STREAM OWNS WHAT A HELD BINDER GAVE IT IN ITS OWN INSTANT: a row it
-- leaves on under an end (`End`), read by a reader of its own world, in
-- its own instant, outside the instants the binder is exempt for,
-- follows a begin of its name before that end, and its count never
-- falls to nothing between the two — the binder holds the instant until
-- its end, and so does every stream it gave a begin to, and past the end
-- the row's own reader still holds what it relays.  A reader subscribed
-- past the binder's begin joins at the binder's next row, its end row at
-- the latest, which the binder holds the instant through.
-- The exemption is the binder's own, not the scope's: a body under a
-- connect is exempt for the connect's instant only for the connect's
-- own binder.
Own : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
Own {Γ} {env = env} {cs} eh t s = ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h
  → ∀ {e₁} → W⁼ (Hots env) s e₁ → e₁ ≺ h
  → ∀ {y e} → (h ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s → Leaves e → t y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
  → Nl.¬ Nl.¬ Begins eh s t y e h

OwnD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
OwnD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → Own eh (enter d p) p

-- A HELD BINDER'S ROW BELOW AN OLDER BINDER'S END: binder `k`'s row `g`
-- lies strictly below the end `h`, every listed subscription over it
-- lies over the end, and `k`'s source owns each leaving row `g` shows as
-- a stream owns the end's instant (`Own`).  The subscription `s` may lie
-- in the end's cascade: a begin past the end is then one shown.
record HeldRow {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} (eh : EnvHeld ρ env cs) (s h : Pos) : Set₁ where
  field
    {X}    : Set
    k      : X ∈ Γ
    g      : Pos
    {ag}   : Ev (AIE X)
    row    : Proper (Ann (EnvHeld.bound eh k)) g ag
    g-hot  : Hots env g
    {l₀}   : Label
    under  : (h ⊕ [ l₀ ]) ⊑ g
    clear  : ∀ {c} → c ∈ cs → c ⊑ g → c ⊑ h
  Bk = EnvHeld.bound eh k
  Sk = Src Bk
  field
    owns   : ∀ {g₀ e} → g₀ ⊑ g → Sk g₀ e → Leaves e
           → Nl.¬ Nl.¬ (Σ Pos λ yb → Sk yb (out (instEmit (mark begin) (nameOf g₀))) × yb ≺ g₀ × Before eh s h yb × KeptTo Sk yb g₀ e)

-- A held row, for a subscription below.
row-sub : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} {eh : EnvHeld ρ env cs} {s h} ys
        → HeldRow eh s h → HeldRow eh (s ⊕ ys) h
row-sub {eh = eh} {s = s} {h} ys hr = record
  { k = HeldRow.k hr ; g = HeldRow.g hr ; row = HeldRow.row hr ; g-hot = HeldRow.g-hot hr ; l₀ = HeldRow.l₀ hr ; under = HeldRow.under hr
  ; clear  = HeldRow.clear hr
  ; owns   = λ gl sg lv k → HeldRow.owns hr gl sg lv λ (yb , a , b , c , e) → k (yb , a , b , before-grow eh {s ⊕ ys} {s} (⊑-≼ {s} (ys , refl)) c , e) }

-- A STREAM OWNS WHAT A HELD BINDER'S ROW GAVE IT IN ITS OWN INSTANT, the
-- row below an older binder's end and owned by its binder's source: a
-- row it leaves on under a join of the
-- row, read by a reader of its own world, outside the instants the older
-- binder is exempt for, follows a begin of its name before that end, and
-- its count never falls to nothing between the two.
OwnH : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → EmissionSet (IE A) → Pos → Set₁
OwnH {Γ} {env = env} eh t s = ∀ {Y} (Js : Y ∈ Γ) {h} → End eh Js h → (hr : HeldRow eh s h)
  → ∀ {e₁} → W⁼ (Hots env) s e₁ → e₁ ≺ HeldRow.g hr
  → ∀ {y e} → (HeldRow.g hr ⊕ [ sub e₁ ]) ⊑ y → rootOf y ≡ rootOf s → Leaves e → t y e → Nl.¬ ExI (BEx (EnvHeld.bound eh Js)) y
  → Nl.¬ Nl.¬ Begins eh s t y e h

OwnHD : ∀ {Γ Δ} {ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ} {env : DenEnv Δ} {cs} → EnvHeld ρ env cs → ∀ {A} → Den (IE A) → Set₁
OwnHD {env = env} eh d = ∀ p → Ok (Hots env) p → Fresh eh p → Early p → OwnH eh (enter d p) p

-- Held under every environment of held binders, at every position
-- admissible under them, with every row a lane can hang on admissible.
-- A record, so that a statement about a former is compared by its
-- arguments, never by the elaborated tree its meaning unfolds to.
record IH (m : Maybe ℕ) {Γ Δ A} (ρ : ∀ {X} → X ∈ L.map AIE Γ → X ∈ Δ) (o : Obs Timeline Γ A) : Set₁ where
  constructor ih
  field
    holds  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → HeldD (Hots env) (Fresh eh) (ev m (elab ρ o) env) cs
    placed : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → PlacedD (Hots env) (Fresh eh) (ev m (elab ρ o) env)
    first  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → FirstD eh (ev m (elab ρ o) env)
    sends  : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → SendsD eh (ev m (elab ρ o) env)
    own    : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnD eh (ev m (elab ρ o) env)
    own-held : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → OwnHD eh (ev m (elab ρ o) env)
    unlisted : ∀ (env : DenEnv Δ) cs → GoodEnv env → (eh : EnvHeld ρ env cs) → UnlistedD eh (ev m (elab ρ o) env)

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

  -- A STEP'S ROW IS IN NO BINDER'S INSTANT outside its burst's: that
  -- instant's root would lie in the world, and the binder's end, a hot
  -- row, under it.
  step-alone : ∀ {K ws} → All Plain ws → W (Hots env) p (K ∙ ws) → Nl.¬ ExI (p ∷ cs) (K ∙ ws)
             → ∀ {X} (J : X ∈ Γ) {yE} → Ann (EnvHeld.bound eh J) yE end → instant yE ≡ K → ⊥
  step-alone {K} {ws} ps w nx J {yE} aE iE with w-pre (K ∙ []) ws ps (inW w)
  ... | inj₁ here             = nx (atI refl)
  ... | inj₁ (inW w′)         = proj₂ ok (ann-hot-end eh J aE) w′ (⊑-inside (under-root yE iE))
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
