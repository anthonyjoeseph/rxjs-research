{-# OPTIONS --safe --guardedness #-}

-- THE HELD INDUCTION'S PARTS: its hypothesis, the leaves, the one-input
-- operators, the connects, and the hots a flatMap's scan reads past.
module simultaneous.HeldBase where

open import Data.List using (List; []; _∷_; [_])
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup; _∷_) renaming ([] to []ᵉ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import simultaneous.ElabUndone using (Undone; AUndone; EnvU; hot-u; module Over; elab-undone)
open import simultaneous.ElabUnsub using (Unsub; AUnsub; EnvS; ann-unsub)

open import Tree using (Obs; map)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; last; _⊕_; cascade)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Den; hot; enter; Proper; DenEnv)
open import simultaneous.SObs using (lone; module Elaborate)
open import simultaneous.Routed using (Held; Early)
open import simultaneous.LaneLocal using (Fit)
open import simultaneous.CombSent using (hots-at)
open import denotation.Laws.Worlds using (InvAt; W; step; here; inW; plain-ix; plain-last; Plain; ⊑-snoc; ⊑-snoc⁺; ⊑-trans; ⊕-injˡ;
  ⊕-injʳ; ⊕-identityʳ; W⁼; w-up; ⊕-assoc; ⊑-cmp)
import Data.List.Relation.Unary.All.Properties as AllP
open import denotation.Position using (_∙_; instant; inside; cascade) renaming (tick to tickᵖ)
open import simultaneous.ColdFew using (fresh-past) renaming (Fresh to CFresh)
open import denotation.EmissionSet using (Ev; skip; pin; Silent)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import denotation.Laws.Worlds using (Hots; GoodEnv)
open import simultaneous.CombSent using (src-op; own-op; cat-op; tag-op; no-track; no-close; tag-branch; Cat-of; Tag; sent-branch; Closing; closing-mark; closing-value; closer-marks; closer-good; src-where; Where) renaming (under to w-under; past to w-past)
open import denotation.EmissionSet using (map-end) renaming (ended to r-ended; late to r-late; shown to r-shown)
open import denotation.Laws.Worlds using (Ok; InvD; Lawful; _∪ʰ_)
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
open import denotation.Laws.Cut using (capprox-ev)
open import simultaneous.HeldComb using (inv-ev; upto; Cutoff; ev; ev-reads)
open import denotation.Laws.Worlds using (⊑-inside)
open import simultaneous.Routed using (Sync)
open import denotation.Laws.Worlds using (inside-⊑)
import Relation.Nullary as Nl
open import Data.Product using (Σ; proj₂)
open import simultaneous.InstEmit using (instEmit; value; mark)
open import simultaneous.Routed using (nameOf; Carried; ExI; c-value; c-stop; c-over; c-done; c-end)
open import denotation.Position using (fired; _▸_)
open import simultaneous.Layers using (run-tail) renaming (run-row to run-row∈)
open import simultaneous.Relations using (Met)
open import simultaneous.Counts using (Shuts)
open import simultaneous.Routed using (cnt)
open import denotation.Position using (sub)
open import denotation.EmissionSet using (out; end)
open import simultaneous.HeldConnect using (rootOf-ext)
open import denotation.Read using (Visible)
open import denotation.EmissionSet using (out; end)
open import denotation.Laws.Worlds using (ok-step; _⊑_)
open import denotation.Laws.Worlds using (⊑-≼)
open import denotation.Laws.Modulus using (≺-irrefl; ≺→≼)
open import denotation.Laws.Worlds using (join; timer; step≢root; plain-sub; anc-≼; world-anc⁼)
open import denotation.Laws.Modulus using (≺-≼-≺)
open import denotation.Events using (<ᵖ-between)
open import Function using (Equivalence)
open import Data.Bool.Properties using (T-≡)
open import denotation.Read using (Visible)
open import Data.Sum using (inj₁)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; subst; trans)
open import denotation.Read using (Run)
import denotation.Read as Run
open import Data.Bool using (true)
import Data.List.Relation.Unary.Any as Any
open import denotation.Laws.Worlds using (⊕-identityʳ)
open import denotation.Laws.HotInv using (lawful-hot)
open import simultaneous.InvReads using (inv-iff)
open import simultaneous.Sends using (Shape; sh-mark; sh-skip; sh-pin; shape; ashape; NoWrap; Derives; d-same; d-value; d-end;
  d-none; d-mark; Sort; begin?; Wrap; Ender; OwnRow)
open import simultaneous.Sends using (w-in)
open import denotation.Laws.Worlds using (world-after)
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
    m     : Cutoff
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
ev-undone (upto K n) ρ o env eu = subst Undone (capprox-ev K n (elab ρ o) env) (elab-undone K n ρ o env eu)

-- An annotated source ends no lane where the source ends none.
ann-ev : ∀ m {Θ X} (src : Obs Timeline Θ (IE X)) (env : DenEnv Θ) → Undone (ev m src env) → AUndone (ev m (annotate src) env)
ann-ev m = Over.ann-u (ev m) (ev-reads m)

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
