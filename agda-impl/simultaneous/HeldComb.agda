{-# OPTIONS --guardedness #-}

-- A FLATMAP'S SCAN HOLDS WHAT ITS SOURCE PROMISES.  The scan steps
-- `react` over each row its source meets and lays the step's outputs
-- under that row, the `j`-th at `q ⊕ (ix 1 ∷ ix j ∷ [])`; past the
-- source's end it ends at the same position.  So what the scanned
-- stream holds is read off its source's rows alone: what a begin is
-- named, what precedes an over, and, run by run, the counts of the
-- outputs laid out (`CombIn`).
module simultaneous.HeldComb where

open import Data.Bool using (false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_)
import Data.List as L
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Unit using (⊤)
open import denotation.Position using (Pos; root; _≟ᵖ_; ix; _⊕_)
open import denotation.Read using (Run; _∷_; Visible)
open import Relation.Nullary using (¬_)

open import Tree using (Obs; FlatOp)
open import denotation.Events using (Timeline; fresh)
open import denotation.EmissionSet using (EmissionSet; Ev; out; end; skip; pin; Den; DenEnv; ⟦_⟧; approx)
open import denotation.Laws.Worlds using (_⊑_; ⊑-refl)
open import simultaneous.HeldIn using (Upto; ++-split)
open import simultaneous.InstEmit using (instEmit; value; mark; begin; stop; over)
open import simultaneous.SObs using (Flat; flat; lone; module Elaborate)
open import simultaneous.Relations using (Met; values; values-++)
open import Data.List.Properties using (foldl-++; ++-assoc; ++-identityʳ; ∷-injective; ++-conicalʳ)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import simultaneous.Shut using (r₀)
open import simultaneous.FlatSim using (Inv; inv₀; react-inv; react-exact; NoCB; tot; live; dead)
open import simultaneous.Routed using (Carried; c-end; c-value; c-stop; c-over; c-done; nm)
open import Data.Nat using (_≤_; s≤s; z≤n; _⊓_; zero; _+_; _∸_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m; m⊓n≤n; +-monoˡ-≤; n≤0⇒n≡0)
open import Data.Bool using (true; if_then_else_; _∧_; _∨_)
open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.Any using () renaming (map to any-map)
open import denotation.Laws.Worlds using (⊑-trans; ⊑-inside; inside-⊑)
open import Tree using (mergeᶠ; switchᶠ; exhaustᶠ)
open import simultaneous.InstEmit using (outerOpen; outerClose; laneStart; laneDone; burstEnd; outerDone; subscribed; completed)
open import simultaneous.SObs using (isZero; outerB; laneB; closeB; Branch)
open import Relation.Nullary using (does)
import Relation.Nullary as Nl
open import simultaneous.Readings using (rootOf)
open import simultaneous.Routed using (Held; Carried; cnt; Ex; nameOf; Early; Valued; opos; Routing; Idle; Rest)

open Elaborate {C = Timeline} _≟ᵖ_ root (fresh (λ p → p)) lone using (IE; Routes; count; Out; Input; react; each;
  cut; unpark; arrive; burstOver; left; begun; overed; stopped; onMark; share; anyHolds; setAt)
  renaming (ended to laneEnded; stops to stopsᵒ)

------------------------------------------------------------------------
-- What the scan lays out

-- The meaning, or its n-th approximant.
ev : Maybe ℕ → ∀ {Γ A} → Obs Timeline Γ A → DenEnv Γ → Den A
ev nothing  o ρ = ⟦ o ⟧ ρ
ev (just n) o ρ = approx n o ρ

-- The scan's first state: nothing counted, no output.
init : ∀ {B} → Out B
init = flat root 0 0 false false false 0 0 0 0 [] , []

-- A step's outputs, laid under the row that caused them.
lay : ∀ {B} → Pos → ℕ → List (IE B) → List (Pos × Ev (IE B))
lay q j []       = []
lay q j (x ∷ xs) = (q ⊕ (ix 1 ∷ ix j ∷ []) , out x) ∷ lay q (suc j) xs

-- Every output a run of the source causes, from a state, then the end.
outRows : ∀ {B} → FlatOp → Out B → List (Pos × Ev (Maybe (Input B))) → List (Pos × Ev (IE B))
outRows op o []                  = []
outRows op o ((q , out x) ∷ rx)  = lay q 0 (proj₂ (react op o x)) ++ outRows op (react op o x) rx
outRows op o ((q , end) ∷ rx)    = (q , end) ∷ []
outRows op o ((q , skip) ∷ rx)   = outRows op o rx
outRows op o ((q , pin _) ∷ rx)  = outRows op o rx

------------------------------------------------------------------------
-- Held, run by run

-- Past a point where a run's count holds no route of the instant it last
-- began, no value of that instant.
ShutRun : ∀ {A : Set} → List (Pos × Ev (IE A)) → Set
ShutRun rs = ∀ r₁ r₂ → rs ≡ r₁ ++ r₂ → proj₂ (cnt r₁) ≡ 0
           → ∀ {q} → (q , out (instEmit (mark begin) (proj₁ (cnt r₁)))) ∈ r₁
           → ∀ {y a j} → (y , out (instEmit (value a) j)) ∈ r₂ → rootOf y ≡ rootOf q → ⊥

-- What `Held` asks of one run met.
record RunHeld {A : Set} (cs : List Pos) (rs : List (Pos × Ev (IE A))) : Set where
  field
    covered : ∀ r₁ {y e} r₂ → rs ≡ r₁ ++ (y , e) ∷ r₂ → Carried e → ¬ Ex cs y
            → Σ ℕ λ k → cnt r₁ ≡ (nameOf y , suc k)
    exact   : ∀ r₁ {y n} r₂ → rs ≡ r₁ ++ (y , out (instEmit (mark stop) n)) ∷ r₂
            → Σ ℕ λ k → proj₂ (cnt r₁) ≡ suc k
    shut    : ShutRun rs

-- What a run holds, its prefixes hold.
runs-prefix : ∀ {A cs} {rs : List (Pos × Ev (IE A))} ext → RunHeld cs (rs ++ ext) → RunHeld cs rs
runs-prefix {rs = rs} ext h = record
  { covered = λ r₁ r₂ eq → RunHeld.covered h r₁ (r₂ ++ ext) (ext-eq r₁ r₂ eq)
  ; exact   = λ r₁ r₂ eq → RunHeld.exact h r₁ (r₂ ++ ext) (ext-eq r₁ r₂ eq)
  ; shut    = λ r₁ r₂ eq z bq vy iq → RunHeld.shut h r₁ (r₂ ++ ext) (trans (cong (_++ ext) eq) (++-assoc r₁ r₂ ext)) z bq (∈-++⁺ˡ vy) iq }
  where
    ext-eq : ∀ r₁ {y} r₂ → rs ≡ r₁ ++ y ∷ r₂ → rs ++ ext ≡ r₁ ++ y ∷ (r₂ ++ ext)
    ext-eq r₁ {y} r₂ eq = trans (cong (_++ ext) eq) (++-assoc r₁ (y ∷ r₂) ext)

-- Held is its rows' facts and every run's.
held-runs : ∀ {A} {t : EmissionSet (IE A)} {cs}
          → (∀ {y n} → t y (out (instEmit (mark begin) n)) → n ≡ nameOf y)
          → (∀ {y m n} → t y (out (instEmit (mark m) n)) → Routing m)
          → (∀ {y a n} → t y (out (instEmit (value a) n)) → Early y)
          → (∀ {y} → t y end → Early y)
          → (∀ {y n} → t y (out (instEmit (mark completed) n)) → Early y)
          → (∀ {y n} → t y (out (instEmit (mark over) n)) → Valued (rootOf y) × opos (rootOf y) ⊑ y)
          → Idle t
          → Rest t
          → (∀ {rs} → Met t rs → RunHeld cs rs)
          → Held t cs
held-runs nm rt ea en dn lt id re rh = record
  { named = nm
  ; covered = λ m → RunHeld.covered (rh m)
  ; exact = λ m → RunHeld.exact (rh m)
  ; routing = rt
  ; shut = λ m r₁ r₂ e z bq vy iq → RunHeld.shut (rh m) r₁ r₂ e z bq vy iq
  ; early = ea
  ; ends = en
  ; done = dn
  ; late = lt
  ; idle = id
  ; rest = re
  }

------------------------------------------------------------------------
-- Held, row by row

-- The count a list of rows leaves, from a count.
from : ∀ {B} → Routes → List (Pos × Ev (IE B)) → Routes
from c rs = L.foldl count c (values rs)

-- The scan's state past a run of its source.
past : ∀ {B} → FlatOp → Out B → List (Pos × Ev (Maybe (Input B))) → Out B
past op o []                 = o
past op o ((q , out x) ∷ rx) = past op (react op o x) rx
past op o ((q , end) ∷ rx)   = o
past op o ((q , skip) ∷ rx)  = past op o rx
past op o ((q , pin _) ∷ rx) = past op o rx

-- A ROW A RUN OF THE SOURCE LAYS OUT: a step's output under the row it
-- read, or the source's end.
data Laid {B} (op : FlatOp) (o : Out B) (rx : List (Pos × Ev (Maybe (Input B)))) : Pos → Ev (IE B) → Set where
  laid  : ∀ rx₁ {q x} rx₂ {j v} → rx ≡ rx₁ ++ (q , out x) ∷ rx₂ → v ∈ proj₂ (react op (past op o rx₁) x)
        → Laid op o rx (q ⊕ (ix 1 ∷ ix j ∷ [])) (out v)
  ended : ∀ rx₁ {q} rx₂ → rx ≡ rx₁ ++ (q , end) ∷ rx₂ → Laid op o rx q end

lay-in : ∀ {B} q j (xs : List (IE B)) {y e} → (y , e) ∈ lay q j xs
       → Σ ℕ λ j′ → Σ (IE B) λ v → y ≡ q ⊕ (ix 1 ∷ ix j′ ∷ []) × e ≡ out v × v ∈ xs
lay-in q j (x ∷ xs) (here refl) = j , x , refl , refl , here refl
lay-in q j (x ∷ xs) (there i) with lay-in q (suc j) xs i
... | j′ , v , ey , ee , vi = j′ , v , ey , ee , there vi

laid-in : ∀ {B} op (o : Out B) rx {y e} → (y , e) ∈ outRows op o rx → Laid op o rx y e
laid-in op o ((q , out x) ∷ rx) i with ∈-++⁻ (lay q 0 (proj₂ (react op o x))) i
... | inj₁ li with lay-in q 0 _ li
...   | j′ , v , refl , refl , vi = laid [] rx refl vi
laid-in op o ((q , out x) ∷ rx) i | inj₂ ri with laid-in op (react op o x) rx ri
... | laid rx₁ rx₂ refl vi = laid ((q , out x) ∷ rx₁) rx₂ refl vi
... | ended rx₁ rx₂ refl   = ended ((q , out x) ∷ rx₁) rx₂ refl
laid-in op o ((q , end) ∷ rx) (here refl) = ended [] rx refl
laid-in op o ((q , skip) ∷ rx) i with laid-in op o rx i
... | laid rx₁ rx₂ refl vi = laid ((q , skip) ∷ rx₁) rx₂ refl vi
... | ended rx₁ rx₂ refl   = ended ((q , skip) ∷ rx₁) rx₂ refl
laid-in op o ((q , pin r) ∷ rx) i with laid-in op o rx i
... | laid rx₁ rx₂ refl vi = laid ((q , pin r) ∷ rx₁) rx₂ refl vi
... | ended rx₁ rx₂ refl   = ended ((q , pin r) ∷ rx₁) rx₂ refl

-- THE SHORTEST RUN LAYING OUT A ROW: what a run lays out up to a row,
-- the run up to the source row that row lies under lays out too.
trim : ∀ {B} op (o : Out B) rx rs₀ {y e} ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op o rx
     → Σ _ λ rx₀ → Σ Pos λ q → Σ _ λ eq → Σ _ λ rx₂ → rx ≡ rx₀ ++ (q , eq) ∷ rx₂ × q ⊑ y
       × Σ _ λ ext′ → rs₀ ++ (y , e) ∷ ext′ ≡ outRows op o (rx₀ ++ (q , eq) ∷ [])
trim op o []               []          _   ()
trim op o []               (_ ∷ _)     _   ()
trim op o ((q , end) ∷ rx) []          ext refl = [] , q , end , rx , refl , ⊑-refl q , [] , refl
trim op o ((q , end) ∷ rx) (_ ∷ [])    _   ()
trim op o ((q , end) ∷ rx) (_ ∷ _ ∷ _) _   ()
trim op o ((q , skip) ∷ rx) rs₀ ext eq with trim op o rx rs₀ ext eq
... | rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′ = (q , skip) ∷ rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′
trim op o ((q , pin r) ∷ rx) rs₀ ext eq with trim op o rx rs₀ ext eq
... | rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′ = (q , pin r) ∷ rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′
trim op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq
  with ++-split rs₀ ((y , e) ∷ ext) (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) eq
... | inj₁ ([] , e₁ , e₂) with trim op (react op o x) rx [] ext e₂
...   | rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′ =
  (q , out x) ∷ rx₀ , q′ , e′ , rx₂ , refl , u , ext′ ,
  trans (cong (_++ (y , e) ∷ ext′) (trans (sym (++-identityʳ rs₀)) (sym e₁))) (cong (lay q 0 (proj₂ (react op o x)) ++_) eq′)
trim op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₁ ((y′ , e′) ∷ m′ , e₁ , e₂) with ∷-injective e₂
... | refl , _ with lay-in q 0 (proj₂ (react op o x)) (subst ((y , e) ∈_) (sym e₁) (∈-++⁺ʳ rs₀ (here refl)))
...   | j′ , v , refl , _ , _ =
  [] , q , out x , rx , refl , (ix 1 ∷ ix j′ ∷ [] , refl) , m′ ++ [] ,
  trans (sym (++-assoc rs₀ ((y , e) ∷ m′) [])) (cong (_++ []) (sym e₁))
trim op o ((q , out x) ∷ rx) rs₀ {y} {e} ext eq | inj₂ (m , e₁ , e₂) with trim op (react op o x) rx m ext (sym e₂)
... | rx₀ , q′ , e′ , rx₂ , refl , u , ext′ , eq′ =
  (q , out x) ∷ rx₀ , q′ , e′ , rx₂ , refl , u , ext′ ,
  trans (cong (_++ (y , e) ∷ ext′) e₁) (trans (++-assoc (lay q 0 (proj₂ (react op o x))) m _) (cong (lay q 0 (proj₂ (react op o x)) ++_) eq′))

-- What one row owes, given the count before it.
record Local {B : Set} (cs : List Pos) (c : Routes) (y : Pos) (e : Ev (IE B)) : Set where
  field
    carried : Carried e → ¬ Ex cs y → Σ ℕ λ k → c ≡ (nameOf y , suc k)
    stops   : ∀ {n} → e ≡ out (instEmit (mark stop) n) → Σ ℕ λ k → proj₂ c ≡ suc k

-- What every row of a list owes, each from the count the rows before it
-- leave.
Locals : ∀ {B} → List Pos → Routes → List (Pos × Ev (IE B)) → Set
Locals cs c []             = ⊤
Locals cs c ((y , e) ∷ rs) = Local cs c y e × Locals cs (from c ((y , e) ∷ [])) rs

locals-at : ∀ {B cs c} r₁ {y} {e : Ev (IE B)} {r₂} → Locals cs c (r₁ ++ (y , e) ∷ r₂) → Local cs (from c r₁) y e
locals-at []                   (l , _)  = l
locals-at ((_ , out _) ∷ r₁)   (_ , ls) = locals-at r₁ ls
locals-at ((_ , end) ∷ r₁)     (_ , ls) = locals-at r₁ ls
locals-at ((_ , skip) ∷ r₁)    (_ , ls) = locals-at r₁ ls
locals-at ((_ , pin _) ∷ r₁)   (_ , ls) = locals-at r₁ ls

-- A run whose rows each owe what they should holds, but for its dead
-- instants.
locals-runs : ∀ {B cs} {rs : List (Pos × Ev (IE B))} → Locals cs r₀ rs → ShutRun rs → RunHeld cs rs
locals-runs {cs = cs} L sh = record
  { covered = λ r₁ r₂ eq → Local.carried (at r₁ r₂ eq)
  ; exact   = λ r₁ r₂ eq → Local.stops (at r₁ r₂ eq) refl
  ; shut    = sh }
  where
    at : ∀ r₁ {y e} r₂ → _ ≡ r₁ ++ (y , e) ∷ r₂ → Local cs (cnt r₁) y e
    at r₁ r₂ eq = locals-at r₁ (subst (Locals cs r₀) eq L)

-- A row met lies in what is read, and is shown.
run-row : ∀ {A} {t : EmissionSet A} {c} r₁ {q e r₂} → Run t c (r₁ ++ (q , e) ∷ r₂) → t q e × Visible e
run-row []       ((sn , vi , _) ∷ _) = proj₁ (proj₁ sn) , vi
run-row (_ ∷ r₁) (_ ∷ rn)            = run-row r₁ rn

-- The end owes a route of its instant.
local-end : ∀ {B cs c y} → (¬ Ex cs y → Σ ℕ λ k → c ≡ (nameOf y , suc k)) → Local {B} cs c y end
local-end cov = record { carried = λ { c-end → cov } ; stops = λ () }

-- A step's outputs, laid out, count as the step sent them.
values-lay : ∀ {B} q j (xs : List (IE B)) → values (lay q j xs) ≡ xs
values-lay q j []       = refl
values-lay q j (x ∷ xs) = cong (x ∷_) (values-lay q (suc j) xs)

from-++ : ∀ {B} c (r₁ r₂ : List (Pos × Ev (IE B))) → from c (r₁ ++ r₂) ≡ from (from c r₁) r₂
from-++ c r₁ r₂ = trans (cong (L.foldl count c) (values-++ r₁ r₂)) (foldl-++ count c (values r₁) (values r₂))

-- THE SCAN'S COUNT OF WHAT IT SENT IS THE ONE IT KEEPS: each step keeps
-- its counters within what it has sent.
inv-from : ∀ {B} op (o : Out B) c rx → Inv c (proj₁ o) → Inv (from c (outRows op o rx)) (proj₁ (past op o rx))
inv-from op o c []                 i = i
inv-from op o c ((q , out x) ∷ rx) i =
  subst (λ c′ → Inv c′ (proj₁ (past op (react op o x) rx))) (sym (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx)))
    (inv-from op (react op o x) (from c (lay q 0 (proj₂ (react op o x)))) rx
      (subst (λ c′ → Inv c′ (proj₁ (react op o x))) (cong (L.foldl count c) (sym (values-lay q 0 (proj₂ (react op o x)))))
        (react-inv op o x i)))
inv-from op o c ((q , end) ∷ rx)   i = i
inv-from op o c ((q , skip) ∷ rx)  i = inv-from op o c rx i
inv-from op o c ((q , pin _) ∷ rx) i = inv-from op o c rx i

inv-past : ∀ {B} op rx → Inv (from r₀ (outRows {B} op init rx)) (proj₁ (past op init rx))
inv-past op rx = inv-from op init r₀ rx inv₀

-- The count's instant is the scan's.
inv-at : ∀ {c s} → Inv c s → proj₁ c ≡ Flat.at s
inv-at (live _ _) = refl
inv-at (dead _ _) = refl

-- THE SCAN'S COUNT OF WHAT IT SENT IS EXACTLY ITS COUNTERS, so long as
-- no closer begins a route.
exact-from : ∀ {B} op (o : Out B) c rx → (∀ rx₁ {q x} rx₂ → rx ≡ rx₁ ++ (q , out x) ∷ rx₂ → NoCB x)
           → Inv c (proj₁ o) → proj₂ c ≡ tot (proj₁ o) → proj₂ (from c (outRows op o rx)) ≡ tot (proj₁ (past op o rx))
exact-from op o c []                 nc i e = e
exact-from op o c ((q , out x) ∷ rx) nc i e =
  trans (cong proj₂ (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx)))
    (exact-from op (react op o x) (from c (lay q 0 (proj₂ (react op o x)))) rx
      (λ rx₁ rx₂ eq → nc ((q , out x) ∷ rx₁) rx₂ (cong (_ ∷_) eq))
      (subst (λ c′ → Inv c′ (proj₁ (react op o x))) cv (react-inv op o x i))
      (subst (λ c′ → proj₂ c′ ≡ tot (proj₁ (react op o x))) cv (react-exact op o x (nc [] rx refl) i e)))
  where cv = cong (L.foldl count c) (sym (values-lay q 0 (proj₂ (react op o x))))
exact-from op o c ((q , end) ∷ rx)   nc i e = e
exact-from op o c ((q , skip) ∷ rx)  nc i e = exact-from op o c rx (λ rx₁ rx₂ eq → nc ((q , skip) ∷ rx₁) rx₂ (cong (_ ∷_) eq)) i e
exact-from op o c ((q , pin r) ∷ rx) nc i e = exact-from op o c rx (λ rx₁ rx₂ eq → nc ((q , pin r) ∷ rx₁) rx₂ (cong (_ ∷_) eq)) i e

exact-past : ∀ {B} op rx → (∀ rx₁ {q x} rx₂ → rx ≡ rx₁ ++ (q , out x) ∷ rx₂ → NoCB x)
           → proj₂ (from r₀ (outRows {B} op init rx)) ≡ tot (proj₁ (past op init rx))
exact-past op rx nc = exact-from op init r₀ rx nc inv₀ refl

-- Rows owing what they should, then more from the count they leave.
locals-++ : ∀ {B cs c} (r₁ : List (Pos × Ev (IE B))) {r₂} → Locals cs c r₁ → Locals cs (from c r₁) r₂ → Locals cs c (r₁ ++ r₂)
locals-++ []                 _        l₂ = l₂
locals-++ ((_ , out _) ∷ r₁) (l , ls) l₂ = l , locals-++ r₁ ls l₂
locals-++ ((_ , end) ∷ r₁)   (l , ls) l₂ = l , locals-++ r₁ ls l₂
locals-++ ((_ , skip) ∷ r₁)  (l , ls) l₂ = l , locals-++ r₁ ls l₂
locals-++ ((_ , pin _) ∷ r₁) (l , ls) l₂ = l , locals-++ r₁ ls l₂

-- WHAT THE SCAN LAYS OUT IS READ OFF ITS STEPS: each step's outputs,
-- from the count the outputs before them leave, and the end.
walk : ∀ {B} op cs (o : Out B) c rx
     → (∀ rx₁ {q x} rx₂ → rx ≡ rx₁ ++ (q , out x) ∷ rx₂
        → Locals cs (from c (outRows op o rx₁)) (lay q 0 (proj₂ (react op (past op o rx₁) x))))
     → (∀ rx₁ {q} rx₂ → rx ≡ rx₁ ++ (q , end) ∷ rx₂ → Local {B} cs (from c (outRows op o rx₁)) q end)
     → Locals cs c (outRows op o rx)
walk op cs o c []                 st fn = _
walk op cs o c ((q , out x) ∷ rx) st fn =
  locals-++ (lay q 0 (proj₂ (react op o x))) (st [] rx refl)
    (walk op cs (react op o x) (from c (lay q 0 (proj₂ (react op o x)))) rx
      (λ rx₁ {q′} {x′} rx₂ eq → subst (λ c′ → Locals cs c′ (lay q′ 0 (proj₂ (react op (past op (react op o x) rx₁) x′))))
                        (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₁))
                        (st ((q , out x) ∷ rx₁) rx₂ (cong ((q , out x) ∷_) eq)))
      (λ rx₁ {q′} rx₂ eq → subst (λ c′ → Local cs c′ q′ end) (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx₁))
                        (fn ((q , out x) ∷ rx₁) rx₂ (cong ((q , out x) ∷_) eq))))
walk op cs o c ((q , end) ∷ rx)   st fn = fn [] rx refl , _
walk op cs o c ((q , skip) ∷ rx)  st fn =
  walk op cs o c rx (λ rx₁ rx₂ eq → st ((q , skip) ∷ rx₁) rx₂ (cong ((q , skip) ∷_) eq)) (λ rx₁ rx₂ eq → fn ((q , skip) ∷ rx₁) rx₂ (cong ((q , skip) ∷_) eq))
walk op cs o c ((q , pin r) ∷ rx) st fn =
  walk op cs o c rx (λ rx₁ rx₂ eq → st ((q , pin r) ∷ rx₁) rx₂ (cong ((q , pin r) ∷_) eq)) (λ rx₁ rx₂ eq → fn ((q , pin r) ∷ rx₁) rx₂ (cong ((q , pin r) ∷_) eq))

-- WHAT ONE STEP SENDS, row by row, from the count before it: nothing, one
-- row, or stops, each finding a route of the row's instant.
private
  -- What a run is exempt for at its read, it is exempt for below it.
  ex-lay : ∀ cs q j → (∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q) → Ex cs q → Ex cs (q ⊕ (ix 1 ∷ ix j ∷ []))
  ex-lay cs q j rt = any-map λ {c} (i , r) → ⊑-inside (⊑-trans (inside-⊑ c q i) ((ix 1 ∷ ix j ∷ []) , refl)) , trans (rt j) r

  -- An open count, of the read's instant or none, is of the row's.
  open-at : ∀ {m K q k} j → (∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q) → (K ≡ 0 ⊎ m ≡ nameOf q) → K ≡ suc k
          → (m , K) ≡ (nameOf (q ⊕ (ix 1 ∷ ix j ∷ [])) , suc k)
  open-at j rt (inj₁ refl) ()
  open-at {k = k} j rt (inj₂ refl) refl = cong (λ z → z , suc k) (cong nm (sym (rt j)))

  named-of : ∀ {m K q} → suc K ≡ 0 ⊎ m ≡ nameOf q → m ≡ nameOf q
  named-of (inj₁ ())
  named-of (inj₂ e) = e

  locals-stops : ∀ {B} cs (m : Pos) K k n q j → (∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q)
               → (K ≡ 0 ⊎ m ≡ nameOf q) → k ≤ K → Locals cs (m , K) (lay q j (stopsᵒ {B} k n))
  locals-stops cs m K       zero    n q j rt cur le       = _
  locals-stops cs m (suc K) (suc k) n q j rt cur (s≤s le) =
    record { carried = λ { c-stop _ → K , open-at {m = m} {K = suc K} {q = q} j rt cur refl } ; stops = λ _ → K , refl }
    , locals-stops cs m K k n q (suc j) rt (inj₂ (named-of {q = q} cur)) le

  locals-cut : ∀ {B} cs (m : Pos) K k n s q → (∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q)
             → (K ≡ 0 ⊎ m ≡ nameOf q) → k ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (cut {B} k n s)))
  locals-cut cs m K k n s q rt cur le with Flat.spent s | anyHolds (Flat.at s) (Flat.live s)
  ... | true  | _     = _
  ... | false | true  = _
  ... | false | false = locals-stops cs m K k n q 0 rt cur le

  -- The counters hold no more routes than are counted.
  inv-tot : ∀ {c s} → Inv c s → tot s ≤ proj₂ c
  inv-tot (live _ le) = le
  inv-tot (dead _ z)  = ≤-reflexive z

  outer≤ : ∀ s → Flat.outer s ≤ tot s
  outer≤ s = ≤-trans (m≤m+n (Flat.outer s) (Flat.lanes s)) (≤-trans (m≤m+n _ (Flat.held s)) (m≤m+n _ (Flat.parked s)))

  lanes≤ : ∀ s → Flat.lanes s ≤ tot s
  lanes≤ s = ≤-trans (m≤n+m (Flat.lanes s) (Flat.outer s)) (≤-trans (m≤m+n _ (Flat.held s)) (m≤m+n _ (Flat.parked s)))

  held≤ : ∀ s → Flat.held s ≤ tot s
  held≤ s = ≤-trans (m≤n+m (Flat.held s) (Flat.outer s + Flat.lanes s)) (m≤m+n _ (Flat.parked s))

  parked≤ : ∀ s → Flat.parked s ≤ tot s
  parked≤ s = m≤n+m (Flat.parked s) _

  ended≤ : ∀ s kd → kd ⊓ Flat.lanes s + Flat.held s ≤ tot s
  ended≤ s kd = ≤-trans (+-monoˡ-≤ (Flat.held s) (≤-trans (m⊓n≤n kd (Flat.lanes s)) (m≤n+m (Flat.lanes s) (Flat.outer s))))
                     (m≤m+n _ (Flat.parked s))

  share≤ : ∀ b s → share b s ≤ tot s
  share≤ outerB s = outer≤ s
  share≤ laneB  s = lanes≤ s
  share≤ closeB s = z≤n

  stop≤ : ∀ b s {c} → Inv c s → (if Flat.spent s then 0 else share b s) ≤ proj₂ c
  stop≤ b s (live sp le) rewrite sp = ≤-trans (share≤ b s) le
  stop≤ b s (dead sp _)  rewrite sp = z≤n

  module Step {B : Set} (cs : List Pos) (m : Pos) (K : ℕ) (q : Pos)
              (rt : ∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q) (cur : K ≡ 0 ⊎ m ≡ nameOf q) where

    quiet : ∀ {mk n} → (mk ≡ stop → ⊥) → (mk ≡ over → ⊥) → (mk ≡ completed → ⊥) → Locals cs (m , K) (lay {B} q 0 (instEmit (mark mk) n ∷ []))
    quiet ns no nd = record { carried = λ { c-stop → ⊥-elim (ns refl) ; c-over → ⊥-elim (no refl) ; c-done → ⊥-elim (nd refl) }
                            ; stops = λ { refl → ⊥-elim (ns refl) } } , _

    -- A completion read is passed on, finding a route where the read did.
    done-l : ∀ n → (¬ Ex cs q → Σ ℕ λ k → K ≡ suc k) → Locals cs (m , K) (lay {B} q 0 (instEmit (mark completed) n ∷ []))
    done-l n vo = record { carried = λ { c-done ne → let k , e = vo (λ x → ne (ex-lay cs q 0 rt x)) in k , open-at {m = m} {K = K} {q = q} 0 rt cur e }
                         ; stops = λ () } , _

    stopped-l : ∀ b n s k → k ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (stopped {B} b n s k)))
    stopped-l b n s zero    _        = _
    stopped-l b n s (suc _) le = locals-stops cs m K 1 n q 0 rt cur (≤-trans (s≤s z≤n) le)

    ended-l : ∀ k n s → k + Flat.held s ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (laneEnded {B} k n s)))
    ended-l k n s le with Flat.queue s
    ... | suc _ = _
    ... | zero with Flat.finished s | Flat.active s
    ...   | true  | zero  = _
    ...   | true  | suc _ = locals-cut cs m K (k + Flat.held s) n (record s { held = 0 }) q rt cur le
    ...   | false | _     = locals-cut cs m K (k + Flat.held s) n (record s { held = 0 }) q rt cur le

    burst-l : ∀ h n s → Flat.held s ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (burstOver {B} h n s)))
    burst-l true  n s _  = _
    burst-l false n s le = locals-cut cs m K (Flat.held s) n (record s { held = 0 }) q rt cur le

    left-l : ∀ n s → Flat.outer s ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (left {B} n s)))
    left-l n s le with isZero (Flat.active s) ∧ isZero (Flat.queue s)
    ... | true  = _
    ... | false = locals-cut cs m K (Flat.outer s) n (record s { outer = 0 }) q rt cur le

    unpark-l : ∀ n s → Flat.parked s ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (unpark {B} n s)))
    unpark-l n s le with anyHolds (Flat.at s) (Flat.live s)
    ... | true  = _
    ... | false = locals-stops cs m K (Flat.parked s) n q 0 rt cur le

    arrive-l : ∀ op n s → Flat.lanes s ≤ K → Locals cs (m , K) (lay q 0 (proj₂ (arrive {B} op n s)))
    arrive-l (mergeᶠ (just _)) n s _  = _
    arrive-l (mergeᶠ nothing)  n s _  = _
    arrive-l switchᶠ           n s le = locals-cut cs m K (Flat.lanes s) n (record s { active = 0 ; lanes = 0 }) q rt cur le
    arrive-l exhaustᶠ          n s _  = _

    begun-l : ∀ b n s → Locals cs (m , K) (lay q 0 (proj₂ (begun {B} b n s)))
    begun-l b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
    ... | true  = _
    ... | false = quiet (λ ()) (λ ()) (λ ())

    overed-l : ∀ n s → (Flat.spent s ≡ false → ¬ Ex cs q → Σ ℕ λ k → K ≡ suc k) → Locals cs (m , K) (lay q 0 (proj₂ (overed {B} n s)))
    overed-l n s oo with Flat.spent s
    ... | true  = _
    ... | false = record { carried = λ { c-over ne → let k , e = oo refl (λ x → ne (ex-lay cs q 0 rt x)) in k , open-at {m = m} {K = K} {q = q} 0 rt cur e }
                         ; stops = λ () } , _

    mark-l : ∀ op b mk n s → Inv (m , K) s → (Flat.spent s ≡ false → mk ≡ over → ¬ Ex cs q → Σ ℕ λ k → K ≡ suc k)
           → (mk ≡ completed → ¬ Ex cs q → Σ ℕ λ k → K ≡ suc k)
           → Locals cs (m , K) (lay q 0 (proj₂ (onMark {B} op b s mk n)))
    mark-l op b begin      n s iv oo dn = begun-l b n s
    mark-l op b stop       n s iv oo dn = stopped-l b n s _ (stop≤ b s iv)
    mark-l op b over       n s iv oo dn = overed-l n s (λ sp → oo sp refl)
    mark-l op b outerOpen  n s iv oo dn = arrive-l op n s (≤-trans (lanes≤ s) (inv-tot iv))
    mark-l op b outerClose n s iv oo dn = _
    mark-l op b laneStart  n s iv oo dn = _
    mark-l op b (laneDone kd) n s iv oo dn = ended-l (kd ⊓ Flat.lanes s) n (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ kd ; dead = true }) (≤-trans (ended≤ s kd) (inv-tot iv))
    mark-l op b burstEnd   n s iv oo dn = burst-l (isZero (Flat.held s) ∨ Flat.dead s) n s (≤-trans (held≤ s) (inv-tot iv))
    mark-l op b outerDone  n s iv oo dn = left-l n (record s { finished = true }) (≤-trans (outer≤ s) (inv-tot iv))
    mark-l op b subscribed n s iv oo dn = quiet (λ ()) (λ ()) (λ ())
    mark-l op b completed  n s iv oo dn = done-l n (dn refl)

-- ONE STEP'S OUTPUTS OWE WHAT THEY SHOULD when the routes open at its
-- row are of the row's instant, a begin it reads is named for it, and
-- a value or a live over it reads finds a route.
step-local : ∀ {B} op cs (o : Out B) c q x → Inv c (proj₁ o)
           → (proj₂ c ≡ 0 ⊎ proj₁ c ≡ nameOf q)
           → (∀ {b n} → x ≡ just (inj₁ (b , instEmit (mark begin) n)) → n ≡ nameOf q)
           → (∀ {b a n} → x ≡ just (inj₁ (b , instEmit (value a) n)) → ¬ Ex cs q → Σ ℕ λ k → proj₂ c ≡ suc k)
           → (∀ {b n} → x ≡ just (inj₁ (b , instEmit (mark over) n)) → Flat.spent (proj₁ o) ≡ false → ¬ Ex cs q
              → Σ ℕ λ k → proj₂ c ≡ suc k)
           → (∀ {b n} → x ≡ just (inj₁ (b , instEmit (mark completed) n)) → ¬ Ex cs q → Σ ℕ λ k → proj₂ c ≡ suc k)
           → (∀ j → rootOf (q ⊕ (ix 1 ∷ ix j ∷ [])) ≡ rootOf q)
           → Locals cs c (lay q 0 (proj₂ (react op o x)))
step-local op cs (s , _) (m , K) q nothing iv cur bn vo oo dn rt = _
step-local op cs (s , _) (m , K) q (just (inj₁ (b , instEmit (value v) n))) iv cur bn vo oo dn rt =
  record { carried = λ { c-value ne → let k , e = vo refl (λ x → ne (ex-lay cs q 0 rt x)) in k , open-at {m = m} {K = K} {q = q} 0 rt cur e }
         ; stops = λ () } , _
step-local op cs (s , _) (m , K) q (just (inj₁ (b , instEmit (mark mk) n))) iv cur bn vo oo dn rt =
  Step.mark-l cs m K q rt cur op b mk n s iv (λ { sp refl → oo refl sp }) λ { refl → dn refl }
step-local op cs (s , _) (m , K) q (just (inj₂ (i , r))) iv cur bn vo oo dn rt =
  Step.unpark-l cs m K q rt cur root (record s { live = setAt i r (Flat.live s) }) (≤-trans (parked≤ s) (inv-tot iv))

------------------------------------------------------------------------
-- A zero count is a whole step's

-- WHAT ONE STEP SENDS: nothing, one row, or stops.
data Sends {B : Set} : List (IE B) → Set where
  s-nil   : Sends []
  s-one   : ∀ v → Sends (v ∷ [])
  s-stops : ∀ k n → Sends (stopsᵒ k n)

private
  sends-cut : ∀ {B} k n s → Sends (proj₂ (cut {B} k n s))
  sends-cut k n s with Flat.spent s | anyHolds (Flat.at s) (Flat.live s)
  ... | true  | _     = s-nil
  ... | false | true  = s-nil
  ... | false | false = s-stops k n

  sends-unpark : ∀ {B} n s → Sends (proj₂ (unpark {B} n s))
  sends-unpark n s with anyHolds (Flat.at s) (Flat.live s)
  ... | true  = s-nil
  ... | false = s-stops (Flat.parked s) n

  sends-arrive : ∀ {B} op n s → Sends (proj₂ (arrive {B} op n s))
  sends-arrive (mergeᶠ (just _)) n s = s-nil
  sends-arrive (mergeᶠ nothing)  n s = s-nil
  sends-arrive switchᶠ           n s = sends-cut (Flat.lanes s) n (record s { active = 0 ; lanes = 0 })
  sends-arrive exhaustᶠ          n s = s-nil

  sends-ended : ∀ {B} k n s → Sends (proj₂ (laneEnded {B} k n s))
  sends-ended k n s with Flat.queue s
  ... | suc _ = s-nil
  ... | zero with Flat.finished s | Flat.active s
  ...   | true  | zero  = s-nil
  ...   | true  | suc _ = sends-cut (k + Flat.held s) n (record s { held = 0 })
  ...   | false | _     = sends-cut (k + Flat.held s) n (record s { held = 0 })

  sends-burst : ∀ {B} h n s → Sends (proj₂ (burstOver {B} h n s))
  sends-burst true  n s = s-nil
  sends-burst false n s = sends-cut (Flat.held s) n (record s { held = 0 })

  sends-left : ∀ {B} n s → Sends (proj₂ (left {B} n s))
  sends-left n s with isZero (Flat.active s) ∧ isZero (Flat.queue s)
  ... | true  = s-nil
  ... | false = sends-cut (Flat.outer s) n (record s { outer = 0 })

  sends-begun : ∀ {B} b n s → Sends (proj₂ (begun {B} b n s))
  sends-begun b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
  ... | true  = s-nil
  ... | false = s-one _

  sends-stopped : ∀ {B} b n s k → Sends (proj₂ (stopped {B} b n s k))
  sends-stopped b n s zero    = s-nil
  sends-stopped b n s (suc _) = s-one _

  sends-overed : ∀ {B} n s → Sends (proj₂ (overed {B} n s))
  sends-overed n s with Flat.spent s
  ... | true  = s-nil
  ... | false = s-one _

  sends-mark : ∀ {B} op b s mk n → Sends (proj₂ (onMark {B} op b s mk n))
  sends-mark op b s begin         n = sends-begun b n s
  sends-mark op b s stop          n = sends-stopped b n s (if Flat.spent s then 0 else share b s)
  sends-mark op b s over          n = sends-overed n s
  sends-mark op b s outerOpen     n = sends-arrive op n s
  sends-mark op b s outerClose    n = s-nil
  sends-mark op b s laneStart     n = s-nil
  sends-mark op b s (laneDone kd) n = sends-ended (kd ⊓ Flat.lanes s) n (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ kd ; dead = true })
  sends-mark op b s burstEnd      n = sends-burst (isZero (Flat.held s) ∨ Flat.dead s) n s
  sends-mark op b s outerDone     n = sends-left n (record s { finished = true })
  sends-mark op b s subscribed    n = s-one _
  sends-mark op b s completed     n = s-one _

sends-react : ∀ {B} op (o : Out B) x → Sends (proj₂ (react op o x))
sends-react op (s , _) (just (inj₁ (b , instEmit (value v) n))) = s-one _
sends-react op (s , _) (just (inj₁ (b , instEmit (mark m) n)))  = sends-mark op b s m n
sends-react op (s , _) (just (inj₂ (i , r)))                    = sends-unpark root (record s { live = setAt i r (Flat.live s) })
sends-react op (s , _) nothing                                  = s-nil

private
  rep-suffix : ∀ {X : Set} (v : X) k a b → L.replicate k v ≡ a ++ b → Σ ℕ λ j → b ≡ L.replicate j v
  rep-suffix v k       []      b eq = k , sym eq
  rep-suffix v zero    (x ∷ a) b ()
  rep-suffix v (suc k) (x ∷ a) b eq = rep-suffix v k a b (proj₂ (∷-injective eq))

  stops-zero : ∀ {B} m j n → L.foldl count (m , 0) (stopsᵒ {B} j n) ≡ (m , 0)
  stops-zero m zero    n = refl
  stops-zero m (suc j) n = stops-zero m j n

  rest-stops : ∀ {B} (c : Routes) n (b : List (IE B)) → proj₂ c ≡ 0 → Σ ℕ (λ j → b ≡ stopsᵒ j n) → L.foldl count c b ≡ c
  rest-stops (m , _) n _ refl (j , refl) = stops-zero m j n

-- PAST A ZERO PARTWAY THROUGH A STEP'S OUTPUTS, the rest leave it: only
-- stops follow, and they take nothing from nothing.
fold-rest : ∀ {B} {xs : List (IE B)} → Sends xs → ∀ c a b → xs ≡ a ++ b → (a ≡ [] → ⊥) → proj₂ (L.foldl count c a) ≡ 0
          → L.foldl count c xs ≡ L.foldl count c a
fold-rest s-nil         c []          b  eq na z = ⊥-elim (na refl)
fold-rest s-nil         c (_ ∷ _)     b  () na z
fold-rest (s-one v)     c []          b  eq na z = ⊥-elim (na refl)
fold-rest (s-one v)     c (x ∷ [])    [] refl na z = refl
fold-rest (s-one v)     c (x ∷ [])    (_ ∷ _) () na z
fold-rest (s-one v)     c (x ∷ _ ∷ _) b  () na z
fold-rest (s-stops k n) c a b eq na z =
  trans (cong (L.foldl count c) eq) (trans (foldl-++ count c a b) (rest-stops (L.foldl count c a) n b z (rep-suffix _ k a b eq)))

-- THE SOURCE RUN A ZERO COUNT IS READ AT: a run of the scan, not ended,
-- whose count is empty, is laid out by the source run up to the row its
-- last row lies under, and counts what that run lays out whole.
zero-trim : ∀ {B} op (o : Out B) c rx rs₀ {y e} ext → rs₀ ++ (y , e) ∷ ext ≡ outRows op o rx → (e ≡ end → ⊥)
          → proj₂ (from c (rs₀ ++ (y , e) ∷ [])) ≡ 0
          → Σ _ λ rx₀ → Σ Pos λ z → Σ _ λ x → Σ _ λ rx₂ → rx ≡ rx₀ ++ (z , out x) ∷ rx₂ × Σ ℕ (λ j → y ≡ z ⊕ (ix 1 ∷ ix j ∷ []))
            × Σ _ (λ ext′ → rs₀ ++ (y , e) ∷ ext′ ≡ outRows op o (rx₀ ++ (z , out x) ∷ []))
            × from c (rs₀ ++ (y , e) ∷ []) ≡ from c (outRows op o (rx₀ ++ (z , out x) ∷ []))
zero-trim op o c []                []          _   () ne z
zero-trim op o c []                (_ ∷ _)     _   () ne z
zero-trim op o c ((q , end) ∷ rx)  []          ext refl ne z = ⊥-elim (ne refl)
zero-trim op o c ((q , end) ∷ rx)  (_ ∷ [])    _   () ne z
zero-trim op o c ((q , end) ∷ rx)  (_ ∷ _ ∷ _) _   () ne z
zero-trim op o c ((q , skip) ∷ rx) rs₀ ext eq ne z with zero-trim op o c rx rs₀ ext eq ne z
... | rx₀ , z′ , x , rx₂ , refl , u , lo , ce = (q , skip) ∷ rx₀ , z′ , x , rx₂ , refl , u , lo , ce
zero-trim op o c ((q , pin r) ∷ rx) rs₀ ext eq ne z with zero-trim op o c rx rs₀ ext eq ne z
... | rx₀ , z′ , x , rx₂ , refl , u , lo , ce = (q , pin r) ∷ rx₀ , z′ , x , rx₂ , refl , u , lo , ce
zero-trim op o c ((q , out x) ∷ rx) rs₀ {y} {e} ext eq ne z
  with ++-split rs₀ ((y , e) ∷ ext) (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) rx) eq
... | inj₁ ([] , e₁ , e₂) with zero-trim op (react op o x) (from c (lay q 0 (proj₂ (react op o x)))) rx [] ext e₂ ne
                                 (trans (cong proj₂ (sym (cz rs₀ e₁))) z)
  where
    cz : ∀ r → lay q 0 (proj₂ (react op o x)) ≡ r ++ [] → from c (r ++ (y , e) ∷ []) ≡ from (from c (lay q 0 (proj₂ (react op o x)))) ((y , e) ∷ [])
    cz r e′ = trans (from-++ c r ((y , e) ∷ [])) (cong (λ r′ → from (from c r′) ((y , e) ∷ [])) (trans (sym (++-identityʳ r)) (sym e′)))
...   | rx₀ , z′ , x′ , rx₂ , refl , u , (ext′ , eq′) , ce =
  (q , out x) ∷ rx₀ , z′ , x′ , rx₂ , refl , u ,
  (ext′ , trans (cong (_++ (y , e) ∷ ext′) (trans (sym (++-identityʳ rs₀)) (sym e₁))) (cong (lay q 0 (proj₂ (react op o x)) ++_) eq′)) ,
  trans (trans (from-++ c rs₀ ((y , e) ∷ [])) (cong (λ r → from (from c r) ((y , e) ∷ [])) (trans (sym (++-identityʳ rs₀)) (sym e₁))))
        (trans ce (sym (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) (rx₀ ++ (z′ , out x′) ∷ [])))))
zero-trim op o c ((q , out x) ∷ rx) rs₀ {y} {e} ext eq ne z | inj₁ ((y′ , e′) ∷ m′ , e₁ , e₂) with ∷-injective e₂
... | refl , _ with lay-in q 0 (proj₂ (react op o x)) (subst ((y , e) ∈_) (sym e₁) (∈-++⁺ʳ rs₀ (here refl)))
...   | j′ , v , refl , refl , _ =
  [] , q , x , rx , refl , (j′ , refl) ,
  (m′ ++ [] , trans (sym (++-assoc rs₀ ((y , out v) ∷ m′) [])) (cong (_++ []) (sym e₁))) ,
  sym (trans (cong (L.foldl count c) (trans (cong values (++-identityʳ (lay q 0 xs))) (values-lay q 0 xs)))
             (fold-rest (sends-react op o x) c a (values m′) xs≡ na z))
  where
    xs = proj₂ (react op o x)
    a  = values (rs₀ ++ (y , out v) ∷ [])

    xs≡ : xs ≡ a ++ values m′
    xs≡ = trans (sym (values-lay q 0 xs))
            (trans (cong values (trans e₁ (sym (++-assoc rs₀ ((y , out v) ∷ []) m′)))) (values-++ (rs₀ ++ (y , out v) ∷ []) m′))

    na : a ≡ [] → ⊥
    na eq′ with ++-conicalʳ (values rs₀) (v ∷ []) (trans (sym (values-++ rs₀ ((y , out v) ∷ []))) eq′)
    ... | ()
zero-trim op o c ((q , out x) ∷ rx) rs₀ {y} {e} ext eq ne z | inj₂ (m , e₁ , e₂)
  with zero-trim op (react op o x) (from c (lay q 0 (proj₂ (react op o x)))) rx m ext (sym e₂) ne (trans (cong proj₂ (sym (cz rs₀ e₁))) z)
  where
    cz : ∀ r → r ≡ lay q 0 (proj₂ (react op o x)) ++ m → from c (r ++ (y , e) ∷ []) ≡ from (from c (lay q 0 (proj₂ (react op o x)))) (m ++ (y , e) ∷ [])
    cz r eq′ = trans (cong (λ r′ → from c (r′ ++ (y , e) ∷ [])) eq′)
                 (trans (cong (from c) (++-assoc (lay q 0 (proj₂ (react op o x))) m ((y , e) ∷ []))) (from-++ c (lay q 0 (proj₂ (react op o x))) (m ++ (y , e) ∷ [])))
... | rx₀ , z′ , x′ , rx₂ , refl , u , (ext′ , eq′) , ce =
  (q , out x) ∷ rx₀ , z′ , x′ , rx₂ , refl , u ,
  (ext′ , trans (cong (_++ (y , e) ∷ ext′) e₁) (trans (++-assoc (lay q 0 (proj₂ (react op o x))) m _) (cong (lay q 0 (proj₂ (react op o x)) ++_) eq′))) ,
  trans (trans (cong (λ r′ → from c (r′ ++ (y , e) ∷ [])) e₁)
               (trans (cong (from c) (++-assoc (lay q 0 (proj₂ (react op o x))) m ((y , e) ∷ []))) (from-++ c (lay q 0 (proj₂ (react op o x))) (m ++ (y , e) ∷ []))))
        (trans ce (sym (from-++ c (lay q 0 (proj₂ (react op o x))) (outRows op (react op o x) (rx₀ ++ (z′ , out x′) ∷ [])))))

-- A BEGIN THE SCAN SENDS IS ONE IT READ: every other step sends values,
-- stops, overs, or the mark it read.
private
  no-begin-stops : ∀ {B} k n {n′} → instEmit (mark begin) n′ ∈ stopsᵒ {B} k n → ⊥
  no-begin-stops (suc k) n (here ())
  no-begin-stops (suc k) n (there i) = no-begin-stops k n i

  nb-cut : ∀ {B} k n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (cut {B} k n s) → ⊥
  nb-cut k n s with Flat.spent s | anyHolds (Flat.at s) (Flat.live s)
  ... | true  | _     = λ ()
  ... | false | true  = λ ()
  ... | false | false = no-begin-stops k n

  nb-unpark : ∀ {B} n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (unpark {B} n s) → ⊥
  nb-unpark n s with anyHolds (Flat.at s) (Flat.live s)
  ... | true  = λ ()
  ... | false = no-begin-stops (Flat.parked s) n

  nb-arrive : ∀ {B} op n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (arrive {B} op n s) → ⊥
  nb-arrive (mergeᶠ (just _)) n s ()
  nb-arrive (mergeᶠ nothing)  n s ()
  nb-arrive switchᶠ           n s i = nb-cut (Flat.lanes s) n (record s { active = 0 ; lanes = 0 }) i
  nb-arrive exhaustᶠ          n s ()

  nb-ended : ∀ {B} k n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (laneEnded {B} k n s) → ⊥
  nb-ended k n s with Flat.queue s
  ... | suc _ = λ ()
  ... | zero with Flat.finished s | Flat.active s
  ...   | true  | zero  = λ ()
  ...   | true  | suc _ = nb-cut (k + Flat.held s) n (record s { held = 0 })
  ...   | false | _     = nb-cut (k + Flat.held s) n (record s { held = 0 })

  nb-burst : ∀ {B} h n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (burstOver {B} h n s) → ⊥
  nb-burst true  n s ()
  nb-burst false n s i = nb-cut (Flat.held s) n (record s { held = 0 }) i

  nb-left : ∀ {B} n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (left {B} n s) → ⊥
  nb-left n s with isZero (Flat.active s) ∧ isZero (Flat.queue s)
  ... | true  = λ ()
  ... | false = nb-cut (Flat.outer s) n (record s { outer = 0 })

  nb-stopped : ∀ {B} b n s k {n′} → instEmit (mark begin) n′ ∈ proj₂ (stopped {B} b n s k) → ⊥
  nb-stopped b n s zero    ()
  nb-stopped b n s (suc _) (here ())
  nb-stopped b n s (suc _) (there ())

  nb-overed : ∀ {B} n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (overed {B} n s) → ⊥
  nb-overed n s with Flat.spent s
  ... | true  = λ ()
  ... | false = λ { (here ()) ; (there ()) }

  rb-begun : ∀ {B} b n s {n′} → instEmit (mark begin) n′ ∈ proj₂ (begun {B} b n s) → n′ ≡ n
  rb-begun b n s with does (n ≟ᵖ Flat.at s) ∧ Flat.spent s
  ... | true  = λ ()
  ... | false = λ { (here refl) → refl ; (there ()) }

  rb-mark : ∀ {B} op b s mk n {n′} → instEmit (mark begin) n′ ∈ proj₂ (onMark {B} op b s mk n) → mk ≡ begin × n′ ≡ n
  rb-mark op b s begin         n i = refl , rb-begun b n s i
  rb-mark op b s stop          n i = ⊥-elim (nb-stopped b n s (if Flat.spent s then 0 else share b s) i)
  rb-mark op b s over          n i = ⊥-elim (nb-overed n s i)
  rb-mark op b s outerOpen     n i = ⊥-elim (nb-arrive op n s i)
  rb-mark op b s outerClose    n ()
  rb-mark op b s laneStart     n ()
  rb-mark op b s (laneDone kd) n i = ⊥-elim (nb-ended (kd ⊓ Flat.lanes s) n (record s { active = Flat.active s ∸ 1 ; lanes = Flat.lanes s ∸ kd ; dead = true }) i)
  rb-mark op b s burstEnd      n i = ⊥-elim (nb-burst (isZero (Flat.held s) ∨ Flat.dead s) n s i)
  rb-mark op b s outerDone     n i = ⊥-elim (nb-left n (record s { finished = true }) i)
  rb-mark op b s subscribed    n (here ())
  rb-mark op b s subscribed    n (there ())
  rb-mark op b s completed     n (here ())
  rb-mark op b s completed     n (there ())

react-begin : ∀ {B} op (o : Out B) x {n} → instEmit (mark begin) n ∈ proj₂ (react op o x)
            → Σ Branch λ b → x ≡ just (inj₁ (b , instEmit (mark begin) n))
react-begin op (s , _) (just (inj₁ (b , instEmit (value v) n))) (here ())
react-begin op (s , _) (just (inj₁ (b , instEmit (value v) n))) (there ())
react-begin op (s , _) (just (inj₁ (b , instEmit (mark m) n)))  i with rb-mark op b s m n i
... | refl , refl = b , refl
react-begin op (s , _) (just (inj₂ (i′ , r))) i = ⊥-elim (nb-unpark root (record s { live = setAt i′ r (Flat.live s) }) i)
react-begin op (s , _) nothing ()

-- A BEGIN A RUN OF THE SOURCE LAYS OUT lies under a begin it read.
laid-begin : ∀ {B} op rx {y n} → (y , out (instEmit (mark begin) n)) ∈ outRows {B} op init rx
           → Σ Pos λ z → Σ Branch λ b → Σ ℕ λ j → (z , out (just (inj₁ (b , instEmit (mark begin) n)))) ∈ rx × y ≡ z ⊕ (ix 1 ∷ ix j ∷ [])
laid-begin op rx i with laid-in op init rx i
... | laid rx₁ {q} {x} rx₂ {j} refl vi with react-begin op (past op init rx₁) x vi
...   | b , refl = q , b , j , ∈-++⁺ʳ rx₁ (here refl) , refl

-- No begin among the rows.
NoBegin : ∀ {A} → List (Pos × Ev (IE A)) → Set
NoBegin rs = ∀ {k n} → (k , out (instEmit (mark begin) n)) ∈ rs → ⊥

-- A begin names the route it counts.
begin-name : ∀ {A} (c : Routes) n → proj₁ (count {A} c (instEmit (mark begin) n)) ≡ n
begin-name (m , k) n with n ≟ᵖ m
... | Nl.yes e = sym e
... | Nl.no _  = refl

private
  keep-name : ∀ {A} (c : Routes) (x : IE A) → (∀ n → x ≡ instEmit (mark begin) n → ⊥) → proj₁ (count c x) ≡ proj₁ c
  keep-name (m , k) (instEmit (value _) _)          _  = refl
  keep-name (m , k) (instEmit (mark begin) n)       nb = ⊥-elim (nb n refl)
  keep-name (m , k) (instEmit (mark stop) _)        _  = refl
  keep-name (m , k) (instEmit (mark over) _)        _  = refl
  keep-name (m , k) (instEmit (mark outerOpen) _)   _  = refl
  keep-name (m , k) (instEmit (mark outerClose) _)  _  = refl
  keep-name (m , k) (instEmit (mark laneStart) _)   _  = refl
  keep-name (m , k) (instEmit (mark (laneDone _)) _) _ = refl
  keep-name (m , k) (instEmit (mark burstEnd) _)    _  = refl
  keep-name (m , k) (instEmit (mark outerDone) _)   _  = refl
  keep-name (m , k) (instEmit (mark subscribed) _)  _  = refl
  keep-name (m , k) (instEmit (mark completed) _)   _  = refl

  nb-cons : ∀ {A} {k e} {rs : List (Pos × Ev (IE A))} → (∀ {n} → e ≡ out (instEmit (mark begin) n) → ⊥) → NoBegin rs → NoBegin ((k , e) ∷ rs)
  nb-cons ne nb (here refl) = ne refl
  nb-cons ne nb (there i)   = nb i

  is-begin : ∀ {A} (x : IE A) → Σ Pos (λ n → x ≡ instEmit (mark begin) n) ⊎ (∀ n → x ≡ instEmit (mark begin) n → ⊥)
  is-begin (instEmit (value _) _)          = inj₂ λ _ ()
  is-begin (instEmit (mark begin) n)       = inj₁ (n , refl)
  is-begin (instEmit (mark stop) _)        = inj₂ λ _ ()
  is-begin (instEmit (mark over) _)        = inj₂ λ _ ()
  is-begin (instEmit (mark outerOpen) _)   = inj₂ λ _ ()
  is-begin (instEmit (mark outerClose) _)  = inj₂ λ _ ()
  is-begin (instEmit (mark laneStart) _)   = inj₂ λ _ ()
  is-begin (instEmit (mark (laneDone _)) _) = inj₂ λ _ ()
  is-begin (instEmit (mark burstEnd) _)    = inj₂ λ _ ()
  is-begin (instEmit (mark outerDone) _)   = inj₂ λ _ ()
  is-begin (instEmit (mark subscribed) _)  = inj₂ λ _ ()
  is-begin (instEmit (mark completed) _)   = inj₂ λ _ ()

-- A COUNT IS NAMED BY THE LAST BEGIN, or keeps its first name.
cnt-last : ∀ {A} c (rs : List (Pos × Ev (IE A)))
         → (NoBegin rs × proj₁ (L.foldl count c (values rs)) ≡ proj₁ c)
         ⊎ Σ _ λ r₁ → Σ Pos λ b → Σ _ λ r₂ → rs ≡ r₁ ++ (b , out (instEmit (mark begin) (proj₁ (L.foldl count c (values rs))))) ∷ r₂ × NoBegin r₂
cnt-last c [] = inj₁ ((λ ()) , refl)
cnt-last {A} c ((k , out x) ∷ rs) with cnt-last (count c x) rs
... | inj₂ (r₁ , b , r₂ , eq , nb) = inj₂ ((k , out x) ∷ r₁ , b , r₂ , cong ((k , out x) ∷_) eq , nb)
... | inj₁ (nb , e) with is-begin x
...   | inj₁ (n , refl) = inj₂ ([] , k , rs , cong (λ n′ → (k , out (instEmit (mark begin) n′)) ∷ rs) (sym (trans e (begin-name {A} c n))) , nb)
...   | inj₂ nx = inj₁ (nb-cons (λ { refl → nx _ refl }) nb , trans e (keep-name c x nx))
cnt-last c ((k , end) ∷ rs) with cnt-last c rs
... | inj₁ (nb , e) = inj₁ (nb-cons (λ ()) nb , e)
... | inj₂ (r₁ , b , r₂ , eq , nb) = inj₂ ((k , end) ∷ r₁ , b , r₂ , cong ((k , end) ∷_) eq , nb)
cnt-last c ((k , skip) ∷ rs) with cnt-last c rs
... | inj₁ (nb , e) = inj₁ (nb-cons (λ ()) nb , e)
... | inj₂ (r₁ , b , r₂ , eq , nb) = inj₂ ((k , skip) ∷ r₁ , b , r₂ , cong ((k , skip) ∷_) eq , nb)
cnt-last c ((k , pin r) ∷ rs) with cnt-last c rs
... | inj₁ (nb , e) = inj₁ (nb-cons (λ ()) nb , e)
... | inj₂ (r₁ , b , r₂ , eq , nb) = inj₂ ((k , pin r) ∷ r₁ , b , r₂ , cong ((k , pin r) ∷_) eq , nb)

-- At a zero count the scan holds no route.
zero-tot : ∀ {B} op rx → proj₂ (from r₀ (outRows {B} op init rx)) ≡ 0 → tot (proj₁ (past op init rx)) ≡ 0
zero-tot op rx z = n≤0⇒n≡0 (≤-trans (inv-tot (inv-past op rx)) (≤-reflexive z))

------------------------------------------------------------------------
-- What the source promises

record CombIn {B : Set} (D : Pos → Set) (op : FlatOp) (M : EmissionSet (Maybe (Input B))) (cs : List Pos) : Set where
  field
    named  : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark begin) n)))) → n ≡ nameOf q
    early  : ∀ {q b a n} → M q (out (just (inj₁ (b , instEmit (value a) n)))) → Early q
    ends   : ∀ {q} → M q end → Early q
    late   : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark over) n)))) → Valued (rootOf q) × opos (rootOf q) ⊑ q
    done   : ∀ {q b n} → M q (out (just (inj₁ (b , instEmit (mark completed) n)))) → Early q
    runs   : ∀ {rx} → Met M rx → Upto D rx → RunHeld cs (outRows op init rx)

