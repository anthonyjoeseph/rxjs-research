# Agda traps

Traps **inside the language**; build and tooling traps live in
[docs/agda-build.md](docs/agda-build.md). Each cost real time at least once, and most share a shape:
**Agda reports them against the WRONG thing.** Read the entry before reasoning from the error.

## Trap style guide

- bad agda code example, in markdown
- good agda code example
- sentence fragment explaining the advantage to the 'good' version

The bad/good examples should be as brief as possible, under 7 lines if possible.
Expressiveness is much better than formal correctness — make heavy use of pseudocode
conventions.

Read thru all examples before adding a new one — make sure you're not adding anything
redundant. Always better to augment an existing example, or, best of all, leave everything
as-is.

---

## Names

### A binder collides with something in scope

```agda
f (acc hs) = …        -- "hs is not a constructor of _≤_"  (hs is a constructor somewhere)
g (consᵗ a as) = …    -- NoParseForLHS, "Operators used: None"  (`as` is a mixfix name part)
```
```agda
f (acc hs′) = …       -- after `grep 'hs :'`
g (consᵗ a xs) = …
```
Your variable stays a variable. "X is not a constructor of T" → grep `X :`; an LHS that
won't parse with every constructor in scope → suspect the binders, rename one letter.

### A `variable` block generalises in declaration order

```agda
variable n : ℕ ; Γ : Ctx n
lemma : P Γ → Q n      -- "Γ.n != n", or an out-of-scope variable in a well-formed type
```
```agda
lemma : ∀ {n} {Γ : Ctx n} → P Γ → Q n
```
One name per number, binders in the order you wrote — use `variable` only for
single-binder signatures.

### Inside `abstract`, every `where` binding needs a signature

```agda
abstract
  S-lemma = … step … where step = …    -- MissingTypeSignatureForOpaque + a desugared dump
```
```agda
abstract
  S-lemma = … step … where step : T ; step = …
```
Agda never infers an abstract type; the dump is Agda's own rendering, not mangled source.

## Unsolved metas — an implicit nothing in the term determines

```agda
… ∧-true _ _ …             -- the goal reduced its own ∧ away
… +-monoˡ-≤ (s≤s z≤n) …     -- z≤n's implicit; and implicits under _+_ (≤-refl won't invert _+_)
f = all (λ v → P v) vs       -- P's implicit {e}: a fresh meta per element
… hopDᵉ (inputᶜ i) …        -- inputᶜ's Γ appears only in its RESULT type
… T (p k x) … root …        -- T forgets k; root : Path Γ lo t t leaves lo free
… scan-st (evalTm s) …      -- existential index: no error, Agda normalises the conclusion looking for it
… lv-of lk …                 -- LinkedOn unfolds to a ∀: its indices are never read back off lk
```
```agda
… ∧-true b c …
… +-monoˡ-≤ (s≤s (z≤n {k})) …
f {e = e} = all (λ v → P {e = e} v) vs
… hopDᵉ (inputᶜ {Γ = Γ} i) …
… f {lo = 1} … root …       -- census every application with one grep; pin them together
… scan-st {A = A} (evalTm s) …
… lv-of {Ψ = maps env} {y = p} {y* = p*} lk …
```
The meta closes over a variable instead of asking the unifier. When a meta is blamed on an
application whose arguments look determined, look for an argument whose type variable
appears in its result only. A meta with no error and only a growing heap is the
existential-index case: 18 s pinned against 14 GB unpinned.

## Cost — the checker runs what it unfolds

`make time-check` fails a definition over budget by name ([time-check.md](time-check.md)).
A slow check is charged to the definition that TRIGGERS the unfolding, not the large one.
Cap the heap (`agda +RTS -M4G -RTS`) so it fails fast, and profile
(`make bg T=agda F=… AGDA_PROFILE="--profile=definitions"`) before rewriting anything.
**Profile the bisection's green prefix first:** a cap below the module's own
baseline peak (imports, `Miscellaneous`) exhausts on whatever definition comes
next, and the bisection names an innocent one. Measured: a connect module's
prefix peaked near 6 GB; capped at 6 GB, a cheap lemma read as the culprit.

### A `with` normalises its head and pays for its context

```agda
f c with agrees c                 -- runs evaluate↓ symbolically: OOM, no error
g x with lemma x                  -- only destructures a Σ / splits a ⊎: pays for the whole context
... | (r , d) = …
```
```agda
f c = helper (agrees c)           -- or a non-dependent eliminator, scrutinee FIRST
g x = let (r , d) = lemma x in …  -- refl / Dec / indexed constructor: match in a small helper
```
Nothing gets abstracted over the context, so nothing gets normalised.
The context counts everything a module's parameters bring in: inside a
module applied to a record of lanes, a `with tab-func … | refl` on two
rows abstracts over every lane's `Out`. Measured: `o-func` past 17 min,
`mg-o-func` heap exhausted → each under a minute as `inj (tab-func …)`.

```agda
[ (λ x → … proj₁ x …) , (λ y → …) ]′ (anat r)   -- arms checked before the scrutinee types them
let (a , b) = E₁ ; (c , d) = E₂ a ; … in …       -- each projection re-elaborates the chain above it
mk⇔ (λ le lt → le (g x′ x lt)) (λ …)              -- implicits of g solved from the lambda: same hang
```
```agda
case anat r of [ (λ x → …) , (λ y → …) ]′        -- or a local eliminator taking the row first
E₁ |>′ λ (a , b) → …                             -- one let per value, never a chain
mk⇔ to from where to : k ≼ k′ → …                 -- signed arms, g's implicits given
```
Measured: the first, 10–20 s per arm pair, and 75 s → 2 s for one pair inside a
tuple handed to a continuation; the second, 12 s → past 20 min; the third,
past 19 min → under a second, two lemmas of one merge module.

```agda
all* l* lt* with end← N xo l*          -- … | c , l , refl: c* in the goal, past 10 min
XO*.run cr* (B.each-row xo) (end→ N xo l) (Equivalence.to …) …   -- constructor's implicits from its args
```
```agda
all* l* = from-end (end← N xo l*)      -- from-end (c , l , eq) = … subst … eq …
XO*.run {N} {q₁*} … cr* x1 r1 r2 …     -- every implicit given, every argument a signed where-binding
```
Measured: each past 10 min → under a second, the run chain of an exhaust joiner.
A module-applied data type's constructor takes the module's own parameter
HIDDEN (`XO*.run {N}`), though its type takes it explicit (`XO*.Cur N`).

```agda
f N xo y with Corr.row→ (lane-corr (RC N xo)) y tt   -- L* an elaborated table: runs it
g x x′ with tab-func n eachS … x x′                   -- … | refl: the same, over an `each`
h N y with done*? N l                                 -- goal names the elaborated merge
```
```agda
f N xo y = corr-end (lane-corr (RC N xo)) y           -- the split in a generic lemma
g x x′ = out-inj (tab-func n eachS … x x′)            -- an injectivity, no match
h N y = dec (done*? N l) (λ d → …) (λ nd → …)         -- split the join by clause, sums passed on
```
Measured: one module past 10 min at 13 GB → 30 s, no other change.
Again for a pin case, `with if-t→ eq pu` then `with tab-func … | refl`: past
20 min at 12 GB → under a second as two local helpers, the `Row` an argument,
the equation passed to `subst`.

```agda
c sb y = let (x , z , lt) = ended sb y in x , in-lane sb z , lt   -- in-lane's hidden place := proj₁ (ended …)
```
```agda
c sb y = by (ended sb y) where by (x , z , lt) = x , in-lane sb {x} {closed a} z , lt
```
Measured: past 40 s → under a second; a row of a program's meaning passed on
with its place left to be solved unfolds the meaning on both sides.

A small helper is not enough when its OWN patterns name the big term:
```agda
h (just (valAt q′ a′ r)) hq … (here refl) with hq refl    -- R := valRec …: heap exhausted
k P with bounded-entries …                                 -- a with-built package, whnf'd
```
```agda
h (just v) hq … (here eq) = trans (cong LaneRec.st eq) … , … (ValAt.row v) …   -- project, never match
k′ (o , G , _ , eG , _) = …        -- a helper takes the package; its listing stays a variable
```
Measured: each heap exhausted at 6 GB → the module in 36 s.

### A parameter whose type opens hidden is wrapped at every pass

```agda
core : ∀ … (ρι : Ren Γ Δ) … → Same (R ρι …) (R′ ρι …) N y      -- Ren Γ Δ = ∀ {X} → …
flat = over … (core … ρι …)            -- its type now says R (λ {X} → ρι {X}) …, the goal R ρι …
```
```agda
module Core … (ρι : Ren Γ Δ) … where   -- a module application passes the parameter as it is
flat = over … K.core where module K = Core … ρι …
```
The two types differ only by η, but the syntactic shortcut fails, so the
records under them are compared in full. `--show-implicit` on a wrong goal
shows the wrapping. Where the wrapped value comes from a hypothesis no module
can restate, state NO type on the definition holding it, and read its fields.
Measured: 13 s, 30 s and 15 s → 1.5 s, under a second and 5 s, the coherence
of a flatMap, a connect and a defer under two environments.

### A deep `with` charges every term in its branches

```agda
f … with a … | b … | c …
... | x | y | refl = <long body>       -- occurs-check against the whole with-context
```
```agda
f-at : ∀ x y … → …                     -- top-level, declared BEFORE f; plain variables
f-at x y … = <long body>
f … with a … | b … | c …
... | x | y | refl = f-at x y …        -- a `where` under the branch keeps the context
```
Profile names `Typing.OccursCheck`, not the `with`. Clause binders in the signature's
order; implicits the unifier can't invert, passed at the call.

```agda
… with ∈-∃++ i
... | u , v , refl = … where absurd : … ; absurd refl ()   -- 12–17 s for two trivial clauses
quiet with outRows … tl in eq                              -- abstracts a big normal form out of the goal
```
```agda
… = split (∈-∃++ i) where split (u , v , eq) = … subst … eq …   -- equation kept abstract
absurd : … ; absurd refl ()        -- generic, at module level: free
quiet = none _ refl ; none : ∀ ys → outRows … tl ≡ ys → ys ≡ []   -- match the free ys
```
Measured: one module 130 s → 91 s; ten listed definitions under budget.

### A transparent definition unfolds into its consumers

```agda
tbl = record { …many fields… }             -- unfolded at every conversion that meets it
row : enter (capprox N n o env) p q e      -- whnf'd for implicit insertion: runs the denotation
d = let … in …                             -- unfolds into every consumer's `with`
```
```agda
opaque
  tbl = record { … }                       -- own lemmas `unfolding tbl`
  Row o p q e = enter (capprox N n o env) p q e  -- step lemmas once, over a variable program
```
Opaque names compare by argument, so two spellings of one program meet cheaply; a
consumer that only passes the value on never notices.

```agda
lane-eq nothing = refl   -- ev m (laneˢ x) ρ ≡ Op.takeWhile … MM: whnf's both into Den lambdas
f nothing … = core nothing … r   -- per-m clause: `ev` reduces, every argument unfolds
```
```agda
ev-tw nothing i p T ρ = refl                      -- one per former, the subtree a variable
lane-eq m = trans (ev-tw m … MMo ρ) (cong … (mm-eq m))   -- mismatch meets once, at the leaves
f m … = f-at m (h₁-eq m P) …   -- m abstract; f-at m refl … = core m …
```
`Den` is a function type: a whole-program `refl` between spellings unfolds every operator.
With `m` a variable `ev m` is stuck, so conversion compares arguments.

```agda
lx = lane-x … (R.adm (valRec N v)) …     -- projection → valRec's where-proof → unfolds, both sides
x : Same CT.rel′ …                       -- consumer says `flat-core … op`: two records unfold
field lane≡ : lane ≡ to-lane … (Ls …)    -- over the record's own variables: heap exhausted
```
```agda
valAd N x = …   -- the record's facts named at module level; valRec builds from them
lx = lane-x … (P.valAd N x) …            -- the same name on both sides: compared by argument
x : Same (flat-core … op) …              -- the consumer's spelling
```
Measured: `lx` 22 s → under 2 s; the `flat-core` spelling took the concat case from 15 s to under 2 s.

```agda
order : RestAt Ψ ρ p p* (JR.RestBy.R … J H)   -- stated outside: meets rest's own R, both records whnf
order = JR.RestBy.rest … J H                  -- generic J: 127 s; the concrete joiner: heap exhausted
```
```agda
record Joined op Sp where field rel : Rel Sp … ; rest : RestAt … rel
joined = record { rel = R ; rest = rest }      -- paired inside RestBy, where they share one name
merge-joined : JR.Joined (mergeᶠ nothing) Sp   -- the consumer compares the operator only
```
Measured: `merge-joined` 74 ms. A type left as `_` is as cheap and shows the stated one is the cost.

```agda
merge-joined … = JR.RestBy.joined … mergeJ (Over.mergeH …)   -- concrete hangs as RestBy's argument: heap exhausted
```
```agda
merge-by … H = JR.RestBy.joined … mergeJ H     -- over a variable hangs: 0.5 s
merge-joined … = merge-by … (Over.mergeH …)     -- 0.2 s
```
```agda
root-is N xo x bu with cc-root N xo               -- goal holds a concrete seat's `RS N xo`: heap exhausted
root-is N xo x bu = root-at N {ls = rt-ls N xo} x (rt-x N xo) (rt-eq N xo) bu   -- root-at over an abstract w, matched refl: 3.7 s
```
```agda
data Chain N : ∀ {q a} → oM N q (out a) → Set where      -- constructors name RS N xo, RCc N xo: heap exhausted
  behind : … → RS N xo′ ≺ LaneRec.seat (RCc N xo) → … → Chain N xo
subst (p ≺_) … (≺-trans {p} {RS N xo′} {c ⊕ [ ix 1 ]} …)  -- RS N xo against c ⊕ [ ix 1 ] by conversion: same
```
```agda
module ChainOf N (seat Rs : ∀ {q a} → oM N q (out a) → Pos) … where data Chain …   -- seats abstract
st-at : ∀ {N} (R : LaneRec N) {c} → LaneRec.seat R ≡ c → LaneRec.st R ≡ c ⊕ [ ix 1 ] ; st-at R refl = refl
subst (p ≺_) (sym (st-at (RCc N xo) refl)) …          -- the spellings meet as an equation: 0.7 s
```

```agda
peel r = … (conn-out s F p (conn-out s′ F′ p′ r))   -- s, F re-elaborated in the term: whole program unfolds
peel r = … (share-id K n (x k) b ρ P r)            -- even a generic identity over the same program
```
```agda
peel (Connecting.body (Connecting.body r , _) , _) = …   -- indices come from r's own reduct
```
Measured: `peel` 22 s → 3 s; the identity alone cost 12 s.

```agda
module MCo = MergeCorr args          -- a second application of Flat: its own copy of ρ*c
rel′ = record { corr = MCo.mg-corr ; func* = core-func … }   -- copy meets copy: both whnf
sh-tab N = hotOf (proj₁ (listC-ok … shared …))               -- … down to the share's listing
```
```agda
opaque
  sh-tab N = …                       -- copies reduce to one stuck name, compared by argument
```
Every listing an environment holds, opaque. Restating at one module, `INLINE`, a shared
application: no help. Measured: `rel′` 15.7 s → 0.2 s, `merge-core` 16.9 s → 0.5 s.

```agda
lane-gen (λ k → shareˢ (x k) …) part-in   -- generic in g, cheap alone; at the λ: 52 s
merge-v … (backR K n M (λ k → shareˢ …) …)  -- capprox meets capprox: both whnf'd into Den
```
```agda
opaque  Sh′ k = shareˢ (x k) … ; M-eq : M ≡ flatMap … Sh′ …   -- equal at `Obs`, by name
lane-gen Sh′ part-in ; backR K n M Sh′ … M-eq …
opaque unfolding Sh′ ; sh-in k P … (Connecting.body … r …) = …  -- match the rows, never convert
```
`capprox` only ever meets its own spelling; where the share's rows are needed, match
them under `unfolding` (a `subst` or a wrapper converting the type: 6–12 s).
Measured: `lane-at` 42 s, `ended-fail` 43 s → under 2 s each.

```agda
p≡ = pin≡ (tab-func … y* (subst (… TR (LT (RC N xo)) …) … (lane-pin-row (RC N xo) yr)))  -- RC = valRec
field left-pin* : … TR (ETab (RC′ N xo) N) l e′ …   -- instantiated at mergeSeat: same
```
```agda
fc = λ F lt → RL′.pin-fair (RC N xo) N F … lt   -- the fact proven once over an abstract record
field left-pin* : … RT* N xo l e′ …              -- the seating's own spelling of the row
```
Two spellings of a concrete lane record's table meet only by unfolding the lane: heap
exhausted at 12 GB, both times. Take the fact from a lemma over an abstract record.

### A module applied to many arguments pays in the dead-code walk

```agda
module Seated (Lns : …) (RC′ : …) (RT : …) … (hand-above : …) where …   -- 31 parameters
open Seated Lns RC (λ N _ → LM …) … (λ N xo y ()) public                  -- 600 s, no definition charged
```
```agda
record Seating : Set₂ where no-eta-equality ; field Seats : … ; RC′ : … ; …
module Seated (Sg : Seating) where open Seating Sg
mergeSeat : Seating ; mergeSeat = record { Seats = Lns ; … }
open Seated mergeSeat public                                               -- the application passes one name
```
The cost is `DeadCode.DeadCodeReachable` (`--profile=internal`), billed to no definition,
so `--profile=definitions` shows only "Miscellaneous". Not the copies' export: dropping
`public` changed nothing. `--save-metas`: no help. Measured: MergeCorr 687 s → 82 s.

The same bundling pays where MANY modules share the arguments: each definition's type holds
the telescope, and each `open` of a sibling copies it again. Telling sign: every definition
costs about the same second, and typing is a third of `--profile=internal`.
```agda
module CombLanes (m : …) (ρ : …) … (H₁ : Held (…) …) … (ep₃ : …) where     -- 23 parameters, in 34 modules
  open CombSrc m ρ op f s env … ok₃ ep₃
```
```agda
module CombLanes (Φ : FlatCtx) where                                       -- a record, no-eta-equality
  open FlatCtx Φ ; open CombSrc Φ
```
Measured: HeldSrc 168 s → 49 s, HeldLaneRoutes 172 s → 41 s, no proof changed. The arguments
of an application inside such a module are copied as well: name each, with its type, and pass
the names (HeldSrc 112 s → 71 s of those). `make copies-check` fires on the repeated telescope.

Few arguments do not save a BIG module: an application copies every definition in it,
nested applications included, so applying a joiner's whole table module to read one name
exhausted the heap.
```agda
module TS = Switching n f s ρ … ad ad*                 -- 13 min, then heap exhausted
flat-joined switchᶠ = TS.switch-joined
```
```agda
flat-joined switchᶠ = Switching.switch-joined n f s ρ … ad ad*   -- no copy; module 30 s
```
Reach a member as `M.x args`; apply `M` only where most of it is used. The cost adds up
per applied module: a sixty-line leaves module applying four seated-joiner modules
exhausted the heap; reaching every name in full, it checks in 30 s.

The same holds for a submodule, and through every `public` re-export: applying the top of a
re-exporting tower copies the tower, once per consumer, before anything is proved.
```agda
module JG = JoinGen args ; module MCo = MergeOrd args      -- five of these, empty body: 8.8 GB
module G = JG.GenBase Os … ; open MCo.Joiners Os …
```
```agda
module G = JoinGen.GenBase args Os …                       -- only GenBase is copied
open MergeCorr.Joiners args Os … using (…)                 -- from the module that DEFINES it
```

A submodule taken through an applied ALIAS is far dearer than the same one named in full.
```agda
module MJs = MergeCorr.Joiners args ; module MJn = MJs.Joins J    -- over 9 min, never finished
```
```agda
module MJn = MergeCorr.Joiners.Joins args J                       -- the whole module: 158 s
```
`make copies-check` fires on both shapes.

A parameter typed by a module's own record, then opened by the copy that `open M args`
makes, has every field's type compared between the two.
```agda
module HangBy … (J : Joiner …) (H : JoinHang.Base.Hangs args J) where    -- over 180 s, never finished
  open JoinHang.Base args J ; open Hangs H
```
```agda
module HangBy … (J : Joiner …) where                                     -- the whole module: 47 s
  open JoinHang.Base args J
  module _ (H : Hangs) where
    open Hangs H
```
`make copies-check` fires on it (`FOREIGN`).

A member applied to its module's arguments in full, under a STATED type, has its result
compared before those arguments are read: each is an unknown, and the unifier unfolds the
member's type to find them.
```agda
j : ∀ N → BCorrX (φ′ N) … ; j N = HangBy.mg-bcorrX args N …    -- over 30 min, never finished
```
```agda
by = HangBy.mg-bcorrX args                                     -- no type stated: arguments first
j : ∀ N → BCorrX (φ′ N) … ; j N = by N …                       -- 0.06 s
```

A `with` under a long module telescope abstracts over all of it: a two-line lemma never ended.
```agda
lane-at xo xo′ refl y′ ly′ with out-inj (RO.func xo′ xo) ; ... | refl = y′ , ly′
```
```agda
lane-at {q} {k = k} xo xo′ refl y′ ly′ = subst (λ v → Σ (LM v …) λ _ → …) (out-inj (RO.func xo′ xo)) (y′ , ly′)
```

A big Σ-type two copies of a module name is compared by CONTENTS once the copies' heads
differ; as a record it is compared by name, and one line went from never finishing to 0.4 s.
`make copies-check` fires on it (`PRODUCT`).
```agda
OX : ℕ → Pos → Pos → Set₁ ; OX N z z* = OFair N z z* × EnvCut … × BdFair …
```
```agda
record OX (N : ℕ) (z z* : Pos) : Set₁ where no-eta-equality ; pattern ; constructor mkOX ; field …
```
A VALUE of a record type has the same trap: written `record { … }` it unfolds, and two
copies' proofs are compared field by field. By copatterns, in a `no-eta-equality` record,
it stays a name. Telling sign: `λ J → J` from the copy's type to the original's never ends.
```agda
mergeSeat = record { Seats = Lns ; … }
```
```agda
Seating.Seats mergeSeat = Lns ; …
```
A FIELD whose type reads a deep record costs seconds even at `λ x → x`, and each field pays
again. State it as a definition of its own type and put the name in the record: 22 s to none.
```agda
read = record { φ-at = λ _ _ → refl ; late⇒ = λ x → x ; … }                -- 4.5 s a field
```
```agda
φ-read : ∀ N k → Rel.φ RR N k ≡ … ; φ-read _ _ = refl ; read = record { φ-at = φ-read ; … }
```
A record of facts ABOUT concrete records has every field's type compared through them. Build
it once where they are variables, and apply that.
```agda
rests : Rests ccSeat ccJ ccOrd hold hangs ; rests = record { seat-fair = … cc-chain … ; … }  -- never finished
```
```agda
module Chaining (Sg : Seating) (J : Joiner Sg) (SO : …) … where rests : Chains Sg → Rests Sg J SO …
rests = Chaining.rests … ccSeat ccJ ccOrd hold hangs cc-chain                                 -- 9 s
```
The same holds of a `record` DECLARED at concrete records: its positivity walk reads through
them. Declare it at top level over variables.

An ARGUMENT whose type names a copy's function is compared the same way. State it where that
function is a variable, or apply only the member needed, not its module.
```agda
off→ : (val q′ ≺ MV.φ′ N c) → … ; module SD = DoneBy args off→           -- never finished
```
```agda
off→ : ∀ {m} → (val q′ ≺ m) → … ; module SD = DoneBy args (λ N → off→ N)  -- 0.1 s
```

A tuple's part met once as `proj₁ en` and once as its `where` name differs in spelling, so
everything built from it is unfolded and compared. Take the parts as a lemma's variables.
```agda
waited N k₀ = … nth′ , (… , tc) where nth′ = proj₁ (proj₂ en) ; tc = … nth′ …   -- never finished
```
```agda
waited-of N nth′ sts′ y l = … ; waited N k₀ = go (sched-end N k₀) where go (… , nth′ , sts′ , …) = waited-of …
```
Measured: ConcatPair, heap exhausted at 12 GB → 4 GB and 81 s, no proof changed.

### An unsigned `where` tuple guesses its Σ family

```agda
… (b o) …   where o = (e , y , un , nl)   -- y : TR (Cut … q′) k e, b wants TR (LaneRec.tab R)
                                          -- family inferred from y, then met against the record's: heap exhausted
```
```agda
where o : Own (TR (LaneRec.tab R)) (Rel.Late RL N) k ; o = e , y , un , nl
```
The signature checks each component against the consumer's spelling; nothing is re-guessed.
Measured: past 12 GB → the whole module in 47 s. `make copies-check` fires on it (`TUPLE`).

### Re-spelling a renaming argument

```agda
f : … elab ρ (flatMap op f s) …           -- ρ : ∀ {X} → X ∈ Γ → X ∈ Δ
f = conn⁴ … (elab ρ (flatMap op f s)) …   -- ρ arrives eta-expanded: no syntactic match,
                                         -- conversion unfolds the elaboration and denotation
ρ⁴ i = there (there (there (there (ρ i))))   -- upstream wrote the λ inline: every lemma at ρ⁴
```
```agda
f = conn⁴ … (elab _ (flatMap op f s)) …   -- or leave it to refl; ρ comes from the goal
lemma (λ i → there (there (there (there (ρ i))))) …   -- the upstream module's spelling, verbatim
```
```agda
T  = bd n o ρ uρ (dbd D) q          -- D a definition: stored as λ {X} → dbd D {X}
lemma : ∀ D → … bd n o ρ uρ (dbd D) q   -- D a variable: substituted, stays dbd D
x : T ; x = lemma D …                -- unequal spellings: bd unfolds over the whole tree
f = lemma {Γ = IE A ∷ ⊤ ∷ Δ} …       -- a spelled context mismatches the tree's own too
```
```agda
x : enter (Op.flatMap op (λ a → capprox K n (laneˢ …) ρ) O) …   -- branch function re-spelled
x = tr-in … (core op) …                -- capprox unfolds the whole denotation to compare
```
```agda
tbd n o uρ D q = bd n o _ uρ (dbd D) q  -- every table states its hangs through the variable
f = lemma n {o = body op} refl …        -- contexts and subtrees read off the goal's term
lemma : o ≡ flatMap op g s → … capprox K n (g a) ρ …  -- branches bound by the refl, never spelled
```
Unification copies the goal's spelling; nothing unfolds. `opaque` and `NOT_PROJECTION_LIKE` don't help.
Measured: a named renaming against the inline one, 25 s → 3 s for a single consumer; one hangs
boundary, 757 s → 7 s; a re-spelled branch function, 34 s → 0.15 s.

A fact about a module's record, handed back to a lemma of that module applied in full, meets
the renaming both ways: `Put (lane (RC ρ …))` against `Put (lane (RC (λ {X} → ρ {X}) …))`.
```agda
hang N xo P = M.hang-before n f s ρ … ρι … N xo (inj₂ P)    -- P : Put (lane (RC N xo)); never finished
```
```agda
hang-before N xo y (inj₂ P) … = … Rest.put-ahead (rest (lane (RC N xo))) … P  -- proven where it is used
```
`_` for the renaming, an equation `R ≡ RC N xo` and `opaque` on the type don't help.

### A big closed numeral meets a variable

```agda
U = 10^44 ; … 1 + U … (with j free)      -- falls off GMP, peels U one suc at a time
```
```agda
step : ∀ a b → … a … b …                 -- state over variables, apply at the obligation's spellings
… step U j …                              -- pass implicits explicitly; proj₁/proj₂, not `with`
```
Keeps the numeral away from the variable; shrinking it doesn't help, the peel is linear.

## Arithmetic

### `_+_`, `_*_` and `≤ᵇ` match on the LEFT

```agda
∀ j → P (k + j)         -- k-deep suc-tower; under _*_ a degree-d subject costs (k+1)^d
solve … (V + 3) …
rewrite *-identityʳ     -- suc sz * 1 = suc (sz * 1): the inner product is untouched
bad : T (not (suc m ≤ᵇ n))  -- won't reduce as written
```
```agda
∀ j → P (j + k)         -- stuck, neutral; spend k ≤ S with subst over m∸n+n≡m
solve … (3 + V) …
rewrite *-identityʳ | *-identityʳ
ok : T (not (m <ᵇ n))   -- what it unfolds to; drop a cons via ≤ᵇ⇒≤ / ≤-trans / ≤⇒≤ᵇ
```
Spell terms the way the left-matching clauses actually leave them.

## `with` and carried premises

```agda
f h with lookupNode nid (nodes st)    -- h : P (lookupNode …): rewritten to P <pattern>, reduced
... | c = callee h                    -- UnequalTerms at the argument
```
```agda
f h with lookupNode nid (nodes st) in eq
... | c = callee (subst (λ z → P z ≡ true) (sym eq) h)  -- bare eq the other way round
```
`in` names the scrutinee without a pattern position. Better still, let the proof and the
lookup share ONE `with`, so refining one refines the other and no equation is needed.

```agda
g x with …                         -- goal mentions `h y`, h y = if b then u else v
... | _ rewrite h-eq = …           -- "did not apply": the goal already shows the if
... | _ = lemma _ _                -- implicits won't infer from the unfolded if
```
```agda
... | _ = trans (lemma {y = y}) …  -- trans with the equation; implicits explicit
```
Works on the unfolded goal Agda actually holds, not the folded one you wrote.

## Termination

### Bisect on a subset of the block

```agda
mutual a … ; b … ; c … ; d … ; e …     -- one error naming every member
```
```agda
mutual a … ; b …  ;  postulate c d e   -- then route one call edge at a time to a postulated copy
```
Only the loops among the survivors are left to check, and that is much faster.

### A `with`, an alias or an as-pattern rebuilds what was matched

```agda
f (acc rs) with b … | _ = f (acc rs)   -- with-function gets the FIELD rs: unrelated, not equal
g (suc (suc j)) = … g j′ where j′ = j  -- where-bound alias of the pattern
h aU@(acc fU) … = h aU …               -- as-pattern handed back is rebuilt
```
```agda
f (acc rs) = f′ (decide b) (acc rs)    -- decide outside the cycle: let for Σ, eliminator for Bool
g (suc (suc j)) = … g j …              -- inline it
h (acc fU) … = go … where go = …       -- one nested where-level per lexicographic component
```
The recursive call receives the argument that was matched, so it is visibly smaller. The
error names every call, and reads as a bad measure rather than a pattern problem.

### A lambda strips a copattern's guard; a `with` keeps it

```agda
fold … = [ (λ x → succ x) , … ]′ d     -- successor is an ARGUMENT of [_,_]′: unguarded
```
```agda
fold … with d
... | inj₁ x = succ x                   -- head of a with-branch, under a constructor: guarded
```
The successor sits under the copattern it answers. This pulls opposite to the previous
entry: drop `with` where an `acc` is matched, keep it where a guarded successor is built.

## Instances

### An instance typed by a projection answers goals it should not

```agda
instance o = rc-ok N xo        -- o : OkAt (LaneRec.Sl (RC N xo)) N
… Rel.corr (lane R′) N …       -- any OkAt _ N goal: o is a candidate, ambiguity or the wrong lane
```
```agda
… Rel.corr (lane (RC N xo)) N ⦃ rc-ok N xo ⦄ …
```
The candidate's family is a stuck projection, so it unifies with every lane's; passing it at
the call names the lane.

## Runtime — a pattern `let` runs its right-hand side per component

`make time-lets` fails a pattern `let` in a module the compiled binaries import.

```agda
let (r , d) = eval … in b      -- b[proj₁ E, proj₁ (proj₂ E)]: E evaluated per use, compounding
let x = E in … x … x …          -- same
```
```agda
E |>′ λ (r , d) → b            -- runtime modules; definitionally equal; write implicit lambdas out
fold … with E … | (r , d) = b   -- in a fold copattern building the successor (keeps the guard)
fold (acc rs) … = helper E (acc rs)  -- …and if it also re-applies acc rs: helper in the mutual block
```
E is passed as one argument, so it is evaluated once. Nothing reports this but the clock.
