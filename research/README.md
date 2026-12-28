# Simplification research

Research only; nothing here is wired to `Main` or checked by the gate.
Scratch modules are named `scratch.*`: to typecheck one, link
`research/scratch` into `agda-impl/scratch`.

## 1. A simpler elaboration

**Within today's statement: no.** Three facts force the route protocol.

- A path from the firing cold to the top can be cut mid-cascade
  (`takeWhile`, a switch), so the `over` that would end the instant is
  dropped. Something must say `stop` in its place.
- `connect` multicasts. A cut on one reader's path ends that path only,
  so the batcher must count paths, and a late reader must report the
  paths it joins.
- A completion is not an emit, and it continues the instant: a bounded
  merge subscribes its queued lane when a lane ends. So the flatMap has
  to reconstruct what the real flatMap did at a lane's end.

Alternatives tried on paper and rejected: lanes that are never cut
(a synchronous infinite lane under a `take` would hang where plain rxjs
terminates); each stream stopping its own routes at completion (races
the queued lane's burst: two batches in one instant); one hoisted
timer or a side channel (colds are per lane; `Obs` has no former that
writes to a subject).

**With a restated spec: yes, by a lot.** `scratch/LazyElab.agda` is an
elaboration whose batcher releases a batch when the *next* instant
begins or the run completes. It has `begin` and nothing else: no
`over`, no `stop`, no route counts, no lane frame, no flatMap scan, no
trackers. About 110 lines against 450.

The cost is the statement: a batch no longer leaves inside its own
instant. Its values, order and grouping are unchanged; it is delivered
late, and the last batch of a run that never completes is never
delivered. That is a change to the batchSimultaneous spec.

## 2. Deriving `Held` from the relation

**No.** They say different things about different rows.

- `Corr`/`Rel` relate values, positions and instants. `shown←` covers
  value and end rows only; `place` locates a row by instant.
- `Held` counts marks along a run: every instant named, every route
  ended once, none ended early or late.

No field of one implies a field of the other. What the two legs do
share is the row-by-row description of each elaborated operator, which
each leg proves in its own vocabulary. Under the lazy elaboration of
question 1, `Held` shrinks to roughly "each instant's first row at the
top is its begin".

## 3. Stating the relation on the emission set

**Not constructively.** Already recorded as dead routes in
`simultaneous/RootErasure.agda` and `simultaneous/Approximants.agda`.

- An emission set is truncated: a row exists only past finitely many
  earlier rows. An open subterm cannot decide that.
- So an image exists constructively only where the environment is
  listed, which is a closed program's finite cut.
- A double-negated image cannot be made positive at the root: matching
  values is undecidable at an arbitrary value type, and the search is
  unbounded.

The cuts are the constructive content. Removing them needs a classical
axiom, or a narrower statement (for example, value types with decidable
equality).

### Dropping the tables

Measured. Almost every module already reads a table through the
denotation's own operators: `simultaneous.ListTR` says each former's
listing holds the operator's rows over its parts' (`MapT`, `ScanT`,
`JoinT`), and the proofs start from there. So the listing is no third
copy of the operators for them. What reasoned about raw lists was two
modules, 903 lines, proving where a listed row and a listed pin lie.

**Landed**: `simultaneous/PastRows.agda` proves both on the denotation,
in one induction of about 200 lines, and reads them back through
`listC-exact`. Any listed environment has a denotation, each hot the
emission set of its rows, so nothing is lost in scope.

What keeps the tables is finiteness: a table decides whether a row is
there and covers the rows before a position, which an emission set does
not. That is needed wherever a proof branches on a row.

## 4. `Rel`'s fields

**Landed**, in `simultaneous/TableCorr.agda`: `Rel` has 10 fields, from
27.

- A `Side` holds one table's own facts: at most one event a position,
  no row under another, pins in range, rows past the subscription, rows
  within the boundaries. `Rel` has one per table, `side` and `side*`.
- `TableSide.tab-side` proves a `Side` for any program, so no builder
  proves these facts itself.
- `Rel` is indexed by the two boundary families. `Out` names the
  programs' own there, so nothing pins them separately.
- What holds across cuts is one field, `stable`: a deeper cut's row whose
  image is settled is the shallower cut's, imaged alike. That the plain
  side settles with it follows from one cut's boundaries (`rel-pull`),
  so no builder proves it. An operator that only rewrites values gets
  its `stable` from its child's (`stable-over`).
- The row lists (`bk`, `in-bk`, `pb-few`) are gone: the one reader uses
  the cut's own rows.

**Indexing by the program does not fit every layer.** A flatMap's middle
layers relate cuts that are no program's listing: the plain flatMap less
its source's pins, against the join core's elaboration. Such a layer has
boundaries but no program to name.

## 5. A cut with one frontier

**One program: already so.** A cut's boundaries carry a tag
(`simultaneous.Horizon.Tag`): `free`, or `held q` for a hang inside the
subscribe burst of the connect at `q`. That is a main frontier and one
frontier per connect's burst. An ordinary row is settled before every
boundary; a pin of `q`, once `q` is, before those `q` holds
(`Cuts.Bounded.fwd`, `fwd-pin`). `TreeBounded.tree-bounded` proves it of
every program.

**Two programs: `scratch/Together.agda`**, checked. Today the plain
program's boundaries are matched to the elaboration's one by one
(`HorizonCorr.Inter.BCorr`). The scratch asks whether the fact read off
that matching, a row and its image clear together, passes through a
former with no matching.

- **A take: yes.** A take drops a boundary only where it drops every row
  past it, so nothing compares a failing value with a boundary across
  the two sides. Against `simultaneous/TakePair.agda`.
- **A connect: not alone.** A body's row must lie before the source's
  boundaries on both sides alike, and a source's row before the body's.
  Neither child's fact says so: each speaks of its own rows. The same
  holds between a joiner's lanes.

So the fact must range over rows a term does not own. A matching of
boundaries is one way to say that; a term's minimum boundary, between
which every row in scope and its image lie alike, would be another, and
it composes: of two parts' minima the lesser on each side are between
the same rows, whichever pair they come from (`least`). What a minimum cannot
carry is what today's pairs carry beside their order (`BCorrX`: each
hot in scope cut alike at the pair).

**With no matching at all: `scratch/Kept.agda`**, checked. A minimum per
term is refuted (`OneShort`): two cuts can be clear together at every
single moment and still differ once a connect or a take unsubscribes at
one moment and is read at another, since a held hang outlives the
unsubscribe. The statement that does pass asks for both moments:
unsubscribe at `f`; nothing still hanging lies at or before `u` (`Kept`),
on the one side exactly when on the other (`Alike`).

- **Every operator that filters boundaries passes it**, against the
  repo's own boundary definitions, one direction each: the other is the
  two sides swapped. A take is its source unsubscribed at the first
  failing value too; a connect, its source unsubscribed at the body's end
  too, and the burst; a lane, unsubscribed at its cut too.
- **It is no stronger than the matching** (`Matched`), over the moments
  ordered against each match as their images are.
- **That ordering is where the matching comes back.** The leaves assume
  it (`leaf`): a cold's hang must lie on one side of every moment, on both
  programs alike, and the moments are other streams' rows. Today's pairs
  exist to say so (`BdFair`, `EnvCut`). Without pairs, two moments that
  two different streams vouch for need one hang both were ordered against,
  which a statement over moments can only name by quantifying over
  everything any subscription could see.

Not adopted. By reading, not by migrating: most lines of `ConnPairX`,
`HorizonJoinPair` and `TakePair` carry order facts a leaf's hang needs
either way, and `CombTab`, `CombRest`, `JoinSettle`, `ConnStable` and
`TableErasure` use the partner itself. What would go is the tag cases.

**A hang is the next row: `scratch/NextRow.agda`**, checked. A cut stops
at a hang because a deeper cut lists a row there, so hangs need not be
compared across programs where rows already are.

- **One program (`Next`).** At every hang every deeper cut adds a row, or
  adds one before it. Proven of a timer; of a connect over its real rows and
  hangs, given it of the parts; of the hot its body reads, whose hangs add
  the source's rows, not the reader's. The connect takes its parts' layout
  (no body row over a source's, the body's end past its hangs) as
  parameters, not yet discharged from a program.
- **Two programs, elaborated to plain (`Back.clear-back`).** On the real
  `Rel`: a value or an end is before every plain hang where its image is
  before every elaborated one. It reads `corr`, `stable`, both sides'
  boundedness and `Next`, and never `bcorr`; two layout facts of the plain
  hangs are parameters.
- **Plain to elaborated (`Forth.clear-forth`)** needs two facts no record
  states: a settled row keeps its image (`still`), and a new elaborated row
  that shows nothing comes only with a new plain one (`extra`). Both speak
  of a term's own rows; no other stream's moment appears.

- **Connect's `stable` (`scratch/ConnStableNext.agda`)**, checked: all of
  `simultaneous.ConnStable` with neither `bcorr` nor `bcorr-env`. Its two
  uses of a matched hang go: a body end imaged before the elaborated hangs
  is the deeper cut's end, by the body's rows and `stable` alone; and the
  source is clear at a pin's connect before such an end, because a hang
  there would be a new source row (`None.none`) placed before the end's
  image, which the row facts the proof already had (`body-lvl`, `body-pl`,
  `pin-put`) say. Asked of the parts instead: the source's `Next`, that no
  source hang lies over a pin's connect, and that a pulled placement keeps
  its event (`PutSame`), which the connect then keeps too.

- **A join's `stable` (`scratch/JoinHangNext.agda`,
  `scratch/JoinSettleNext.agda`)**, checked: the generic joiner and the
  superseding joiners' settling, with no matched hang. A lane's value imaged
  before the elaborated hangs is the deeper cut's (`Up.val-up`); the lane is
  clear at a kept pin's connect by `None.clear`. Asked of the output and of
  each lane: `Next`, no hang over a pin's connect, `PutSame`. Not redone:
  concat's settling.
- **A defer (`scratch/DeferNext.agda`)**, checked, in full: `stable`, and
  everything asked of a part handed on from its child (`next′`, `off-pin′`,
  `put-same`, `put-after′`).
- **A take (`scratch/TakeNext.agda`)**, checked: `stable` with no plain
  clearness, where the old proof made two plain cuts agree to carry a
  failure across. A failure is carried by its value instead, and the take's
  row is built again at the shallower cut. It hands on `put-same`,
  `off-pin′` and `put-after′`. It asks one fact more of its child: a value
  before a placed row is imaged before its placement (`put-after`), which
  `Corr` does not state.
- **A take's `Next`** (`TakeNext.Hang.next′`) is proven from its child's,
  given three shape facts across cuts that no record states: no row of one
  cut under a row of another (`xflat`), no hang properly under a row of
  another cut (`xgap`), no row of a cut under its own hang (`off-row`). A
  kept hang's new row may be dropped by a failure a deeper cut adds
  earlier; the take's new row is then that failure's.
- **A cold has all seven** (`ColdNext`): its rows are one stream's, a cut
  listing more of it, so the hang is the stream's next row and no row is
  under another whichever cuts list them; it has no pin and places nothing.
  `of` has no hang, and a spin's hang is its next tick. A hot's reader was
  not tried: its hangs are its source's.
- **Concat's lanes** read a child only through `Stable.pull`
  (`ConcatDown`), so need nothing new; the join's own hangs are
  `JoinHangNext`'s.
- **The root cannot use the row facts** (`ExtraNeeded.fails`). Its
  `clear→` takes a plain row before the plain hangs to an image before the
  elaborated ones, and two cuts satisfying `Corr`, `Stable`, `Bounded` and
  `Next` on both sides break it: the elaboration's deeper cut adds a row
  that shows nothing, before the image. Given `Next` of the elaboration,
  `clear→` is exactly "a deeper cut adds no elaborated row before a
  settled row's image" (`Forth.clear-forth`, `Forth.extra-of`). `Corr`
  gives a row that shows nothing no plain preimage, so that fact compares
  such rows of one stream with images of another, which is what the
  matching's pairs do.

So `bcorr` is replaced, per program, by seven facts of that program alone
(`Next`, no hang over a pin's connect, `PutSame`, `put-after`, `xflat`,
`xgap`, `off-row`) and one of the pair (`Extra`), which is the matching's
content stated of rows. The three shape facts are inductive obligations of
every operator, as `flat` is today; the route moves the matching, and adds
to what each operator owes. Not migrated.

## 6. A cut by position

Asked: keep the emission set, and observe it as "everything at or before
position `z`" in place of a budget of `N` rows a leaf.

**At the root: already so** (`scratch/Upto.agda`, `Closed.prefix`,
checked). Where finitely many rows precede `q`, every late enough cut has
exactly the run's rows up to `q`, listed. `simultaneous.Settled.Run`
proves it and its consumers name no boundary. The budget is how the list
is found, not what the consumer sees.

**A leaf listed by position: mirrors rxjs, and still needs a budget.**
The oracle's listing already stops a stream at a tick
(`quickcheck.Tabled.walk`, `horizon`), with fuel beside it. The fuel
cannot go: a frame may never yield, and rxjs ends a take over one.

```ts
const forever = new Observable<number>((s) => { let i = 0; while (!s.closed) s.next(i++); });
forever.pipe(take(3)).subscribe(log);
// next 0, next 1, next 2, complete
```

A listing of `forever` up to any position past its first row does not
end, so its parent must be read off a listing cut short. A boundary
inside one instant is what is left, and it is the case the matching's
proofs are about: a boundary at a later tick is past every row a
position bound keeps, on both programs alike, since the elaboration
keeps ticks.

**Inside the induction: a position is not what a parent reads.** A
subscription's work does not stop at its unsubscribe.

```ts
const source = of(1, 2, 3, 4).pipe(tap((v) => console.log('source', v)));
source.pipe(
  connect((h) => merge(h, h.pipe(map((v) => v * 10)))),
  takeWhile((v) => v !== 2),
).subscribe(log);
// source 1, next 1, next 10, source 2, complete, source 3, source 4
```

The denotation says so: a take keeps a pin past its failing value
(`TakeT.left`; `Upto.Take.past`, checked), and `denotation.Laws.Count`
counts per row for this reason. So a take's rows up to `z` are not a
function of its child's rows up to any one position. What a parent reads
is a pair, unsubscribed at `f` and read at `u`, and the bursts already
begun: section 5's `Kept`, whose verdict stands.

**What every form of the statement owes.** The root needs finitely many
elaborated rows before a row's image wherever finitely many plain rows
precede the row: the elaboration's work is finite where the plain
program's is, in the same order. As matched boundaries this is `bcorr`;
as rows, `Extra`; as prefixes, `Few` carried across. An operator proves
it once in any of them, and none makes it follow from the rows'
correspondence (`scratch/ExtraNeeded.agda`).

Not adopted: the root has it, and the induction cannot use it.

## 7. A reusable termination argument

Asked: a record over any pair of programs, with three fields (every
elaborated leaf that can hang is a copy of a plain one; partners are
unsubscribed at corresponding moments; a pair lies on the same side of
every row and its image), and one theorem carrying `Few` across.

**The theorem holds and is small** (`scratch/LeafSim.agda`, checked, over
the real `Rel`). It reads one fact per elaborated hang, `Ahead`: every
settled plain row is imaged before it. With that, the rows' order and
`Stable.pull`, a settled plain row's image is settled. No plain hang is
named, so the first field is not needed.

**The third field mostly follows from the rows.** `Ahead` holds at a hang
when a deeper plain cut has a new row imaged at or before it (`Link`), or
when the hang lies in an instant holding a new plain row's image and the
shallower plain cut has no row in that row's instant (`by-new`). Both use
only `Corr.mono`, `Corr.inst` and that an instant is an interval. A hang
inside a synchronous burst still owes its order by hand.

**The second field is the elaboration's own and cannot be factored out.**
Two programs with the same rows, one of which keeps its source running:

```ts
const counter = new Observable((s) => { for (let i = 0; i < 6 && !s.closed; i++) s.next(i); });
counter.pipe(takeWhile((v) => v < 2)).subscribe(log);
// source 0, next 0, source 1, next 1, source 2, complete
counter.pipe(connect((h) => h), takeWhile((v) => v < 2)).subscribe(log);
// source 0, next 0, source 1, next 1, source 2, complete, source 3, source 4, source 5
```

Uncapped, the second never returns. `SObs`'s header records the same
trap as the reason no child is a connect's source itself. Whether an
elaborated leaf outlives its plain one depends on which operators the
elaboration puts around it, so each one that is not the plain operator
around the elaborated child proves it.

**What is reusable already exists.** For an operator the elaboration
keeps, the hangs' correspondence passes through by a lemma that never
mentions the elaboration: `TakePair`, `ConnPairX`, `HorizonJoinPair`,
`JoinGen`, `HorizonCorr.Sub`. A second elaboration keeping an operator
reuses its lemma. What it re-implements (here: the leaf, the reader, the
connect's annotation, all of flatMap) it proves, and that is where the
lines are.

Not migrated: `Ahead` in place of `bcorr` would shorten the root and the
kept operators, which are already short, and leave the re-implemented
ones as they are.

## 8. What a reusable theorem can carry

Asked: order is owed by hand; is there another theorem that carries most
of the termination argument for any elaboration?

**Time is free: `scratch/Confined.agda`**, checked, over the real `Corr`.
Every live elaborated row before a plain row's image lies in the
subscription's instant, or in the instant of the image of a plain row at
or before that one. It reads `place`, `mono`, `inst` and that an instant
is an interval; no hang, no cut. So an elaboration whose rows correspond
cannot be late by an instant: where finitely many plain rows precede a
row, the elaborated rows before its image lie in finitely many instants.

**What is left is inside one instant**, and it is the unsubscribing of a
synchronous burst. Section 7's pair differs only because its source is
synchronous. On a timer the same two programs agree:

```ts
const ticker = new Observable((s) => { let i = 0; const id = setInterval(() => s.next(i++), 5); return () => clearInterval(id); });
ticker.pipe(takeWhile((v) => v < 2)).subscribe(log);
// source 0, next 0, source 1, next 1, source 2, complete, unsubscribed
ticker.pipe(connect((h) => h), takeWhile((v) => v < 2)).subscribe(log);
// source 0, next 0, source 1, next 1, source 2, complete, unsubscribed
```

A leaf that emits by timer is unsubscribed before its next emission
whichever way the unsubscribe reaches it. One that emits in its subscribe
burst, a `defer` loop and a frame that never yields are stopped only by
what the operators around them do mid-burst, and that is the
elaboration's own.

Not checked: that a cut's hang before a settled row's image is then a
synchronous one. It needs a hang to become a row of its own instant at a
deeper cut, which `NextRow` proves of a timer, a connect and a hot, not
of every program.

**Tried and dead this round.**

- A step-by-step simulation on the shared engine. The engine runs the
  least-keyed mark, keyed by position, so matching the two machines' next
  steps is the same order between streams, asked of pending marks.
- The limit, with no cuts. A row of an emission set exists only past
  finitely many earlier rows, so there the rows' correspondence is the
  termination argument and nothing is left over; but section 3 stands, an
  image is constructive only in a cut.
- A cut whose leaves diverge instead of going quiet, so that a settled
  row is a row and a hang needs no name. Its tables are infinite.
- The lazy elaboration of section 1 still shares a flatMap's source, so
  it is not the plain tree under value rewriting.

**What it comes to.** `Corr` already carries the asynchronous part.
`bcorr` is needed for synchronous bursts cut mid-way and for nothing
else, yet every operator proves it of every hang, because a hang's kind
is not in the statement.

## 9. The bridge, and a take without pairs

**The bridge holds: `scratch/Bridge.agda`**, checked, over the real `Rel`.
Take an elaborated hang and the row a deeper cut lists there. If that row
is live, not heard from the scope, outside the subscription's instant and
outside the instant of every settled plain row's image (`Async`), every
settled plain row is imaged before the hang (`bridge`). So the pair owes
that fact at the other hangs only (`Owed`), and from it a settled row's
image settles (`settles`). It reads `corr`, `stable`, the plain side's
boundedness and one fact of the elaborated side alone: a deeper cut lists
a row at each hang (`NextRow.Next`). It never reads `bcorr`.

`Next` is not proven of every program: of a timer, a connect and a hot
(`NextRow`), a cold (`ColdNext`), and a take given three shape facts
(`TakeNext`). An operator adds no hang of its own, so what the bridge
needs is `Next` where it is applied.

**A take hands the fact on: `scratch/TakeAhead.agda`**, checked, against
`TableTake`'s own rows, map and hangs. From the child's fact at each of
its elaborated hangs, the take's at each hang it keeps, in about 12 lines
against `TakePair`'s 110. It reuses `Unfailed` and `Stable.pull`; no plain
hang is paired, no failure is carried across the two sides, no placement
is read.

It is one direction of the three things the pairs give. The other two,
an elaborated row settled only where its plain row is, and the same for
placed rows, are what `rel-pull` and `rel-put-pull` read `bcorr` for;
`NextRow.Back.clear-back` has the first from `Next` and two layout facts.

Not tried: a connect and a join, where a part's row must lie before
another part's hang. The bridge gives that at an asynchronous hang with no
fact across parts; at a synchronous one it is still owed.

## 10. A connect needs the pairs

**`scratch/ConnAhead.agda`**, checked. A connect does not hand on the fact
a take does (§9): its parts can each satisfy all of `Target.Hangs`, over a
real `Rel`, and the connect fail (`refuted`).

- The body ends at tick one. The source shows nothing before tick five,
  and its elaboration hangs in the subscribe burst.
- The source's own facts allow that. "Every settled row is imaged before
  the hang" holds because the source has no settled row; the hang's next
  row is in the subscription's instant, where `Corr.place` admits any.
- In the connect the body's end is settled and its image is past the hang.
- The bridge does not help: the hang is a synchronous one, which is the
  case it leaves owed.

The source keeps today's `bcorr` too, its two hangs being partners where
no own row lies between them. So what excludes the case is only what
`RestAt.bcorr-env` carries beside the pairs, that partners are cut alike
by the rest of the program. By reading, not checked: the other `RestAt`
fields speak of rows, and every image here is the row's own position. A
join has the same shape, a lane's row against another lane's hang; it was
not tried.

So a term must say where its hangs lie against rows it does not own, which
is what §5 found of minima and of moments. The bridge confines that debt
to synchronous hangs; it does not remove it, and `bcorr` stays.

## 11. Cutting by whole ticks

Asked: restrict spec to programs whose every instant is finite, cut by
whole instants, and drop the hang pairing.

**Whole instants means whole ticks.** A timer's instant is at a later tick
than the subscription that made it (`denotation.Events.start`, `frames`;
`denotation.Laws.Worlds.timer-after`): there is no chain of instants at
one tick. So "every row up to tick `N`" is the cut by whole instants.

**Cut so, the pairing is one lemma for every operator**
(`scratch/TickCuts.agda`, checked). The cut hangs at the first position
of tick `N + 1` on both sides, and:

- `bounded`: `Cuts.Bounded`, from nothing about the operator;
- `pair`: today's `Inter.BCorr`, from "an image and a placement keep
  their row's tick";
- `stable`: today's `Stable`, where the correspondence names no cut.

Forward, reverse, placements and "the plain side halts, so the elaborated
one does" are all "a row is settled exactly when its tick is at most
`N`". §10's counter-model is not a cut by ticks: its elaborated source
shows nothing at cut zero and a row of the subscribe burst at cut one.

**The hypothesis has to hold at every subscription, not at the root.**

```ts
const forever = new Observable<number>((s) => { let i = 0; while (!s.closed) s.next(i++); });
forever.pipe(take(3)).subscribe(log);
// next 0, next 1, next 2, complete
```

Run: every instant of this program is finite. The take's child has an
infinite first tick, so no table lists it up to a tick; it is listed cut
short inside the instant, and what the take needs of it there is that the
failing value's image lies before the elaborated child's hang, a
synchronous one: §9's debt, §10's counter-model. A position bound does
not replace the tick (§6: a take keeps pins past its failing value). So
the programs left out are those where a take ends a synchronous loop:
`of(7).pipe(repeat(), take(2))` too.

**What it costs.** Not checked, by reading:

- The statement: spec under a hypothesis read off the tree, at every
  subscription the program makes, a `defer` unfolded as far as a tick
  needs. It is not a property of the program's emission set.
- Every cut is redefined: `HorizonTree.Cut` lists `3 + N` rows a leaf, not
  a tick, and each operator's hangs (`bdM`) go. That is the layer every
  table proof stands on.
- An operator still owes that its image keeps the tick (no `Corr` field
  says so; `inst` and `home` compare instants), that its table up to a
  tick is read off its parts' tables up to that tick, and a
  correspondence that names no cut. Today's `Stable` proofs are where the
  last two are paid; how much shorter they get was not measured.

Verdict: it works, at every subscription, as a rewrite of the cut layer
under a restated spec. It does not work as a hypothesis at the root.
