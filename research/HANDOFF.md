# Handoff: replacing the matched hangs (`Rel.bcorr`)

Written for someone who has not followed the research. Read `CLAUDE.md`
first; it governs everything here. `research/README.md` §5, §7, §8, §9
hold the findings this builds on.

## Outcome: no

Stage 1 item 1 fails, so nothing below it was started and `agda-impl` is
unchanged. `research/scratch/ConnAhead.agda` (typechecks) builds a source
and a body that each satisfy every field of `Hangs`, and `refuted` shows
their connect does not satisfy `ahead`. `README.md` §10 says why. The
rest of this file is the plan as it stood.

## What is being attempted

`Rel.bcorr` (in `agda-impl/simultaneous/TableCorr.agda`) pairs every
plain hang with an elaborated hang. Each operator proves that pairing by
hand; it is the largest per-operator cost in the proof of spec.

The research found a replacement: ten facts that mostly speak of one
side at a time. They are the fields of the record
`scratch.Target.Hangs` (`research/scratch/Target.agda`, typechecks).

**This is not known to work.** Stage 1 below is a set of experiments.
Only if all of them pass is Stage 2 (the migration) worth doing. There
are two acceptable conclusions:

- **Yes:** Stage 1 passes, Stage 2 lands, `bcorr` and the pairing
  modules are deleted.
- **No:** a Stage 1 item fails for a structural reason. Write a
  `-- DEAD ROUTE:` line in the header of the scratch file that failed,
  add a paragraph to `research/README.md`, change nothing in
  `agda-impl`, and report.

Do not weaken a statement to make it pass. A statement that cannot be
proven as written is a finding.

## How to work

- Stage 1 is scratch only: files in `research/scratch/`, each starting
  `{-# OPTIONS --safe --guardedness #-}`, module name `scratch.<File>`,
  no postulates. What a lemma needs but cannot prove is a **module
  parameter**, as every existing scratch file does.
- Check one file: `research/check.sh <File>` (for example
  `research/check.sh Bridge`). `EXIT=0` is success. One Agda at a time.
- Nothing under `agda-impl/` changes in Stage 1.
- Before writing any lemma: `make find Q='<shape of the conclusion>'`
  from the repo root.
- On any Agda error, read `docs/agda-traps.md` first. One trap met
  constantly here: `≼` computes, so implicit positions are not inferred.
  Pass them explicitly, as in `older {k} {y} cl yk xy`.

## What already exists (all typecheck)

| Name | File | Says | Asks for |
| --- | --- | --- | --- |
| `Hangs` | `Target` | the ten-plus-two fields that would replace `bcorr` | — |
| `Use.clear→` | `Target` | settled plain row ⇒ image settled | `Hangs.ahead` |
| `Use.clear←-val` | `Target` | value with settled image ⇒ settled | `next`, `off-row`, `off-pin` |
| `Use.pull-val` | `Target` | `rel-pull` for a value, no `bcorr` | same |
| `Terminates.Ahead` | `LeafSim` | "every settled row is imaged before this hang" | — |
| `Terminates.terminates′` | `LeafSim` | `Ahead` at every hang ⇒ image settled | `Stable.pull` |
| `confined` | `Confined` | an elaborated row before an image is in the subscribe instant or the instant of an earlier image | `Corr` only |
| `Bridge.bridge` | `Bridge` | `Ahead` holds at a hang whose next row is `Async` | `Next` of the elaborated side |
| `Bridge.all-ahead`, `settles` | `Bridge` | so only `Owed` is left | `next*`, `Owed` |
| `TakeAhead.take-ahead` | `TakeAhead` | take hands `Ahead` on from its child | child's `Ahead` |
| `Next`, `New`, `At`, `next-any` | `NextRow` | "a deeper cut lists a row at each hang" | — |
| `cold-next`, `Conn.hot-next`, `Conn` | `NextRow` | `Next` of a plain cold, a hot, a connect given its parts | layout parameters |
| `None.clear`, `Up.row-up`, `Up.val-up`, `Back.clear-back` | `NextRow` | elaborated-to-plain, for a value or an end | `next`, `off-row`, `off-pin` |
| `Forth.clear-forth`, `Forth.extra-of` | `NextRow` | plain-to-elaborated is exactly `Extra` | `next*` |
| `ColdNext.next`, `off-pin`, `put-same`, `put-after`, `xflat`, `xgap`, `off-row` | `ColdNext` | a plain cold has all seven one-side facts | — |
| `TakeNext.stable`, `put-same`, `off-pin′`, `put-after′`, `Hang.next′` | `TakeNext` | take's `stable` and one-side facts from its child's | child's facts |
| `DeferNext.stable`, `next′`, `off-pin′`, `put-same`, `put-after′` | `DeferNext` | same for defer | child's facts |
| `ConnStab` (whole module), `rpp` | `ConnStableNext` | connect's `stable` with no matched hang; `rel-put-pull` from `PutSame` | parts' `Next`, `PutSame` |
| `JoinGenHang.GenHang`, `JoinSettle.Plain` | `JoinHangNext`, `JoinSettleNext` | a join's `stable` with no matched hang | parts' `Next`, `PutSame` |
| `fails` | `ExtraNeeded` | the one-side facts alone do NOT give `clear→` | — |

## The target record

`scratch.Target.Hangs R`, for `R : Rel Sp P Q H H* s s*`:

| Field | Meaning |
| --- | --- |
| `next`, `next*` | each side: a deeper cut lists a row at each hang |
| `off-row` | no plain hang under a plain row of the same cut |
| `off-pin` | no plain hang under the connect of a pin of any cut |
| `xflat` | no plain row of one cut under a row of another |
| `xgap` | no plain hang properly under a row of another cut |
| `put-same` | a pulled placement keeps its event |
| `put-after` | a value before a placed row is imaged before the placement |
| `ahead` | every settled row is imaged before each elaborated hang |
| `ahead-put` | every settled row's placement is before each elaborated hang |
| `skip-back` | a skip whose image is settled is settled |
| `none` | no plain hang ⇒ no elaborated hang |

`ahead`, `ahead-put`, `skip-back` and `none` are the only fields about
the pair. The first eight are proven for some operators (table above).
The last four are proven for **no** operator except `ahead` for take.

## Stage 1: decide. Most uncertain first.

Each item is a new scratch file. Finish them in this order. Stop at the
first structural failure.

### 1. `conn-ahead` — `research/scratch/ConnAhead.agda`

Connect hands `ahead` on. Open the connect as `ConnStableNext` does
(`module ConnStab (cx : ConnCx Γ A B)`; copy its `open` lines). Module
parameters: `Hangs` of the source record `RS` and of the body record
`Rb`. Prove, for `le : N ≤ N′`:

```agda
conn-ahead : ∀ {b* g*} → ct-bd* N b* g* → Terminates.Ahead ct-rel le b*
```

(`ct-rel`, `ct-bd*` are in `simultaneous/ConnRecord.agda` and
`ConnTable.agda`.) A connect's elaborated hang is the body's or the
annotated source's; a connect's row is the body's or the source's. Four
cases:

- row and hang from the same part: that part's `ahead`.
- row from one part, hang from the other: this is the hard case, and
  the whole question. Use `Bridge.bridge`: take the hang's next row
  from that part's `next*`; if it is `Async`, done. Otherwise the hang
  is in the subscribe instant or in the instant of a settled row's
  image, and the order must come from layout facts of the connect that
  `ConnStableNext` already uses (`body-lvl`, `body-pl`, `pin-put`,
  `pin-before-body`).

**Fails if** the cross-part synchronous case needs a fact that relates
a body row to a source hang and that fact is only available today
through `RestAt.bcorr-env`, `BdFair` or `EnvCut`. That is the pairing
coming back; record it as a dead route and stop.

### 2. `join-ahead` — `research/scratch/JoinAhead.agda`

The same for a join. Open as `JoinSettleNext.JoinSettle.Plain` does.
Parameters: `Hangs` of the outer record (`Out.rel Os`) and of each lane
record (`Out.rel (LaneRec.lane R)`). Prove `Terminates.Ahead` at each
`jbd* op N` hang for the join's `rel` (`simultaneous/JoinGenJoin.agda`).
Cross cases: outer row against a lane's hang, lane row against the
outer's hang, lane row against another lane's hang. Same method and same
failure condition as item 1.

### 3. `ahead-put` — `research/scratch/PutAhead.agda`

Never tried. Prove the `ahead-put` field for a take from its child's
(module `TakeAhead` shows the shape; placements are `K₀.Put′`). Then for
a connect inside `ConnAhead.agda`. If it holds for take with a proof
like `take-ahead`, treat the leaves and defer as routine.

### 4. `skip-back` — `research/scratch/SkipBack.agda`

`NextRow.Back.clear-back` needs the image to show something
(`Shown (One valuesOf) e′`), so it covers values and ends only.
`rel-pull` is used on skips too. Prove `skip-back` for a cold and for a
take. Method to try first: `None.clear` directly (it does not need the
image shown; it needs `img`, `put-skip`, `put-pin`, which `Corr.mono`,
`Corr.put-before`, `Corr.pin-before` gave in `clear-back`; the missing
step is `Up.row-up` for a skip, i.e. that a skip with settled image is
the deeper cut's row).

**Fails if** a not-late skip's image carries nothing that ties it to
the same plain row at the deeper cut.

### 5. The root — `research/scratch/RootNext.agda`

Three consumers read the pairing for more than "settled together":

- `simultaneous/RootErasure.agda`, `whole-ahead`: reads
  `Inter.BCorr.from`. Replace with the `none` field. Check that `none`
  is provable for a take and a connect.
- `simultaneous/RootLead.agda`, `Lead.lead`: reads `Top.partner`
  (`simultaneous/TableTop.agda`), which comes from
  `RestAt.bcorr-env` in `simultaneous/TableErasure.agda`
  (`from-out`, local `partner`). Re-prove `lead` over `Hangs`: the
  statement is "a plain row leading its instant, an elaborated row in
  its image's instant settled ⇒ the plain row settled". Try
  `None.clear` with `confined`.
- `simultaneous/CombTab.agda`, `outer-off`: reads
  `Inter.BCorrX.from (fewer (SrcSeen.bcorr-end SS N))` to apply
  `RestAt.seen`. Find what it needs of the hang and whether
  `next*` plus `confined` gives it.

**Fails if** `lead` or `outer-off` needs the plain partner of an
elaborated hang itself, not a fact about rows.

### 6. `next*` for every elaborated former

`Bridge` needs it. Proven: none for the elaborated side (the existing
`cold-next` is of a plain `cold`). Prove in this order, each handing on
from its child: elaborated cold (`cold-bd*` in
`simultaneous/TableCold.agda`), map, scan, take (reuse
`TakeNext.Hang.next′`, instantiated at the elaborated side: it needs
`xflat`, `xgap`, `off-row` of the elaborated child, which then become
three more `*` fields of `Hangs`), defer, connect (`NextRow.Conn`),
reader, join, then the three flatMap layers (`TableClose`,
`TableShare`, `CombTab`).

### Go / no-go

Go only if items 1–5 all pass with proofs clearly shorter than the
pairing code they replace (`ConnPairX`, `HorizonJoinPair`, `TakePair`).
Report to Anthony before starting Stage 2 either way.

## Stage 2: migrate (only after a go)

Reconciliation rules of `CLAUDE.md` apply: outside in, postulates as
leaves, `make gate F='<files>'` on touched modules, PR, CI green.

### New modules in `agda-impl/simultaneous/`

- `NextRow.agda`: `New`, `Before`, `At`, `AnyAt`, `HeldAt`, `NextAt`,
  `Next`, `next-any`, `before-dn`, `at-≺` from `scratch/NextRow.agda`.
  Must sit BELOW `TableCorr` (import only `Horizon`).
- `NextBack.agda`: modules `None`, `Up`, `Back` from
  `scratch/NextRow.agda`. Sits above `TableCorr`.
- `Ahead.agda`: `Terminates` from `scratch/LeafSim.agda` (only
  `Ahead`, `older`, `terminates′`), `confined`, `Bridge`.

### Definitions to modify

1. **`Rel`** (`TableCorr.agda`): delete field `bcorr`; add the `Hangs`
   fields inline (a record cannot mention itself, so `Ahead` and
   `PutSame` are written out against the record's own fields).
2. **`rel-pull`** (`TableCorr.agda`): replace `Inter.clear←` by the
   proof of `Target.Use.pull-val`, extended to ends (same proof, `end`
   in place of `out a`) and to skips (`skip-back`). Its signature gains
   `N < N′` or is split by `N ≟ N′`; all 20 call sites pass `le`.
   Callers: `CombTab`, `ConcatDown`, `ConnStable`, `JoinGenCut`,
   `JoinGenHang`, `JoinSettle`, `ReaderStable`, `RootSame`,
   `TableDefer`.
3. **`rel-put-pull`** (`TableCorr.agda`): replace by
   `ConnStableNext.rpp`. Its third result (plain `Clear`) goes; check
   each caller that reads it (`ConnStable`, `CombTab`).
4. **`stable-over`** (`TableCorr.agda`): follows `rel-pull`.
5. **`RootSame.Same`**: `clear→` := `Use.clear→`; `clear←` := the new
   `rel-pull` route; `clear-put` := `ahead-put`.
6. **`RootErasure.Erased.whole-ahead`**, **`RootLead.Lead.lead`**,
   **`TableTop.Top`** (drop field `partner`),
   **`TableErasure.from-out`**: per Stage 1 item 5.
7. **`RestAt`** (`TableEnv.agda`): delete field `bcorr-env`.
8. **Every builder of a `Rel`** gets the new fields in place of
   `bcorr = …`:

| Builder | File | Already in scratch | Still owed |
| --- | --- | --- | --- |
| `rel′` | `TableOf` | has no hang: all hang fields are vacuous | `put-same`, `put-after` |
| `rel′` | `TableCold` | `ColdNext` (seven plain-side facts) | `next*`, `ahead`, `ahead-put`, `skip-back`, `none` |
| `rel′` | `TableSpin` | — | all |
| `rel′` | `TableMap`, `TableScan` | — | all (expected: hand on from child, rows are the child's) |
| `rel′` | `TableTake` | `TakeNext`, `TakeAhead.take-ahead` | `next*`, `ahead-put`, `skip-back`, `none` |
| `rel′` | `TableDefer` | `DeferNext` | `next*`, `ahead`, `ahead-put`, `skip-back`, `none` |
| `ct-rel` | `ConnRecord` | `NextRow.Conn`, `ConnStableNext` | Stage 1 items 1, 3, 5; `xflat`, `xgap`, `off-row` |
| `rel′` | `ConnReader` | — | all |
| `rel` | `JoinGenJoin` | `JoinHangNext`, `JoinSettleNext` | Stage 1 item 2; all one-side facts |
| `rel′` | `TableClose`, `TableShare`, `CombTab` | — | all |
| the `Rel` at the end of `CombEnd` | `CombEnd` | — | all |

### Postulates to state first (outside in)

State the migration with the owed facts as postulates, get the root
(`RootSame`, `RootErasure`, `RootLead`) typechecking over them, then
discharge. Name each `<prefix>-<field>` with the builder's existing
prefix, one per owed cell of the table above:

`of-`, `cold-`, `spin-`, `map-`, `scan-`, `take-`, `defer-`, `ct-`
(connect), `rd-` (reader), `j-` (join), `cz-` (close), `sr-` (share),
`cb-` (comb), `end-` (comb end); fields `next`, `next*`, `off-row`,
`off-pin`, `xflat`, `xgap`, `put-same`, `put-after`, `ahead`,
`ahead-put`, `skip-back`, `none`.

Example: `ct-ahead`, `j-skip-back`, `cz-next*`. Each is a leaf with the
field's exact type at that builder's `P`, `Q`, `H`, `H*`. File every
one in a `PROOF-STATE.md` group (`make roadmap-check`). Discharge order:
`ahead` and `ahead-put` of connect and join first (most uncertain),
leaves last.

### To delete once nothing reads them

- `simultaneous/HorizonCorr.agda`: `Inter.BCorr`, `BCorrX`, `weakenX`,
  `forget`, `clear→`, `clear←`, `clear-put`, `clear-put←`, modules
  `Sub`, `SubX`, `Wrap`. Keep `Own`, `OwnPut`, `PW`, `Btw` if still
  read.
- `simultaneous/TakePair.agda`: module `TakePair` (keep `Unfailed`;
  `TakeAhead` uses it).
- `simultaneous/ConnPairX.agda`, `HorizonJoinPair.agda`, `ConnHangs.agda`
  (`src-hangs→`, `src-hangs←`), `SrcSeen.bcorr-end`.
- Every `bcorr-env′` / `*-bcorr` definition: `TakeRest.bcorr-env′`,
  `DeferRest.bcorr-env′`, `PlaceRest` (its `bcorr-env`),
  `ConnTable.conn-old-bcorr`, `ConnTable.ct-src-bcorr`,
  `ConnRecord.ct-body-bcorr`, `ConnRecord.ct-bcorr`,
  `ConnPast.ct-body-pins`, `ConnStable.src-partner`,
  `JoinGen.outer-bcorr`, `JoinGen.lane-bcorr`, `JoinGen` `bcorr`,
  `JoinGenJoin.j-bcorr`, `CombRest.bcorrX`, `CombTab.cb-mid`,
  `CombTab.cb-bcorr`, `TableClose.cz-bcorr`, `TableShare.sr-bcorr`,
  `TableShare.sr-bcorr-env`, `TableDefer.defer-bcorr`,
  `TableTake.take-bcorr`, `TableCold` `pairs`, `ConnReader.rd-bcorr`, `ConnReader.rd-bcorr-env`,
  `HotHangs.Reads.reader-bcorr`.
- `BdFair`, `EnvCut` (`TableFair.agda`) and the `RestAt` fields that
  only feed them, if `make wiring` then reports them unreachable. Verify
  per `CLAUDE.md` DELETION before removing: other `RestAt` fields
  (`twin`, `put-to`, `put-from`) read `Fair`, which may keep them alive.

Full list of files that mention the pairing today (36): run
`grep -ln "bcorr-env\|BCorrX\|BCorr\b" agda-impl/simultaneous/*.agda`.

## Things that are easy to get wrong

- `Ahead` relates a hang of cut `N` to images under the map of cut
  `N′`. The single-cut form (`φ N k ≺ b*`) is `Ahead` at `≤-refl`.
- `Bridge` is forward only. It says nothing about elaborated-to-plain.
- `ExtraNeeded.fails` is a checked counter-model: any plan that derives
  `ahead` from the one-side facts and `Corr` alone is wrong.
- `TakePair` never reads `Cuts.Bounded.fwd`; dropping some hangs from
  the pairing would not shorten it. Only replacing the pairing does.
- `Tree.agda`, `Main.agda` and `CLAUDE.md` are not to be edited without
  Anthony's yes.
- The two stop conditions in `CLAUDE.md` still apply. Neither is
  expected here: this work changes no semantics.
