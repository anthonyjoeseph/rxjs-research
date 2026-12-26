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

## 4. `Rel`'s 27 fields

| Fields | Finding |
| --- | --- |
| `got*` | Read nowhere. Built at 7 sites. Delete. |
| `bk`, `in-bk`, `pb-few` | Derivable. The one reader wants membership only, and a cut's own positions list every preimage. `scratch/RelLean.agda`. |
| `across`, `steady` | Four builders make both from one `Stable` proof. One field would do for two. |
| `func`, `func*`, `flat`, `flat*`, `got`, `Bd`, `Bd*`, `bounded`, `bounded*` | One-sided facts about a program's table. Every `Out` holds a `Rel` at `Tab n o` and `Tab* n ρι o`, where `tab-func`, `tab-flat`, `got-ok`, `tree-bounded` prove them once and `bd-pin`/`bd-pin*` already pin the boundaries. Fields only because `Rel` is indexed by arbitrary tables. |
| `pin-in`, `pin-in*`, `after`, `after*`, `pin-after*` | Also one-sided. No general lemma exists yet; would need one per fact, by induction on the program. |
| `φ`, `Put`, `Late`, `Hd`, `corr`, `bcorr`, `after-φ` | The relation itself. Stay. |

Indexing `Rel` by the program instead of by two tables would move up to
14 fields out of the record, leaving about 10. Each of the roughly 13
builders would stop transporting them.
