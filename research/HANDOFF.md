# Moving `spec` onto the heard ending

Read this first when picking the work up. Delete it once `spec` is green.

**The order is Anthony's:** the elaboration changed first, which breaks
`spec`; the rest is fixing the type errors it leaves. The statement of
`spec` does not move.

## The design

- srxjs (`typescript/src/srxjs/`) is the reference; the oracle passes on it.
  `simultaneous/SObs.agda` mirrors it operator for operator.
- An emit is `begin` or `value a`. An async step of a cold sends `begin`
  first. No names, no `over`, no `stop`, no route counts.
- `flatMap` shares its outer: its begins go around the real flatMap.
- `batchSimultaneous`, meeting a `begin`, subscribes the leaf `ending`,
  which emits as the instant it is subscribed in ends. It is srxjs's
  `instant.over`. It needs no name, since a begin is always read inside
  the instant it opens.
- **Only the batcher uses `ending`. `elaborate` does not**, so the two
  halves of the proof below are independent.

## The leaf

- `Timeline` gets `ending : A → Timeline A` and loses `fresh`, which only
  the old elaboration needed.
- `denotation.Position.Label` gets `shut : ℕ → Pos → Label`, a round and the asker, after every other
  label. A leaf subscribed at `p = i ∙ _` plays a one-value burst nested at
  `i ∙ [ shut p ]`: past everything in instant `i` that is not itself an
  ending, before the next instant, and two endings in subscription order,
  as a `Subject` notifies. Its stamp is `i` with nothing to prove.
- In `Laws.Worlds`, a subscription's world gets one constructor for it,
  `Parent` and `Back` one each.
- The IO runtime needs it too (`operation.Observable`, `quickcheck.Clock`).

## The proof, in two halves

**Erasure** (`simultaneous.Erasure`): the elaborated run is the plain one,
value for value and instant for instant. Keep its architecture: `Rel`, the
cuts, the tables, the recursion `TableRel.rel`. What changes is what sits
between a child and its operator:

- `cold`: one lane per step, `begin` beside the value; no mint.
- `flatMap`: a share, then a merge of two lanes, `begins` and the real
  flatMap. The layers for the scan, the closer and the lane's frame go.
- `connect`: the child elaborations, nothing between; `annotate`,
  `reader` and the watchers go.
- the top: nothing; `elaborate` is `elab`.

**The batcher** (`Batches`, `EndsWith` in `simultaneous.Relations`): replaces
every `Held*` module and what only they use. Two facts:

- LED: in the elaborated run, a VISIBLE row (a value or an end) past the
  subscribe burst has a `begin` earlier in its instant. By induction on the
  program, for a subscription at `p`: every such row outside `p`'s instant
  is led. Under a double negation for open programs, decided at the top
  (`LedTop`).
- the batcher's own rows: each begin's ending flushes past every value of
  its instant, so each batch is one instant's values, in it.

**The run's own end is heard too.** `batchSimultaneous` merges the run,
followed by `done`, with an `over` closing the subscribe burst; each begin
adds an ending `over`; a `takeWhile` completes at `done`. Without `done`, a
run that completes in an instant that then loops for ever never releases
its last batch: `concat(timer, connect(loop, take 1))`. The run is a
connect's source, so `done` is queued before it starts; behind a plain
concat, a run ending inside a subscribe burst that loops would not be heard.

**Position `core`.** The elaborated run is read where the batcher
subscribes it (`Readings.core`), not at the root. A run row at `q` is told
at `q ⊕ [ sub g ]`, `g` the body's subscription.

**The assembly, in order.** Each is a module:

1. `LedTop`: LED at `core`, decided.
2. no row of the elaborated run lies under a `shut` label, so an ending
   lies past every value of its instant.
3. the rows of `reads`: a value under the elaborated run's; the frame's
   `over`; a begin's `over` at `shutAt` its lane; `done` under the
   elaborated end. Each finite below when the elaborated row is.
4. a list lemma: a list of values, overs and `done` in which an `over` or
   `done` of a value's instant follows it before any other instant's row
   scans to the values grouped by instant.
5. `batches` and `batcher-ends`, which `Statement` imports in place of
   `Holding` and `Batcher`.

## Progress

- [x] `InstEmit`, `SObs`
- [x] the leaf: `Position`, `Events`, `EmissionSet`, `denotation/Laws`, `Flat`, `Key`
- [x] the leaf in the engine, in `adequacy` and in the IO runtime
- [x] `quickcheck` and the TypeScript oracle: no names; the IO engine also plays the batched program
- [x] `Readings`, `Relations`; every `open Elaborate` takes the leaf
- [ ] `composite`: edited (`Shifted`, new `Ticks`), to be checked
- [x] the erasure: `simultaneous.Erasure` and all below it
- [ ] the batcher: written whole (`Told`, `Heeded`, `Heard`, `BatchList`,
  `BatchRun`, `Batches`); check in that order and fix what Agda finds
- [x] delete what nothing reaches; `make gate-cheap` is green
- [ ] this file deleted; full gate; PR
