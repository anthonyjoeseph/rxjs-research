# PROOF-STATE — the risk ledger

Rules: CLAUDE.md, "PROOF-STATE.md — the risk ledger" and "Two phases".

## Tier −1 — the emission set is compositional

**Compositional:** every former but `defer` means its operator; `defer` unfolds to its body at admissible subscriptions.

### Ledger

## Tier 0 — adequacy

**Adequacy:** what the pure semantics shows is what a reader of the emission set meets, row by row.

### Ledger

## Tier 1 — the instant is a datum

**The instant is a datum:** the subscribe frame, or one async emission (`cascade t e l`), carried in the position; everything green over it.

### Ledger

## Tier 2 — the simultaneous spec

**The spec:** the batched run, each batch stamped by its instant, is the spec's grouping of the plain run, each value stamped by its instant.

### Ledger

#### A TAKE'S PINS PAST ITS FAILURE

A take keeps pins past its failure; clear in the take there needs its
kept held boundaries ordered with the child's. Untried. Settled by a body
over the child's back-clear at the failure row, or a held boundary the
child keeps that the take drops.

Members: `put-clear-past`.

#### THE ROOT'S LEADING ROW

A closed program's instant-leading row is clear where an elaborated row
of its image's instant is. False below the root (a reader's pre-subscription
boundaries). Open: whether a cold hung mid-instant, absent from the cut,
can lie before the cut's leading row. Settled by a tree-level body, or such
a cold.

Members: `root-lead`.

#### THE HANGS ACROSS CUTS

Each `Rel` owes `TableCorr.Across`; `TableCorr.across-of` builds it from
one cut's `bcorr` and `TableCorr.Stable`, both at aligned cuts only: an own row whose image lies
before a shallower cut's elaborated hangs is in that cut, on the same
image; a late row whose placement does is in that cut, placed there.
Untried. Settled by bodies, or a deeper row before the elaborated hangs
whose shallower image or placement moved. The scan's (`cb-stable`) and
the share's (`sr-stable`) are proven, and the model.

Members: `defer-stable`, `take-steady`.

#### THE ROOT'S LEAVES

The crossings are the `Rel`'s. Left: a closed program's boundaries are
real and over none of its rows (false of an open one), and the map and
placements are read alike by cuts agreeing up to them. Untried. Settled
by bodies over the tree, or a placement that moves between agreeing cuts.

Members: `root-real`, `root-real*`, `root-off`, `root-off*`,
`root-φ-agree`, `root-late-agree`, `root-put-up`, `root-put-down`.

#### THE ONE-CHILD HANGS

Untried: the defer's bound across its marker row, the take's pair
where a placement leaves its row, the defer's pair. Settled by bodies.

Members: `defer-bounded`, `defer-bounded*`, `defer-bcorr`, `take-bcorr`.

#### THE ORDER FACTS

Unproven: each one-to-one
former's rows carry the record's order facts (`Rest`): linked to their
images, each shown row cutting every hot in scope and the stream's own
rows of every cut alike up each creator chain. A one-to-one
former's are its child's. Settled by
bodies, or a row whose creator chain is cut unlike its image's.

Members: `map-order`, `scan-order`, `take-order`, `defer-order`.

#### THE BATCH RANK

Untried, batcher-only: the batcher keeps the elaborated run's instants,
an `each` over a `scan` adding rows only within an instant of its
source; a batch leaves in the instant of the mark releasing it, named
for the last begin, as a value it held is (`batch-release`).

Members: `batch-release`, `batch-instant`, `elab-instant`.

#### THE RELEASE

Untried, batcher-only: past the last value with nothing held, the first
mark releasing it is a begin renamed, the subscribe mark, the completion,
or a mark emptying the count (`first-release`); holding, the marks kept
are begins, stops and overs of the held name (`kept-past`); the burst
lasts until the subscribe mark (`late-sub`). Settled by walking the
batcher with `Tally`.

Members: `first-release`, `kept-past`, `late-sub`.

#### THE PROTOCOL

Untried: the subscribe mark sits in the frame, once, before every
begin and every async value, every value past it async; every value
precedes the completion, and the completion the end; a frame value is
closed by a frame mark, the subscribe mark or the completion. Settled
per leaf over the elaboration.

Members: `sub-frame`, `sub-first`, `sub-one`, `sub-async`, `done-last`,
`done-before-end`, `async-after`, `frame-closes`.

#### THE TOP

Untried: the program carried through the told run, the merge and take
with the completion mark, and the restamp. The closed run owes that
the program never emits a completion mark. Settled by bodies.

Members: `told-rel`, `closed-rel`, `stamped-rel`.

#### THE COLD'S ROWS

The rewrite: the elaborated cold's table is its rows written out
(`CRow`); the top merge, the scan, its merge, the concat's schedule and
each render are matched. Untried: the
rows are functional and flat, and the elaborated tree hangs only where
its cold does. Settled by bodies, or a listed row `CRow` lacks.

Members: `rows-func`, `rows-flat`, `cold-hang→`, `cold-hang←`.
