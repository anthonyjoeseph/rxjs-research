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

## Tier 3 — the composite operators

**The composite operator spec:** `composite.Laws`, what is true of the operators built from the primitives, for every program.

### Ledger

#### A program subscribed elsewhere

An author's program shows the same rows wherever and whenever it is subscribed, up to an order-preserving renaming of positions. Every operator reading a source's completion, or resubscribing one, rests on it. Settled by stating it of `enter` at two positions and proving it former by former.
Members: `repeat-concats`, `flatMap-of-left`, `bufferCount-{joins,finishes,sizes}`, `delay-finishes`.

#### Lanes nested differently

The same lanes under differently nested flattenings keep one order. The hardest is `concatMap`, whose left nesting subscribes earlier. Settled by a renaming of positions between the two nestings.
Members: `mergeMap-assoc`, `concatMap-assoc`, `concatMap-sync`, `merge-comm`, `flatMap-of-right`.

#### A source shared by its own readers

What the readers of one `connect` show together, in terms of the source's rows. Settled by reading a hot's rejoined rows back as the source's.
Members: `window-merges`, `partition-merges`, `diamond-settles`, `debounce-silence`, `throttle-{spaced,selects}`.

#### Recursion through defer

A program unfolded as deep as its tree of results. Settled by induction on the tree, once a lane's rows are a program's subscribed there.
Members: `expand-finishes`, `expand-depth`, `expandOne-breadth`.

#### Lanes counted

How many lanes run at a row, read off the reports lanes make. Settled by induction along a run, over the schedule each policy keeps.
Members: `merge-bounded`, `exhaust-bounded`, `switch-latest`, `lanes-in-order`.

#### One source, read through

The rows of a source read through operators on top; `simultaneous.Layers` already reads a `scan` and a merge of `of`s this way. No doubt about any of them.
Members: `buffer-joins`, `scan-linked`, `distinct-neighbours`, `pairwise-chains`, `filter-{holds,filter,instants}`, `take-bounds`, `mergeMap-of`, `takeWhile-takeWhile`, `pipeline-of`, `map-instants`, `scan-instants`, `batched-once`, `end-stops`, `delay-shifts`, `alike`.
