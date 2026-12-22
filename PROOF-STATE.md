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

#### THE CONNECT UNDER A READER'S LANE

`Fair` now carries each side's lanes: where the subscription lies under a
hot row's lane, its image under the row's image, and that lane's reader
fair to the pair (and back, under `LaneFree`). The connect mints its own
subscriptions — source, body, rows — and nothing in its context relates
their paths under a reader to the elaborated ones, nor says the body's
pairs lie under no reader's lane. Settled by threading that relation
from the reader as context.

Members: `c-sub-p`, `c-lane-fair`, `c-rows-sub`, `c-rows-lane-at`,
`c-rows-lane-fair`, `c-body-lane-in`, `c-body-lane-free`.

#### A SUBSCRIPTION'S LANES

Each operator that mints a subscription (a lane, a lane row's
descendants) owes `fair-to` the lanes it lies under and their readers'
fairness, and each pair it hands on owes `LaneFree` for the lanes it
subscribes. Untried; the same relation as the group above, at every
other operator. Settled by an invariant on `RestAt` (subscriptions under
a reader's lane are the reader's) or by per-operator proofs.

Members: `mg-o-free`, `jr-lane-at`, `jr-lane-fair`, `jr-row-at`,
`jr-row-fair`, `jr-lane-free`, `jg-row-at`, `jg-row-fair`,
`jg-under-free`, `cc-sub-lanes`, `cc-own-sub-fair`,
`cc-queued-sub-fair`, `cc-o-free`.

#### THE HELD PAIR OVER ITS ROWS

`BdFair`'s first clause now skips shown rows under the pair, and a
joiner's pair over a lane's subscription owes the lane's rows' images,
puts and shown subscriptions past it (`LUnder`, `MUnder`). Owed: a body
row off the connect (a hot's row) imaged off it, at its instant alike;
and the joiners' under-lane facts from the boundary that cut the pair.
Settled by the connect's alignment (`Alike`'s `Lvl`) over a body row's
home, and the lanes' `after` under the burst's hold.

Members: `c-body-img-off`, `c-body-inst`, `cc-o-under`, `cc-l-under`,
`mg-o-under`.

#### THE FLATMAP'S WATCH

The scan watches each hot in scope until its `nothing`, sent past the
three branches' ends. Owed: the watch's hangs are kept exactly while no
`nothing` precedes their hold; the `nothing` follows the lanes'
flatMap's end's image, and precedes every watched hang past it (the two
share a world position no hang in scope lies under, `env-lead`); the
scan's hangs are the lanes' flatMap's, tags kept (none in the inner
connect's burst), or the watch's; no core boundary under a core
placement. Untried. Settled by unfolding the scan's tree, or a hang
between the lanes' flatMap's end and the `nothing`.

Members: `cb-watch-kept`, `cb-watch-live`, `cb-stop-past`, `cb-stop-before`, `cb-only`,
`cb-place-off*`.

#### A HOT'S HANGS ARE ITS IMAGE'S

The environment pairs each hot's hangs with its image's, each pair
another part's from every subscription both sides admit alike
(`FairAll`). Owed at the connect: the source's partners, fair from the
body, and an old hot's kept fair with the new hot's rows. Untried.
Settled by bodies over the source's `Rest.bcorr-env` and `cut-body`, or
a hang under a subscription the body admits.

Members: `conn-hangs→`, `conn-hangs←`.

#### ANOTHER PART'S ROWS, PER FORMER

Each former owes `Rest`'s fair-pair fields: its images apart, its puts
apart from later images, its rows and puts ordered both ways against a
pair fair to it, a pin's connect bounding it as the elaborated pin's does, and fair to a subscription under one of its rows, or to a pair
under a shown row and its image. A fair
placement is tied to a linked pair at or after it (`Tied`): untried
whether every former's puts are. Untried for the hot reader and a
connect's old body. Settled by bodies, or a reader row whose image lies
over another's, or a put fair to a lane with no linked pair after it.

Members: `rd-img-apart`, `rd-put-img`, `rd-twin`, `rd-put-ahead`, `rd-pin-fair`,
`rd-fair-below`, `rd-fair-apart`, `rd-fair-mark`, `conn-old-below`,
`conn-old-apart`, `conn-old-mark`.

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

#### THE CONNECT'S PLACEMENTS ORDERED BACK

`Inter.BCorr.to` orders placements both ways: a late row whose
placement lies before an elaborated hang lies before its plain partner
(`Inter.PutAfter`). Riskiest: the connect places a body's source row at
its own image, which the source's `Corr` does not constrain. Settled by
a body, or a put row past a plain hang whose placement lies before the
partner.

Members: `ct-body-src-put←`.

#### THE HANGS ACROSS CUTS

Each `Rel` owes `TableCorr.Across`; `TableCorr.across-of` builds it from
one cut's `bcorr` and `TableCorr.Stable`, both at aligned cuts only: an own row whose image lies
before a shallower cut's elaborated hangs is in that cut, on the same
image; a late row whose placement does is in that cut, placed there.
Untried. Settled by bodies, or a deeper row before the elaborated hangs
whose shallower image or placement moved.

Members: `cold-pull`, `defer-stable`, `rd-stable`,
`cb-stable`, `sr-stable`, `ct-stable`, `take-steady`.

#### THE ROOT'S LEAVES

The crossings are the `Rel`'s. Left: a closed program's boundaries are
real and over none of its rows (false of an open one), and the map and
placements are read alike by cuts agreeing up to them. Untried. Settled
by bodies over the tree, or a placement that moves between agreeing cuts.

Members: `root-real`, `root-real*`, `root-off`, `root-off*`,
`root-φ-agree`, `root-late-agree`, `root-put-up`, `root-put-down`.

#### THE CONNECT'S HANGS

The connect's pair is `ConnPairX.PairX`: the body's pair cut through
`Rest.bcorr-env` with its pins ordered (`ct-body-pins`), the annotated
source's a `ConnPairX.SrcCorr` owed only on kept boundaries. Riskiest:
the source's subscription's siblings fair to it (`ct-sib-fair`),
which homes its partners alike;
the annotation keeping its source's boundaries until the source
ends (`ct-ann-keep`); then each part's images and
placements off the other's boundaries. Settled by bodies, or a
sibling pair the scope's rows order apart.

Members: `ct-sib-fair`, `ct-ann-keep`, `ct-src-put-off`,
`ct-body-pins`, `ct-body-img-src`, `ct-echo-img-body`, `ct-src-put-body`,
`ct-body-put-off`, `ct-body-src`, `ct-body-src-put`.

#### THE HOT READER'S HANGS

A reader is bounded by its hot's boundaries through `Horizon.RejoinB`,
its table read as `Rejoin` at the subscription. Untried: that reading
and the readers' pair. Settled by bodies,
or a reader row the rejoined hot lacks.

Members: `rd-rejoin→`, `rd-rejoin←`, `rd-apart`, `rd-bcorr-env`.

#### THE LAYERS' HANGS

Each wrapping layer's pair is `HorizonCorr.Wrap` over its body's; the
combined scan, closer and share owe which rows they keep, which they
move and where. Untried. Settled by
bodies, or a kept row whose hang the layer drops.

Members: `cb-keeps`, `cz-only`, `sr-bcorr-env`.

#### THE ONE-CHILD HANGS

Untried: the defer's bound across its marker row, the take's pair
where a placement leaves its row, the defer's pair, the cold's pair. Settled by bodies.

Members: `defer-bounded`, `defer-bounded*`, `defer-bcorr`, `take-bcorr`,
`cold-bcorr`.

#### THE COMBINED SCAN

The combined scan's record is written: a lanes' row re-emitted at the
lane branch's reader, the flatMap's end at the `nothing` past the last
of the three branches' ends (probed). Untried: its fields,
the scan emitting nothing but marks besides. Settled by bodies.

Members: `cb-corr`.

#### THE SCAN'S END

The combined scan re-emits every row of the lanes' flatMap under its
image but the end, imaged at the scan's own end past its branches' ends.
Untried: that end stands for the lanes' flatMap's — linked, cut alike,
apart, and ordered against every fair pair as that end is. Settled by
bodies, or a pair the two ends order differently.

Members: `cb-end-moved`, `cb-end-linked`, `cb-end-cuts`, `cb-end-seen`, `cb-end-apart`,
`cb-end-put`, `cb-end-twin`, `cb-end-mark`, `cb-end-below`, `cb-below-end`,
`cb-end-fair`, `cb-end-bd`, `cb-watch-x`.

#### THE LAYERS' ROWS

Untried: a row a layer shows at a put is its body's there; puts stay
off the scan's reads and the share's source connect; the source's pin
puts are fair as its rows are. Settled by bodies.

Members: `cb-row←`, `cb-put-under`, `cz-row←`, `sr-row←`, `sr-src-row←`,
`sr-pin-noput`, `sr-src-apart`, `sr-src-below`.

#### THE SWITCH

The switch's record is the merge's assembly over every lane, a lane cut
off (`Superseded`) where the next value arrives. Open: a kept pin
inside its connect's burst, its lane cut at the pin by a value of its
instant, pulls to a shallower cut placed alike. Its lane need not be
clear there, so the row must settle as a pin (`Cuts.Bounded.fwd-pin`).
Settled by its body, or an outer row under a lane's connect.

Members: `sw-kept-pull`.

#### THE BOUNDED MERGE'S QUEUE

A queued lane is seated at the end of the lane it waited on; two lanes
are ordered down their chains (`lanes-both`), a queued lane twin to
whatever is fair to the lane it waited on. Open: a lane under another's
handed end against a third (`cc-past`: a lane queued behind a hot
reader's end lies under no source value); a lane's subscription under
another's nests under its handed end (`cc-sub-nest`); a handed end's
mark against every lane row (`cc-hand-lane-twin`, false of the handed
end's own row as stated: owes a hypothesis parting the two). Settled by
bodies, or a lane past a handed end ordered unlike its image.

Members: `cc-past`, `cc-sub-nest`, `cc-own-free`, `cc-end-one`,
`cc-img-under`, `cc-root*`, `cc-behind*`, `cc-src-pos`, `cc-hand-sub`,
`cc-hand-sub*`, `cc-hand-twin`, `cc-hand-lane-twin`, `cc-pin-past`.

#### THE BOUNDED MERGE'S SETTLING

Its rows settle as the seated joiner's (`JoinGenHang`). Open: a lane row
whose hang point is clear at a shallower cut has its lane subscribed
there, seated alike; a value's image before its lane's elaborated
subscription; the elaborated end and hand-offs read off the rows up to
them. Untried. Settled by bodies, or a queued lane started only past a
shallower cut's hangs.

Members: `cc-seat-settle`, `cc-val-sub`, `cc-done*-agree`, `cc-hand*-agree`.

#### THE BOUNDED MERGE'S SEATING

The bounded merge's record and its pairs' holder are written. Open: the
seating's facts read off the listing, the queue's state a run's, the
elaborated queue subscribing where the plain one does. Untried. Settled
by bodies.

Members: `cc-lane-at*`, `cc-lane-of*`, `cc-lane-same`, `cc-hand→*`,
`cc-hand*←`, `cc-hand-not-src`, `cc-put-unhanded`, `cc-done?`, `cc-done*?`,
`cc-runs→`, `cc-runs←`, `cc-done-src`, `cc-done-lane`, `cc-sub*-started`,
`cc-rc-sub*`, `cc-sub*-at`.

#### THE CLOSER AND THE SHARE

Each record is its body's, the connect showing its body's rows as they
are and its source's only as pins and skips; the share puts the
source's pins where its connect shows them, the layers inside relating
the plain flatMap without them. The closer's correspondence is its
body's grown (`corr-grow`), owing only that each closer mark shares the
instant of an earlier inner row (the scan reads the same outer row
first). The share's pins sit before every reader, so borrowing cannot
place them: untried. Settled by bodies.

Members: `cz-borrow`, `sr-corr`, `sr-img`.

#### THE CONNECT'S HOT

A reader of the connect's hot is related wherever it is subscribed:
its rows are the source's hot rows one label down, its images the
source's carried under the annotation's reader and its own, its end
on the elaborated reader's. Riskiest: the elaborated reader's rows
reading back to the source's. Settled by bodies.

Members: `rd-corr`, `rd-linked`, `rd-seen`, `rd-cuts-end`, `rd-end-src*`.

#### THE CONNECT

The connect's order facts are its body's, or its source's one label
down, a pair fair to the connect fair to both. Open: a body row
seeing a source boundary pair (`c-body-src-fair`) and the source's
first children (`echo-below`); the connect's own pair as a boundary
pair — riskiest, an unshown row or a placement before it imaged
before it (`c-skip-p`, `c-put-p`), which alignment gives only for
shown rows — then its image off rows in scope (`c-img-up`); body and source
images apart and ordered (`c-apart-bs`, `c-put-apart`, `c-put-past`);
a source pin's elaborated pin (`c-pin-fair-src`). Settled by bodies.

Members: `conn-old-cut`, `conn-old-bcorr`, `ct-corr`,
`c-body-src-fair`, `c-skip-p`, `c-put-p`, `c-img-up`, `echo-below`, `c-apart-bs`, `c-put-apart`, `c-put-past`,
`c-pin-fair-src`.

#### THE ORDER FACTS

Probed at every uncut subterm, unproven: each
former's rows carry the record's order facts (`Rest`): linked to their
images, each shown row cutting every hot in scope and the stream's own
rows of every cut alike up each creator chain. A leaf former's rows lie at steps of timers it created
at its subscription; a one-to-one former's are its child's. Settled by
bodies, or a row whose creator chain is cut unlike its image's.

Members: `cold-order`, `of-order`, `spin-order`, `map-order`,
`scan-order`, `take-order`, `defer-order`.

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
rows are functional, flat, causal across cuts. Settled by bodies, or a
listed row `CRow` lacks.

Members: `rows-func`, `rows-flat`.

#### THE COLD'S WALK

The rewrite: the plain cold's cuts, renamed onto the elaborated
cold's, keep order, instants and kinds. Untried; each is about one
walk of one timeline. Settled by bodies.

Members: `walk-under`, `walk-end`, `walk-before`, `walk-apart`,
`walk-ren→`, `walk-ren←`, `walk-kind`, `walk-func`, `walk-flat`, `walk-alone`,
`φ-mono`, `φ-inst`, `φ-home`, `φ-after`, `φ-back`.
