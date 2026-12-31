# Simplification research

Research only; nothing here is wired to `Main` or checked by the gate.
Scratch modules are named `scratch.*`: to typecheck one, link
`research/scratch` into `agda-impl/scratch`.

## 1. Stating the relation on the emission set

**Not constructively.** Already recorded as dead routes in
`sobs/proof/assembly/RootErasure.agda` and `sobs/proof/assembly/Approximants.agda`.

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
denotation's own operators: `library.ListTR` says each former's
listing holds the operator's rows over its parts' (`MapT`, `ScanT`,
`JoinT`), and the proofs start from there. So the listing is no third
copy of the operators for them. What reasoned about raw lists was two
modules, 903 lines, proving where a listed row and a listed pin lie.

**Landed**: `library/PastRows.agda` proves both on the denotation,
in one induction of about 200 lines, and reads them back through
`listC-exact`. Any listed environment has a denotation, each hot the
emission set of its rows, so nothing is lost in scope.

What keeps the tables is finiteness: a table decides whether a row is
there and covers the rows before a position, which an emission set does
not. That is needed wherever a proof branches on a row.

## 2. `Rel`'s fields

**Landed**, in `sobs/proof/common/RelRecord.agda`: `Rel` has 10 fields, from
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

## 3. A cut with one frontier

**One program: already so.** A cut's boundaries carry a tag
(`library.Horizon.Tag`): `free`, or `held q` for a hang inside the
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
  the two sides. Against `library/TakePair.agda`.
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

## 4. The position map as a formula

Today each former builds its own map from a plain row to its elaborated
row, cut by cut (`Rel.φ`), and proves pair by pair that the map keeps
order against whatever stands outside the former (`library.TablePos`'s
`Twin`, `library.TableFair`'s `Fair`).

**A formula of the position alone: no.** Three things stand in the way,
each read off the definitions.

- The same label is rewritten differently by what stands above it. A
  late reader ends at its subscription's `last`; so does an `of`. The
  elaborated reader is a `merge`, so its end is two labels deeper.
- A flatMap's lane is the program its value picks. What lies under a
  lane's subscription cannot be translated without the value there.
- A bounded merge subscribes a queued lane where an earlier lane ended,
  so where a lane lies is read off the run too.

So the map has to be directed by the program, and at a lane by the run.

**As steps, with order kept once: yes, on the slice.**
`scratch/Steps.agda`, checked, for a connect, a leaf and the readers of
a shared source. A former says how each label it owns is rewritten
after a path (`Step`); a path is translated one step at a time (`Tr`).
One theorem keeps order for every pair of translated paths (`tr-lt`),
and paths apart stay apart (`tr-apart`). It asks two facts of the plain
program alone: one kind of node at a path, and no reader subscribed
under another. It asks nothing of the elaboration and carries no pair
through a former.

A reader's step translates its subscription, so the steps and the
translation are one mutual family; the proof is by the same recursion.

**What it would save: next to nothing, so it is not wired in.** Counted
by what is proven rather than by what is mentioned, the proofs whose
conclusion is an order fact are about 2,100 lines of the 46,700 in
`library/` and `sobs/proof/`. Files that name the pair vocabulary are far
longer, but most of their lines prove that rows exist, not that they are
in order.

Those proofs are also already compositional. A former hands on its
child's fact in two to six lines (`sobs.proof.connect.ConnRows`'s `c-twin`,
`sobs.proof.takeWhile.TakeRest`'s `own-seat′`), and only a leaf and a reader argue it
from the ground (`sobs.proof.leaves.MadeOrd`, `sobs.proof.connect.HotReads`). One theorem over
all formers would ask each for a proof of the same length, that its rows
are translated, in place of the ones it removes.

A local form needs no table of node kinds: a row's pair grows out of its
subscription's, under it, under a live hot row's lane read from it, or in
a timer made there. From that `twin` follows once for all formers. What a
stream sees from under its own rows (`fair-below`) does not: it needs to
know that nothing else lies under a reader's subscription.

What is left of the cost is that an image exists under a finite cut: late
rows and their placements, pins, boundaries. Steps say where an image
would lie, never that a row is there.

**Not tried.**

- A timer's instant holds the position that made it. It would be
  translated as a reader's subscription is.
- A lane's steps, read off a table at its value.
- A row with no image (`Late`) and its placement (`Put`): today's
  `Ahead` and `Behind` keep less than order for these, and they would
  stay outside the translation.

**For the relation's shape.** A former's lemma over any two programs
would say: its rows are translated by its steps, given its parts' are.
The fields that speak of order (`mono`, `inst`, `home`, `place`) and
the pairs threaded beside the record would follow from `tr-lt`.
