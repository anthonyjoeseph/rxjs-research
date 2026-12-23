# `make spelled-check` — a type must not run a program

Statements about a program are indexed by an evaluator applied to it: the table
`listC` lists, or the denotation at a cut. When two such types meet and their
heads agree, Agda compares argument by argument, which is cheap even where the
arguments are spelled differently. When the heads differ — one side a record
projection, a second application of a module, or already part-reduced — it
unfolds both, and a concrete program does not get stuck: the evaluator runs.

An opaque evaluator cannot unfold, so its head cannot change. Two spellings then
meet by argument, and two that truly differ fail at once, at the line that wrote
them.

## What it checks

| Finding | Meaning | Repair |
| --- | --- | --- |
| `TRANSPARENT` | a guarded evaluator is not declared in an `opaque` block | put it back |
| `UNFOLDS` | a module unfolds a guarded evaluator in more blocks than the ratchet allows | state the step as a lemma where the evaluator is already unfolded, and call that |
| `SPELLED` | a module spells more concrete programs under a transparent evaluator than the ratchet allows | state the lemma over a variable program, or bind the program by an equation |

`GUARDED` in `scripts/check-spelled.py` names each guarded evaluator and the
module declaring it: `listC`, whose steps are the equations beside it
(`map-is`, `of-is`, …), and `capprox`. A block unfolds one to state a step as a
lemma, never to make a conversion go through. A proof that calls the step costs
nothing; one that unfolds pays for every program its types mention.

`SPELLED` counts an evaluator of `TRANSPARENT` with an argument that begins with
a former of `Obs`, read off `Tree.agda`. It sees what is written, not what Agda
infers, and it finds risk, not cost: `time-check` is what measures cost. Two
applications are stuck and so not counted: `ev m` under a variable mode, which it
cases on, and any evaluator at a `defer`, a limit or a wait on the depth.

A proof repeated per evaluator is stated once over a variable one, given
`Reads` (`denotation.Laws.Reads`), the equations its formers satisfy: a program
under a variable evaluator cannot run at all.

## The ratchet

`scripts/spelled-ratchet.txt` holds, per module, the blocks unfolding each guarded
evaluator and the programs spelled under a transparent one. A count may fall and
never rise; `make spelled-tighten` rewrites the file to the counts found, never
upwards. A module absent from it is allowed none.

## Self-test

`make spelled-selftest`: `scripts/spelled-selftest/` holds one tree per finding,
each of which must fail naming it, a clean tree that must pass with a program
spelled in a comment, one under a guarded evaluator and two stuck ones, and a tree
whose count the ratchet allows.
