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
| `UNFOLDS` | a module other than its own unfolds a guarded evaluator | rewrite by the evaluator's equation, below; a step it lacks is a lemma in its module |
| `SPELLED` | a program is spelled under a transparent evaluator | state it over a variable program, bind the program by an equation, or write the operators the evaluator gives |

`GUARDED` in `scripts/check-spelled.py` names each guarded evaluator and the
module declaring it: `listC` and `capprox`. Beside each is its step, transparent
and one former deep (`LStep`, `Step`), and the equation between the two
(`listC-is`, `capprox-is`). A proof transports along the equation at the one
program it opens (`row-is`, `after-is`), and every program below stays opaque.
Unfolding pays for every program the types mention.

`SPELLED` reads the program an evaluator of `TRANSPARENT` is applied to for the
formers of `Obs`, read off `Tree.agda`. One former at the head, over variables, is
an equation: the evaluator takes that step and sticks. A former anywhere else is a
program it can run into. The check sees what is written, not what Agda
infers, and it finds risk, not cost: `time-check` is what measures cost. Two
applications are stuck and so not counted: `ev m` under a variable mode, which it
cases on, and any evaluator at a `defer`, a limit or a wait on the depth.

A proof repeated per evaluator is stated once over a variable one, given
`Reads` (`denotation.Laws.Reads`), the equations its formers satisfy: a program
under a variable evaluator cannot run at all.

## Self-test

`make spelled-selftest`: `scripts/spelled-selftest/` holds one tree per finding,
each of which must fail naming it, a tree without the evaluators' modules that must
fail, and a clean tree that must pass with a program spelled in a comment, one under
a guarded evaluator, stuck ones, and an equation of one former.
