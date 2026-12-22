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
| `UNFOLDS` | a module outside the evaluator's boundary unfolds it | state the step as a lemma in a boundary module and call that |
| `SPELLED` | a module spells more concrete programs under a transparent evaluator than the ratchet allows | state the lemma over a variable program, or bind the program by an equation |

`GUARDED` in `scripts/check-spelled.py` lists the guarded evaluators and their
boundary modules. A module joins a boundary to state one evaluator step as a
lemma, never to make a conversion go through.

`SPELLED` counts an evaluator of `TRANSPARENT` with an argument that begins with
a former of `Obs`, read off `Tree.agda`. It sees what is written, not what Agda
infers, and it finds risk, not cost: `time-check` is what measures cost.

## The ratchet

`scripts/spelled-ratchet.txt` holds a count per module. A count may fall and never
rise; `make spelled-tighten` rewrites the file to the counts found, never upwards.
A module absent from it is allowed none. Guarding an evaluator removes it from
`TRANSPARENT`, and its spellings from the counts.

## Self-test

`make spelled-selftest`: `scripts/spelled-selftest/` holds one tree per finding,
each of which must fail naming it, a clean tree that must pass with a program
spelled in a comment and one under the guarded evaluator, and a tree whose count
the ratchet allows.
