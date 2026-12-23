# `make copies-check` — an application copies the module

`module X = M args` and `open M args` copy every definition `M` holds, those it
re-exports with `public`, and those of every instance named inside it. A tower of
re-exports therefore multiplies: the top layer's application copies every layer
below. The time is charged to no definition — `time-check` reports it as
`Miscellaneous` — and the memory is held until the module is done.

A copy of a copy is worse than a copy. `module J = X.Joins args`, where `X` is
itself an instance, took one module past every limit; naming the module that
defines `Joins` brought it to minutes, though both copy as many definitions.

## What it checks

| Finding | Meaning | Repair |
| --- | --- | --- |
| `ALIAS` | a submodule taken through an applied alias, `X.Sub args` where `module X = M …` | apply `M.Sub` with `M`'s arguments first |
| `WEIGHT` | an application copying more definitions than the budget | apply the inner module that defines what is used, from the module that declares it |
| `RECORD` | `open M … X public` where `X = record { … }` | define `X` by copatterns, its record type `no-eta-equality` |

A `record` value unfolds: once the module around it is copied, the copy's types name
the copy's `X` and the original's name `X`, and comparing the two compares their
fields, proofs included. One such comparison never finished; by copatterns `X` stays a
name and it takes no time (`docs/agda-traps.md`).

The weight is an estimate read off the source: signatures at the module's own
level, in its submodules, and in every application a copy carries on, which is one
that is named or `public`. A private name, a plain `open`'s names and a `where`'s
are not copied, so none counts. `make copies-check` with `--list`
(`scripts/check-copies.py --list`) ranks every application.

## The ratchet

`scripts/copies-ratchet.txt` holds, per module, the aliases, the heavy
applications and the `record` values already there. A count may fall and never rise; `make copies-tighten`
rewrites the file to the counts found, never upwards. A module absent from it is
allowed none. An alias over a small module costs little: the ratchet is where
such a one is recorded.

## Self-test

`make copies-selftest`: `scripts/copies-selftest/` holds a tree per finding, each
of which must fail naming it, a clean tree whose private instances exceed the
budget and must pass, and a count the ratchet allows.
