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

Every finding is a failure, wherever it is and however small the module.

| Finding | Meaning | Repair |
| --- | --- | --- |
| `ALIAS` | a submodule taken through an applied alias, `X.Sub args` where `module X = M …` | apply `M.Sub` with `M`'s arguments first |
| `WEIGHT` | an application copying more definitions than the budget | apply the inner module that defines what is used, from the module that declares it |
| `TELESCOPE` | two modules spelling out the same long parameters | one `no-eta-equality` record of them, the modules taking it alone |
| `FOREIGN` | a parameter typed `M.R args` in a module that does `open M args`, then `open R x` | open `M` first, take the parameter after it, `module _ (x : R) where` |
| `RECORD` | `open M … X public` where `X = record { … }` | define `X` by copatterns, its record type `no-eta-equality` |
| `PRODUCT` | a module copied more than once defines a product `X a b = P × Q` in `Set₁` or above and passes `X` on short of its arguments | a `no-eta-equality ; pattern` record with a constructor |
| `TUPLE` | a `where` name bound to a tuple of three parts or more, with no signature | sign it, or write the tuple where it is used |

A `record` value unfolds: once the module around it is copied, the copy's types name
the copy's `X` and the original's name `X`, and comparing the two compares their
fields, proofs included. One such comparison never finished; by copatterns `X` stays a
name and it takes no time (`docs/agda-traps.md`).

`open M args` makes a copy of `M`, its records among it. A parameter whose type names
`M`'s record and which is opened by the copy's has every field's type compared between
the two, each unfolding the whole of `M`. One such line ran past every limit; with the
parameter taken after the `open` it cost nothing measurable.

Two copies of a product passed as an argument are compared by contents, where two
copies of a record are compared by name. An unsigned tuple guesses the family of each
Σ in it, then compares the guess with what its user wanted. Each took a module past
every limit (`docs/agda-traps.md`, "Cost").

Three more causes in "Cost" have no check, because the source does not tell the slow
ones apart: a `with` under a long telescope (hundreds are fast), a member called with
its module's arguments under a stated type, and a run of `where` names projecting one
tuple. The module limit catches those, and names the declaration
([time-check.md](time-check.md)).

The weight is an estimate read off the source: signatures at the module's own
level, in its submodules, and in every application a copy carries on, which is one
that is named or `public`. A private name, a plain `open`'s names and a `where`'s
are not copied, so none counts. `make copies-check` with `--list`
(`scripts/check-copies.py --list`) ranks every application.

A telescope is copied onto the type of every definition beneath it, and each module
that opens another with the same arguments carries the pair again. `TELESCOPE` fires
where two modules spell out over 600 characters of the same parameters: thirty-four
modules once shared a list of twenty-three, and one record in its place cut the
slowest from 168 s to 49 s. Moving the parameters is mechanical — the bodies keep
their names by opening the record — so a proof does not change.

## Self-test

`make copies-selftest`: `scripts/copies-selftest/` holds a tree per finding, each
of which must fail naming it, and a clean tree whose private instances exceed the
budget and must pass.
