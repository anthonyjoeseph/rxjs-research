# `make unsafe-check` — every proof module is `--safe`

**Agda is the guard.** Each proof module opens with
`{-# OPTIONS --safe --guardedness #-}`. Under `--safe` Agda refuses a
`postulate`, `TERMINATING`, `NO_POSITIVITY_CHECK`, `REWRITE`,
`--type-in-type` and the rest, and refuses to import a module that is not
`--safe` itself. So a claim declared `--safe` is a claim about everything
under it, the standard library included, and `make agda` checks it.

What does IO cannot be `--safe`: it binds Haskell by `postulate`. That is the
live runtime, the oracle, the test runners, and `Main`, which imports the
tests. None of them is under a claim, or Agda would say so.

The check is what Agda cannot see, that the declaration is still there:

| Finding | What it means |
| --- | --- |
| `UNDECLARED` | a module without `--safe` that does no IO, its own or imported |
| `CLAIM` | `Main` imports a module without `--safe` that is not under `quickcheck.` |
| `PRAGMA` | an unsafe pragma or option, in a module doing IO where Agda allows one |

**A postulate does not typecheck in a proof module.** To state an assembly
over gaps, drop `--safe` from that module and from what consumes it; the check
is red until the gaps are proven, which is what it is for.
`make unsafe-selftest` proves each finding fires.
