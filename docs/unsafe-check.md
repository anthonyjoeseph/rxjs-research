# `make unsafe-check` — a proof module that owes nothing is `--safe`

**Agda is the guard.** A proof module opens with
`{-# OPTIONS --safe --guardedness #-}`. Under `--safe` Agda refuses a
`postulate`, `TERMINATING`, `NO_POSITIVITY_CHECK`, `REWRITE`,
`--type-in-type` and the rest, and refuses to import a module that is not
`--safe` itself. So a claim declared `--safe` is a claim about everything
under it, the standard library included, and `make agda` checks it.

Two kinds of module go without it:

- **What does IO**, since it binds Haskell by `postulate`: the live runtime,
  the oracle, the test runners, and `Main`, which imports the tests.
- **What rests on a gap**: a module that states a postulate, and everything
  that imports it. That is how partial progress lands. The gaps are in
  PROOF-STATE.md, and the green line names the modules resting on them.

The check is what Agda cannot see:

| Finding | What it means |
| --- | --- |
| `UNDECLARED` | a module without `--safe` and no reason for it: no IO and no postulate, its own or imported |
| `CLAIM` | `Main` imports a module doing IO that is not under `quickcheck.` |
| `PRAGMA` | an unsafe pragma or option anywhere |

When the last gap under a module is proven, `UNDECLARED` fires until `--safe`
is back. `make unsafe-selftest` proves each finding fires.
