# `make time-check` — what only the clock reports

Most Agda traps stop the build. The cost traps do not: a definition that takes
three minutes typechecks, and the only symptom is a slower gate for every PR
after it. `time-check` turns that into a failure naming the definition.

## The commands

```
make time-check           the profile in TIME_LOG within budget, then time-lets   ← in the gate, after agda
make time-lets            no pattern `let` in a runtime module                    ← in the cheap block
make time-selftest        the checker still fires, both ways                       ← in the cheap block
make conv-report          comparisons settled by unfolding, per module             ← printed by the gate, never fails it
```

Against a log of your own (a session does not run the gate):

```
make bg T=check F=<file> AGDA_PROFILE=--profile=definitions
make time-check TIME_LOG=/tmp/rxjs-bg-rxjs-research-check.log
```

## The budget

`make gate` runs `make agda` with `--profile=definitions` and tees it into
`TIME_LOG` (`agda-impl/_build/time-check.log`). Every staged Agda process closes
with a table of definition times; the checker takes each name's largest time
across the tables and fails any over `TIME_BUDGET_MS` (10 s).

**Only what the run rechecks is timed.** CI restores interfaces from the newest
cache, so a PR is held to the budget on the modules it changes and on their
consumers, which is exactly the code it is answerable for. Agda leaves profiling
options out of an interface's validity key, so profiling rechecks nothing.

Names are as Agda prints them: fully qualified, with `_` for an anonymous module,
so a `where`-bound helper reads `simultaneous.M.Mod._.helper`. Time is charged to
the innermost definition being checked, which is not always the one that caused
it: see `docs/agda-traps.md`, "Cost".

**Every definition is held to the budget; there is no list of slow ones.** The
repair for a definition over budget is the trap's (`docs/agda-traps.md`, "Cost").

## The unfolding count — `conv-report`

The gate also passes `--profile=conversion`, which prints, per module, how many
comparisons Agda settled by unfolding. A count does not depend on the machine, so
two logs can be compared where two times cannot:

```
make bg T=check F=<file> AGDA_PROFILE="--profile=definitions --profile=conversion"
make conv-report TIME_LOG=<after> BASE=<before>
```

It names a module, not a definition, and a large module has a large count, so it
is a diagnosis and not a budget. Only modules present in both logs are compared.

## The runtime half — `time-lets`

A pattern `let (a , b) = E in …` compiles to `E` evaluated once per projection,
compounding through recursion (`docs/agda-traps.md`, "Runtime"). The typechecker
never sees it. `time-lets` walks the import closure of the compiled binaries
(`quickcheck/Bug-Cache-Runner.agda`, `quickcheck/Oracle-CLI.agda`) and fails any
`let (` outside a comment. Proof modules outside that closure may use one freely:
nothing executes them.

## Self-test

`scripts/time-selftest/`: a synthetic profile with one definition over budget,
checked at the default budget and at one above it, and two source trees — a
runtime module with a pattern `let`, and a tree where the only ones are in a
proof module and a comment. Each failing case must fail naming its check; each
passing case must pass.
