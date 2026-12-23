# `make time-check` — what only the clock reports

Most Agda traps stop the build. The cost traps do not: a definition that takes
three minutes typechecks, and the only symptom is a slower gate for every PR
after it. `time-check` turns that into a failure naming the definition.

## The commands

```
make time-check           the profile in TIME_LOG within budget, then time-lets   ← in the gate, after agda
make time-lets            no pattern `let` in a runtime module                    ← in the cheap block
make time-selftest        the checker still fires, both ways                       ← in the cheap block
make clock-selftest       the module limit still stops a run and names the module     ← in the cheap block
make find-slow F=<file>   which definition a slow module spends its time on       ← run by the module limit
make find-slow-selftest   the search names the definition, and blames none where time is spread   ← in the cheap block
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

## The module limit

Much of a module's time is charged to no definition: the copies its module
applications make, reachability, writing the interface. The budget above cannot
see it, nor a definition that never ends, whose profile is never printed.

So every Agda call in the Makefile runs under `scripts/agda-clock.py`. It prints
each module's own time, its imports' left out (`module-clock  94.1s  M`), and
**stops the run at a module over `MODULE_LIMIT_S`**, naming it. A module never
legitimately needs longer; do not wait on one and do not raise the limit to pass.

It then finds the declaration (`scripts/find-slow.py`): Agda never says which one it
is checking, so the script checks prefixes of the module in a scratch copy of the
tree, halving between one that is fast and one that is not. A prefix is slow once it
runs 30 s past the fast one below it; the answer is a declaration that costs 10 s or
more, printed `find-slow: SLOW  <file>:<line>: <name>`. Where no one declaration
does, it says the time is spread. It gives up after 15 minutes, naming the lines it
had narrowed to. `make find-slow F=<file under agda-impl>` runs it on a module that
is slow and still under the limit; it is an Agda build, so not beside another.
It must pass the Makefile's own `-W error`: under any other warning mode no saved
interface is valid, and the scratch copy rechecks every import
([agda-build.md](agda-build.md)). On a slow module from history it named the
definition in ten tries and seven minutes.

The usual causes, with their repairs, are in
`docs/agda-traps.md`, "Cost": a tower copied, a member called with its module's
arguments under a stated type, a Σ-type compared by contents, a `with` under a
long telescope.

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
