# `docs/` — one file per tool, and why they are not in CLAUDE.md

CLAUDE.md is the **file of record for directives**: rulings, standing rules, laws.
It is read in full at the start of every session, so every byte in it is paid for
by every session. These files hold the part that is **not a directive** — how a
tool works, what its flags mean, which trap cost a day. A session reads one of
these when it is about to USE the thing.

**The split is by KIND, not by length.** A rule that must be obeyed
prophylactically stays in CLAUDE.md. Mechanics, error catalogues, and the
evidence behind a rule come here.

**These files are under the same no-dates rule as CLAUDE.md**, enforced by
`make roadmap-check`.

## `make gate` — the cheap block, then `make agda`

The cheap block's checks run side by side, and all of them run past a red one.
`make gate F='<files>'` narrows Agda to those files ([agda-build.md](agda-build.md)).

| Target | Doc | What it will not let you do |
| --- | --- | --- |
| `wiring-selftest` | [wiring.md](wiring.md) | ship a wiring checker that has stopped firing |
| `wiring-gate` | [wiring.md](wiring.md) | leave a definition, postulate or module with no route to Main |
| `unsafe-check` | [unsafe-check.md](unsafe-check.md) | drop `--safe` from a proof module, or hide an unsafe pragma in one that does IO |
| `unsafe-selftest` | [unsafe-check.md](unsafe-check.md) | ship a `--safe` checker that has stopped firing |
| `dup-selftest` | [find.md](find.md) | ship a duplicate checker that has stopped firing |
| `dup-check` | [find.md](find.md) | prove the same fact twice under two names |
| `imports-selftest` | [imports-check.md](imports-check.md) | ship an import checker that has stopped firing |
| `imports-check` | [imports-check.md](imports-check.md) | leave an import no name in the file spends, or one that names nothing it takes |
| `roadmap-selftest` | [roadmap-check.md](roadmap-check.md) | ship a roadmap checker that has stopped firing |
| `roadmap-check` | [roadmap-check.md](roadmap-check.md) | leave a postulate out of PROOF-STATE's groups, overrun a budget, or date PROOF-STATE, CLAUDE.md or docs |
| `comments-selftest` | [comments-check.md](comments-check.md) | ship a comment checker that has stopped firing |
| `comments-check` | [comments-check.md](comments-check.md) | date a source comment, record what happened to a declaration, bury the evidence mid-paragraph, cite a twin that is not there |
| `time-selftest` | [time-check.md](time-check.md) | ship a time checker that has stopped firing |
| `time-lets` | [time-check.md](time-check.md) | put a pattern `let` in a module the compiled binaries run |
| `spelled-selftest` | [spelled-check.md](spelled-check.md) | ship a spelled-program checker that has stopped firing |
| `spelled-check` | [spelled-check.md](spelled-check.md) | make a guarded evaluator transparent, unfold one outside its own module, or spell a program under a transparent one |
| `clock-selftest` | [time-check.md](time-check.md) | ship a module limit that no longer stops a slow module |
| `find-slow-selftest` | [time-check.md](time-check.md) | ship a search that names the wrong definition, or none |
| `copies-selftest` | [copies-check.md](copies-check.md) | ship a module-copy checker that has stopped firing |
| `copies-check` | [copies-check.md](copies-check.md) | apply a whole module tower, take a submodule through an applied alias, pass a product on as an argument, or leave a long `where` tuple unsigned |
| `ts-gate` | — | land TypeScript that does not typecheck or lint |
| `agda` | [agda-build.md](agda-build.md) | land anything that does not typecheck from Main, warnings included |
| `time-check` | [time-check.md](time-check.md) | land a definition over the time budget |

Beside the gate, in its own CI job: `bug-cache` — [bug-cache.md](bug-cache.md).

## The rest

| Doc | Subject |
| --- | --- |
| [agda-traps.md](agda-traps.md) | traps inside the language: errors blamed on the wrong thing, slow definitions, runtime cost |
| [agda-build.md](agda-build.md) | the `AGDA` variable, `-W error`, the GHC backend's own failures |
| [bg.md](bg.md) | `make bg` / `bg-check` / `bg-wait` — detaching a build that outlives a tool call |
| [find.md](find.md) | `make find` and `make dup-check` — search by the shape of the STATEMENT |
| [cone.md](cone.md) | `make cone` — the postulates one definition rests on, with the chain to each |
| [lines.md](lines.md) | `make lines` — the lines one module, and what only it uses, brings in |
| [find-prose.md](find-prose.md) | `make find-prose` — search FINDINGS: dead routes, rulings, traps |
| [imports-check.md](imports-check.md) | `make imports-check` / `imports-fix` — dead imports, blanket imports, the claim root, the orphan guard |
| [split.md](split.md) | `make split` — cut a long module into parts and retarget its consumers |
| [notify.md](notify.md) | `make notify` — the ntfy.sh push a gate sends on the way out |
