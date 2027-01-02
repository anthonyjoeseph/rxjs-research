import { spawnSync } from "node:child_process";
import {
  BehaviorSubject,
  Observable,
  ReplaySubject,
  VirtualTimeScheduler,
  defer,
  finalize,
  lastValueFrom,
  queueScheduler,
  subscribeOn,
  takeUntil,
  tap,
  timer,
  toArray,
} from "rxjs";
import { Code, Hear, Value, compileProg, queued, rxjs, srxjs } from "./obs.js";
import {
  batchSimultaneous,
  toObservable,
} from "./srxjs/primitive-operators.js";

// THE ORACLE: every generated program, run in real rxjs and compared with
// what the three Agda engines make of it.  Agda generates and prints
// (`quickcheck.Oracle-CLI`); this side only replays.  Same unfolding
// budget as the CLI, so both sides run the same finite tree.
//
// srxjs runs beside it: its values, batched or not, must be rxjs's at
// rxjs's times, and its batches the emission set's values cut by instant.
//
// A second program a seed holds batches inside batches, which only srxjs
// and the engines run.  A third holds inputs told as the instant they are
// subscribed in ends, which rxjs hears on its `queueScheduler`; srxjs has
// no such input for an author to write.
//
// The IO engine and rxjs are also compared on when each of the program's
// inputs is torn down; the other semantics have no teardown to show.
//
//   oracle [COUNT] [FROM]

const UNFOLD = 3;

// `off`: the n-th input subscribed is torn down.
type Event = { tick: number } | { val: Value } | { off: number };

// A natural past 2^53 is exact only as text: an Agda trace is read with
// its integers quoted, and every event compared as that same text.
const exactly = (json: string): unknown =>
  JSON.parse(json.replace(/([:,[]\s*)(\d+)(?=\s*[,\]}])/g, '$1"$2"'));
const canon = (v: unknown): unknown =>
  typeof v === "number" || typeof v === "bigint"
    ? String(v)
    : Array.isArray(v)
      ? v.map(canon)
      : v !== null && typeof v === "object"
        ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, canon(x)]))
        : v;
type End = "completed" | "silent" | "cut";
type Trace = { events: Event[]; end: End };
type Row = {
  seed: number;
  prog: Code;
  denote: Trace;
  pure: Trace;
  // the table's trace; `null` if the enumerator listed nothing
  table: Trace | null;
  // its batches, `tick` counting them; `null` as `table`
  batches: Trace | null;
  // the seed's program with batches inside, and its elaboration's trace
  nested: { prog: Code; trace: Trace };
  // the seed's program with inputs told as an instant ends
  ending: { prog: Code; denote: Trace; pure: Trace };
};

const bin = process.env.AGDA_CLI_BIN ?? "../agda-impl/_cli/Oracle-CLI";
const timeoutMs = Number(process.env.ORACLE_CASE_TIMEOUT_MS ?? 10000);

// Whether the program holds a cold that plays its frames forever: its run
// never drains, so it is read up to `HORIZON` and reported cut.
const HORIZON = 2000;
const loops = (c: unknown): boolean =>
  Array.isArray(c) &&
  (c[0] === "cold"
    ? c[3] === true && (c[1] as unknown[]).length > 0
    : c.some(loops));

const endOf = (prog: Code, completed: boolean): End =>
  completed ? "completed" : loops(prog) ? "cut" : "silent";

// What one library shows of a program, and when each of its inputs is torn
// down, each with the virtual scheduler's frame.
type Shown<A> = { t: number; e: { val: A } | { off: number } };

const played = async <A>(
  prog: Code,
  make: (sch: VirtualTimeScheduler, hear: Hear) => Observable<A>,
): Promise<{ shown: Shown<A>[]; end: End }> => {
  const sch = new VirtualTimeScheduler();
  const log = new ReplaySubject<Shown<A>>();
  const subscribed = new BehaviorSubject(0);
  const completed = new BehaviorSubject(false);
  const until = loops(prog) ? HORIZON : Number.MAX_SAFE_INTEGER;
  const hear: Hear = (source) =>
    defer(() => {
      const n = subscribed.value;
      subscribed.next(n + 1);
      return source.pipe(
        finalize(() => log.next({ t: sch.now(), e: { off: n } })),
      );
    });
  const done = lastValueFrom(
    make(sch, hear).pipe(
      tap({
        next: (val) => log.next({ t: sch.now(), e: { val } }),
        complete: () => completed.next(true),
      }),
      takeUntil(timer(until, sch)),
      toArray(),
    ),
  );
  sch.flush();
  await done;
  log.complete();
  const shown = await lastValueFrom(log.pipe(toArray()));
  return {
    // what the harness itself stops is not the program's doing
    shown: shown.filter(({ t }) => t < until),
    end: endOf(prog, completed.value),
  };
};

// A tick opens each run of events at one time, as the Agda traces print it.
const traceOf = (shown: Shown<Value>[], end: End): Trace => ({
  events: shown.flatMap(({ t, e }, i): Event[] =>
    i === 0 || shown[i - 1].t !== t ? [{ tick: t }, e] : [e],
  ),
  end,
});

// Its values alone.
const values = <A>(shown: Shown<A>[]): { t: number; val: A }[] =>
  shown.flatMap(({ t, e }) => ("val" in e ? [{ t, val: e.val }] : []));

// A run as every semantics shows it, and as IO does: its teardowns too.
type Run = { plain: Trace; live: Trace };

const runOf = ({ shown, end }: { shown: Shown<Value>[]; end: End }): Run => ({
  plain: traceOf(
    values(shown).map(({ t, val }) => ({ t, e: { val } })),
    end,
  ),
  live: traceOf(shown, end),
});

const rxjsRun = async (prog: Code): Promise<Run> =>
  runOf(
    await played(prog, (sch, hear) =>
      compileProg(rxjs, sch, hear, UNFOLD, prog),
    ),
  );

// The subscribe burst is an instant too, so it is an action of the queue.
const queuedRun = async (prog: Code): Promise<Run> =>
  runOf(
    await played(prog, (sch, hear) =>
      compileProg(queued, sch, hear, UNFOLD, prog).pipe(
        subscribeOn(queueScheduler),
      ),
    ),
  );

const srxjsRun = async (prog: Code): Promise<Run> =>
  runOf(
    await played(prog, (sch, hear) =>
      toObservable(compileProg(srxjs, sch, hear, UNFOLD, prog)),
    ),
  );

// The batched run read three ways: its values at the times they leave, its
// batches at theirs, and its batches numbered.
const batchedTraces = async (
  prog: Code,
): Promise<{ values: Trace; batches: Trace; batched: Trace }> => {
  const { shown, end } = await played(prog, (sch, hear) =>
    toObservable(
      batchSimultaneous(compileProg(srxjs, sch, hear, UNFOLD, prog)),
    ),
  );
  const batches = values(shown);
  return {
    values: traceOf(
      batches.flatMap(({ t, val }) => val.map((a) => ({ t, e: { val: a } }))),
      end,
    ),
    batched: traceOf(shown, end),
    batches: {
      events: batches.flatMap(({ val }, i): Event[] => [
        { tick: i },
        ...val.map((a) => ({ val: a })),
      ]),
      end,
    },
  };
};

const same = (a: Event, b: Event): boolean =>
  JSON.stringify(canon(a)) === JSON.stringify(canon(b));
const prefix = (xs: Event[], ys: Event[]): boolean =>
  xs.length <= ys.length && xs.every((x, i) => same(x, ys[i]));

// `quickcheck.Quickcheck.agrees`: a trace the budget cut only has to
// be a prefix of the other, and of two cut traces either may be shorter.
const agrees = (a: Trace, b: Trace): boolean =>
  a.end === "cut" && b.end === "cut"
    ? prefix(a.events, b.events) || prefix(b.events, a.events)
    : a.end === "cut"
      ? prefix(a.events, b.events)
      : b.end === "cut"
        ? prefix(b.events, a.events)
        : a.end === b.end &&
          prefix(a.events, b.events) &&
          prefix(b.events, a.events);

const cli = (
  args: string[],
  timeout = timeoutMs,
): { out: string; failed?: string } => {
  const r = spawnSync(bin, args, {
    encoding: "utf8",
    timeout,
    maxBuffer: 1 << 28,
  });
  return r.error !== undefined
    ? { out: r.stdout ?? "", failed: String(r.error) }
    : r.status !== 0
      ? {
          out: r.stdout ?? "",
          failed: `exit ${r.status}: ${r.stderr.trim().split("\n")[0]}`,
        }
      : { out: r.stdout };
};

const show = (t: Trace): string => JSON.stringify(canon(t));

// Where a stuck seed's listing got to: the last lines of its walk, which
// the CLI writes unbuffered so a timeout keeps them.
const traced = (seed: number): string =>
  (
    spawnSync(bin, ["table-trace", String(seed)], {
      encoding: "utf8",
      timeout: 3 * timeoutMs,
      maxBuffer: 1 << 28,
    }).stdout ?? ""
  )
    .trim()
    .split("\n")
    .slice(-12)
    .map((l) => `\n    ${l}`)
    .join("");

// The fraction of the seeds whose batched run the IO engine plays too.
const BATCHED = 0.1;

// The IO engine's run of one of a seed's programs, teardowns and all.  It
// returns only once nothing is left to wait for, which a looping program
// never reaches: it is skipped there.
const live = (command: string, row: Row, prog: Code, want: Trace): string[] => {
  if (loops(prog)) return [];
  const io = cli([command, String(row.seed)]);
  if (io.failed !== undefined) return [`${command} ${io.failed}`];
  const got = exactly(io.out) as Trace;
  return agrees(got, want)
    ? []
    : [`${command} ${show(got)}`, `  wanted   ${show(want)}`];
};

// A program with batches inside: rxjs has none, so srxjs is held to the
// emission set of its elaboration, and to the IO engine's run of it.
const checkNested = async (row: Row): Promise<string[]> => {
  const { prog, trace } = row.nested;
  const srx = await srxjsRun(prog);
  const bad = [
    ...(agrees(trace, srx.plain) ? [] : [`nested     ${show(trace)}`]),
    ...(row.seed % (1 / BATCHED) !== 0
      ? []
      : live("nested-io", row, prog, srx.live)),
  ];
  return bad.length === 0
    ? []
    : [
        `with batches inside ${JSON.stringify(prog)}`,
        ...bad,
        `srxjs      ${show(srx.plain)}`,
      ].map((l) => `  ${l}`);
};

// A program with inputs told as an instant ends, which rxjs hears on its
// queue.
const checkEnding = async (row: Row): Promise<string[]> => {
  const { prog, denote, pure } = row.ending;
  const rx = await queuedRun(prog);
  const bad = [
    ...(agrees(denote, rx.plain) ? [] : [`denotation ${show(denote)}`]),
    ...(agrees(pure, rx.plain) ? [] : [`pure       ${show(pure)}`]),
    ...live("ending-io", row, prog, rx.live),
  ];
  return bad.length === 0
    ? []
    : [
        `with inputs told as an instant ends ${JSON.stringify(prog)}`,
        ...bad,
        `rxjs       ${show(rx.plain)}`,
      ].map((l) => `  ${l}`);
};

const check = async (row: Row): Promise<string[]> => {
  const { plain: rx, live: rxLive } = await rxjsRun(row.prog);
  const { plain: srx } = await srxjsRun(row.prog);
  const { values, batches, batched } = await batchedTraces(row.prog);
  const bad = [
    ...(agrees(row.denote, rx) ? [] : [`denotation ${show(row.denote)}`]),
    ...(agrees(row.pure, rx) ? [] : [`pure       ${show(row.pure)}`]),
    ...live("io", row, row.prog, rxLive),
    // the elaborated and batched program, each engine's own
    ...(row.seed % (1 / BATCHED) !== 0
      ? []
      : live("batched-io", row, row.prog, batched)),
    // the QUICKCHECK leg: the pure semantics, against the denotation
    ...(agrees(row.denote, row.pure) ? [] : ["(denotation and pure disagree)"]),
    ...(row.table === undefined || row.table === null
      ? ["table      missing"]
      : agrees(row.table, rx)
        ? []
        : [`table      ${show(row.table)}`]),
    ...(agrees(srx, rx) ? [] : [`srxjs      ${show(srx)}`]),
    ...(agrees(values, rx) ? [] : [`batched    ${show(values)}`]),
    ...(row.batches === undefined || row.batches === null
      ? ["batches    missing"]
      : agrees(batches, row.batches)
        ? []
        : [`batches    ${show(batches)}`, `  wanted   ${show(row.batches)}`]),
  ];
  return bad.length === 0
    ? []
    : [...bad, `rxjs       ${show(rx)}`].map((l) => `  ${l}`);
};

// Whether every seed agrees, its failures printed.
const run = async (start: number, count: number): Promise<boolean> => {
  // The listing runs every seed's two Agda engines: one case's time each.
  const listing = cli(
    ["prog", String(start), String(count)],
    timeoutMs * Math.max(1, Math.ceil(count / 50)),
  );
  // A listing cut short is listed again a seed at a time, so a seed whose
  // engines never finish is named, and the others still checked.
  // Five stuck seeds end the search: a slowdown everywhere is one finding.
  const seeds = Array.from({ length: count }, (_, i) => start + i);
  const single = seeds.reduce<
    { seed: number; listed?: { out: string; failed?: string } }[]
  >(
    (acc, s) =>
      listing.failed === undefined ||
      acc.filter(({ listed }) => listed?.failed !== undefined).length >= 5
        ? acc
        : [...acc, { seed: s, listed: cli(["prog", String(s), "1"]) }],
    [],
  );
  const stuck = single.filter(({ listed }) => listed?.failed !== undefined);
  stuck.forEach(({ seed, listed }) =>
    console.log(
      `oracle: FAIL seed ${seed}\n  prog       ${cli(["code", String(seed)]).out.trim()}\n  listing    ${listed?.failed}\n  denote     ${cli(["denote", String(seed)]).failed ?? "finishes"}\n  pure       ${cli(["pure", String(seed)]).failed ?? "finishes"}\n  table      ${cli(["table", String(seed)]).failed ?? "finishes"}\n  walk${traced(seed)}`,
    ),
  );
  const rows = (
    listing.failed === undefined
      ? listing.out
      : single
          .filter(({ listed }) => listed?.failed === undefined)
          .map(({ listed }) => listed?.out ?? "")
          .join("\n")
  )
    .split("\n")
    .filter((l) => l.trim().length > 0)
    .map((l) => {
      const exact = exactly(l) as Row;
      return {
        ...(JSON.parse(l) as Row),
        denote: exact.denote,
        pure: exact.pure,
        table: exact.table,
        batches: exact.batches,
        nested: {
          prog: (JSON.parse(l) as Row).nested.prog,
          trace: exact.nested.trace,
        },
        ending: {
          prog: (JSON.parse(l) as Row).ending.prog,
          denote: exact.ending.denote,
          pure: exact.ending.pure,
        },
      };
    });
  const verdicts = await Promise.all(
    rows.map(async (row) => ({
      row,
      bad: [
        ...(await check(row)),
        ...(await checkNested(row)),
        ...(await checkEnding(row)),
      ],
    })),
  );
  const failures = verdicts.filter(({ bad }) => bad.length > 0);
  failures.forEach(({ row, bad }) =>
    console.log(
      `oracle: FAIL seed ${row.seed}\n  prog       ${JSON.stringify(row.prog)}\n${bad.join("\n")}`,
    ),
  );
  console.log(
    `oracle: ${rows.length - failures.length}/${rows.length} seeds agree`,
  );
  const tables = rows.flatMap((r) =>
    r.table === undefined || r.table === null ? [] : [r.table],
  );
  if (tables.length > 0)
    console.log(
      `oracle: ${tables.length} seeds tabled, ${tables.filter((t) => t.end !== "cut").length} uncut, ${tables.filter((t) => t.events.length > 0).length} with events`,
    );
  return failures.length === 0 && rows.length === count;
};

const main = async (): Promise<void> => {
  const count = Number(process.argv[2] ?? 1000);
  const start = Number(process.argv[3] ?? 0);
  const ok = await run(start, count);
  process.exitCode = ok ? 0 : 1;
};

await main();
