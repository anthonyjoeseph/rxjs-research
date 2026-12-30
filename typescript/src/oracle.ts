import { spawnSync } from "node:child_process";
import {
  Observable,
  VirtualTimeScheduler,
  lastValueFrom,
  map,
  materialize,
  takeUntil,
  timer,
  toArray,
} from "rxjs";
import { Code, Value, compileProg, rxjs, srxjs } from "./obs.js";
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
//   oracle [COUNT] [FROM]

const UNFOLD = 3;

type Event = { tick: number } | { val: Value };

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
// A `fresh` name compares only by equality, and each runtime draws its
// own: Agda's engines print a position or a counter, rxjs hands out a new
// object.  So each trace's names are renamed in order of first sight.
const isName = (v: unknown): v is { name: unknown } =>
  v !== null && typeof v === "object" && !Array.isArray(v) && "name" in v;
const nameList = (v: unknown): unknown[] =>
  isName(v)
    ? [v.name]
    : Array.isArray(v)
      ? v.flatMap(nameList)
      : v !== null && typeof v === "object"
        ? Object.values(v).flatMap(nameList)
        : [];
const renamed = (order: Map<unknown, number>, v: unknown): unknown =>
  isName(v)
    ? { name: order.get(v.name) }
    : Array.isArray(v)
      ? v.map((x) => renamed(order, x))
      : v !== null && typeof v === "object"
        ? Object.fromEntries(
            Object.entries(v).map(([k, x]) => [k, renamed(order, x)]),
          )
        : v;
const names = (t: Trace): Trace => ({
  ...t,
  events: renamed(
    new Map([...new Set(nameList(t.events))].map((n, i) => [n, i])),
    t.events,
  ) as Event[],
});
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

// What one library shows of a program, each emit with the virtual
// scheduler's frame.
const played = async <A>(
  prog: Code,
  make: (sch: VirtualTimeScheduler) => Observable<A>,
): Promise<{ shown: { t: number; v: A }[]; end: End }> => {
  const sch = new VirtualTimeScheduler();
  const done = lastValueFrom(
    make(sch).pipe(
      materialize(),
      map((n) => ({ t: sch.now(), n })),
      takeUntil(timer(loops(prog) ? HORIZON : Number.MAX_SAFE_INTEGER, sch)),
      toArray(),
    ),
  );
  sch.flush();
  const log = await done;
  return {
    shown: log.flatMap(({ t, n }) =>
      n.kind === "N" ? [{ t, v: n.value }] : [],
    ),
    end: endOf(
      prog,
      log.some(({ n }) => n.kind === "C"),
    ),
  };
};

// A tick opens each run of values at one time, as the Agda traces print it.
const traceOf = (shown: { t: number; v: Value }[], end: End): Trace => ({
  events: shown.flatMap(({ t, v }, i): Event[] =>
    i === 0 || shown[i - 1].t !== t ? [{ tick: t }, { val: v }] : [{ val: v }],
  ),
  end,
});

const rxjsTrace = async (prog: Code): Promise<Trace> => {
  const { shown, end } = await played(prog, (sch) =>
    compileProg(rxjs, sch, UNFOLD, prog),
  );
  return traceOf(shown, end);
};

const srxjsTrace = async (prog: Code): Promise<Trace> => {
  const { shown, end } = await played(prog, (sch) =>
    toObservable(compileProg(srxjs, sch, UNFOLD, prog)),
  );
  return traceOf(shown, end);
};

// The batched run read twice: its values at the times they leave, and its
// batches.
const batchedTraces = async (
  prog: Code,
): Promise<{ values: Trace; batches: Trace }> => {
  const { shown, end } = await played(prog, (sch) =>
    toObservable(batchSimultaneous(compileProg(srxjs, sch, UNFOLD, prog))),
  );
  return {
    values: traceOf(
      shown.flatMap(({ t, v }) => v.map((a) => ({ t, v: a }))),
      end,
    ),
    batches: {
      events: shown.flatMap(({ v }, i): Event[] => [
        { tick: i },
        ...v.map((val) => ({ val })),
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
const agrees = (x: Trace, y: Trace): boolean =>
  agreesRenamed(names(x), names(y));
const agreesRenamed = (a: Trace, b: Trace): boolean =>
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

const show = (t: Trace): string => JSON.stringify(canon(names(t)));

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

// The CLI's subcommands for one family of programs: the seed's program,
// or its named one (`quickcheck.Quickcheck.named`).
// `engines`: whether the CLI can run each engine's leg alone.
// `share`: the fraction of the seeds the family runs.
type Family = {
  label: string;
  prog: string;
  code: string;
  io: string;
  engines: boolean;
  share: number;
};
const families: Family[] = [
  {
    label: "",
    prog: "prog",
    code: "code",
    io: "io",
    engines: true,
    share: 1,
  },
  {
    label: "named ",
    prog: "named",
    code: "named-code",
    io: "named-io",
    engines: false,
    share: 0.1,
  },
];

const check = async (fam: Family, row: Row): Promise<string[]> => {
  const rx = await rxjsTrace(row.prog);
  const srx = await srxjsTrace(row.prog);
  const { values, batches } = await batchedTraces(row.prog);
  // The IO engine returns only once nothing is left to wait for, which a
  // looping program never reaches: its leg is skipped there.
  const io = loops(row.prog) ? undefined : cli([fam.io, String(row.seed)]);
  const ioTrace: Trace | undefined =
    io?.failed === undefined && io !== undefined
      ? (exactly(io.out) as Trace)
      : undefined;
  const bad = [
    ...(agrees(row.denote, rx) ? [] : [`denotation ${show(row.denote)}`]),
    ...(agrees(row.pure, rx) ? [] : [`pure       ${show(row.pure)}`]),
    ...(io === undefined
      ? []
      : ioTrace === undefined
        ? [`io         ${io.failed}`]
        : agrees(ioTrace, rx)
          ? []
          : [`io         ${show(ioTrace)}`]),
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

// Whether every seed of one family agrees, its failures printed.
const run = async (
  fam: Family,
  start: number,
  count: number,
): Promise<boolean> => {
  // The listing runs every seed's two Agda engines: one case's time each.
  const listing = cli(
    [fam.prog, String(start), String(count)],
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
        : [...acc, { seed: s, listed: cli([fam.prog, String(s), "1"]) }],
    [],
  );
  const stuck = single.filter(({ listed }) => listed?.failed !== undefined);
  stuck.forEach(({ seed, listed }) =>
    console.log(
      `oracle: FAIL ${fam.label}seed ${seed}\n  prog       ${cli([fam.code, String(seed)]).out.trim()}\n  listing    ${listed?.failed}${fam.engines ? `\n  denote     ${cli(["denote", String(seed)]).failed ?? "finishes"}\n  pure       ${cli(["pure", String(seed)]).failed ?? "finishes"}\n  table      ${cli(["table", String(seed)]).failed ?? "finishes"}\n  walk${traced(seed)}` : ""}`,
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
      };
    });
  const verdicts = await Promise.all(
    rows.map(async (row) => ({ row, bad: await check(fam, row) })),
  );
  const failures = verdicts.filter(({ bad }) => bad.length > 0);
  failures.forEach(({ row, bad }) =>
    console.log(
      `oracle: FAIL ${fam.label}seed ${row.seed}\n  prog       ${JSON.stringify(row.prog)}\n${bad.join("\n")}`,
    ),
  );
  console.log(
    `oracle: ${rows.length - failures.length}/${rows.length} ${fam.label}seeds agree`,
  );
  const tables = rows.flatMap((r) =>
    r.table === undefined || r.table === null ? [] : [r.table],
  );
  if (tables.length > 0)
    console.log(
      `oracle: ${tables.length} ${fam.label}seeds tabled, ${tables.filter((t) => t.end !== "cut").length} uncut, ${tables.filter((t) => t.events.length > 0).length} with events`,
    );
  return failures.length === 0 && rows.length === count;
};

const main = async (): Promise<void> => {
  const count = Number(process.argv[2] ?? 1000);
  const start = Number(process.argv[3] ?? 0);
  const ok = await families.reduce<Promise<boolean>>(async (acc, fam) => {
    const before = await acc;
    return (await run(fam, start, Math.ceil(count * fam.share))) && before;
  }, Promise.resolve(true));
  process.exitCode = ok ? 0 : 1;
};

await main();
