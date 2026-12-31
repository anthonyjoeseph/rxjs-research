import * as rx from "rxjs";
import { SObservable } from "./srxjs/inst-emit.js";
import * as P from "./srxjs/primitive-operators.js";
import * as C from "./srxjs/composite-operators.js";

// THE COMPOSITES AGAINST RXJS: each composite operator of srxjs, and the
// rxjs operator of its name, over the same drawn sources on a virtual
// clock, must show the same values at the same times and end alike.  Then
// the pinned batches: programs written out with what they batch as.
//
//   composites [COUNT]

type Timeline = { frames: [number, number[]][]; completes: boolean };

// A linear congruential draw: the `k`-th number of seed `s`, below `n`.
const draw = (s: number, k: number, n: number): number => {
  const mixed = Math.imul(s * 7919 + k * 104729 + 1, 2654435761) >>> 0;
  return ((mixed ^ (mixed >>> 15)) >>> 3) % n;
};

const timeline = (s: number, k: number): Timeline => ({
  frames: Array.from({ length: draw(s, k, 5) }, (_, i): [number, number[]] => [
    i * 4 + draw(s, k + 10 + i, 4),
    Array.from({ length: 1 + draw(s, k + 20 + i, 2) }, (_, j) =>
      draw(s, k + 30 + 2 * i + j, 5),
    ),
  ]),
  completes: draw(s, k + 40, 4) > 0,
});

const playing =
  (sch: rx.SchedulerLike) =>
  ({ frames, completes }: Timeline): rx.Observable<number> =>
    rx.concat(
      rx.merge(
        ...frames.map(([t, xs]) =>
          t === 0
            ? rx.from(xs)
            : rx.timer(t, sch).pipe(rx.mergeMap(() => rx.from(xs))),
        ),
      ),
      completes ? rx.EMPTY : rx.NEVER,
    );

type Case = {
  name: string;
  plain: (
    a: rx.Observable<number>,
    b: rx.Observable<number>,
    sch: rx.SchedulerLike,
  ) => rx.Observable<unknown>;
  simultaneous: (
    a: SObservable<number>,
    b: SObservable<number>,
    sch: rx.SchedulerLike,
  ) => SObservable<unknown>;
};

const even = (x: number): boolean => x % 2 === 0;
const smaller = (x: number): number[] => (x > 1 ? [x - 1, x - 2] : []);

const cases: Case[] = [
  {
    name: "mergeMap",
    plain: (a, b) => a.pipe(rx.mergeMap((x) => b.pipe(rx.map((y) => [x, y])))),
    simultaneous: (a, b) =>
      a.pipe(C.mergeMap((x) => b.pipe(P.map((y) => [x, y])))),
  },
  {
    name: "mergeMap of two",
    plain: (a, b) =>
      a.pipe(rx.mergeMap((x) => b.pipe(rx.map((y) => [x, y])), 2)),
    simultaneous: (a, b) =>
      a.pipe(C.mergeMap((x) => b.pipe(P.map((y) => [x, y])), 2)),
  },
  {
    name: "concatMap",
    plain: (a, b) => a.pipe(rx.concatMap((x) => b.pipe(rx.map((y) => [x, y])))),
    simultaneous: (a, b) =>
      a.pipe(C.concatMap((x) => b.pipe(P.map((y) => [x, y])))),
  },
  {
    name: "switchMap",
    plain: (a, b) => a.pipe(rx.switchMap((x) => b.pipe(rx.map((y) => [x, y])))),
    simultaneous: (a, b) =>
      a.pipe(C.switchMap((x) => b.pipe(P.map((y) => [x, y])))),
  },
  {
    name: "exhaustMap",
    plain: (a, b) =>
      a.pipe(rx.exhaustMap((x) => b.pipe(rx.map((y) => [x, y])))),
    simultaneous: (a, b) =>
      a.pipe(C.exhaustMap((x) => b.pipe(P.map((y) => [x, y])))),
  },
  {
    name: "merge",
    plain: (a, b) => rx.merge(a, b),
    simultaneous: (a, b) => C.merge(a, b),
  },
  {
    name: "concat",
    plain: (a, b) => rx.concat(a, b),
    simultaneous: (a, b) => C.concat(a, b),
  },
  {
    name: "filter",
    plain: (a) => a.pipe(rx.filter(even)),
    simultaneous: (a) => a.pipe(C.filter(even)),
  },
  ...[0, 1, 3].map((n): Case => ({
    name: `take(${n})`,
    plain: (a) => a.pipe(rx.take(n)),
    simultaneous: (a) => a.pipe(C.take(n)),
  })),
  {
    name: "distinctUntilChanged",
    plain: (a) => a.pipe(rx.distinctUntilChanged()),
    simultaneous: (a) => a.pipe(C.distinctUntilChanged()),
  },
  {
    name: "pairwise",
    plain: (a) => a.pipe(rx.pairwise()),
    simultaneous: (a) => a.pipe(C.pairwise()),
  },
  {
    name: "repeat",
    plain: (a) => a.pipe(rx.repeat(3)),
    simultaneous: (a) => a.pipe(C.repeat(3)),
  },
  ...[1, 2, 3].map((n): Case => ({
    name: `bufferCount(${n})`,
    plain: (a) => a.pipe(rx.bufferCount(n)),
    simultaneous: (a) => a.pipe(C.bufferCount(n)),
  })),
  {
    name: "buffer",
    plain: (a, b) => a.pipe(rx.buffer(b)),
    simultaneous: (a, b) => a.pipe(C.buffer(b)),
  },
  {
    name: "window, merged",
    plain: (a, b) =>
      a.pipe(rx.window(b), rx.mergeMap(rx.scan((n, x) => n + x, 0))),
    simultaneous: (a, b) =>
      a.pipe(
        C.window(
          b,
          P.scan((n, x) => n + x, 0),
        ),
      ),
  },
  {
    name: "window, switched",
    plain: (a, b) => a.pipe(rx.window(b), rx.switchMap(rx.pairwise())),
    simultaneous: (a, b) =>
      a.pipe(C.window(b, C.pairwise(), { type: "switch" })),
  },
  {
    name: "partition",
    plain: (a) =>
      a.pipe(
        rx.connect((s) =>
          rx.merge(
            s.pipe(rx.filter(even)),
            s.pipe(
              rx.filter((x) => !even(x)),
              rx.map((x) => -x),
            ),
          ),
        ),
      ),
    simultaneous: (a) =>
      a.pipe(
        C.partition(even, (yes, no) => C.merge(yes, no.pipe(P.map((x) => -x)))),
      ),
  },
  {
    name: "combineLatest",
    plain: (a, b) => rx.combineLatest([a, b]),
    simultaneous: (a, b) => C.combineLatest(a, b),
  },
  {
    name: "delay",
    plain: (a, _, sch) => a.pipe(rx.delay(3, sch)),
    simultaneous: (a, _, sch) => a.pipe(C.delay(3, sch)),
  },
  {
    name: "debounceTime",
    plain: (a, _, sch) => a.pipe(rx.debounceTime(3, sch)),
    simultaneous: (a, _, sch) => a.pipe(C.debounceTime(3, sch)),
  },
  {
    name: "throttleTime",
    plain: (a, _, sch) => a.pipe(rx.throttleTime(5, sch)),
    simultaneous: (a, _, sch) => a.pipe(C.throttleTime(5, sch)),
  },
  {
    name: "expand",
    plain: (a, _, sch) =>
      a.pipe(
        rx.expand((x) => rx.from(smaller(x)).pipe(rx.delay(x, sch))),
        rx.take(40),
      ),
    simultaneous: (a, _, sch) =>
      a.pipe(
        C.expand((x) => P.of(...smaller(x)).pipe(C.delay(x, sch))),
        C.take(40),
      ),
  },
  {
    name: "expandOne",
    plain: (_, __, sch) =>
      rx
        .of(4)
        .pipe(rx.expand((x) => rx.from(smaller(x)).pipe(rx.delay(x, sch)), 1)),
    simultaneous: (_, __, sch) =>
      C.expandOne((x) => P.of(...smaller(x)).pipe(C.delay(x, sch)), 4),
  },
  {
    name: "an endless burst, cut",
    plain: (a) =>
      a.pipe(
        rx.expand((x) => rx.of(x + 1)),
        rx.take(5),
      ),
    simultaneous: (a) =>
      a.pipe(
        C.expand((x) => P.of(x + 1)),
        C.take(5),
      ),
  },
];

const HORIZON = 200;

const logged = async (
  make: (sch: rx.VirtualTimeScheduler) => rx.Observable<unknown>,
): Promise<string> => {
  const sch = new rx.VirtualTimeScheduler();
  const log = rx.lastValueFrom(
    make(sch).pipe(
      rx.materialize(),
      rx.map((n) =>
        n.kind === "N" ? [sch.now(), n.value] : [sch.now(), n.kind],
      ),
      rx.takeUntil(rx.timer(HORIZON, sch)),
      rx.toArray(),
    ),
  );
  sch.flush();
  return JSON.stringify(await log);
};

type Verdict = { name: string; seed: number; got: string; want: string };

const compared = async (c: Case, seed: number): Promise<Verdict> => {
  const [a, b] = [timeline(seed, 0), timeline(seed, 100)];
  const raw = (sch: rx.SchedulerLike) => playing(sch);
  return {
    name: c.name,
    seed,
    got: await logged((sch) =>
      P.toObservable(
        c.simultaneous(
          P.fromObservable(raw(sch)(a)),
          P.fromObservable(raw(sch)(b)),
          sch,
        ),
      ),
    ),
    want: await logged((sch) => c.plain(raw(sch)(a), raw(sch)(b), sch)),
  };
};

// Real time: `cold` as its users write it.
const pinned: [string, SObservable<unknown>, unknown[]][] = [
  [
    "a burst",
    P.cold((sub) => {
      sub.next(1);
      sub.next(2);
      sub.complete();
    }),
    [[1, 2]],
  ],
  [
    "two in one callback",
    P.cold((sub) => {
      sub.next(1);
      const id = setTimeout(() => {
        sub.next(2);
        sub.next(3);
        sub.complete();
      });
      return () => clearTimeout(id);
    }),
    [[1], [2], [3]],
  ],
  [
    "a lane reading a shared source late",
    P.connect(
      P.fromObservable(rx.timer(1)).pipe(C.mergeMap(() => P.of(1, 2))),
      (s) =>
        s.pipe(
          C.take(1),
          C.mergeMap((x) => C.concat(P.of(x), s)),
        ),
    ),
    [[1, 2]],
  ],
  [
    "the diamond",
    P.connect(P.fromObservable(rx.interval(1).pipe(rx.take(3))), (a) =>
      C.combineLatest(a, a.pipe(P.map((x) => x * 10))),
    ),
    [
      [[0, 0]],
      [
        [1, 0],
        [1, 10],
      ],
      [
        [2, 10],
        [2, 20],
      ],
    ],
  ],
  [
    "batched twice",
    P.batchSimultaneous(
      P.fromObservable(rx.timer(1)).pipe(C.mergeMap(() => P.of(1, 2))),
    ),
    [[[1, 2]]],
  ],
  [
    "a shared burst batched below its connect",
    P.connect(
      C.concat(P.of(1, 2), P.fromObservable(rx.timer(1).pipe(rx.map(() => 9)))),
      (s) => P.batchSimultaneous(s),
    ),
    [[[1, 2]], [[9]]],
  ],
  [
    "beside its own batch",
    P.connect(P.fromObservable(rx.interval(1).pipe(rx.take(2))), (a) =>
      C.merge<unknown>(a, P.batchSimultaneous(a)),
    ),
    [
      [0, [0]],
      [1, [1]],
    ],
  ],
  [
    "beside its own batch, three deep",
    P.connect(P.fromObservable(rx.interval(1).pipe(rx.take(2))), (a) =>
      C.merge<unknown>(
        a,
        P.batchSimultaneous(a),
        P.batchSimultaneous(C.merge<unknown>(a, P.batchSimultaneous(a))),
      ),
    ),
    [
      [0, [0], [0, [0]]],
      [1, [1], [1, [1]]],
    ],
  ],
  [
    "a batch joined midway through an instant",
    P.connect(
      P.fromObservable(rx.interval(1).pipe(rx.take(2))).pipe(
        C.mergeMap((x) => (x === 0 ? P.of(1, 2, 3) : P.of(4))),
      ),
      (s) => s.pipe(C.exhaustMap(() => P.batchSimultaneous(s))),
    ),
    [[[2, 3]], [[4]]],
  ],
  // The batch of "b" waits before its reader joins, at 1.
  [
    "a reader joining a waiting batch",
    P.connect(
      P.fromObservable(rx.timer(1)).pipe(C.mergeMap(() => P.of(0, 1))),
      (s) =>
        C.merge<unknown>(
          s.pipe(C.mergeMap((x) => (x === 0 ? P.of("a") : P.empty))),
          P.connect(
            P.batchSimultaneous(
              s.pipe(C.mergeMap((x) => (x === 0 ? P.of("b") : P.empty))),
            ),
            (b) => s.pipe(C.mergeMap((x) => (x === 1 ? b : P.empty))),
          ),
        ),
    ),
    [["a", ["b"]]],
  ],
  [
    "a reader freed from a queue joining a waiting batch",
    P.connect(
      P.fromObservable(rx.timer(1)).pipe(C.mergeMap(() => P.of(0, 1))),
      (s) =>
        C.merge<unknown>(
          s.pipe(C.mergeMap((x) => (x === 0 ? P.of("a") : P.empty))),
          P.connect(
            P.batchSimultaneous(
              s.pipe(C.mergeMap((x) => (x === 0 ? P.of("b") : P.empty))),
            ),
            (b) =>
              C.concat<unknown>(
                s.pipe(
                  P.takeWhile((x) => x === 0),
                  C.mergeMap(() => P.empty),
                ),
                b,
              ),
          ),
        ),
    ),
    [["a", ["b"]]],
  ],
  [
    "a batch cut while it waits",
    P.fromObservable(rx.timer(1)).pipe(
      C.mergeMap(() => P.of("x", "y")),
      C.switchMap((v) =>
        P.batchSimultaneous(C.merge(P.of(v), P.fromObservable(rx.NEVER))),
      ),
      C.take(1),
    ),
    [[["y"]]],
  ],
];

const pin = async ([name, program, want]: (typeof pinned)[number]) => ({
  name,
  seed: 0,
  got: JSON.stringify(
    await rx.lastValueFrom(
      P.toObservable(P.batchSimultaneous(program)).pipe(rx.toArray()),
    ),
  ),
  want: JSON.stringify(want),
});

const main = async (): Promise<void> => {
  const count = Number(process.argv[2] ?? 500);
  const drawn = await Promise.all(
    cases.flatMap((c) =>
      Array.from({ length: count }, (_, seed) => compared(c, seed)),
    ),
  );
  const verdicts = [...drawn, ...(await Promise.all(pinned.map(pin)))];
  const bad = verdicts.filter(({ got, want }) => got !== want);
  const names = [...new Set(bad.map(({ name }) => name))];
  names.forEach((name) => {
    const of = bad.filter((v) => v.name === name);
    const least = of.reduce((x, y) =>
      y.want.length + y.got.length < x.want.length + x.got.length ? y : x,
    );
    console.log(
      `composites: FAIL ${name}, ${of.length} of ${verdicts.filter((v) => v.name === name).length}\n  seed ${least.seed} ${JSON.stringify([timeline(least.seed, 0), timeline(least.seed, 100)])}\n  srxjs  ${least.got}\n  rxjs   ${least.want}`,
    );
  });
  console.log(
    `composites: ${verdicts.length - bad.length}/${verdicts.length} agree, over ${cases.length} operators and ${pinned.length} pinned programs`,
  );
  process.exitCode = bad.length === 0 ? 0 : 1;
};

await main();
