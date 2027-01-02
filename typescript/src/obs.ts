import {
  EMPTY,
  NEVER,
  Observable,
  SchedulerLike,
  concat,
  connect,
  defer,
  exhaustMap,
  from,
  map,
  mergeMap,
  observeOn,
  of,
  queueScheduler,
  repeat,
  scan,
  subscribeOn,
  switchMap,
  takeWhile,
  timer,
} from "rxjs";
import { SObservable } from "./srxjs/inst-emit.js";
import * as S from "./srxjs/primitive-operators.js";
import { concat as concatS } from "./srxjs/composite-operators.js";

// THE TREE, AS AGDA PRINTS IT (`quickcheck.Code.showCode`), compiled onto
// real rxjs, or onto srxjs.  Every node is the operator of the same name
// in either; nothing here is an implementation of an operator.  Variables
// are positions counted from the innermost binder.

// `quickcheck.Ty`'s values: unit is null, a pair an array, a sum a
// one-key object.  A natural is exact, as Agda's `ℕ` is: a literal reads
// as a number, and arithmetic makes a bigint.
export type Value =
  null | boolean | number | bigint | Value[] | { l: Value } | { r: Value };

export type Tm =
  | ["var", number]
  | ["unit"]
  | ["bool", boolean]
  | ["if", Tm, Tm, Tm]
  | ["nat", number]
  | ["plus", Tm, Tm]
  | ["less", Tm, Tm]
  | ["pair", Tm, Tm]
  | ["fst", Tm]
  | ["snd", Tm]
  | ["inl", Tm]
  | ["inr", Tm]
  | ["case", Tm, Tm, Tm]
  | ["nil"]
  | ["cons", Tm, Tm]
  | ["digits", Tm];

export type FlatOp = ["merge"] | ["merge", number] | ["switch"] | ["exhaust"];

export type Code =
  | ["cold", [number, Value[]][], boolean, boolean, boolean]
  | ["ending", Tm]
  | ["empty"]
  | ["of", Tm[]]
  | ["map", Tm, Code]
  | ["scan", Tm, Tm, Code]
  | ["takeWhile", boolean, Tm, Code]
  | ["flatMap", FlatOp, Code, Code]
  | ["concat", Code, Code]
  | ["connect", Code, Code]
  | ["connected", number]
  | ["mu", Code]
  | ["var", number]
  | ["defer", Code]
  | ["batch", Code];

const nat = (v: Value): bigint => BigInt(v as number | bigint);
const pair = (v: Value): Value[] => v as Value[];

export const evalTm = (tm: Tm, th: Value[]): Value => {
  switch (tm[0]) {
    case "var":
      return th[tm[1]];
    case "unit":
      return null;
    case "bool":
      return tm[1];
    case "if":
      return evalTm(tm[1], th) === true ? evalTm(tm[2], th) : evalTm(tm[3], th);
    case "nat":
      return tm[1];
    case "plus":
      return nat(evalTm(tm[1], th)) + nat(evalTm(tm[2], th));
    case "less":
      return nat(evalTm(tm[1], th)) < nat(evalTm(tm[2], th));
    case "pair":
      return [evalTm(tm[1], th), evalTm(tm[2], th)];
    case "fst":
      return pair(evalTm(tm[1], th))[0];
    case "snd":
      return pair(evalTm(tm[1], th))[1];
    case "inl":
      return { l: evalTm(tm[1], th) };
    case "inr":
      return { r: evalTm(tm[1], th) };
    case "case": {
      const e = evalTm(tm[1], th) as { l: Value } | { r: Value };
      return "l" in e
        ? evalTm(tm[2], [e.l, ...th])
        : evalTm(tm[3], [e.r, ...th]);
    }
    case "nil":
      return [];
    case "cons":
      return [evalTm(tm[1], th), ...pair(evalTm(tm[2], th))];
    case "digits":
      return pair(evalTm(tm[1], th)).reduce<bigint>(
        (n, a) => n * 10n + nat(a),
        1n,
      );
  }
};

// A scripted cold: frames, each a gap after the one before it, a tick
// more than it says past the first.  A first frame with no gap is
// synchronous; each later one is a timer set where the frame before it
// ends, as `quickcheck.Clock.asked` plays it.
// A cold is a primitive source: a later frame stands for one timer
// callback calling `next` once per value, so each value is an emission
// of its own.  `timer` then `from` is only how rxjs plays that here; it
// is not a timer whose one emission cascades into the values.
const frame = (sch: SchedulerLike, gap: number, xs: Value[]) =>
  timer(gap, sch).pipe(mergeMap(() => from(xs)));

// Every frame a tick more than its gap after the one before it.
const following = (sch: SchedulerLike, frames: [number, Value[]][]) =>
  concat(...frames.map(([gap, xs]) => frame(sch, gap + 1, xs)));

// What is played after the subscribe call returns, and how.
type Late = (played: Observable<Value>) => Observable<Value>;

// A replay starts a tick after the last frame, as `quickcheck.Code.scriptML`
// restarts, so it is never synchronous.
const scripted = (
  sch: SchedulerLike,
  late: Late,
  frames: [number, Value[]][],
  completes: boolean,
  loops: boolean,
): Observable<Value> => {
  if (frames.length === 0) return completes && !loops ? EMPTY : NEVER;
  const [[gap, xs], ...others] = frames;
  const end = loops
    ? following(sch, frames).pipe(repeat())
    : completes
      ? EMPTY
      : NEVER;
  const rest = concat(following(sch, others), end);
  return gap === 0
    ? concat(from(xs), others.length === 0 && !loops ? end : late(rest))
    : late(concat(frame(sch, gap, xs), rest));
};

// One that `turns` begins as many frames along as the tick it is
// subscribed at, as `quickcheck.Code.turned` has it.
const cold = (
  sch: SchedulerLike,
  late: Late,
  frames: [number, Value[]][],
  completes: boolean,
  loops: boolean,
  turns: boolean,
): Observable<Value> =>
  turns && frames.length > 0
    ? defer(() => {
        const k = sch.now() % frames.length;
        return scripted(
          sch,
          late,
          [...frames.slice(k), ...frames.slice(0, k)],
          completes,
          loops,
        );
      })
    : scripted(sch, late, frames, completes, loops);

// One library's operators, `O` its observable of a value.  rxjs has no
// batch, and is never handed a program holding one.
type Library<O> = {
  cold: (source: Observable<Value>) => O;
  empty: O;
  of: (values: Value[]) => O;
  map: (f: (a: Value) => Value, s: O) => O;
  scan: (f: (acc: Value, a: Value) => Value, seed: Value, s: O) => O;
  takeWhile: (p: (a: Value) => boolean, inclusive: boolean, s: O) => O;
  flatMap: (op: FlatOp, lane: (a: Value) => O, s: O) => O;
  concat: (s: O, t: O) => O;
  connect: (s: O, body: (shared: O) => O) => O;
  defer: (make: () => O) => O;
  batch?: (s: O) => O;
  // told as the running instant ends: only plain rxjs is handed one
  ending?: (a: Value) => O;
  late?: Late;
};

export const rxjs: Library<Observable<Value>> = {
  cold: (source) => source,
  empty: EMPTY,
  of: (values) => of(...values),
  map: (f, s) => s.pipe(map(f)),
  scan: (f, seed, s) => s.pipe(scan(f, seed)),
  takeWhile: (p, inclusive, s) => s.pipe(takeWhile(p, inclusive)),
  flatMap: (op, lane, s) => {
    switch (op[0]) {
      case "merge":
        return s.pipe(op.length === 2 ? mergeMap(lane, op[1]) : mergeMap(lane));
      case "switch":
        return s.pipe(switchMap(lane));
      case "exhaust":
        return s.pipe(exhaustMap(lane));
    }
  },
  concat: (s, t) => concat(s, t),
  connect: (s, body) => s.pipe(connect(body)),
  defer,
};

// Plain rxjs where an instant has an end to hear: each call of a cold's
// `next` or `complete` past its subscribe is an action of the queue.
export const queued: Library<Observable<Value>> = {
  ...rxjs,
  ending: (a) => of(a).pipe(subscribeOn(queueScheduler)),
  late: (played) => played.pipe(observeOn(queueScheduler)),
};

export const srxjs: Library<SObservable<Value>> = {
  cold: S.fromObservable,
  empty: S.empty,
  of: (values) => S.of(...values),
  map: (f, s) => s.pipe(S.map(f)),
  scan: (f, seed, s) => s.pipe(S.scan(f, seed)),
  takeWhile: (p, inclusive, s) => s.pipe(S.takeWhile(p, inclusive)),
  flatMap: (op, lane, s) =>
    s.pipe(
      S.flatMap(
        op[0] === "merge"
          ? { type: "merge", concurrent: op[1] }
          : { type: op[0] },
        lane,
      ),
    ),
  concat: (s, t) => concatS(s, t),
  connect: S.connect,
  defer: S.defer,
  batch: (s) => s.pipe(S.batchSimultaneous),
};

// The recursion variables, unfolded at most `n` more times; the last
// unfolding is a cold that never emits, as `quickcheck.Code.knot` cuts it.
type Rec<O> = () => O;

// What is done to each cold's source: the oracle logs its teardown.
export type Hear = (source: Observable<Value>) => Observable<Value>;

type Scope<O> = {
  lib: Library<O>;
  sch: SchedulerLike;
  hear: Hear;
  n: number;
  g: Rec<O>[]; // bound by a `mu`, not yet past a `defer`
  d: Rec<O>[]; // usable
  th: Value[]; // the elements of the enclosing lanes
  gamma: O[]; // the `connect` handles
};

const knot =
  <O>(s: Scope<O>, c: Code): Rec<O> =>
  () =>
    s.n === 0
      ? s.lib.cold(s.hear(NEVER))
      : compile(
          { ...s, n: s.n - 1, g: [knot({ ...s, n: s.n - 1 }, c), ...s.g] },
          c,
        );

const compile = <O>(s: Scope<O>, code: Code): O => {
  const { lib } = s;
  switch (code[0]) {
    case "cold":
      return lib.cold(
        s.hear(
          cold(
            s.sch,
            lib.late ?? ((played) => played),
            code[1],
            code[2],
            code[3],
            code[4],
          ),
        ),
      );
    case "ending": {
      if (lib.ending === undefined)
        throw new Error("an ending in a program for a library without one");
      return lib.ending(evalTm(code[1], s.th));
    }
    case "empty":
      return lib.empty;
    case "of":
      return lib.of(code[1].map((t) => evalTm(t, s.th)));
    case "map": {
      const f = code[1];
      return lib.map((a) => evalTm(f, [a, ...s.th]), compile(s, code[2]));
    }
    case "scan": {
      const f = code[1];
      return lib.scan(
        (acc, a) => evalTm(f, [a, acc, ...s.th]),
        evalTm(code[2], s.th),
        compile(s, code[3]),
      );
    }
    case "takeWhile": {
      const [, inclusive, p, src] = code;
      return lib.takeWhile(
        (a) => evalTm(p, [a, ...s.th]) === true,
        inclusive,
        compile(s, src),
      );
    }
    case "flatMap": {
      const [, op, l, src] = code;
      return lib.flatMap(
        op,
        (a) => compile({ ...s, th: [a, ...s.th] }, l),
        compile(s, src),
      );
    }
    case "concat":
      return lib.concat(compile(s, code[1]), compile(s, code[2]));
    case "connect": {
      const b = code[2];
      return lib.connect(compile(s, code[1]), (sh) =>
        compile({ ...s, gamma: [sh, ...s.gamma] }, b),
      );
    }
    case "connected":
      return s.gamma[code[1]];
    case "mu":
      return compile({ ...s, g: [knot(s, code[1]), ...s.g] }, code[1]);
    case "var":
      return s.d[code[1]]();
    case "defer": {
      const c = code[1];
      return lib.defer(() => compile({ ...s, g: [], d: [...s.g, ...s.d] }, c));
    }
    case "batch": {
      if (lib.batch === undefined)
        throw new Error("a batch in a program for a library without one");
      return lib.batch(compile(s, code[1]));
    }
  }
};

export const compileProg = <O>(
  lib: Library<O>,
  sch: SchedulerLike,
  hear: Hear,
  n: number,
  code: Code,
): O => compile({ lib, sch, hear, n, g: [], d: [], th: [], gamma: [] }, code);
