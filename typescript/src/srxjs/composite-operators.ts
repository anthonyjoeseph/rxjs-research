import { SchedulerLike, asyncScheduler, timer } from "rxjs";
import { SObservable } from "./inst-emit.js";
import {
  FlatOp,
  connect,
  defer,
  empty,
  flatMap,
  fromObservable,
  map,
  of,
  scan,
  takeWhile,
} from "./primitive-operators.js";

// THE COMPOSITE OPERATORS: rxjs's operators built from the primitives
// alone, each as `composite.Operators` builds it.
//
// A SOURCE'S COMPLETION IS READ AS A VALUE (`notices`) wherever rxjs acts
// on it: `bufferCount` flushes, `debounceTime` shows what it holds,
// `throttleTime` stops waiting on its timer.

//////////////////////////////////////////////////////////////////////////
// The flattenings, by their rxjs names

export const mergeMap = <A, B>(
  f: (a: A) => SObservable<B>,
  concurrent?: number,
) => flatMap<A, B>({ type: "merge", concurrent }, f);

export const concatMap = <A, B>(f: (a: A) => SObservable<B>) =>
  flatMap<A, B>({ type: "merge", concurrent: 1 }, f);

export const switchMap = <A, B>(f: (a: A) => SObservable<B>) =>
  flatMap<A, B>({ type: "switch" }, f);

export const exhaustMap = <A, B>(f: (a: A) => SObservable<B>) =>
  flatMap<A, B>({ type: "exhaust" }, f);

export const merge = <A>(...sources: SObservable<A>[]): SObservable<A> =>
  of(...sources).pipe(mergeMap((s) => s));

export const concat = <A>(...sources: SObservable<A>[]): SObservable<A> =>
  of(...sources).pipe(concatMap((s) => s));

//////////////////////////////////////////////////////////////////////////
// One value at a time

// Each value replaced by a list, at once.
const spread = <A, B>(f: (a: A) => readonly B[]) =>
  mergeMap((a: A) => of(...f(a)));

export const filter = <A>(p: (a: A) => boolean) =>
  spread((a: A) => (p(a) ? [a] : []));

type Stepped<S, B> = readonly [S, readonly B[]];

// A state, and what each step shows.
const machine =
  <S, A, B>(f: (s: S, a: A) => Stepped<S, B>, seed: S) =>
  (source: SObservable<A>): SObservable<B> =>
    source.pipe(
      scan(([s]: Stepped<S, B>, a: A) => f(s, a), [seed, []]),
      spread(([, shown]) => shown),
    );

export const take =
  <A>(n: number) =>
  (source: SObservable<A>): SObservable<A> =>
    n <= 0
      ? empty
      : source.pipe(
          scan(
            ([i]: Stepped<number, A>, a: A): Stepped<number, A> => [i + 1, [a]],
            [0, []],
          ),
          takeWhile(([i]) => i < n, true),
          spread(([, shown]) => shown),
        );

type Maybe<A> = { readonly just: A } | null;

export const distinctUntilChanged = <A>(
  same: (a: A, b: A) => boolean = (a, b) => a === b,
) =>
  machine<Maybe<A>, A, A>(
    (last, a) => [{ just: a }, last !== null && same(last.just, a) ? [] : [a]],
    null,
  );

export const pairwise = <A>() =>
  machine<Maybe<A>, A, [A, A]>(
    (last, a) => [{ just: a }, last === null ? [] : [[last.just, a]]],
    null,
  );

//////////////////////////////////////////////////////////////////////////
// One after another

// The source subscribed `n` times, each once the last completes.
export const repeat =
  <A>(n: number) =>
  (source: SObservable<A>): SObservable<A> =>
    of(...Array.from({ length: n }, () => null)).pipe(concatMap(() => source));

// The values, then the completion as one more.
const notices = <A>(source: SObservable<A>): SObservable<Maybe<A>> =>
  concat<Maybe<A>>(source.pipe(map((a) => ({ just: a }))), of(null));

//////////////////////////////////////////////////////////////////////////
// Buffers and windows

// Buffers of `n`, the rest as the source completes.
export const bufferCount =
  <A>(n: number) =>
  (source: SObservable<A>): SObservable<A[]> =>
    notices(source).pipe(
      machine<A[], Maybe<A>, A[]>((held, a) => {
        if (a === null) return [[], held.length === 0 ? [] : [held]];
        const next = [...held, a.just];
        return next.length === n ? [[], [next]] : [next, []];
      }, []),
    );

// A value, a word from the notifier, or the source's completion.
type Token<A> = { readonly item: A } | "cut" | "stop";

// The source and its notifier, over once the source is.
const tokens = <A>(
  notifier: SObservable<unknown>,
  source: SObservable<A>,
): SObservable<Token<A>> =>
  merge<Token<A>>(
    concat<Token<A>>(source.pipe(map((item) => ({ item }))), of("stop")),
    notifier.pipe(map(() => "cut")),
  ).pipe(takeWhile((t) => t !== "stop", true));

// What is held leaves at each word from `notifier`, and as the source
// completes.
export const buffer =
  (notifier: SObservable<unknown>) =>
  <A>(source: SObservable<A>): SObservable<A[]> =>
    tokens(notifier, source).pipe(
      machine<A[], Token<A>, A[]>(
        (held, t) =>
          typeof t === "string" ? [[], [held]] : [[...held, t.item], []],
        [],
      ),
    );

// A window shuts before the next opens.
type Pane<A> = { readonly item: A } | "shut" | "open";

const panes = <A>(t: Token<A>): Pane<A>[] =>
  t === "cut" ? ["shut", "open"] : t === "stop" ? ["shut"] : [t];

// `window(notifier)`, each window put through `f` and flattened by `op`.
export const window =
  <A, B>(
    notifier: SObservable<unknown>,
    f: (pane: SObservable<A>) => SObservable<B>,
    op: FlatOp = { type: "merge" },
  ) =>
  (source: SObservable<A>): SObservable<B> =>
    connect(
      concat<Pane<A>>(
        of("open"),
        tokens(notifier, source).pipe(spread((t) => panes(t))),
      ),
      (shared) =>
        shared.pipe(
          filter((p) => p === "open"),
          flatMap(op, () =>
            f(
              shared.pipe(
                takeWhile((p) => p !== "shut"),
                spread((p) => (typeof p === "string" ? [] : [p.item])),
              ),
            ),
          ),
        ),
    );

// `partition(p)` of one shared source, its halves put through `f`.
export const partition =
  <A, B>(
    p: (a: A) => boolean,
    f: (yes: SObservable<A>, no: SObservable<A>) => SObservable<B>,
  ) =>
  (source: SObservable<A>): SObservable<B> =>
    connect(source, (shared) =>
      f(shared.pipe(filter(p)), shared.pipe(filter((a) => !p(a)))),
    );

//////////////////////////////////////////////////////////////////////////
// combineLatest

type Side<A, B> = { readonly left: A } | { readonly right: B };

export const combineLatest = <A, B>(
  a: SObservable<A>,
  b: SObservable<B>,
): SObservable<[A, B]> =>
  merge<Side<A, B>>(
    a.pipe(map((left) => ({ left }))),
    b.pipe(map((right) => ({ right }))),
  ).pipe(
    machine<[Maybe<A>, Maybe<B>], Side<A, B>, [A, B]>(
      ([l, r], side) => {
        const left = "left" in side ? { just: side.left } : l;
        const right = "right" in side ? { just: side.right } : r;
        return [
          [left, right],
          left === null || right === null ? [] : [[left.just, right.just]],
        ];
      },
      [null, null],
    ),
  );

//////////////////////////////////////////////////////////////////////////
// Time

const after = (ms: number, scheduler: SchedulerLike): SObservable<unknown> =>
  fromObservable(timer(ms, scheduler));

export const delay = <A>(
  ms: number,
  scheduler: SchedulerLike = asyncScheduler,
) => mergeMap((a: A) => after(ms, scheduler).pipe(map(() => a)));

// Each value waits for its timer or the source's completion, whichever is
// first, unless the next value comes before both.
export const debounceTime =
  <A>(ms: number, scheduler: SchedulerLike = asyncScheduler) =>
  (source: SObservable<A>): SObservable<A> =>
    connect(notices(source), (shared) =>
      shared.pipe(
        mergeMap((m) =>
          m === null
            ? empty
            : merge<A[]>(
                shared.pipe(map((next) => (next === null ? [m.just] : []))),
                after(ms, scheduler).pipe(map(() => [m.just])),
              ).pipe(
                take(1),
                spread((shown) => shown),
              ),
        ),
      ),
    );

// A value leaves at once and starts the timer; those met while it runs are
// dropped.  The source's completion waits for no timer.
export const throttleTime =
  <A>(ms: number, scheduler: SchedulerLike = asyncScheduler) =>
  (source: SObservable<A>): SObservable<A> =>
    connect(notices(source), (shared) =>
      merge<Maybe<A>>(
        shared.pipe(
          spread((m) => (m === null ? [] : [m])),
          exhaustMap((m) =>
            concat<Maybe<A>>(
              of(m),
              after(ms, scheduler).pipe(
                take(1),
                spread(() => []),
              ),
            ),
          ),
        ),
        shared.pipe(filter((m) => m === null)),
      ).pipe(
        takeWhile((m) => m !== null),
        spread((m) => (m === null ? [] : [m.just])),
      ),
    );

//////////////////////////////////////////////////////////////////////////
// Recursion

// Each value shown, then run through `f`, its results too.
export const expand = <A>(
  f: (a: A) => SObservable<A>,
): ((source: SObservable<A>) => SObservable<A>) =>
  mergeMap((a) =>
    merge(
      of(a),
      defer(() => f(a).pipe(expand(f))),
    ),
  );

// One level of the tree of results: each value shown, its results kept.
type Level<A> = { readonly shown: A } | { readonly result: A };

const level = <A>(
  f: (a: A) => SObservable<A>,
  values: readonly A[],
): SObservable<Level<A>> =>
  of(...values).pipe(
    concatMap((a) =>
      merge<Level<A>>(
        of({ shown: a }),
        f(a).pipe(map((result) => ({ result }))),
      ),
    ),
  );

// `of(...values).pipe(expand(f, 1))` for one value: one at a time, results
// queued behind every value already waiting.
export const expandOne = <A>(
  f: (a: A) => SObservable<A>,
  ...values: A[]
): SObservable<A> =>
  notices(level(f, values)).pipe(
    machine<A[], Maybe<Level<A>>, { readonly shown: A } | readonly A[]>(
      (kept, m) =>
        m === null
          ? [[], [kept]]
          : "shown" in m.just
            ? [kept, [m.just]]
            : [[...kept, m.just.result], []],
      [],
    ),
    mergeMap((next) =>
      "shown" in next
        ? of(next.shown)
        : next.length === 0
          ? empty
          : defer(() => expandOne(f, ...next)),
    ),
  );
