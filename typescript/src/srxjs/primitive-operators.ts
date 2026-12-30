import * as rx from "rxjs";
import { InstEmit, SObservable, begin, value } from "./inst-emit.js";

// THE PRIMITIVES, each a function over `SObservable`, written in rxjs's own
// operators.  Everything in `composite-operators` is built from these.
// Values, their order and their timing are those of the rxjs operator of
// the same name; a `begin` passes through untouched.
//
// Errors are outside the model: one passes through as rxjs passes it, and
// a batch not yet released is lost with it.

const isBegin = (
  e: InstEmit<unknown>,
): e is Extract<InstEmit<unknown>, { type: "begin" }> => e.type === "begin";

const isValue = <A>(
  e: InstEmit<A>,
): e is Extract<InstEmit<A>, { type: "value" }> => e.type === "value";

const mapValue =
  <A, B>(f: (a: A) => B) =>
  (e: InstEmit<A>): InstEmit<B> =>
    isValue(e) ? value(f(e.value)) : e;

//////////////////////////////////////////////////////////////////////////
// The leaves

// Sent as a cold's own subscribe call returns: what follows is async.
const LATE = { kind: "late" } as const;

// `new Observable(subscribe)`.  What is sent before `subscribe` returns is
// of whatever instant subscribed the cold; every later call of `next`, and
// a later `complete`, is an instant of its own, even two in one callback.
//
// Calling `next` from inside another `next`'s cascade is unsupported: the
// outer instant is cut in two.
//
// The instant's step sends to a subscriber that may be cut part-way, and
// runs on to `over` all the same.
export const cold = <A>(
  subscribe: (subscriber: rx.Subscriber<A>) => rx.TeardownLogic,
): SObservable<A> =>
  rx
    .merge(new rx.Observable(subscribe).pipe(rx.materialize()), rx.of(LATE))
    .pipe(
      rx.scan(
        (
          { late }: Phase<A>,
          sent: rx.ObservableNotification<A> | typeof LATE,
        ): Phase<A> =>
          sent.kind === "late" ? { late: true } : { late, notification: sent },
        { late: false },
      ),
      rx.mergeMap(({ late, notification }) =>
        notification === undefined
          ? rx.EMPTY
          : late
            ? step(notification)
            : rx.of(emitOf(notification)),
      ),
      rx.dematerialize(),
    );

type Phase<A> = {
  late: boolean;
  notification?: rx.ObservableNotification<A>;
};

const emitOf = <A>(
  n: rx.ObservableNotification<A>,
): rx.ObservableNotification<InstEmit<A>> =>
  n.kind === "N" ? { kind: "N", value: value(n.value) } : n;

const step = <A>(
  n: rx.ObservableNotification<A>,
): rx.Observable<rx.ObservableNotification<InstEmit<A>>> =>
  new rx.Observable((out) => {
    const over = new rx.Subject<void>();
    out.next({ kind: "N", value: begin({ over }) });
    out.next(emitOf(n));
    over.next();
    over.complete();
    out.complete();
  });

export const empty: SObservable<never> = rx.EMPTY;

export const of = <A>(...values: A[]): SObservable<A> =>
  rx.from(values.map((a) => value(a)));

//////////////////////////////////////////////////////////////////////////
// One value at a time

export const map =
  <A, B>(f: (a: A) => B) =>
  (source: SObservable<A>): SObservable<B> =>
    source.pipe(rx.map(mapValue(f)));

export const scan =
  <A, B>(f: (acc: B, a: A) => B, seed: B) =>
  (source: SObservable<A>): SObservable<B> =>
    source.pipe(
      rx.scan(
        ({ acc }: { acc: B; emit?: InstEmit<B> }, e: InstEmit<A>) =>
          isValue(e)
            ? ((next: B) => ({ acc: next, emit: value(next) }))(f(acc, e.value))
            : { acc, emit: e },
        { acc: seed },
      ),
      rx.mergeMap(({ emit }) => (emit === undefined ? rx.EMPTY : rx.of(emit))),
    );

// `inclusive`: whether the first failing value leaves before the
// completion.
export const takeWhile =
  <A>(p: (a: A) => boolean, inclusive = false) =>
  (source: SObservable<A>): SObservable<A> =>
    source.pipe(rx.takeWhile((e) => !isValue(e) || p(e.value), inclusive));

//////////////////////////////////////////////////////////////////////////
// Flattening and sharing

// How `flatMap` takes a value while other lanes are live: runs them side by
// side, at most `concurrent` at once and the rest queued; switches to it;
// or ignores it.
export type FlatOp =
  | { readonly type: "merge"; readonly concurrent?: number }
  | { readonly type: "switch" }
  | { readonly type: "exhaust" };

const flattening = <A, B>(
  op: FlatOp,
  f: (a: A) => rx.Observable<B>,
): rx.OperatorFunction<A, B> => {
  switch (op.type) {
    case "merge":
      return rx.mergeMap((a) => f(a), op.concurrent);
    case "switch":
      return rx.switchMap((a) => f(a));
    case "exhaust":
      return rx.exhaustMap((a) => f(a));
  }
};

// `source` shared by `body`.  It is not the inner `connect`'s source
// itself: rxjs runs that to the end of its synchronous burst whatever
// unsubscribes below, so an infinite burst would never be cut.  It is
// queued in a concat until the body has subscribed, where a cut reaches it.
const share = <A, B>(
  source: rx.Observable<A>,
  body: (shared: rx.Observable<A>) => rx.Observable<B>,
): rx.Observable<B> =>
  rx.EMPTY.pipe(
    rx.connect((subscribed) =>
      rx.concat(subscribed, source).pipe(rx.connect(body)),
    ),
  );

// The outer's `begin`s go around the real operator, so a switch, an exhaust
// or a queue never holds one back.
export const flatMap =
  <A, B>(op: FlatOp, f: (a: A) => SObservable<B>) =>
  (source: SObservable<A>): SObservable<B> =>
    share(source, (outer) =>
      rx.merge(
        outer.pipe(rx.filter(isBegin)),
        outer.pipe(
          rx.filter((e) => isValue(e)),
          flattening(op, (e) => f(e.value)),
        ),
      ),
    );

// rxjs's `connect(selector)`: `body` is subscribed first, then `source`,
// once, however often `body` reads it.
export const connect = <A, B>(
  source: SObservable<A>,
  body: (shared: SObservable<A>) => SObservable<B>,
): SObservable<B> => source.pipe(rx.connect(body));

export const defer = <A>(make: () => SObservable<A>): SObservable<A> =>
  rx.defer(make);

//////////////////////////////////////////////////////////////////////////
// Batching

// An emit, the end of an instant, or the end of the run.
type Read<A> =
  InstEmit<A> | { readonly type: "over" } | { readonly type: "done" };

type Batching<A> = {
  readonly held: readonly A[];
  readonly out: readonly InstEmit<A[]>[];
};

const over: Read<never> = { type: "over" };
const done: Read<never> = { type: "done" };

// A begin's end is heard before the begin is passed on.
const heed = <A>(e: Read<A>): rx.Observable<Read<A>> =>
  e.type === "begin"
    ? rx.merge(e.instant.over.pipe(rx.map(() => over)), rx.of(e))
    : rx.of(e);

const batchStep = <A>({ held }: Batching<A>, e: Read<A>): Batching<A> => {
  switch (e.type) {
    case "value":
      return { held: [...held, e.value], out: [] };
    case "begin":
      return { held, out: [e] };
    case "over":
    case "done":
      return { held: [], out: held.length === 0 ? [] : [value([...held])] };
  }
};

// The values of one instant as one array, released as the instant ends, in
// the order they came.  The subscribe burst is one batch.  A run's end
// releases what is held and completes at once: its last instant may never
// end, where a source it left loops for ever.  So the run is read through a
// `connect`: `done` is queued before the run starts, and a run that ends
// within its subscribe burst is heard to end there and then.
//
// Each `begin` is sent on only once its `over` is heard here, so whatever
// batches the result again hears that `over` later, and meets this batch
// first.
//
// Meant for the top of a program, which is all the spec speaks of.  Below
// the top a batch leaves as its instant ends, so an operator reading a
// batched stream beside an unbatched one of the same instant can see that
// instant split in two.
export const batchSimultaneous = <A>(
  source: SObservable<A>,
): SObservable<A[]> =>
  rx
    .merge(
      source.pipe(rx.connect((run) => rx.concat(run, rx.of(done)))),
      rx.of(over),
    )
    .pipe(
      rx.mergeMap((e: Read<A>) => heed(e)),
      rx.takeWhile((e) => e.type !== "done", true),
      rx.scan((b: Batching<A>, e: Read<A>) => batchStep(b, e), {
        held: [],
        out: [],
      }),
      rx.mergeMap(({ out }) => rx.from(out)),
    );

//////////////////////////////////////////////////////////////////////////
// To and from rxjs

export const fromObservable = <A>(source: rx.Observable<A>): SObservable<A> =>
  cold((subscriber) => source.subscribe(subscriber));

export const toObservable = <A>(source: SObservable<A>): rx.Observable<A> =>
  source.pipe(
    rx.filter((e) => isValue(e)),
    rx.map((e) => e.value),
  );
