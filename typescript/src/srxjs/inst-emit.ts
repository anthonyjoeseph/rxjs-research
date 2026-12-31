import { Observable } from "rxjs";

// AN INSTANT: the subscribe burst, or everything one asynchronous call of a
// cold's `next` or `complete` causes before it returns.  Each runs as one
// action of rxjs's `queueScheduler`, which holds back whatever is scheduled
// on it meanwhile until the action returns.  So an instant's end is heard by
// scheduling on the queue (`ending`), and nothing here names an instant.

// What every srxjs observable emits.  `begin` says that more may still come
// in this instant, from work whoever reads this cannot otherwise see: a
// batch not yet released below, or a reader newly joined.  Only a batch
// heeds it; to every other operator it is nothing.
export type InstEmit<A> =
  { readonly type: "begin" } | { readonly type: "value"; readonly value: A };

// The oracle ties this to the Agda elaboration (`simultaneous.SObs`).
export type SObservable<A> = Observable<InstEmit<A>>;

export const value = <A>(a: A): InstEmit<A> => ({ type: "value", value: a });

export const begin: InstEmit<never> = { type: "begin" };
