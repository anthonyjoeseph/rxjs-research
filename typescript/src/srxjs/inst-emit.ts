import { Observable } from "rxjs";

// THE INSTANT: the subscribe burst, or everything one asynchronous call of
// a cold's `next` or `complete` causes before it returns.  `over` fires
// once, as that call returns, and then completes.  A cold sends it whether
// or not anything still listens to the cold, so an instant's end never
// depends on the path its values took.  An instant is known by identity:
// two are the same only if they are the same object.
export type Instant = { readonly over: Observable<void> };

// What every srxjs observable emits.  `begin` opens an instant and comes
// ahead of everything the instant shows; whatever leaves after it, until
// the next `begin`, is of that instant.  What leaves before any `begin` is
// of the subscribe burst.
export type InstEmit<A> =
  | { readonly type: "begin"; readonly instant: Instant }
  | { readonly type: "value"; readonly value: A };

// The Agda elaboration (`simultaneous.SObs`), which the spec is proven of,
// has no `over`: its batcher subscribes a leaf that emits as the instant it
// is subscribed in ends.  The oracle ties the two.
export type SObservable<A> = Observable<InstEmit<A>>;

export const value = <A>(a: A): InstEmit<A> => ({ type: "value", value: a });

export const begin = (instant: Instant): InstEmit<never> => ({
  type: "begin",
  instant,
});
