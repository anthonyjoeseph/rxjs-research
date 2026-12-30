# Composite operator spec

Operators built only from the `Obs` primitives, and what is true of them for every program.

**Reading a law.** A *run* is what a subscriber at the root is shown first: values and the end, each at its tick.
`s ≈ t`: every run of one is a run of the other, tick for tick. *Live*: finitely many steps up to any tick, so it never hangs.
"So far" laws hold of every run, hanging programs included; "at the end" laws speak of runs that completed.

## Nothing lost, nothing reordered
1. `buffer(c)`: the buffers joined are, so far, a prefix of the source's values, and at the end all of them. `bufferCount(n)`: the same, and it completes when the source does.
2. `window(c)`: the windows merged show, so far, the source's values, and at the end all of them.
3. `partition(p)` over one shared source: the two halves merged ≈ the source. (Over a cold source subscribed twice it is false: the halves come one after the other.)
4. `bufferCount(n)`: every buffer has `n` values, except possibly the last, which has 1 to `n`.

## Every output obeys a rule
5. `scan(f)` with `R b (f b a)` always: each output is `R`-related to the next. Adding naturals never decreases.
6. `distinctUntilChanged`: no two neighbours are equal.
7. `pairwise`: each pair's second is the next pair's first.
8. `filter(p)`: every output satisfies `p`. `take(n)`: at most `n` outputs.

## Two programs are the same program
9. `mergeMap(x => of(f(x)))` ≈ `map(f)`.
10. `concatMap(f)` ≈ `mergeMap(f)` when every inner completes within its subscribe call.
11. `filter(p), filter(q)` ≈ `filter(p && q)`; the same for `takeWhile`.
12. `merge(a, b)` ≈ `merge(b, a)` when both are live and share no tick.
13. A pipeline of `map`/`filter`/`scan`/`takeWhile` over `of(xs)` ≈ `of` the same list functions of `xs`.
14. Monad laws. Left and right unit: all four flattenings. Associativity: `mergeMap`; `concatMap` for live programs, values only (the left nesting subscribes earlier). False for `switchMap` and `exhaustMap`.

## Glitch-freedom
15. `combineLatest(a, a.pipe(map(f)))` over one shared `a`, batched: the last pair of every batch is `(x, f(x))`.
16. Batching a batched stream wraps each batch in a singleton and changes nothing else.
17. `map`, `scan`: outputs leave in the instants of the inputs, one for one. `filter`: in a subsequence of them.

## Subscriptions
18. With each inner announcing its start and end: `mergeMap(_, n)` never has more than `n` started and not ended; `exhaustMap` never more than one; under `switchMap` every value belongs to the latest inner started.
19. Once a program has ended, it does no more work (`takeWhile` included).
20. `concatMap` starts its inners in the order their values arrived, skipping none.

## Time
21. `debounceTime(d)`: each output is a source value after which the source is silent for `d`, shown `d` later; or the source's last, shown as it completes.
22. `delay(d)`: the same values in the same order, each exactly `d` later.
23. `throttleTime(d)`: outputs are source values at their own ticks, at least `d` apart.

## Recursion
24. `expand(f)`: over a finite tree of results, whatever their timing, it completes, showing each node once.
25. Over synchronous results, `expand(f)` is depth first and `expand(f, 1)` breadth first.
26. `repeat(n)` ≈ `n` copies joined with `concat`.

## All at once
27. Two programs built alike over related values show related values at the same positions. So an operator that never inspects its values commutes with `map`.
