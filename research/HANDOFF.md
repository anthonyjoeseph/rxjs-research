# `batch-simultaneous` in the `Obs` tree: where this stands

Delete this file when the job lands.

**Asked for (Anthony):** `batchSimultaneous` becomes a former of the `Obs`
tree, named `batch-simultaneous`, one array per instant; then `spec` is
updated to match.

**Done**

- TypeScript: the elaboration supports nested batches (merged).
- `Tree.agda`: `ObsOf B C` carries the former; `Obs` cannot use it,
  `SObs` can, `Unbatched` is an author's program without it.
- `InstEmit.agda`, `SObs.agda`: the new elaboration. A cold sends no
  `begin`; each `connected` read is `merge (of (begin ∷ [])) (connected i)`;
  `begin` means only "more may still come in this instant"; the batcher asks
  for the instant's end afresh on every emit.
- `TableEnv`, `ColdLeaf`, `TableCold` check.

**Stage 1: `spec` as it is stated now, over `Unbatched`**

1. `JoinedRows`, then the table and order facts of a joined read, then
   the `connected` clauses of `rel` and `rel-coh` in `TableRel`.
2. `TableErasure`, `Relations`.
3. Delete the `Cold*` modules nothing reads any more.
4. The batcher: `Unshut`, `Told`, `Heeded`, `Heard`, `Batches`, for a
   `switchMap` over the told run in place of a merge.
5. Delete `Led*`, moving the helpers other modules read.
6. Mirror in TypeScript: the batcher's run is `connect`'s source directly.
7. `quickcheck/Code`, `Oracle`, and `obs.ts` learn the former.

**Stage 2: `spec` over nested batches.** The statement is Anthony's to
choose. Leaning: for every program `s`, batches allowed inside, elaborated
`batch-simultaneous s` groups elaborated `s` by instant, and erasure holds
for unbatched programs.
